# Scala 3.9: заметки о зависимой типизации

Проверено на Scala 3.9.0. Каждый фрагмент — отдельный объект, сообщения
компилятора приведены дословно.

---

## 1. Две разные причины `is uninhabited`

### 1.1. Селектор — сам `Nothing`

```scala
type M[X] = X match
  case Int => String

summon[M[Nothing] =:= String]
```

```
Cannot prove that M[Nothing] =:= String.

Note: a match type could not be fully reduced:
  trying to reduce  M[Nothing]
  failed since selector Nothing
  is uninhabited (there are no values of that type).
```

Тривиальный случай: у `Nothing` нет значений, редукция невозможна.

### 1.2. Необитаема обёртка над `Nothing`-лямбдой

```scala
trait HK[F[_ <: Nothing]]
type Bad  = HK[[_ <: Nothing] =>> Nothing]
type Good = HK[[_ <: Nothing] =>> Int]

type M[X] = X match
  case Bad  => Int
  case Good => String

summon[M[Good] =:= String]   // компилируется
summon[M[Bad] =:= Int]
```

```
Cannot prove that M[Bad] =:= Int.

Note: a match type could not be fully reduced:
  trying to reduce  M[Bad]
  failed since selector Bad
  is uninhabited (there are no values of that type).
```

Здесь `HK[…]` сам по себе не `Nothing`: `M[Good]` редуцируется. Ломает
только лямбда с `resultType = Nothing` — при проверке несовместности
вариантов к ней применяется правило `Nothing ⋔ T`.

Обёртка не должна применять лямбду. Если записать

```scala
type C[F[_ <: Nothing]] = F[Nothing]
type Bad = C[[_ <: Nothing] =>> Nothing]   // Bad = Nothing
```

то `Bad` схлопывается в `Nothing`, и сообщение будет таким же, но причина —
пункт 1.1, а не правило для лямбд.

**Вывод:** не пропускать `Nothing`-значные лямбды через типы, для которых
доказывается несовместность; матчить по конкретному индексу.

---

## 2. `match` по значению не редуцирует match type

```scala
type IfB[b <: Boolean] = b match
  case false => String
  case true  => Int

def f(b: Boolean & Singleton): IfB[b.type] = b match
  case false => "s"
  case true  => 1
```

Код корректен по смыслу: в каждой ветке возвращается значение нужного типа.
Но компилятор сужает только значение, а не тип-селектор:

```
Found:    ("s" : String)
Required: IfB[(b : Boolean & Singleton)]

Note: a match type could not be fully reduced:
  trying to reduce  IfB[(b : Boolean & Singleton)]
  failed since selector (b : Boolean & Singleton)
  does not match  case (false : Boolean) => String
  and cannot be shown to be disjoint from it either.
```

Ветка `case false` не даёт уравнение `b.type = false.type` для редукции
match type. То же самое с обычным полиморфным параметром:

```scala
def g[i <: Boolean](v: i): i = v match
  case false => false   // Found: (false : Boolean), Required: i
  case true  => true
```

**Вывод:** сужение значения не переносится на тип. В таких местах остаются
локальные type-алиасы и `asInstanceOf`, либо мотив переписывается так,
чтобы он не зависел от сужаемого параметра.

---

## 3. Зависимая функция: инстанцирование только по `i.type`

```scala
type Dep[I, F[_ <: I]] = (i: I) => F[i.type]

val d: Dep[Int, [x <: Int] =>> Set[x]] = i => Set(i)
val y = 1
val bad = d(y): Set[Int]
```

```
Found:    Set[(y : Int)]
Required: Set[Int]
```

Результат зависимой функции всегда `F[i.type]`. Для инвариантного `F`
это не `F[I]`, и выбрать более широкое инстанцирование нельзя: у
зависимой функции нет type-аргументов. У нестабильного аргумента
(`d(sub(1))`) теряется и сам singleton — в сообщении появляется
`Set[(?1 : Int)]`.

Если нужно управлять инстанцированием, помогает полиморфный помощник:

```scala
def go[tt <: Int](w: tt): Set[tt] = Set(w)

val a = go[Int](y)      // Set[Int]
val b = go[y.type](y)   // Set[(y : Int)]
```

Тот же приём снимает проблему в рекурсии: внутренний `go[tt]` возвращает
точный `R[tt]`, а наружу можно отдать зависимую функцию.
