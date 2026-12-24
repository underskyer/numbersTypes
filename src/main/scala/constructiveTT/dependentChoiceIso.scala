package constructiveTT

import piTypes.ℿ
import sigmaTypes.{InΣ, ⅀}

// ============================================================================
// Дистрибутивность ℿ над ⅀ (конструктивная аксиома выбора):
//
//   (Π_{x:A} Σ_{y:B(x)} C(x,y))  ≅  (Σ_{f:Π_{x:A} B(x)} Π_{x:A} C(x,f(x)))
//
// В обозначениях проекта (C индексируется singleton-типами значений):
//
//   Left[A, B, C]  = ℿ[A, [a <: A] =>> ⅀[B[a], [b <: B[a]] =>> C[a, b]]]
//   Right[A, B, C] = ⅀[ℿ[A, B], [f <: ℿ[A, B]] =>> Section[A, B, C, f]]
//
// В ℿ и ⅀ семейства применяются к singleton-типам термов, поэтому запись
// C[a, b] соответствует C(a.type, b.type) для a:A и b:B[a.type].
//
// Прямое отображение (forward):
//   h : Π x. Σ y. C(x,y)  ↦  (f, g),
//   где f(x) = h(x).index,  g(x) = h(x).value.
//
// Обратное отображение (backward):
//   (f, g)  ↦  λ x. InΣ(x, f(x), g(x)).
//
// Обе композиции тождественны:
//   backward(forward(h)) = h  — по η-правилу для Σ (разбор InΣ);
//   forward(backward(f,g)) = (f,g) — по η-правилу для Π.
//
// ----------------------------------------------------------------------------
// Замечание о Section
// ----------------------------------------------------------------------------
// В Scala 3 нельзя записать в позиции типа `f(x).type`, если f — терм-
// функция: применение функции не является стабильным путём. Поэтому
// буквальное `ℿ[A, [x <: A] =>> C[x, f(x).type]]` внутри type-лямбды по f
// не выразить. Тип `Section[A, B, C, f]` кодирует это сечение через его
// элиминатор `at`: для каждого x:A и продолжения k он передаёт стабильные
// параметры b : B[x.type] и c : C[x.type, b.type]. Для допустимого Section
// всегда b = f(x), так что это в точности Π x:A. C(x, f(x)).
// ============================================================================
object dependentChoiceIso:

  // Левая часть: Π x:A. Σ y:B(x). C(x,y).
  type Left[A, B[_ <: A], C[a <: A, b <: B[a]]] =
    ℿ[A, [x <: A] =>> ⅀[B[x], [y <: B[x]] =>> C[x, y]]]

  // Сечение над функцией f: Π x:A. C(x, f(x)).
  sealed trait Section[A, B[_ <: A], C[a <: A, b <: B[a]], F <: ℿ[A, B]]:
    def at[R](x: A)(k: (b: B[x.type]) => C[x.type, b.type] => R): R

  // Правая часть: Σ_{f:Π B} Π x:A. C(x, f(x)).
  type Right[A, B[_ <: A], C[a <: A, b <: B[a]]] =
    ⅀[ℿ[A, B], [f <: ℿ[A, B]] =>> Section[A, B, C, f]]

  // Тип всего изоморфизма.
  type Iso[A, B[_ <: A], C[a <: A, b <: B[a]]] =
    Left[A, B, C] ≅ Right[A, B, C]

  // h ↦ (f, g): из каждого h(x) берём индекс и значение.
  def forward[A, B[_ <: A], C[a <: A, b <: B[a]]](
    h: Left[A, B, C]
  ): Right[A, B, C] =
    val f: ℿ[A, B] = (x: A) =>
      h(x) match
        case InΣ(b, _) => b
        case _ => throw new MatchError("unreachable: ⅀ has only InΣ")

    val section = new Section[A, B, C, f.type]:
      def at[R](x: A)(k: (b: B[x.type]) => C[x.type, b.type] => R): R =
        h(x) match
          case InΣ(b, c) =>
            // Связь c : C[x.type, b.type] обеспечена GADT-веткой InΣ;
            // cast снимает потерю уточнения компилятором.
            k(b)(c.asInstanceOf[C[x.type, b.type]])
          case _ => throw new MatchError("unreachable: ⅀ has only InΣ")

    InΣ[ℿ[A, B], [f0 <: ℿ[A, B]] =>> Section[A, B, C, f0], f.type](f, section)

  // (f, g) ↦ λ x. InΣ(x, f(x), g(x)).
  def backward[A, B[_ <: A], C[a <: A, b <: B[a]]](
    r: Right[A, B, C]
  ): Left[A, B, C] =
    r match
      case InΣ(f, section0) =>
        val section = section0.asInstanceOf[Section[A, B, C, f.type]]
        val rawLeft: A => Any = (x: A) =>
          section.at[Any](x) { (b: B[x.type]) => (c: C[x.type, b.type]) =>
            InΣ[B[x.type], [y <: B[x.type]] =>> C[x.type, y], b.type](b, c)
          }
        rawLeft.asInstanceOf[Left[A, B, C]]
      case _ => throw new MatchError("unreachable: ⅀ has only InΣ")

  def iso[A, B[_ <: A], C[a <: A, b <: B[a]]]: Iso[A, B, C] =
    (forward, backward)

  // Конкретные A, B, C подставляются только здесь.
  object test:

    println("==================================================")
    println("            дистрибутивный закон                  ")
    println("==================================================")


    type B[x <: 𝔹] = 𝔹
    type C[x <: 𝔹, y <: 𝔹] = x match
      case false => y match
        case false => String
        case true  => Int
      case true => y match
        case false => Boolean
        case true  => Unit

    type L = Left[𝔹, B, C]
    type R = Right[𝔹, B, C]
    val isoBool: Iso[𝔹, B, C] = iso[𝔹, B, C]

    def leftAt(h: L, x: Boolean): (Any, Any) =
      val p = if x then h(true) else h(false)
      p match
        case InΣ(index, value) => (index, value)
        case _ => throw new MatchError("unreachable: ⅀ has only InΣ")

    def rightParts(r: R): (Any, Any, Any, Any) =
      r match
        case InΣ(f, section0) =>
          val section = section0.asInstanceOf[Section[𝔹, B, C, f.type]]
          val p0 = section.at[(Any, Any)](false)(b => c => (b, c))
          val p1 = section.at[(Any, Any)](true)(b => c => (b, c))
          (f(false), f(true), p0._2, p1._2)
        case _ => throw new MatchError("unreachable: ⅀ has only InΣ")

    def check(name: String, h: L): Unit =
      val r = isoBool.forward(h)
      val h2 = isoBool.backward(r)
      val r2 = isoBool.forward(h2)

      for x <- List(false, true) do
        assert(
          leftAt(h, x) == leftAt(h2, x),
          s"$name: backward(forward(h)) != h при x=$x"
        )
      assert(
        rightParts(r) == rightParts(r2),
        s"$name: forward(backward(r)) != r"
      )
      println(s"$name: OK -> ${rightParts(r)}")

    // false ↦ (false, "zero") : C(false,false) = String
    // true  ↦ (true,  ())     : C(true,true)   = Unit
    val h1: L =
      (((x: 𝔹) =>
        if x then
          InΣ[B[true], [y <: B[true]] =>> C[true, y], true](true, ())
        else
          InΣ[B[false], [y <: B[false]] =>> C[false, y], false](false, "zero")
      ): 𝔹 => Any).asInstanceOf[L]

    // false ↦ (true, 42)    : C(false,true) = Int
    // true  ↦ (false, true) : C(true,false) = Boolean
    val h2: L =
      (((x: 𝔹) =>
        if x then
          InΣ[B[true], [y <: B[true]] =>> C[true, y], false](false, true)
        else
          InΣ[B[false], [y <: B[false]] =>> C[false, y], true](true, 42)
      ): 𝔹 => Any).asInstanceOf[L]

    val r1 = rightParts(isoBool.forward(h1))
    assert(r1._1 == false && r1._2 == true && r1._3 == "zero" && r1._4 == ())

    val r2 = rightParts(isoBool.forward(h2))
    assert(r2._1 == true && r2._2 == false && r2._3 == 42 && r2._4 == true)

    check("h1", h1)
    check("h2", h2)
  end test

end dependentChoiceIso
