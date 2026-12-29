package identityType

import scala.compiletime.ops.int.{+, -}

object zipExact:


  // 1. Вектор фиксированной длины N
  enum Vec[+A, N <: Int]:
    case Nil extends Vec[Nothing, 0]
    case Cons[A, K <: Int](head: A, tail: Vec[A, K]) extends Vec[A, K + 1]

  def append[A, N <: Int, M <: Int](xs: Vec[A, N], ys: Vec[A, M]): Vec[A, N + M] = ???
  def zipExact[A, B, N <: Int](as: Vec[A, N], bs: Vec[B, N]): Vec[(A, B), N] = ???

  // ============================================================================
  // ЧАСТЬ 1: Полная попытка написать индуктивный шаг в `proveCommutative`
  // (Та самая "Ошибка №5" при попытке разложить A на (A - 1) + 1)
  // ============================================================================

  // Вспомогательная лемма конгруэнтности для + 1 (допустим, она у нас даже есть)
//  def congPlusOne[X <: Int, Y <: Int](ev: X =:= Y): (X + 1) =:= (Y + 1) =
//    ev.substituteCo[[Z <: Int] =>> (X + 1) =:= (Z + 1)](summon[(X + 1) =:= (X + 1)])

  // Вспомогательная лемма ассоциативности для + 1: ((X + 1) + Y) =:= ((X + Y) + 1)
  def stepAssoc[X <: Int, Y <: Int]: ((X + 1) + Y) =:= ((X + Y) + 1) = ???

//  def proveCommutative[A <: Int, B <: Int](using va: ValueOf[A], vb: ValueOf[B]): (A + B) =:= (B + A) =
//    va.value match
//      case 0 =>
//        // Ошибка базы индукции (A не уточняется до 0, а 0 + B =:= B + 0 не выводится)
//        summon[(0 + B) =:= (B + 0)]
//
//      case n if n > 0 =>
//        // ПЫТАЕМСЯ НАПИСАТЬ ИНДУКТИВНЫЙ ШАГ:
//        // Хотим представить A как `Prev + 1`, где `Prev = A - 1`.
//        type Prev = A - 1
//
//        // 1. Сначала нам нужен экземпляр ValueOf[Prev] для рекурсивного вызова:
//        given ValueOf[Prev] = ValueOf((n - 1).asInstanceOf[Prev])
//
//        // 2. Рекурсивно доказываем коммутативность для меньшего числа: (Prev + B) =:= (B + Prev)
//        val ih: ((A - 1) + B) =:= (B + (A - 1)) = proveCommutative[Prev, B]
//
//        // 3. Прибавляем 1 к обеим частям: (((A - 1) + B) + 1) =:= ((B + (A - 1)) + 1)
//        val step1: (((A - 1) + B) + 1) =:= ((B + (A - 1)) + 1) = congPlusOne(ih)
//
//        // 4. ОШИБКА КОМПИЛЯЦИИ №5 (здесь и далее):
//        // Нам нужно связать `A + B` с `((A - 1) + 1) + B`, а `B + A` с `B + ((A - 1) + 1)`.
//        // Для этого компилятор должен знать, что `A =:= ((A - 1) + 1)` для абстрактного `A > 0`.
//        // Но `scala.compiletime.ops.int.-` не редуцируется для абстрактного `A`!
//        val expandA: A =:= ((A - 1) + 1) = summon[A =:= ((A - 1) + 1)]
//        // ^^^ ОШИБКА IDE: Cannot prove that A =:= ((A - 1) + 1)
//
//        // Даже если бы expandA существовал, попытка переписать левую часть:
//        val leftRewrite: (A + B) =:= (((A - 1) + 1) + B) =
//          expandA.substituteCo[[X <: Int] =>> (A + B) =:= (X + B)](summon[(A + B) =:= (A + B)])
//
//        // И собрать финальную цепочку транзитивностей:
//        leftRewrite
//          .andThen(stepAssoc[A - 1, B])
//          .andThen(step1)
//          // И здесь снова нужна обратная свёртка `B + ((A - 1) + 1) =:= B + A`, которая тоже не выводится!
//          .asInstanceOf[(A + B) =:= (B + A)]


  // ============================================================================
  // ЧАСТЬ 2: Как хотелось бы написать `mergeByValues` (напрямую через значения)
  // и почему DOT-исчисление запрещает это на уровне синтаксиса и типов
  // ============================================================================

  // Допустим, у нас есть функция append на уровне значений,
  // возвращающая вектор длины, равной сумме аргументов:
//  def appendVal[A](
//    n: Int,
//    m: Int,
//    xs: Vec[A, n.type],
//    ys: Vec[A, m.type]
//  ): Vec[A, (n + m).type] = ???
  //       ^^^^^^^^^^^
  // ОШИБКА КОМПИЛЯЦИИ (Синтаксис / DOT Stable Path):
  // В IDE здесь сразу будет красное подчёркивание:
  // "identifier expected but '+' found" или "n + m is not a valid type because (n + m) is not a stable path".
  // В Scala `.type` можно брать ТОЛЬКО от стабильного идентификатора (`val`), но не от вызова метода `n + m`!

//  def mergeByValues[A, B](
//    n: Int,
//    m: Int,
//    headerA: Vec[A, n.type],
//    bodyA: Vec[A, m.type],
//    bodyB: Vec[B, m.type],
//    headerB: Vec[B, n.type]
//  ): Vec[(A, B), (n + m).type] = // <-- ОШИБКА: (n + m).type невалидный тип
//
//    // Попытка обойти запрет через локальные `val` (создание стабильных путей):
//    val len1: Int = n + m
//    val len2: Int = m + n
//
//    // Если бы appendVal возвращал Vec с зависимым путём:
//    val stream1: Vec[A, len1.type] = ??? // append(headerA, bodyA)
//    val stream2: Vec[B, len2.type] = ??? // append(bodyB, headerB)
//
//    // ОШИБКА КОМПИЛЯЦИИ (DOT не связывает разные стабильные пути):
//    // `len1` и `len2` — два независимых `val` в рантайме.
//    // Для тайпчекера `len1.type` и `len2.type` — абсолютно несвязанные синглтон-типы.
//    val ev: len1.type =:= len2.type = summon[len1.type =:= len2.type]
//    // ^^^ ОШИБКА IDE: Cannot prove that (len1 : Int) =:= (len2 : Int)
//
//    val aligned2: Vec[B, len1.type] = ev.substituteCo[[X <: Int] =>> Vec[B, X]](stream2)
//    zipExact(stream1, aligned2)
