package pathDependent

import scala.util.NotGiven

object natural:

  sealed trait Nat:
    type Prev <: Nat
    def prev: Option[Prev]
    def succ: Succ[this.type] = Succ(Some(this))

    def foldLeft[R](z: R)(f: (R, Nat) => R): R =
      @annotation.tailrec
      def loop(n: Nat, acc: R): R = n.prev match
        case None    => acc
        case Some(p) => loop(p, f(acc, n))
      loop(this, z)

  object zero extends Nat:
    type Prev = Nothing
    def prev = None
  type Zero = zero.type

  final case class Succ[P <: Nat](prev: Option[P]) extends Nat:
    type Prev = P

  object test:

    println("==================================================")
    println("     НАТУРАЛЬНЫЕ ЧИСЛА завиясщие от пути          ")
    println("==================================================")

    // ============================================================
    // 1. Построение: строим числа через succ
    // ============================================================
    val one = zero.succ
    val two = one.succ
    val three = two.succ

    // ============================================================
    // 2. Точность пути: тип-члены и подтипы
    // ============================================================
    summon[zero.Prev  =:= Nothing]
    summon[one.Prev   =:= zero.type]
    summon[two.Prev   =:= one.type]
    summon[three.Prev =:= two.type]

    summon[one.type   <:< Succ[zero.type]]
    summon[two.type   <:< Succ[one.type]]
    summon[three.type <:< Succ[two.type]]

    assert(zero.foldLeft(0)((a, _) => a + 1) == 0)
    assert(one.foldLeft(0)((a, _) => a + 1) == 1)
    assert(two.foldLeft(0)((a, _) => a + 1) == 2)
    assert(three.foldLeft(0)((a, _) => a + 1) == 3)
    assert(three.foldLeft("")((acc, _) => acc + "x") == "xxx")

    println(three.foldLeft("")((acc, _) => acc + "x"))

    // ============================================================
    // 6. НЕДОСТАТОК №3: нестабильный путь теряет точность
    // ============================================================
    summon[one.type <:< Succ[zero.type]]
    summon[NotGiven[one.type =:= Succ[zero.type]]]
    summon[NotGiven[Succ[one.type] =:= Succ[Succ[zero.type]]]]


