package identityType

object natPlusZero:

  sealed trait Nat
  final class Zero extends Nat
  final class Suc[N <: Nat] extends Nat

  type +[X <: Nat, Y <: Nat] <: Nat = X match
    case Zero => Y
    case Suc[n] => Suc[n + Y]

  // Индуктивное доказательство (N + Zero) =:= N в виде typeclass.
  trait RightZero[N <: Nat]:
    def proof: (N + Zero) =:= N

  object RightZero:
    given zero: RightZero[Zero] with
      def proof: (Zero + Zero) =:= Zero =
        summon[Zero =:= Zero]

    given suc[N <: Nat](using r: RightZero[N]): RightZero[Suc[N]] with
      def proof: (Suc[N] + Zero) =:= Suc[N] =
        r.proof.liftCo[[X] =>> Suc[X & Nat]]

  def rightZeroProof[N <: Nat](using r: RightZero[N]): (N + Zero) =:= N =
    r.proof

  object test:
    import RightZero.given

    println("==================================================")
    println("     (N + Zero) =:= N (типы-уровни)               ")
    println("==================================================")

    type Two = Suc[Suc[Zero]]
    type Three = Suc[Two]

    val ev2: (Two + Zero) =:= Two = summon[(Two + Zero) =:= Two]
    val ev3: (Three + Zero) =:= Three = rightZeroProof[Three]

    // Транспорт через =:=: значение типа (Two + Zero) становится значением Two.
    val raw: Two + Zero = null.asInstanceOf[Two + Zero]
    val two: Two = ev2(raw)

    // Подъём равенства по контексту.
    trait Tag[N <: Nat]
    val tagEq: Tag[Two + Zero] =:= Tag[Two] =
      ev2.liftCo[[X] =>> Tag[X & Nat]]

    println(s"ev2 = $ev2")
    println(s"ev3 = $ev3")
    println(s"raw -> two: ${two == null}")
    println(s"tagEq = $tagEq")
    println("natPlusZero.test OK")
