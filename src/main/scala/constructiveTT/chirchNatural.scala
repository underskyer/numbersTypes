package constructiveTT

object chirchNatural:

  type NatFunctor[A] = Zero + Succ[A]

  given natFunctor: Functor[NatFunctor] = [A, B] => f =>
    case Left(z)        => Left(z)
    case Right(Succ(a)) => Right(Succ(f(a)))

  type Nat = μ[NatFunctor]

  val zero: Nat            = [A] => alg => alg(Left(Zero))
  def succ(prev: Nat): Nat = [A] => alg => alg(Right(Succ(prev(alg))))


  val rec: [C] => (C, Nat => C => C) => Nat => C =
    [C] => (z, next) => n =>
      cata[NatFunctor][C](_.fold[C](
        _ => z,
        s => next(n)(s.prev)
      ))(n)

  object test:
    type FactState = (index: Int, result: Long)

    val factorial = rec[FactState](
      (index = 0, result = 1L),
      _ => (currentLong, currentFact) =>
        val nextLong = currentLong + 1
        (nextLong, currentFact * nextLong)
    ).andThen(_.result)

    summon[Nat =:= (Functor[NatFunctor] ?=> [A] => (Zero Either Succ[A] => A) => A)]

    val five: Nat = succ(succ(succ(succ(succ(zero)))))

    println("факториал Чёрча: " + factorial(five))
