package numberTypes.natual

import numberTypes.*
import constructiveTT.sigmaTypes.⅀
import constructiveTT.sigmaTypes.⅀.InΣ
import constructiveTT.{Const, Succ, Zero, μᵢ, 𝔹}


object indNatural:

  type NatFamily[+Prev] = [B <: 𝔹] =>> B match
    case false => Zero.type
    case true  => Succ[Prev]

  type NatFunctor[+Prev] = ⅀[𝔹, NatFamily[Prev]]
  type ZeroΣ = InΣ[𝔹, NatFamily[Nat], false]
  type SuccΣ = InΣ[𝔹, NatFamily[Nat], true]

  type Nat = μᵢ[NatFunctor]
  type NatZero =           μᵢ.In[NatFunctor, ZeroΣ]
  type NatSucc[P <: Nat] = μᵢ.In[NatFunctor, SuccΣ]

  val zero: NatZero = μᵢ.In(InΣ[𝔹, NatFamily[Nat], false](false, Zero))

  def succ[N <: Nat](n: N): Nat =
    μᵢ.In[NatFunctor, SuccΣ](
      InΣ[𝔹, NatFamily[Nat], true](true, Succ(n))
    )

  //type IndexedNatNext[P[_ <: NatIdx]] = [I <: NatIdx] => (prev: Nat[I], prevP: P[I]) => P[SuccIdx[I]]
  type NatInductor = [C[_ <: Nat]]
    => C[NatZero] => ((p: Nat) => C[p.type] => C[Nat]) // зависимая алгебра
    => (n: Nat) => C[n.type] //                ↑↑↑↑↑↑ C[Succ[p.type]]

  val ind: NatInductor =
    [R[_ <: Nat]] => default => next => n => n match
      case μᵢ.In(InΣ(false, _   )) => default.asInstanceOf[R[n.type]]
      case μᵢ.In(InΣ(true, value)) =>
        val p = value.asInstanceOf[Succ[Nat]].prev
        next(p)(ind[R](default)(next)(p)).asInstanceOf[R[n.type]]

  def rec[C] = ind[Const[C]]

  object test:

    println("==================================================")
    println("                НАТУРАЛЬНАЯ ИНДУКЦИЯ              ")
    println("==================================================")

    type FactState = (Long, Long)

    val factStateRec = rec[FactState]((0L, 1L))(
      n => (pair: FactState) =>
          val (currentLong, currentFact) = pair
          val nextLong = currentLong + 1L
          (nextLong, currentFact * nextLong)
    )

    val factorial: Nat => Long = n => factStateRec(n)._2

    val five = succ(succ(succ(succ(succ(zero)))))
    println(s"индуктивный факториал: ${factorial(five)}")



    type TupleFamily[I <: Nat] <: Tuple = I match
      case NatZero    => EmptyTuple
      case NatSucc[p] => Int *: TupleFamily[p]

    val cloneTheAnswer = ind[TupleFamily](EmptyTuple)(
      prev => prevP => (42 *: prevP).asInstanceOf[TupleFamily[Nat]]
    )

    val n0 = zero
    val n1 = succ(n0)
    val n2 = succ(n1)
    val n3 = succ(succ(succ(zero)))

    val r0 = cloneTheAnswer(n0)
    val r1 = cloneTheAnswer(n1)
    val r2 = cloneTheAnswer(n2)

    println(s"r0 = $r0") // EmptyTuple
    println(s"r1 = $r1") // (42)
    println(s"r2 = $r2") // (42, 42)
    println(s"r3 = ${cloneTheAnswer(n3)}") // (42, 42, 42)
    println("==================================================")
