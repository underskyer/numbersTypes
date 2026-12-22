package constructiveTT

import piTypes.*

import scala.util.chaining.scalaUtilChainingOps

object recursor:
  //type Recursor[In[+_], Type] = Π[Any, [C] =>> Algebra[In][C] => Type => C]
  //type Recursor[In[+_], T] = Algebra[In] ~> (T => *)

  type Recursor[In[+_], T] = 𝒜𝓁ℊ[In] ~> (T => *)

  def rec_μ[F[+_]: Functor]: Recursor[F, μ[F]] =
    [R] => alg => _[R](alg)
  
  def rec_Fix[F[+_]: Functor as F]: Recursor[F, Fix[F]] =
    [R] => alg => fix => alg(F(rec_Fix(alg))(fix.unfix))

  object test:

    println("==================================================")
    println("                 recursor                         ")
    println("==================================================")

    
    
    enum Nat:
      case zero
      case succ(prev: Nat)
    export Nat.*

    case class Succ[+Prev](prev: Prev)
    type NatF = Option ∘ Succ // NatF[N] = 1 + Succ[N]

    def rec: Recursor[NatF, Nat] = [R] => alg =>
      case `zero` => alg(None)
      case succ(p) => alg(Some(Succ(rec(alg)(p))))

    type FactState = (index: Int, result: Long)
    val factorial = rec[FactState]:
      case None => (0, 1L)
      case Some(Succ((index, result))) =>
        val next = index + 1
        next -> result * next

    val five: Nat = succ(succ(succ(succ(succ(zero)))))
    val res = factorial(five).result

    println(s"5! = $res")

  end test

