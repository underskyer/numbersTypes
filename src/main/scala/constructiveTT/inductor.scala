package constructiveTT

import constructiveTT.piTypes.*
import constructiveTT.sigmaTypes.⅀
import constructiveTT.sigmaTypes.⅀.InΣ

import scala.util.chaining.scalaUtilChainingOps

object inductor:

  type InductionHypothesis[I, B[_ <: I], T] =
    [i <: I, St[_ <: B[i]] <: T] =>>
      [R[_ <: T]] =>>
        [b <: B[i]] => b => R[St[b]] // ℿ[B[i], [b <: B[i]] =>> R[St[b]]]

  type 𝒜𝓁ℊ𝒟[I, B[_ <: I], T] = [R[_ <: T]] =>>
    [i <: I, Subtree[_ <: B[i]] <: T, t <: T] =>
      i => ([b <: B[i]] => b => Subtree[b]) => // ℿ[B[i], Subtree] => // эти типы должны быть связаны с t
      InductionHypothesis[I, B, T][i, Subtree][R] =>
      R[t]


  type Inductor[I, B[_ <: I], T] = [R[_ <: T]] => 𝒜𝓁ℊ𝒟[I, B, T][R] => [tt <: T] => (t: tt) => R[tt] //ℿ[T, R]

