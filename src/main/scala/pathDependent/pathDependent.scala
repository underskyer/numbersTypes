package pathDependent

type Exsitentional[F[_]] = { type X; val fx: F[X] }
type ∑[X, F[_ <: X]] = {
  val x: X
  val fx: F[x.type]
}

type ∏[X, F[_ <: X]] = (x: X) => F[x.type]


type StringEither = { type L[X] = Either[String, X] }#L
