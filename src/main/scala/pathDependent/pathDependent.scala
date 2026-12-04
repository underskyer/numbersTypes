package pathDependent

type Exsitentional[F[_]] = { type X; val fx: F[X] }
type ∑[F[_]] = {
  type X
  val x: X
  val fx: F[X]
}

type StringEither = ({ type L[X] = Either[String, X] })#L
