package typeLevel

import scala.annotation.tailrec

object typeMatching:

  type Elem[X] = X match
    case String => Char
    case Array[t] => t
    case Iterable[t] => t

  summon[Elem[String] =:= Char]
  summon[Elem[Array[Int]] =:= Int]
  summon[Elem[Nil.type] =:= Nothing]

  infix type ++[Xs <: Tuple, +Ys <: Tuple] <: Tuple = Xs match
    case EmptyTuple => Ys
    case x *: xs => x *: (xs ++ Ys)

  type LeafElem[X] = X match
    case String => Char
    case Array[t] => LeafElem[t]
    case Iterable[t] => LeafElem[t]
    case AnyVal => X

  @tailrec
  def leafElem[X](x: X): LeafElem[X] = x match
    case x: String      => x.charAt(0)
    case x: Array[t]    => leafElem(x(0))
    case x: Iterable[t] => leafElem(x.head)
    case x: AnyVal      => x

  type Vector[A, N <: Int & Singleton] = Nothing

  val vect5: Vector[Double, 5] = ???
