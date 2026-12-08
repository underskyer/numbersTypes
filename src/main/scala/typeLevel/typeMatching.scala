package typeLevel

object typeMatching:

  type Elem[X] = X match
    case String => Char
    case Array[t] => t
    case Iterable[t] => t

  summon[Elem[String] =:= Char]
  summon[Elem[Array[Int]] =:= Int]
  summon[Elem[Nil.type] =:= Nothing]

  type LeafElem[X] = X match
    case String => Char
    case Array[t] => LeafElem[t]
    case Iterable[t] => LeafElem[t]
    case AnyVal => X

