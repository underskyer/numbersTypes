package pathDependent

object hList:

  sealed trait HList:
    type Head
    type Tail <: HList
    def head: Head
    def tail: Tail


  object HNil extends HList:
    type Head = Nothing
    type Tail = Nothing
    def head = throw new NoSuchElementException
    def tail = throw new NoSuchElementException

  final case class HCons[H, T <: HList](h: H, t: T) extends HList:
    type Head = H
    type Tail = T
    def head: H = h
    def tail: T = t
