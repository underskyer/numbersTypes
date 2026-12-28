package typeLevel

import scala.compiletime.ops.int.*
import scala.compiletime.ops.boolean.*
import scala.annotation.tailrec


object list:

  enum List[+A, L <: Int]:
    case Nil extends List[Nothing, 0]
    case Cons[A, N <: Int](head: A, tail: List[A, N]) extends List[A, N + 1]

    def apply[I <: Int & Singleton](idx: I)(using (0 <= I && I < L) =:= true): A =
      List.getAt(idx)(this)

  object List:
    //@tailrec
    def getAt[A, L <: Int](idx: Int): List[A, L] => A = ???
//      case Cons(h, t) =>
//        if idx == 0 then h
//        else getAt(idx - 1)(t)
//      case Nil =>
//        // Недостижимо при корректном доказательстве на уровне типов,
//        // но необходимо для полноты сопоставления с образцом в рантайме
//        throw new IndexOutOfBoundsException(s"Index $idx out of bounds")

  object test:
    val xs = List.Cons("a", List.Cons("b", List.Cons("c", List.Nil))) // List[String, 3]

    val first = xs(0) // Компилируется -> "a"
    val second = xs(1) // Компилируется -> "b"
    val third = xs(2) // Компилируется -> "c"

    // Ошибки компиляции:
    // val outOfBounds = xs(3)  // Cannot prove that (false : Boolean) =:= (true : Boolean)
    // val negative    = xs(-1) // Cannot prove that (false : Boolean) =:= (true : Boolean)
    

    
