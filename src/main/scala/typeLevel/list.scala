package typeLevel

import scala.compiletime.ops.int.*
import scala.compiletime.ops.boolean.*
import scala.annotation.tailrec


object list:

  enum List[+A, L <: Int]:
    case Nil extends List[Nothing, 0]
    case Cons[A, N <: Int](head: A, tail: List[A, N]) extends List[A, N + 1]

    def apply[I <: Int & Singleton](idx: I)(using (0 <= I && I < L) =:= true): A =
      List.getAt(this, idx)
  import List.*

  object List:
    @tailrec
    def getAt[A, L <: Int](list: List[A, L], idx: Int): A = list match
      case Cons(h, t) =>
        if idx == 0 then h
        else getAt(t, idx - 1)
      case Nil => throw new IndexOutOfBoundsException(s"Index $idx out of bounds") // недостижимо

  object test:

    println("==================================================")
    println("     Безопасный доступ к элементам списка         ")
    println("==================================================")


    val xs = Cons("a", Cons("b", Cons("c", Nil))) // List[String, 3]

    val first = xs(0) // Компилируется -> "a"
    val second = xs(1) // Компилируется -> "b"
    val third = xs(2) // Компилируется -> "c"

    println("xs(1) = " + xs(1))

    // Ошибки компиляции:
    //val outOfBounds = xs(3)  // Cannot prove that (false : Boolean) =:= (true : Boolean)
    //val negative    = xs(-1) // Cannot prove that (false : Boolean) =:= (true : Boolean)
    

    
