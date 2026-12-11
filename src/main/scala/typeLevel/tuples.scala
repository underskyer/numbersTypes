package typeLevel

object tuples:

  object test:

    println("==================================================")
    println("     Кортежи как разнородные списки (TUPLES).     ")
    println("==================================================")

    // кортеж — разнородный список фиксированной длины:
    // у каждого элемента свой тип, но форма списка известна на этапе компиляции

    val sasha = ("Саша", 22, true)
    val sex: Boolean = sasha(2) // ≡ sasha._3 (нюансы индексирования)

    summon[(String, Int, Boolean) =:= String *: Int  *: Boolean *: EmptyTuple]

    sasha.head // "Саша"
    sasha.tail // (42, true)
    sasha.size // 3

    val sashaReached = "007" *: sasha ++ (88000000000L, "Воронеж")
    println(sashaReached) // (007,Саша,22,true,88000000000,Воронеж)
    println(sashaReached.size) // 6

    val sashaZayka = sasha.zip(("Зайка", 18, false)) // (("Саша", "Зайка"), (22, 18), (true, false))
    println(sashaZayka)

    import scala.compiletime.erasedValue

    extension [T <: Tuple](tup: T)
      inline def foldLeft[Z](z: Z, f: [x] => (Z, x) => Z): Z =
        inline erasedValue[T] match
          case _: EmptyTuple => z
          case pair: (h *: tail) =>
            val pair = tup.asInstanceOf[h *: tail]
            pair.tail.foldLeft(f(z, pair.head), f)

      inline def foldRight[Z](z: Z, f: [x] => (x, Z) => Z): Z =
        inline erasedValue[T] match
          case _: EmptyTuple => z
          case _: (h *: tail) =>
            val pair = tup.asInstanceOf[h *: tail]
            f(pair.head, pair.tail.foldRight(z, f))

    println(sasha.foldLeft ("", [x] => (acc, x) => acc + x.toString))
    println(sasha.foldRight("", [x] => (x, acc) => acc + x.toString))

    println(sasha.foldRight(List.empty[Any], [x] => (x, acc) => x :: acc))
    println(sasha.foldLeft (List.empty[Any], [x] => (acc, x) => x :: acc))

    type MapBool[T] = T match
      case Boolean => String
      case _ => Option[T]

    println(sasha.map([E] => (e: E) => Option(e)))

    val ll = ("Саша", 22, true).map([E] => (e: E) => Option(e))
    val ii = ("Саша", 22, true)(2): Boolean

    println(sasha.map[MapBool]:
      [E] => e => e match
        case b: Boolean => if b then ("был": String) else ("будет": String)
        case _ => Some(e)
    )
    
    type Head[T <: Tuple] = T match
      case EmptyTuple => Nothing
      case h *: t => h

    extension [T <: Tuple](tup: T)
      inline def headOption: Option[Head[T]] = tup match
        case _: EmptyTuple => None
        case (h: Head[T]) *: t => Some(h)


    sasha.head
    // доступ к элементам по позиции
    println(sasha._1) // ✅ 1
    println(sasha._2) // ✅ hello
    println(sasha._3) // ✅ true
    println(sasha(2)) // ✅ true
    //println(sasha(3)) // ❌ не компилируется: у кортежа из 3 элементов нет 4-го поля
    //println(sasha._4) // ❌ не компилируется: у кортежа из 3 элементов нет 4-го поля

    // деструктуризация: кортеж распаковывается в переменные своих типов
    val (num, str, flag) = sasha
    println(num) // ✅ 1
    println(str) // ✅ hello
    println(flag) // ✅ true

    // операции как у списков: head / tail / last / init
    println(sasha.head) // ✅ 1
    println(sasha.tail) // ✅ (hello,true)
    println(sasha.last) // ✅ true
    println(sasha.init) // ✅ (1,hello)

    // размер известен на этапе компиляции: тип результата — синглтон-тип 3
    val size: 3 = sasha.size
    println(size) // ✅ 3

    // конкатенция кортежей даёт кортеж расширенной формы
    val extended = sasha ++ (42, "world")
    println(extended) // ✅ (1,hello,true,42,world)
    println(extended.size) // ✅ 5

    // zip объединяет два кортежа в кортеж пар
    val zipped = sasha.zip((10, 20, false))
    println(zipped) // ✅ ((1,10),(hello,20),(true,false))

    // выход за границу списка обнаруживается на этапе компиляции
