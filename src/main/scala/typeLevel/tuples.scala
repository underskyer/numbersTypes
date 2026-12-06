package typeLevel

object tuples:

  object test:

    println("==================================================")
    println("     Кортежи как разнородные списки (TUPLES).      ")
    println("==================================================")

    // кортеж — разнородный список фиксированной длины:
    // у каждого элемента свой тип, но форма списка известна на этапе компиляции

    val sasha = ("Саша", 22, true)
    val sex: Boolean = sasha(2) // ≡ sasha._3 (нюансы индексирования)

    summon[(String, Int, Boolean) =:= String *: Int  *: Boolean *: EmptyTuple]

    sasha.head // "Саша"
    sasha.tail // (42, true)
    sasha.size // 3

    val sashaReached = sasha ++ (88000000000L, "Воронеж") // ("Саша", 22, true, 88000000000L, "Воронеж")
    sashaReached.size // 5

    val sashaZayka = sasha.zip(("Зайка", 18, false)) // (("Саша", "Зайка"), (22, 18), (true, false))
    println(sashaZayka)



    type MapBool[T] = T match
      case Boolean => String
      case _ => Option[T]
    val res = sasha.map[MapBool] {
      [E] => e =>
        e match
          case b: Boolean => if b then ("был": String) else ("будет": String)
          case _ => Some(e)
    }
    println(res)

    val t = (1, "hello", true)

    // доступ к элементам по позиции
    println(t._1) // ✅ 1
    println(t._2) // ✅ hello
    println(t._3) // ✅ true
    println(t(2)) // ✅ true
    //println(t(3)) // ❌ не компилируется: у кортежа из 3 элементов нет 4-го поля
    //println(t._4) // ❌ не компилируется: у кортежа из 3 элементов нет 4-го поля

    // деструктуризация: кортеж распаковывается в переменные своих типов
    val (num, str, flag) = t
    println(num) // ✅ 1
    println(str) // ✅ hello
    println(flag) // ✅ true

    // операции как у списков: head / tail / last / init
    println(t.head) // ✅ 1
    println(t.tail) // ✅ (hello,true)
    println(t.last) // ✅ true
    println(t.init) // ✅ (1,hello)

    // размер известен на этапе компиляции: тип результата — синглтон-тип 3
    val size: 3 = t.size
    println(size) // ✅ 3

    // конкатенция кортежей даёт кортеж расширенной формы
    val extended = t ++ (42, "world")
    println(extended) // ✅ (1,hello,true,42,world)
    println(extended.size) // ✅ 5

    // zip объединяет два кортежа в кортеж пар
    val zipped = t.zip((10, 20, false))
    println(zipped) // ✅ ((1,10),(hello,20),(true,false))

    // выход за границу списка обнаруживается на этапе компиляции
