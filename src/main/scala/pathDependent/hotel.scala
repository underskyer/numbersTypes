package pathDependent

object hotel:

  trait Hotel:
    type Key // ключ от номера этого отеля
    def checkIn(guest: String): Key
    def useRoom(key: Key): Unit
    def checkOut(key: Key): Unit

  object Hotel:
    def apply(name: String): Hotel = new:
      type Key = Int
      var nextRoom = 100
      val guests = scala.collection.mutable.Map.empty[Int, String]

      def checkIn(guest: String): Key =
        nextRoom += 1
        guests.addOne(nextRoom, guest)
        nextRoom

      def useRoom(key: Key) = println(s"[$name] номер $key открыт для ${guests(key)}")

      def checkOut(key: Key) =
        val guest = guests.remove(key)
        println(s"[$name] номер $key освобождён $guest")

  type Booking = (h: Hotel) => String => h.Key
  val book: Booking = (h: Hotel) => (guest: String) => h.checkIn(guest)

  object test:

    println("==================================================")
    println("     Пример типов, зависящих пути. ОТЕЛИ.         ")
    println("==================================================")


    val hilton:   Hotel = Hotel("Hilton")
    val marriott: Hotel = Hotel("Marriott")

    summon[hilton.Key <:< Hotel#Key]

    //type ppp = [X <: Hotel] => () => X#Key

    val ka: hilton.Key   = hilton.checkIn("Alice")
    val kb: marriott.Key = book(marriott)("Bob")

    //hilton.useRoom(kb) // ❌ не компилируется
    //ibis.useRoom(ka)   // ❌ не компилируется
    hilton.useRoom(ka)   // ✅ [Hilton] номер 101 используется Alice
    marriott.useRoom(kb) // ✅ [Ibis] номер 101 используется Bob

    //hilton.checkOut(kb) // ❌ не компилируется
    //ibis.checkOut(ka)   // ❌ не компилируется
    hilton.checkOut(ka)   // ✅ [Hilton] номер 101 освобождён Alice
    marriott.checkOut(kb) // ✅ [Ibis] номер 101 освобождён Bob


