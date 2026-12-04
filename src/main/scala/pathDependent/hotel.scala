package pathDependent

object hotel:

  trait Hotel:
    type Key // ключ от номера этого отеля
    def checkIn(guest: String): Key
    def useRoom(key: Key): Unit
    def checkOut(key: Key): Unit

  object Hotel:
    def apply(name: String): Hotel = new Hotel:
      type Key = Int
      var nextRoom = 100
      val guests = scala.collection.mutable.Map.empty[Int, String]

      def checkIn(guest: String): Key =
        nextRoom += 1
        guests.addOne(nextRoom, guest)
        nextRoom

      def useRoom(key: Key) =
        println(s"[$name] номер $key открыт для ${guests(key)}")

      def checkOut(key: Key) =
        val guest = guests.remove(key)
        println(s"[$name] номер $key освобождён $guest")

  object test:
    val hilton: Hotel = Hotel("Hilton")
    val ibis: Hotel = Hotel("Ibis")

    val k1 = hilton.checkIn("Alice")
    val k2 = ibis.checkIn("Bob")

    //hilton.useRoom(k2) // ❌ не компилируется
    //ibis.useRoom(k1)   // ❌ не компилируется
    hilton.useRoom(k1)   // ✅ [Hilton] номер 101 используется Alice
    ibis.useRoom(k2)     // ✅ [Ibis] номер 101 используется Bob

    //hilton.checkOut(k2) // ❌ не компилируется
    //ibis.checkOut(k1)   // ❌ не компилируется
    hilton.checkOut(k1)   // ✅ [Hilton] номер 101 освобождён Alice
    ibis.checkOut(k2)     // ✅ [Ibis] номер 101 освобождён Bob


