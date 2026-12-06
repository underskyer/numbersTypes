package pathDependent


object db:

  println("==================================================")
  println("     Пример типов, зависящих пути. ОТЕЛИ.         ")
  println("==================================================")

  import java.util.UUID
  
  trait Entity:
    type Key
    type Value
    val name: String

  type DbFind = (e: Entity) => e.Key => Option[e.Value]

  object DB:
    private val store = scala.collection.mutable.Map.empty[(String, Any), Any]
    def put(e: Entity)(k: e.Key, v: e.Value): Unit =
      store((e.name, k)) = v
    def find: DbFind = (e: Entity) => (k: e.Key) =>
      store.get((e.name, k)).asInstanceOf[Option[e.Value]]

  val name = new Entity:
    type Key = UUID
    type Value = String
    val name = "имя"

  val age = new Entity:
    type Key = Short
    type Value = Int
    val name = "возраст"

  val uuid = UUID.randomUUID()
  DB.put(name)(uuid, "Имярек")
  DB.put(age)(42, 44)

  val a: Option[String] = DB.find(name)(uuid)
  val b: Option[Int]    = DB.find(age)(42)

  println(a)
  println(b)

