package pathDependent

import scala.util.NotGiven

object config:

  sealed trait Config:
    type Url                          // абстрактный член, не псевдоним
    def url(path: String): Url

  object Config:
    def apply(host: String): Config = new Config:
      type Url = String // фиксируется здесь, но
      def url(path: String): Url = s"$host/$path"

  def get(c: Config)(u: c.Url): String = s"GET $u"

  object test:

    val prod: Config = Config("https://prod") // ← статический тип Config, Url абстрактен
    val dev:  Config = Config("https://dev")

    println(get(prod)(prod.url("home"))) // ✅
    summon[NotGiven[prod.Url =:=  dev.Url]]
    summon[NotGiven[ dev.Url =:= prod.Url]]
    //get(dev)(prod.url("home"))         // ❌ prod.Url ≠ dev.Url
    //get(prod)(dev.url("home"))         // ❌ dev.Url ≠ prod.Url
