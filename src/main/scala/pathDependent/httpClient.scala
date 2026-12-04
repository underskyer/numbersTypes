package pathDependent

object httpClient:

  trait HttpClient:
    type Request

    def request(method: String, path: String): Request

    def execute(req: Request): String // req: this.Request

  object HttpClient:
    def apply(name: String, base: String): HttpClient = new HttpClient:
      type Request = String

      def request(method: String, path: String): Request = s"$method $base/$path"

      def execute(req: Request): String = s"[$name] $req"

  object test:
    val prod: HttpClient = HttpClient("prod", "https://prod.example.com")
    val dev: HttpClient = HttpClient("dev", "https://dev.example.com")

    val req = prod.request("GET", "users")
    println(prod.execute(req)) // ✅ [prod] GET https://prod.example.com/users

    // ❌ Не компилируется: запрос собран одним клиентом, отправляется другим
    //dev.execute(req)
    //   found: prod.Request, required: dev.Request
    //
    // ❌ И наоборот
    // prod.execute(dev.request("GET", "users"))
    //   found: dev.Request, required: prod.Request