package identityType

object valueIdentity:

  // ValId[A] — сигма-пара значений и доказательства тождества их
  // singleton-типов: (a: A, b: A, proof: typeId.Id[a.type, b.type]).
  sealed trait ValId[A]:
    val a: A
    val b: A
    val proof: typeId.Id[a.type, b.type]

  object ValId:
    // Конкретное представление сигма-пары. Отдельный case class с X, Y
    // сохраняет уточнение a: x.type, b: x.type в типе результата refl.
    private final case class Sigma[A, X <: A, Y <: A](
        a: X,
        b: Y,
        proof: typeId.Id[a.type, b.type]
    ) extends ValId[A]

    // Единственный конструктор ValId: идентичность вводится рефлексивностью.
    // Уточнённый тип сохраняет singleton-тип x.type для обоих концов.
    def refl[A](x: A): ValId[A] { val a: x.type; val b: x.type } =
      Sigma[A, x.type, x.type](x, x, typeId.Id.refl[x.type])

    // J выражен напрямую через typeId.Id.J.
    // Мотив C зависит от типов концов и singleton-типа доказательства p.proof.
    def J[A, C[X, Y, P]](
        p: ValId[A]
    )(
        base: [X] => (r: typeId.Id.Refl[X]) => C[X, X, r.type]
    ): C[p.a.type, p.b.type, p.proof.type] =
      typeId.Id.J[C](base)[p.a.type, p.b.type](p.proof)

    // Транспорт Лейбница — частный случай J.
    def subst[A, P[_ <: A]](p: ValId[A])(px: P[p.a.type]): P[p.b.type] =
      J[A, [X, Y, Pf] =>> (P[X & A] => P[Y & A])](p) {
        [X] => _ => (px: P[X & A]) => px
      }(px)

    // Перенос самого значения p.a в тип p.b.
    def transport[A](p: ValId[A])(v: p.a.type): p.b.type =
      J[A, [X, Y, Pf] =>> (X => Y)](p) {
        [X] => _ => (v: X) => v
      }(v)

    // Симметрия: если p: a ~ b, то symm(p): b ~ a.
    def symm[A](p: ValId[A]): ValId[A] { val a: p.b.type; val b: p.a.type } =
      val reversed: typeId.Id[p.b.type, p.a.type] =
        J[A, [X, Y, Pf] =>> typeId.Id[Y, X]](p) {
          [X] => r => r
        }
      Sigma[A, p.b.type, p.a.type](p.b, p.a, reversed)

    // Транзитивность: p: a ~ b и q: b ~ c дают trans(p)(q): a ~ c.
    def trans[A, Z <: A](
        p: ValId[A]
    )(
        q: ValId[A] { val a: p.b.type; val b: Z }
    ): ValId[A] { val a: p.a.type; val b: Z } =
      J[A, [X, Y, Pf] =>>
        (ValId[A] { val a: Y & A; val b: Z } =>
          ValId[A] { val a: X & A; val b: Z })](p) {
        [X] => _ =>
          (r: ValId[A] { val a: X & A; val b: Z }) => r
      }(q)

    // Конгруэнтность: равенство singleton-типов поднимается через F[_].
    def cong[A, F[_]](p: ValId[A]): typeId.Id[F[p.a.type], F[p.b.type]] =
      J[A, [X, Y, Pf] =>> typeId.Id[F[X], F[Y]]](p) {
        [X] => _ => typeId.Id.refl[F[X]]
      }

  object test:
    println("==================================================")
    println("     Идентичность значений (ValId)                ")
    println("==================================================")

    val x = 42
    val p = ValId.refl(x)
    val y: p.b.type = ValId.subst[Int, [T <: Int] =>> T](p)(p.a)
    val e: p.b.type = p.b
    val viaJ: x.type =
      ValId.J[Int, [X, Y, Pf] =>> (X => Y)](p) {
        [X] => _ => (v: X) => v
      }(p.a)
    val listEq: typeId.Id[List[p.a.type], List[p.b.type]] =
      ValId.cong[Int, List](p)
    val movedList = listEq(List(p.a))
    assert(movedList == List(x))
    println(s"refl: x=$x y=$y evidence=$e viaJ=$viaJ movedList=$movedList")

    // Мотив зависит от singleton-типа самого доказательства p.proof.
    val proofFn: p.proof.type => String =
      ValId.J[Int, [X, Y, Pf] =>> (Pf => String)](p) {
        [X] => r =>
          (proof: r.type) => s"refl, proof preserved = ${proof.eq(r)}"
      }
    println(s"J/proof: ${proofFn(p.proof)}")

    // ================================================================
    // Практическая задача 1: типизированная шина событий
    // ================================================================
    //
    // В multi-tenant шине топик создаётся во время выполнения (по одному
    // объекту Topic на арендатора/комнату). Event[T, A] индексирован
    // singleton-типом конкретного runtime-топика T, а Broker[T] принимает
    // только события своего топика.
    //
    // Два модуля могут держать разные ссылки на один и тот же объект Topic.
    // Доказательство p: ValId[Topic] говорит, что p.a и p.b — один и тот же
    // топик, но компилятор не знает, что p.a.type = p.b.type. Элиминатор J
    // переносит событие из типа Event[p.a.type, A] в Event[p.b.type, A],
    // поэтому событие, полученное через один handle, можно опубликовать
    // через Broker другого handle. subst делает то же для пачки событий.
    //
    // Контрпримеры без ValId:
    //   target.publish(event)
    //     -> ошибка компиляции: Event[p.a.type, A] не подходит к
    //        Event[p.b.type, A], который ожидает Broker[p.b.type].
    //   if p.a eq p.b then target.publish(event)
    //     -> проверка тождества в runtime не уточняет singleton-типы ветки.
    //   typeId.Id[Topic, Topic]
    //     -> есть для любых двух Topic (статический тип у всех один), поэтому
    //        равенство типов не различает значения p.a и p.b и не помогает.
    //   Событие из другого runtime-топика опубликовать нельзя: для разных
    //   значений Topic нет ValId (refl связывает значение только с самим собой).
    final class Topic(val name: String):
      def event[A](payload: A): Event[this.type, A] = Event(this, payload)

    final case class Event[+T <: Topic, +A](topic: T, payload: A)

    def forward[A](p: ValId[Topic])(
        event: Event[p.a.type, A]
    ): Event[p.b.type, A] =
      ValId.J[Topic, [X, Y, Pf] =>>
        (Event[X & Topic, A] => Event[Y & Topic, A])](p) {
        [X] => _ => (e: Event[X & Topic, A]) => e
      }(event)

    def forwardAll[A](p: ValId[Topic])(
        events: List[Event[p.a.type, A]]
    ): List[Event[p.b.type, A]] =
      ValId.subst[Topic, [X <: Topic] =>> List[Event[X, A]]](p)(events)

    final class Broker[T <: Topic](val topic: T):
      private val delivered = scala.collection.mutable.ArrayBuffer.empty[Event[T, Any]]
      def publish[A](event: Event[T, A]): String =
        delivered += event
        s"${topic.name}:${event.payload}"

    val topic = new Topic("orders")
    // В реальной системе такое доказательство приходит из слоя проводки,
    // который связывает два интерфейса к одному runtime-топику.
    val topicProof: ValId[Topic] = ValId.refl(topic)
    val source = new Broker[topicProof.a.type](topicProof.a)
    val target = new Broker[topicProof.b.type](topicProof.b)
    val event: Event[topicProof.a.type, Int] = topicProof.a.event(42)
    val forwarded: Event[topicProof.b.type, Int] = forward(topicProof)(event)
    val published = target.publish(forwarded)
    val sourcePublished = source.publish(event)
    val batch: List[Event[topicProof.b.type, Int]] =
      forwardAll(topicProof)(List(event))

    assert(published == "orders:42" && sourcePublished == "orders:42")
    assert(batch.size == 1 && (batch.head.topic eq topic) && batch.head.payload == 42)
    println(s"[ValId/topic] $published; batch=${batch.size}")

    // ================================================================
    // Практическая задача 2: ресурсы, привязанные к runtime-арене
    // ================================================================
    //
    // Арена (Region) создаётся под запрос во время выполнения и владеет
    // ресурсами. alloc возвращает Resource[this.type, A], то есть ресурс
    // привязан к singleton-типу конкретной арены. Освобождать ресурс можно
    // только через handle той же арены.
    //
    // Если два компонента получили разные handle одной арены, p: ValId[Region]
    // доказывает их тождество. ValId.J переносит Resource[p.a.type, A] в
    // Resource[p.b.type, A], и p.b.free принимает ресурс. symm даёт обратную
    // передачу, trans — цепочку handle'ов p: A ~ B, q: B ~ C.
    //
    // Контрпримеры без ValId:
    //   regionProof.b.free(resource)
    //     -> ошибка компиляции: Resource[p.a.type, A] не подходит к
    //        Resource[p.b.type, A], который ожидает free.
    //   if regionProof.a eq regionProof.b then regionProof.b.free(resource)
    //     -> runtime-проверка не меняет типы; ошибка остаётся.
    //   typeId.Id[Region, Region]
    //     -> существует и для двух разных арен, поэтому не доказывает,
    //        что за handle'ами скрыта одна и та же арена.
    //   Для разных Region нет ValId: смешивать ресурсы разных арен нельзя.
    final class Region(val name: String):
      private var released = List.empty[String]
      def alloc[A](value: A): Resource[this.type, A] = Resource(this, value)
      def free[A](resource: Resource[this.type, A]): String =
        released = s"${resource.value}" :: released
        s"freed ${resource.value} in $name"
      def releasedValues: List[String] = released

    final case class Resource[+R <: Region, A](region: R, value: A)

    def transfer[A](p: ValId[Region])(
        resource: Resource[p.a.type, A]
    ): Resource[p.b.type, A] =
      ValId.J[Region, [X, Y, Pf] =>>
        (Resource[X & Region, A] => Resource[Y & Region, A])](p) {
        [X] => _ => (r: Resource[X & Region, A]) => r
      }(resource)

    def giveBack[A](p: ValId[Region])(
        resource: Resource[p.b.type, A]
    ): Resource[p.a.type, A] =
      transfer[A](ValId.symm(p))(resource)

    def releaseThrough[A](p: ValId[Region])(
        resource: Resource[p.a.type, A]
    ): String =
      p.b.free(transfer[A](p)(resource))

    def releaseAfterChain[A, Z <: Region](
        p: ValId[Region],
        q: ValId[Region] { val a: p.b.type; val b: Z }
    )(resource: Resource[p.a.type, A]): Resource[Z, A] =
      val combined = ValId.trans(p)(q)
      transfer[A](combined)(resource)

    val region = new Region("request-42")
    val regionProof: ValId[Region] = ValId.refl(region)
    val resource: Resource[regionProof.a.type, String] =
      regionProof.a.alloc("payload")
    val moved: Resource[regionProof.b.type, String] = transfer(regionProof)(resource)
    val returned: Resource[regionProof.a.type, String] = giveBack(regionProof)(moved)
    val freed = releaseThrough(regionProof)(returned)

    val next: ValId[Region] { val a: regionProof.b.type; val b: regionProof.b.type } =
      ValId.refl(regionProof.b)
    val chained: Resource[regionProof.b.type, String] =
      releaseAfterChain(regionProof, next)(returned)
    val chainedFreed = regionProof.b.free(chained)

    assert(freed == "freed payload in request-42")
    assert(chainedFreed == "freed payload in request-42")
    assert(region.releasedValues == List("payload", "payload"))
    println(s"[ValId/region] $freed; $chainedFreed")

    println("valueIdentity.test OK")
