package identityType

object typeId:

  sealed trait Id[X, Y] extends (X => Y):
    def apply(x: X): Y = this match
      case Id.Refl() => x.asInstanceOf[Y]

  object Id:
    case class Refl[X] private[Id]() extends Id[X, X]
    given refl: [X] => Id[X, X] = Refl()
    inline given cast: [X, Y] => (id: Id[X, Y]) => Conversion[X, Y] = new:
      def apply(x: X): Y = id(x)

    // Мотив C[X, Y, P] индексируется singleton-типом доказательства p.type:
    // именно через него результат J зависит от конкретного p.
    def J[C[X, Y, P]](
      base: [X] => (r: Refl[X]) => C[X, X, r.type]
    ): [X, Y] => (p: Id[X, Y]) => C[X, Y, p.type] =
      [X, Y] => p => p match
        case r: Refl[x] => base[x](r).asInstanceOf[C[X, Y, p.type]]

    def symm[X, Y](p: Id[X, Y]): Id[Y, X] =
      J[[A, B, P] =>> Id[B, A]](
        [A] => r => r // для Refl[A] тип Id[A, A] сходится автоматически
      )[X, Y](p)

    // Транзитивность: J по p с мотивом C[A, B, P] = Id[B, Z] => Id[A, Z].
    def transit[X, Y, Z](p: Id[X, Y], q: Id[Y, Z]): Id[X, Z] =
      J[[A, B, P] =>> (Id[B, Z] => Id[A, Z])](
        [A] => _ => identity
      )[X, Y](p)(q)

    // Конгруэнтность: равенство поднимается через конструктор типов F.
    // Так как Id[F[X], F[Y]] — функция F[X] => F[Y], cong заменяет и
    // транспорт: cong[F, X, Y](p)(fx) переводит F[X] в F[Y].
    def cong[F[_], X, Y](p: Id[X, Y]): Id[F[X], F[Y]] =
      J[[A, B, P] =>> Id[F[A], F[B]]](
        [A] => _ => refl[F[A]]
      )[X, Y](p)

    // Результат применения J к доказательству равенства типов X и Y.
    //
    // Параметр P — тип доказательства (при вызове это singleton-тип p.type).
    // Поля:
    //   proof   — сохранённое исходное доказательство p: Id[X, Y];
    //   convert — функция преобразования значения типа X в значение типа Y,
    //             построенная из этого доказательства.
    //
    // Тип результата зависит от конкретного доказательства: у разных значений p
    // будут разные типы proof (p.type), поэтому это именно зависимый мотив.
    type ProofAndConversion[X, Y, P] = (proof: P, convert: X => Y)

    // По доказательству p: Id[X, Y] строит пару (proof, convert).
    //
    // Мотив индукции: C[X, Y, P] = ProofAndConversion[X, Y, P].
    // Базовый случай J: при X = Y = A и доказательстве r: Refl[A]
    //   - proof = r (само доказательство),
    //   - convert = r: Refl[A] наследует A => A, то есть сам r и есть
    //     нужное преобразование (применение r к значению даёт его же).
    // Для произвольного p: Id[X, Y] J переносит этот результат в C[X, Y, p.type].
    def buildConversion[X, Y](p: Id[X, Y]): ProofAndConversion[X, Y, p.type] =
      J[[A, B, P] =>> ProofAndConversion[A, B, P]](
        [A] => (r: Refl[A]) => (proof = r, convert = r)
      )[X, Y](p)
  end Id

  object test:
    println("==================================================")
    println("     Элиминатор J для Id[X, Y]                    ")
    println("==================================================")

    val x = 42
    val p: Id[x.type, x.type] = summon[Id[x.type, x.type]]

    // 1. Id[X, Y] — одновременно функция X => Y.
    assert(p(x) == x)
    println(s"[apply] p($x) = ${p(x)}")

    // 2. Симметрия: мотив C[X, Y, P] = Id[Y, X].
    val ps: Id[x.type, x.type] = Id.symm(p)
    assert(ps(x) == x)
    println(s"[symm] symm(p)($x) = ${ps(x)}")

    // 3. Транспорт вдоль равенства: cong даёт Id[F[X], F[Y]], а значит
    // и функцию F[X] => F[Y].
    val values: List[x.type] = List(x)
    val moved: List[x.type] = Id.cong[List, x.type, x.type](p)(values)
    assert(moved == List(x))
    println(s"[cong/transport] List($x) -> $moved")

    // 4. Практическая задача: единицы измерения скрывают представление.
    //
    // Внутри модуля Units тип Meters — это Double, поэтому там можно
    // создать доказательство равенства Meters и Double. Снаружи Units
    // параметр Meters непрозрачен: компилятор не знает, что Meters = Double,
    // и не даст просто использовать Meters там, где ожидается Double.
    //
    // Модуль экспортирует доказательство metersIsDouble. По нему зависимый J
    // строит ProofAndConversion: пару из точного доказательства и функции
    // Meters => Double. Так клиентский код получает легальное преобразование
    // без раскрытия представления Meters и без asInstanceOf.
    //
    // Преобразование Meters => Double само по себе можно было бы получить
    // и через `opaque type Meters <: Double = Double`. Но равенство сильнее
    // подтипирования: оно позволяет переносить Meters внутри инвариантных
    // конструкторов вроде Ordering (см. ниже), где `Meters <: Double`
    // ничего бы не дал.
    object Units:
      opaque type Meters = Double

      def meters(value: Double): Meters = value

      // Создаётся внутри Units, где opaque-тип Meters прозрачен и равен Double.
      val metersIsDouble: Id[Meters, Double] = Id.refl[Meters]
      val builtinMetersIsDouble: Meters =:= Double = summon[Meters =:= Double]

      val metersOrdering: Ordering[Meters] = Ordering.Double.TotalOrdering

    val distance: Units.Meters = Units.meters(12.5)

    // Наш Id + зависимый мотив C[X, Y, P] = ProofAndConversion[X, Y, P].
    // J сохраняет доказательство в поле proof (тип proof — точный singleton-тип
    // Units.metersIsDouble.type) и даёт функцию convert: Meters => Double.
    val conversion: Id.ProofAndConversion[Units.Meters, Double, Units.metersIsDouble.type] =
      Id.buildConversion(Units.metersIsDouble)

    val savedProof: Units.metersIsDouble.type = conversion.proof
    val rawDistance: Double = conversion.convert(distance)

    assert(rawDistance == 12.5)
    assert(savedProof.eq(Units.metersIsDouble))
    println(s"[J/dependent] Meters(12.5) -> Double: $rawDistance, proof preserved = ${savedProof.eq(Units.metersIsDouble)}")

    // Ordering инвариантен по типу элемента, поэтому Ordering[Meters]
    // нельзя использовать как Ordering[Double] даже при Meters <: Double.
    // cong вдоль доказательства равенства переносит весь Ordering.
    val rawOrdering: Ordering[Double] =
      Id.cong[Ordering, Units.Meters, Double](Units.metersIsDouble)(Units.metersOrdering)
    assert(rawOrdering.compare(12.5, 3.5) > 0)
    println(s"[cong/invariant] Ordering.compare(12.5, 3.5) = ${rawOrdering.compare(12.5, 3.5)}")

    // 5. Та же практическая задача через встроенный =:=.
    //
    // =:= само является функцией Meters => Double, поэтому его можно просто
    // применить к distance. Снаружи Units компилятор не знает Meters = Double,
    // но экспортированное доказательство builtinMetersIsDouble даёт эту
    // возможность через встроенный механизм равенства типов.
    val builtinDistance: Double = Units.builtinMetersIsDouble(distance)

    assert(builtinDistance == 12.5)
    println(s"[=:=/opaque] Meters(12.5) -> Double: $builtinDistance")

    // 6. Транзитивность: p, затем symm(p).
    val chain: Id[x.type, x.type] = Id.transit(p, Id.symm(p))
    assert(chain(x) == x)
    println(s"[trans] trans(p, symm(p))($x) = ${chain(x)}")

    // 7. Конгруэнтность: поднимаем равенство через List.
    val lifted: Id[List[x.type], List[x.type]] =
      Id.cong[List, x.type, x.type](p)
    assert(lifted(List(x)) == List(x))
    println(s"[cong] cong[List](p) applied to List($x) = ${lifted(List(x))}")

    // 8. Практическая задача: объединение значений из разных контейнеров.
    //
    // Метод combine работает с произвольными F[_] и G[_] и абстрактными A, B.
    // Полиморфная функция f требует, чтобы у обоих контейнеров был один и тот же
    // тип элемента X. Доказательство Id[A, B] приводит G[B] к G[A] через symm
    // и cong — без Functor[G] и без приведения типов в клиентском коде.
    // Если Id[A, B] отсутствует, вызов не компилируется.
    def combine[F[_], G[_], H[_], A, B](
      fa: F[A],
      gb: G[B]
    )(
      f: [X] => (F[X], G[X]) => H[X]
    )(using p: Id[A, B]): H[A] =
      f(fa, Id.cong[G, B, A](Id.symm(p))(gb))

    val primary: Option[Int] = Some(10)
    val fallback: List[Int] = List(1, 2)
    val merged: List[Int] = combine(primary, fallback)([X] =>
      (opt: Option[X], xs: List[X]) => opt.toList ++ xs
    )

    assert(merged == List(10, 1, 2))
    println(s"[combine] Some(10) + List(1, 2) = $merged")

    // 9. Равенство как ограничение на тип-конструктор.
    //
    // Метод расширения asMap на List[A] применим, только если A — это
    // пара (K, V). Доказательство ev: Id[A, (K, V)] поднимается через
    // конструктор List с помощью cong (аналог liftCo), после чего список
    // превращается в List[(K, V)] и собирается в Map.
    extension [A](items: List[A])
      def asMap[K, V](using ev: Id[A, (K, V)]): Map[K, V] =
        Id.cong[List, A, (K, V)](ev)(items).toMap // реализован совершенно аналогичным способом

    val items = List("a" -> 1, "b" -> 2)
    val map1 = items.asMap
    assert(map1 == Map("a" -> 1, "b" -> 2))
    println(s"[Id/cong/liftCo] List.asMap = $map1")
    // val numbers = List(1, 2, 3)
    // numbers.asMap // Ошибка компиляции: нет Id[Int, (K, V)]

    // 10. Перенос состояния между модулями с path-dependent типом State.
    //
    // Предметная область — модули с внутренним состоянием.
    //
    // Термины:
    //   модуль (Module) — самостоятельный компонент, который скрывает
    //     конкретное представление своего состояния за абстрактным
    //     типом-членом State и предоставляет только операции над ним;
    //   состояние (State) — внутренние данные модуля; у каждого модуля
    //     свой path-dependent тип m.State, даже если представление общее;
    //   начальное состояние (initial) — значение State, с которого модуль
    //     начинает работу;
    //   отображение (render) — преобразование состояния в строку;
    //   синхронизация — передача состояния одного модуля другому через
    //     доказательство ev: Id[m1.State, m2.State]. В обобщённой функции
    //     syncAndRender компилятор не знает, что типы состояний совпадают,
    //     поэтому равенство передаётся явно.
    trait Module:
      type State
      def initial: State
      def render(s: State): String

    def syncAndRender(m1: Module, m2: Module)(using ev: Id[m1.State, m2.State]): String =
      val s1: m1.State = m1.initial
      // Передаём состояние из первого модуля во второй.
      m2.render(ev(s1))

    object SourceModule extends Module:
      type State = Int
      def initial: State = 7
      def render(s: State): String = s"source=$s"

    object SinkModule extends Module:
      type State = Int
      def initial: State = 0
      def render(s: State): String = s"rendered($s)"

    val rendered: String = syncAndRender(SourceModule, SinkModule)
    assert(rendered == "rendered(7)")
    println(s"[Id/path-dependent] syncAndRender = $rendered")

    // 11. Фантомные типы: сборка только после заполнения обязательных частей.
    sealed trait Empty
    sealed trait Filled

    case class RequestBuilder[HostState, PathState](host: String = "", path: String = ""):
      def withHost(h: String): RequestBuilder[Filled, PathState] =
        copy(host = h)

      def withPath(p: String): RequestBuilder[HostState, Filled] =
        copy(path = p)

      // Собрать запрос можно только когда оба фантомных типа равны Filled.
      def build(using evHost: Id[HostState, Filled], evPath: Id[PathState, Filled]): String =
        s"https://$host/$path"

    val valid: String = RequestBuilder[Empty, Empty]()
      .withHost("example.com")
      .withPath("api/v1")
      .build
    assert(valid == "https://example.com/api/v1")
    println(s"[Id/phantom] built request = $valid")
    // RequestBuilder[Empty, Empty]().withHost("example.com").build
    // Не компилируется: отсутствует Id[Empty, Filled].

    // 12. Строгое равенство типов против вывода LUB.
    //
    // LUB (Least Upper Bound) — наименьшая верхняя грань типов: наименьший
    // тип U, такой что A <: U и B <: U. В Scala 3 для Int и String это,
    // например, Int | String. Обычный параметр A в def same[A](a: A, b: A)
    // компилятор может поднять до LUB типов аргументов, и вызов same(1, "2")
    // скомпилируется. Здесь же требуется точное Id[A, B], без поднятия типов.
    def strictlySame[A, B](a: A, b: B)(using ev: Id[A, B]): (A, B) = (a, b)

    val strictPair = strictlySame(1, 2)
    assert(strictPair == (1, 2))
    println(s"[Id/strict] strictlySame(1, 2) = $strictPair")
    // strictlySame(1, "2") // Ошибка: нет Id[Int, String]

    println("typeId.test OK")
