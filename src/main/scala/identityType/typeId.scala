package identityType

import constructiveTT.piTypes.ℿ

object typeId:

  sealed trait Id[X, Y] extends (X => Y):
    def apply(x: X): Y = this match
      case Id.Refl() => x.asInstanceOf[Y]

  object Id:
    case class Refl[X] private[Id]() extends Id[X, X]
    given refl: [X] => Id[X, X] = Refl()
    inline given cast: [X, Y] => (id: Id[X, Y]) => Conversion[X, Y] = new Conversion:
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

    def transport[F[_], X, Y](p: Id[X, Y])(fx: F[X]): F[Y] =
      J[[A, B, P] =>> F[A] => F[B]](
        [A] => _ => identity
      )[X, Y](p)(fx)

    // Транзитивность: J по p с мотивом C[A, B, P] = Id[B, Z] => Id[A, Z].
    def transit[X, Y, Z](p: Id[X, Y], q: Id[Y, Z]): Id[X, Z] =
      J[[A, B, P] =>> (Id[B, Z] => Id[A, Z])](
        [A] => _ => identity
      )[X, Y](p)(q)

    // Конгруэнтность: равенство поднимается через конструктор типов F.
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

    // 3. Транспорт вдоль равенства: мотив C[X, Y, P] = F[X] => F[Y].
    val values: List[x.type] = List(x)
    val moved: List[x.type] = Id.transport[List, x.type, x.type](p)(values)
    assert(moved == List(x))
    println(s"[transport] List($x) -> $moved")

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
    // Транспорт вдоль доказательства равенства переносит весь Ordering.
    val rawOrdering: Ordering[Double] =
      Id.transport[Ordering, Units.Meters, Double](Units.metersIsDouble)(Units.metersOrdering)
    assert(rawOrdering.compare(12.5, 3.5) > 0)
    println(s"[transport/invariant] Ordering.compare(12.5, 3.5) = ${rawOrdering.compare(12.5, 3.5)}")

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
    // и transport — без Functor[G] и без приведения типов в клиентском коде.
    // Если Id[A, B] отсутствует, вызов не компилируется.
    def combine[F[_], G[_], H[_], A, B](
      fa: F[A],
      gb: G[B]
    )(
      f: [X] => (F[X], G[X]) => H[X]
    )(using p: Id[A, B]): H[A] =
      f(fa, Id.transport[G, B, A](Id.symm(p))(gb))

    val primary: Option[Int] = Some(10)
    val fallback: List[Int] = List(1, 2)
    val merged: List[Int] = combine(primary, fallback)([X] =>
      (opt: Option[X], xs: List[X]) => opt.toList ++ xs
    )

    assert(merged == List(10, 1, 2))
    println(s"[combine] Some(10) + List(1, 2) = $merged")

    println("typeId.test OK")
