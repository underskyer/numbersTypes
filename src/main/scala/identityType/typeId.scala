package identityType

import constructiveTT.piTypes.ℿ

object typeId:
  @scala.annotation.implicitNotFound(msg = "Cannot prove that ${X} =:= ${Y}.")
  enum Id[X, Y] extends (X => Y):
    case Refl[x]() extends Id[x, x]

    // Все значения Id — это Refl, поэтому приведение X к Y безопасно.
    def apply(x: X): Y = this match
      case Refl() => x.asInstanceOf[Y]

  object Id:
    given refl[X]: Id[X, X] = Id.Refl[X]()

  // Refl используется и как конструктор, и как тип;
  // экспорт позволяет писать Refl[X]() вместо Id.Refl[X]().
  export Id.Refl

  // Мотив C[X, Y, P] индексируется singleton-типом доказательства p.type:
  // именно через него результат J зависит от конкретного p.
  def J[C[X, Y, P <: Singleton]](
    base: [X] => (r: Refl[X]) => C[X, X, r.type]
  ): [X, Y] => (p: Id[X, Y]) => C[X, Y, p.type] =
    [X, Y] => (p: Id[X, Y]) => p match
      case r: Refl[x] => base[x](r).asInstanceOf[C[X, Y, p.type]]

  def symm[X, Y](p: Id[X, Y]): Id[Y, X] =
    J[[A, B, P] =>> Id[B, A]](
      [A] => (r: Refl[A]) => r // для Refl[A] тип Id[A, A] сходится автоматически
    )[X, Y](p)

  def transport[F[_], X, Y](p: Id[X, Y])(fx: F[X]): F[Y] =
    J[[A, B, P] =>> F[A] => F[B]](
      [A] => (_: Refl[A]) => identity[F[A]]
    )[X, Y](p)(fx)

  // Транзитивность: J по p с мотивом C[A, B, P] = Id[B, Z] => Id[A, Z].
  def trans[X, Y, Z](p: Id[X, Y], q: Id[Y, Z]): Id[X, Z] =
    J[[A, B, P] =>> (Id[B, Z] => Id[A, Z])](
      [A] => (_: Refl[A]) => (q: Id[A, Z]) => q
    )[X, Y](p)(q)

  // Конгруэнтность: равенство поднимается через конструктор типов F.
  def cong[F[_], X, Y](p: Id[X, Y]): Id[F[X], F[Y]] =
    J[[A, B, P] =>> Id[F[A], F[B]]](
      [A] => (_: Refl[A]) => Refl[F[A]]()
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
    val ps: Id[x.type, x.type] = symm(p)
    assert(ps(x) == x)
    println(s"[symm] symm(p)($x) = ${ps(x)}")

    // 3. Транспорт вдоль равенства: мотив C[X, Y, P] = F[X] => F[Y].
    val values: List[x.type] = List(x)
    val moved: List[x.type] = transport[List, x.type, x.type](p)(values)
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
      val metersIsDouble: Id[Meters, Double] = Refl[Meters]()
      val builtinMetersIsDouble: Meters =:= Double = summon[Meters =:= Double]

      val metersOrdering: Ordering[Meters] = Ordering.Double.TotalOrdering

    val distance: Units.Meters = Units.meters(12.5)

    // Наш Id + зависимый мотив C[X, Y, P] = ProofAndConversion[X, Y, P].
    // J сохраняет доказательство в поле proof (тип proof — точный singleton-тип
    // Units.metersIsDouble.type) и даёт функцию convert: Meters => Double.
    val conversion: ProofAndConversion[Units.Meters, Double, Units.metersIsDouble.type] =
      buildConversion(Units.metersIsDouble)

    val savedProof: Units.metersIsDouble.type = conversion.proof
    val rawDistance: Double = conversion.convert(distance)

    assert(rawDistance == 12.5)
    assert(savedProof.eq(Units.metersIsDouble))
    println(s"[J/dependent] Meters(12.5) -> Double: $rawDistance, proof preserved = ${savedProof.eq(Units.metersIsDouble)}")

    // Ordering инвариантен по типу элемента, поэтому Ordering[Meters]
    // нельзя использовать как Ordering[Double] даже при Meters <: Double.
    // Транспорт вдоль доказательства равенства переносит весь Ordering.
    val rawOrdering: Ordering[Double] =
      transport[Ordering, Units.Meters, Double](Units.metersIsDouble)(Units.metersOrdering)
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

    // 6. Практическая задача: безопасное приведение значения,
    //    тип которого известен только через runtime-тег.
    //
    // Ty[A] — GADT-представление типа A: конструктор IntTy относится
    // только к Ty[Int], а BoolTy — только к Ty[Boolean].
    enum Ty[A]:
      case IntTy extends Ty[Int]
      case BoolTy extends Ty[Boolean]

    // Сравнение runtime-тегов возвращает доказательство равенства типов.
    // В ветке (IntTy, IntTy) компилятор уже знает A = B = Int,
    // поэтому там можно построить Refl[Int]().
    def sameType[A, B](a: Ty[A], b: Ty[B]): Option[Id[A, B]] =
      a match
        case Ty.IntTy =>
          b match
            case Ty.IntTy => Some(Refl[Int]())
            case Ty.BoolTy => None
        case Ty.BoolTy =>
          b match
            case Ty.IntTy => None
            case Ty.BoolTy => Some(Refl[Boolean]())

    // То же самое через встроенный =:=.
    def sameTypeBuiltin[A, B](a: Ty[A], b: Ty[B]): Option[A =:= B] =
      a match
        case Ty.IntTy =>
          b match
            case Ty.IntTy => Some(summon[Int =:= Int])
            case Ty.BoolTy => None
        case Ty.BoolTy =>
          b match
            case Ty.IntTy => None
            case Ty.BoolTy => Some(summon[Boolean =:= Boolean])

    // Внутри cast компилятор не знает, что A = B: равенство приходит
    // только как значение Option[Id[A, B]] из sameType. Если теги
    // совпали, доказательство применяется как функция A => B.
    def cast[A, B](value: A, from: Ty[A], to: Ty[B]): Option[B] =
      sameType(from, to).map(ev => ev(value))

    def castBuiltin[A, B](value: A, from: Ty[A], to: Ty[B]): Option[B] =
      sameTypeBuiltin(from, to).map(ev => ev(value))

    val number = 42
    val numberAsInt: Option[Int] = cast(number, Ty.IntTy, Ty.IntTy)
    val numberAsBool: Option[Boolean] = cast(number, Ty.IntTy, Ty.BoolTy)
    val builtinNumberAsInt: Option[Int] = castBuiltin(number, Ty.IntTy, Ty.IntTy)

    assert(numberAsInt.contains(42))
    assert(numberAsBool.isEmpty)
    assert(builtinNumberAsInt.contains(42))
    println(s"[runtime type tags] Int -> Int: $numberAsInt, Int -> Boolean: $numberAsBool")
    println(s"[runtime type tags, =:=] Int -> Int: $builtinNumberAsInt")

    // 7. Транзитивность: p, затем symm(p).
    val chain: Id[x.type, x.type] = trans(p, symm(p))
    assert(chain(x) == x)
    println(s"[trans] trans(p, symm(p))($x) = ${chain(x)}")

    // 8. Конгруэнтность: поднимаем равенство через List.
    val lifted: Id[List[x.type], List[x.type]] =
      cong[List, x.type, x.type](p)
    assert(lifted(List(x)) == List(x))
    println(s"[cong] cong[List](p) applied to List($x) = ${lifted(List(x))}")

    println("typeId.test OK")
