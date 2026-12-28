package identityType

object valueIdentity:

  sealed trait ValId[A]:
    val a: A
    val b: A

    // Идентичность концов как первоклассное доказательство типов-синглтонов.
    def eq: a.type =:= b.type

    // Свидетель — само значение b; его тип b.type <: a.type & b.type.
    type Evidence = b.type
    def evidence: b.type = b

    // J: мотив C зависит от типов концов и типа свидетеля.
    // Перенос идёт через eq, поэтому asInstanceOf внутри J нет.
    def J[C[_ <: A, _ <: A, _ <: A]](
        onRefl: (x: A) => C[x.type, x.type, x.type]
    ): C[a.type, b.type, b.type] =
      val base: C[b.type, b.type, b.type] = onRefl(b)
      val eqBA: b.type =:= a.type = eq.flip
      val lifted: C[b.type, b.type, b.type] =:= C[a.type, b.type, b.type] =
        eqBA.liftCo[[Z] =>> C[Z & A, b.type, b.type]]
      lifted(base)

    // Транспорт Лейбница — частный случай J.
    def subst[P[_ <: A]](pa: P[a.type]): P[b.type] =
      J[[X <: A, Y <: A, E <: A] =>> (P[X] => P[Y])] { x =>
        (px: P[x.type]) => px
      }(pa)

  // Структурный мотив с дополнительным индексом-доказательством P.
  // P стоит в контравариантной позиции: базовый случай задаётся на ValId[A],
  // поэтому отрицательная зависимость от p.type выразима, а положительная
  // (база именно на refl(p)) требует канонического терма или каста.
  type Motive[A] = {
    type Out[+X <: A, +Y <: A, +E <: A, -P <: ValId[A]]
  }

  extension [A](p: ValId[A])
    def JProof[M <: Motive[A]](
        m: M
    )(
        onRefl: (x: A) => m.Out[x.type, x.type, x.type, ValId[A]]
    ): m.Out[p.a.type, p.b.type, p.b.type, p.type] =
      val base: m.Out[p.b.type, p.b.type, p.b.type, ValId[A]] = onRefl(p.b)
      val endpointEq: m.Out[p.b.type, p.b.type, p.b.type, ValId[A]] =:=
        m.Out[p.a.type, p.b.type, p.b.type, ValId[A]] =
        p.eq.flip.liftCo[[Z] =>> m.Out[Z & A, p.b.type, p.b.type, ValId[A]]]
      val endpoint: m.Out[p.a.type, p.b.type, p.b.type, ValId[A]] =
        endpointEq(base)
      val lifted: m.Out[p.a.type, p.b.type, p.b.type, p.type] = endpoint
      lifted

  object ValId:
    private final class ReflImpl[A, X <: A](val a: X) extends ValId[A]:
      val b: a.type = a
      val eq: a.type =:= b.type = summon[a.type =:= b.type]

    // Уточнённый тип: refl(x) сохраняет singleton-тип x.type для a и b.
    def refl[A](x: A): ValId[A] { val a: x.type; val b: x.type } =
      ReflImpl[A, x.type](x)

    private def unsafeSingletonEq[A, X <: A, Y <: A]: X =:= Y =
      (summon[X =:= X]).asInstanceOf[X =:= Y]

    private final class RuntimeSame[A, X <: A, Y <: A](
        val a: X,
        val b: Y
    ) extends ValId[A]:
      val eq: a.type =:= b.type =
        unsafeSingletonEq[A, a.type, b.type]

    // same — введение доказательства ValId по результату рантайм-проверки.
    // Он не вызывает J: J — элиминатор, который применяется уже к готовому p.
    // Доверие сосредоточено здесь, в unsafeSingletonEq; перенос значения
    // через p идёт только через J (или через subst, выраженный через J).
    // same сохраняет оба пути: a: x.type, b: y.type.
    def same[A](
        x: A,
        y: A,
        identical: (A, A) => Boolean
    ): Option[ValId[A] { val a: x.type; val b: y.type }] =
      if identical(x, y) then
        Some(RuntimeSame[A, x.type, y.type](x, y))
      else None

  object test:
    println("==================================================")
    println("     Идентичность значений (ValId)                ")
    println("==================================================")

    val x = 42
    val p = ValId.refl(x)
    val y: p.b.type = p.subst[[T <: Int] =>> T](p.a: p.a.type)
    val e: p.b.type = p.evidence
    // У refl(x) концы известны как x.type, поэтому J имеет тип x.type.
    val viaJ: x.type =
      p.J[[X <: Int, Y <: Int, E <: Int] =>> (X => Y)] { r =>
        (v: r.type) => v
      }(p.a)
    println(s"refl: x=$x y=$y evidence=$e viaJ=$viaJ")

    val refA = new Object
    val refB = new Object
    assert(ValId.same(refA, refB, _ eq _).isEmpty)
    val some = ValId.same(refA, refA, _ eq _)
    assert(some.nonEmpty)
    val q = some.get
    val sameRef: q.b.type =
      q.J[[X <: AnyRef, Y <: AnyRef, E <: AnyRef] =>> (X => Y)] { r =>
        (v: r.type) => v
      }(q.a: q.a.type)
    assert(sameRef eq refA)

    val alias: Object = refA
    val q2 = ValId.same(refA, alias, _ eq _).get
    val sameAlias: alias.type =
      q2.subst[[T <: AnyRef] =>> T](q2.a: q2.a.type)
    assert(sameAlias eq refA)

    object ProofMotive:
      type Out[X <: Int, Y <: Int, E <: Int, P <: ValId[Int]] = P => String

    val proofFn: p.type => String =
      p.JProof(ProofMotive) { x0 => (r: ValId[Int]) => s"refl($x0), proof=$r" }
    println(s"JProof: ${proofFn(p)}")

    // ================================================================
    // Новые примеры: практическая польза эквивалентности значений
    // ================================================================

    // 1. Проверка длины во время выполнения открывает типизированный zip.
    //
    // Fixed[N, A] — вектор, длина которого выражена singleton-типом N.
    // zipFixed принимает два вектора только с одним и тем же индексом N.
    // Длины n и m вычисляются в рантайме, поэтому статически n.type и m.type
    // различны. Обычное сравнение n == m типы не сближает. ValId.same даёт
    // доказательство p, а элиминатор p.J переносит ys в индекс n.type.
    final case class Fixed[N <: Int, +A](size: N, items: Vector[A])

    def fixed[A](n: Int)(items: A*): Fixed[n.type, A] =
      Fixed(n, items.toVector)

    def zipFixed[N <: Int, A, B](
        xs: Fixed[N, A],
        ys: Fixed[N, B]
    ): Fixed[N, (A, B)] =
      Fixed(xs.size, xs.items.zip(ys.items))

    val n: Int = "abc".length
    val m: Int = List(1, 2, 3).length
    val xs: Fixed[n.type, String] = fixed(n)("a", "b", "c")
    val ys: Fixed[m.type, Int] = fixed(m)(1, 2, 3)

    // Без ValId:
    // zipFixed(xs, ys)
    //   -> ошибка компиляции: Fixed[m.type, Int] не подходит к Fixed[n.type, Int].
    // if n == m then zipFixed(xs, ys)
    //   -> та же ошибка: == сравнивает значения, но не доказывает равенство типов.

    val zipped: Option[Fixed[n.type, (String, Int)]] =
      ValId.same(n, m, _ == _).map { p =>
        // J по p: мотив C[X, Y, E] = Fixed[Y, Int] => Fixed[X, Int].
        // На refl(r) это тождественная функция; на p даёт перенос
        // Fixed[p.b.type, Int] (то есть Fixed[m.type, Int]) в Fixed[p.a.type, Int].
        val moveToA: Fixed[p.b.type, Int] => Fixed[p.a.type, Int] =
          p.J[[X <: Int, Y <: Int, E <: Int] =>>
            (Fixed[Y, Int] => Fixed[X, Int])] { r =>
            (v: Fixed[r.type, Int]) => v
          }
        val ysAtN: Fixed[n.type, Int] = moveToA(ys)
        zipFixed(xs, ysAtN)
      }

    assert(
      zipped.exists(z =>
        z.size == n && z.items == Vector("a" -> 1, "b" -> 2, "c" -> 3)
      )
    )
    assert(ValId.same(n, 2, _ == _).isEmpty)
    println(s"[ValId/runtime-length] ${zipped.map(_.items)}")

    // 2. Динамический строковый тег открывает типизированный обработчик.
    //
    // Command[Tag, Payload] — команда с фантомным тегом Tag <: String.
    // Обработчик handleTimeout принимает только команду с тегом "timeout".
    // Реальный тег dynamicTag — обычная строка, полученная в рантайме.
    // Доказательство p из ValId.same(dynamicTag, "timeout", _ == _) даёт
    // элиминатор p.J, который переносит команду из тега p.a.type в p.b.type.
    final case class Command[+Tag <: String, +Payload](
        tag: Tag,
        payload: Payload
    )

    def handleTimeout(cmd: Command["timeout", Int]): String =
      s"timeout=${cmd.payload}ms"

    val dynamicTag: String = List("time", "out").mkString
    val rawCommand: Command[dynamicTag.type, Int] =
      Command[dynamicTag.type, Int](dynamicTag, 2500)

    // Без ValId:
    // handleTimeout(rawCommand)
    //   -> ошибка компиляции: Command[dynamicTag.type, Int] не подходит
    //      к Command["timeout", Int].
    // if dynamicTag == "timeout" then handleTimeout(rawCommand)
    //   -> тоже не компилируется: проверка == не уточняет тип тега.

    val handled: Option[String] =
      ValId.same(dynamicTag, "timeout", _ == _).map { p =>
        // J по p: мотив C[X, Y, E] = Command[X, Int] => Command[Y, Int].
        // Это фактически p.subst, развёрнутый до явного J.
        val moveToB: Command[p.a.type, Int] => Command[p.b.type, Int] =
          p.J[[X <: String, Y <: String, E <: String] =>>
            (Command[X, Int] => Command[Y, Int])] { r =>
            (c: Command[r.type, Int]) => c
          }
        handleTimeout(moveToB(rawCommand))
      }

    assert(handled.contains("timeout=2500ms"))
    assert(ValId.same(dynamicTag, "port", _ == _).isEmpty)
    println(s"[ValId/dynamic-tag] ${handled}")

    // 3. Тождество ссылок переносит тикет между алиасами владельца.
    //
    // Ticket[O] привязан к конкретному владельцу O (обычно singleton-типу
    // ссылки). ownerA и ownerB статически имеют разные типы: ownerB объявлен
    // как Owner, хотя в рантайме это тот же объект. ValId.same с предикатом
    // _ eq _ даёт доказательство p, а элиминатор p.J переносит
    // Ticket[ownerA.type] в Ticket[ownerB.type], и тикет принимает ownerB.
    final class Owner(val name: String)
    final case class Ticket[+O <: Owner](owner: O, id: Int)

    def checkIn[O <: Owner](owner: O, ticket: Ticket[O]): String =
      s"${owner.name}#${ticket.id}"

    val ownerA = new Owner("db-1")
    val ownerB: Owner = ownerA
    val ticket: Ticket[ownerA.type] = Ticket[ownerA.type](ownerA, 7)

    // Без ValId:
    // checkIn(ownerB, ticket)
    //   -> ошибка компиляции: Ticket[ownerA.type] не подходит к тикету
    //      владельца типа ownerB.type.
    // if ownerA eq ownerB then checkIn(ownerB, ticket)
    //   -> проверка тождества ссылок не меняет типы в ветке.

    val checked: Option[String] =
      ValId.same(ownerA, ownerB, _ eq _).map { p =>
        // J по p: мотив C[X, Y, E] = Ticket[X] => Ticket[Y].
        // На refl(r) это тождество, на p — перенос тикета к p.b.
        val moveToB: Ticket[p.a.type] => Ticket[p.b.type] =
          p.J[[X <: Owner, Y <: Owner, E <: Owner] =>>
            (Ticket[X] => Ticket[Y])] { r =>
            (t: Ticket[r.type]) => t
          }
        checkIn(p.b, moveToB(ticket))
      }

    assert(checked.contains("db-1#7"))
    val otherOwner = new Owner("db-2")
    assert(ValId.same(ownerA, otherOwner, _ eq _).isEmpty)
    println(s"[ValId/reference] ${checked}")

    println("valueIdentity.test OK")
