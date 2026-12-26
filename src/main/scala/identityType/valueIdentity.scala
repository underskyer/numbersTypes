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

    // same сохраняет оба пути: a: x.type, b: y.type.
    def same[A](
        x: A,
        y: A,
        identical: (A, A) => Boolean
    ): Option[ValId[A] { val a: x.type; val b: y.type }] =
      if identical(x, y) then
        Some(RuntimeSame[A, x.type, y.type](x, y))
      else None

    def J[A, C[_ <: A, _ <: A, _ <: A]](
        p: ValId[A]
    )(
        onRefl: (x: A) => C[x.type, x.type, x.type]
    ): C[p.a.type, p.b.type, p.b.type] =
      p.J[C](onRefl)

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
    println("valueIdentity.test OK")
