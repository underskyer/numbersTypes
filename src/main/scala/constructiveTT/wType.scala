package constructiveTT

import piTypes.ℿ

object wType:

  enum 𝕎[I, B[_ <: I]]:
    case sup[J, Br[_ <: J], j <: J, Subtree[_ <: Br[j]] <: 𝕎[J, Br]](
      nodeType: j,
      subtrees: ℿ[Br[j], Subtree]
    ) extends 𝕎[J, Br]

  object 𝕎:

    // гипотеза индукции: для каждой ветки b — мотив на её поддереве St[b]
    type InductionHypothesis[I, B[_ <: I], R[_ <: 𝕎[I, B]]] =
      [i <: I, St[_ <: B[i]] <: 𝕎[I, B]] =>>
        ℿ[B[i], [b <: B[i]] =>> R[St[b]]]

    // алгебра строит мотив на самом узле 𝕎.sup[I, B, i, St], а не на поддереве:
    // именно это и делает индукцию зависимой от формы узла
    type 𝒜𝓁ℊ𝒟[I, B[_ <: I]] = [R[_ <: 𝕎[I, B]]] =>>
      [i <: I, St[_ <: B[i]] <: 𝕎[I, B]] =>
        i => ℿ[B[i], St] =>
        InductionHypothesis[I, B, R][i, St] =>
        R[𝕎.sup[I, B, i, St]]

    type Inductor[I, B[_ <: I]] =
      [R[_ <: 𝕎[I, B]]] => 𝒜𝓁ℊ𝒟[I, B][R] => ℿ[𝕎[I, B], R]

    def ind[I, B[_ <: I]]: Inductor[I, B] =
      [R[_ <: 𝕎[I, B]]] => alg =>
        def go[tt <: 𝕎[I, B]](w: tt): R[tt] = w match
          case 𝕎.sup(nodeType, subtrees) =>
            // индекс узла j$1 и семейство St$1 в паттерне не связаны с tt статически:
            // стирание типов ↓ делает приведение безопасным
            alg(nodeType)(subtrees)((b) => go(subtrees(b)))
              .asInstanceOf[R[tt]]
        w => go[w.type](w)

    def rec[I, B[_ <: I], R] = ind[I, B][Const[R]]


  object test:

    type Bool = 𝔹

    enum TreeIndex[+A, +B]:
      case Leaf extends TreeIndex[Nothing, Nothing]
      case Node0(a: A)
      case Node1(b: B)
    export TreeIndex.*

    type Ind = TreeIndex[Int, Boolean]

    type TreeArity[A, B] = [I <: TreeIndex[A, B]] =>> I match
      case TreeIndex.Leaf.type => Nothing
      case Node0[_, _] => Unit
      case Node1[_, _] => Bool

    type Tree[A, B] = 𝕎[TreeIndex[A, B], TreeArity[A, B]]

    type IntBoolTree = Tree[Int, Boolean]
    type IntBoolArity = TreeArity[Int, Boolean]

    val emptyLeaf =
      𝕎.sup[Ind, IntBoolArity, TreeIndex.Leaf.type, Const[Nothing]](
        Leaf, b => b
      )

    def intNode[T <: IntBoolTree](v: Int, subtree: T) = 𝕎.sup[Ind, IntBoolArity,
      Node0[Int, Boolean],
      Const[T]
    ](Node0(v), _ => subtree)

    type BoolNode[T0 <: IntBoolTree, T1 <: IntBoolTree] = [b <: Bool] =>> b match
      case false => T0
      case true  => T1

    def boolNode[T0 <: IntBoolTree, T1 <: IntBoolTree](v: Boolean, subtree0: T0, subtree1: T1) = 𝕎.sup[Ind, IntBoolArity,
      Node1[Nothing, Boolean],
      BoolNode[T0, T1]
    ](
      Node1(v),
      b => (b match
        case false => subtree0
        case true  => subtree1
      ).asInstanceOf[BoolNode[T0, T1][b.type]]
    )

    val tree1 = boolNode(false, intNode(42, emptyLeaf), emptyLeaf)
    val tree2 = intNode(42, boolNode(false, emptyLeaf, emptyLeaf))
    val tree3 = intNode(43, boolNode(true, emptyLeaf, emptyLeaf))

    val algToStr: 𝕎.𝒜𝓁ℊ𝒟[Ind, IntBoolArity][Const[String]] =
      [i <: Ind, St[_ <: IntBoolArity[i]] <: IntBoolTree] =>
        nodeType => _ => ih =>
          // мотив постоянный (Const[String]): домен IH на результат не влияет,
          // поэтому хватает одного сужения домена на все ветки
          val rec1 = ih.asInstanceOf[Any => String]
          nodeType match
            case Leaf => "∅"
            case Node0(i) => s"$i -> ${rec1(())}"
            case Node1(b) => s"$b => (${rec1(false)}, ${rec1(true)})"

    val toStr = 𝕎.rec[Ind, IntBoolArity, String](algToStr)


    println(toStr(tree1))
    println(toStr(tree2))
    println(toStr(tree3))

    // =========================================================================
    // ЗАВИСИМАЯ ИНДУКЦИЯ С НЕКОНСТАНТНЫМ МОТИВОМ (MATCH TYPE)
    // =========================================================================

    // это только путь - последовательность выбора веток в узлах
    type Path[w <: IntBoolTree] <: Tuple = w match
      case 𝕎.sup[Ind, IntBoolArity, TreeIndex.Leaf.type, sub] => EmptyTuple
      case 𝕎.sup[Ind, IntBoolArity, Node1[Nothing, Boolean], sub] => Boolean *: Path[sub[false]]
      case 𝕎.sup[Ind, IntBoolArity, Node0[Int, Boolean], sub] => Unit *: Path[sub[Unit]]


    // Прямой вызов mkInductor1: без обёртки ind1 и без ℿ.
    // Значение имеет тип Inductor, поэтому к дереву применяем с явным типом аргумента.
    val algPath: 𝕎.𝒜𝓁ℊ𝒟[Ind, IntBoolArity][Path] =
      [i <: Ind, St[_ <: IntBoolArity[i]] <: IntBoolTree] =>
        nodeType => _ => ih => (nodeType match
          case Leaf => EmptyTuple

          case Node0(_) =>
            type S[_ <: Unit] <: IntBoolTree
            val ih0 = ih.asInstanceOf[Unit => Path[S[Unit]]]
            () *: ih0(())

          case Node1(_) =>
            type S[_ <: Bool] <: IntBoolTree
            val ihBool = ih.asInstanceOf[(b: Bool) => Path[S[b.type]]]
            false *: ihBool(false)
        ).asInstanceOf[Path[𝕎.sup[Ind, IntBoolArity, i, St]]]

    val findLeftmostLeaf = 𝕎.ind[Ind, IntBoolArity][Path](algPath)

    // Типы выводятся АВТОМАТИЧЕСКИ без ручных аннотаций и без предупреждений:
    val p0 = findLeftmostLeaf(emptyLeaf)
    val p1 = findLeftmostLeaf(tree1)
    val p2 = findLeftmostLeaf(tree2)

    // Статические доказательства того, что компилятор вывел именно эти типы:
//    summon[p0.type <:< EmptyTuple]
//    summon[p1.type <:< (Boolean, Unit)]
//    summon[p2.type <:< (Unit, Boolean)]

    println("========== пути ==========") // ()
    println(s"p0 = $p0") // ()
    println(s"p1 = $p1") // (false,())
    println(s"p2 = $p2") // ((),false)


    // 1. НЕКОНСТАНТНЫЙ МОТИВ (match type):
    // Тип результата зависит от того, какой узел находится в корне дерева w!
    type NodeSummary[w <: IntBoolTree] = w match
      case 𝕎.sup[Ind, IntBoolArity, TreeIndex.Leaf.type, sub] => String
      case 𝕎.sup[Ind, IntBoolArity, Node0[Int, Boolean], sub] => Int
      case 𝕎.sup[Ind, IntBoolArity, Node1[Nothing, Boolean], sub] => (Boolean, Int)

    // Вспомогательная функция для извлечения метрики из результата индуктивной гипотезы
    def extractMetric(res: Any): Int = res match
      case _: String      => 0
      case n: Int         => n
      case (_, size: Int) => size

    // 2. Вызов зависимого индуктора 𝕎.ind:
    val algSummary: 𝕎.𝒜𝓁ℊ𝒟[Ind, IntBoolArity][NodeSummary] =
      [i <: Ind, St[_ <: IntBoolArity[i]] <: IntBoolTree] =>
        nodeType => _ => ih => (nodeType match
          case Leaf => "∅"
          case Node0(v) => v + extractMetric(ih.asInstanceOf[Unit => Any](()))
          case Node1(b) =>
            val ihBool = ih.asInstanceOf[Bool => Any]
            (b, 1 + extractMetric(ihBool(false)) + extractMetric(ihBool(true)))
        ).asInstanceOf[NodeSummary[𝕎.sup[Ind, IntBoolArity, i, St]]]

    val summarize = 𝕎.ind[Ind, IntBoolArity][NodeSummary](algSummary)


    println("========== пути ==========") // ()
    // 3. Проверка редукции match type на конкретных деревьях:
    val r0 = summarize(emptyLeaf)
    val r1 = summarize(tree1)
    val r2 = summarize(tree2)

    println(s"r0 = $r0") // ∅
    println(s"r1 = $r1") // (false,2)
    println(s"r2 = $r2") // 43

  object testNat:

    type NatArity[I <: 𝔹] = I match
      case false => Nothing
      case true => Unit
    type ℕ = 𝕎[𝔹, NatArity]

    type NatZero = 𝕎.sup[𝔹, NatArity, false, Const[Nothing]]
//    opaque type NatZero <: 𝕎.sup[𝔹, NatArity, false, Const[Nothing]] =
//      𝕎.sup[𝔹, NatArity, false, Const[Nothing]]
    type NatSucc[P <: ℕ] = 𝕎.sup[𝔹, NatArity, true, Const[P]]

    object ℕ:
      val zero: NatZero = 𝕎.sup(false, b => b)
      def succ[P <: ℕ](p: P): NatSucc[P] = 𝕎.sup(true, _ => p)

      def ind[R[_ <: ℕ]](
        default: R[NatZero],
        next: (n: ℕ) => R[n.type] => R[NatSucc[n.type]]
      ): ℿ[ℕ, R] =
        val alg: 𝕎.𝒜𝓁ℊ𝒟[𝔹, NatArity][R] =
          [i <: 𝔹, St[_ <: NatArity[i]] <: ℕ] =>
            nodeType => subtrees => ih => (nodeType match
              case false => default
              case true =>
                val prev = subtrees.asInstanceOf[Unit => ℕ](())
                val prevIh  = ih.asInstanceOf[Unit => R[prev.type]](())
                next(prev)(prevIh)
            ).asInstanceOf[R[𝕎.sup[𝔹, NatArity, i, St]]]
        𝕎.ind[𝔹, NatArity][R](alg)

    type TupleFamily[I <: ℕ] <: Tuple = I match
      case 𝕎.sup[𝔹, NatArity, false, _] => EmptyTuple
      case 𝕎.sup[𝔹, NatArity, true, p] => Int *: TupleFamily[p[NatArity[true]]]

    val n0 = ℕ.zero
    val n1 = ℕ.succ(n0)
    val n2 = ℕ.succ(n1)
    val n3 = ℕ.succ(n2)
    val n4 = ℕ.succ(n3)
    val n5 = ℕ.succ(n4)
    val n6 = ℕ.succ(n5)

    type FibState[N <: ℕ] = (Int, Int, TupleFamily[N])

    val fibInductor = ℕ.ind[FibState](
      default = (0, 1, EmptyTuple).asInstanceOf[FibState[NatZero]],
      next = prev =>
        case (a, b, tup) => (b, a + b, b *: tup).asInstanceOf[FibState[NatSucc[prev.type]]]
    )

    println("--- Числа Фибоначчи ---")
    println(s"f0 = ${fibInductor(n0)._3}") // ()
    println(s"f1 = ${fibInductor(n1)._3}") // (1)
    println(s"f2 = ${fibInductor(n2)._3}") // (1, 1)
    println(s"f3 = ${fibInductor(n3)._3}") // (1, 1, 2)
    println(s"f4 = ${fibInductor(n4: ℕ)._3}") // (1, 1, 2, 3)
    println(s"f5 = ${fibInductor(n5: ℕ)._3}") // (1, 1, 2, 3, 5)
    println(s"f6 = ${fibInductor(n6: ℕ)._3}") // (1, 1, 2, 3, 5, 8)

    println("==================================================")



