package constructiveTT

import constructiveTT.inductor.{InductionHypothesis, Inductor, 𝒜𝓁ℊ𝒟}
import piTypes.ℿ

object wType:

  sealed trait 𝕎[I, B[_ <: I]]:
    type Node <: I
    type Child[_ <: B[Node]] <: 𝕎[I, B]
    def nodeType: Node
    def subtrees: [Branch <: B[Node]] => (b: Branch) => Child[Branch]

//    def eliminate[R[_ <: 𝕎[I, B]]](
//      f: [j <: I, Subtree[_ <: B[j]] <: 𝕎[I, B]] => (
//        nodeType: j,
//        subtrees: (b: B[j]) => Subtree[b.type]
//      ) => R[𝕎.sup[I, B, j, Subtree]]
//    ): R[this.type]

  object 𝕎:
    final case class sup[J, Br[_ <: J], j <: J, Subtree[_ <: Br[j]] <: 𝕎[J, Br]](
      nodeType: j,
      subtrees: [Branch <: Br[j]] => (b: Branch) => Subtree[Branch]
    ) extends 𝕎[J, Br]:
      type Node = j
      type Child[t <: Br[Node]] = Subtree[t]

//      override def eliminate[R[_ <: 𝕎[J, Br]]](
//        f: [k <: J, Sub[_ <: Br[k]] <: 𝕎[J, Br]] => (
//          nodeType: k,
//          subtrees: (b: Br[k]) => Sub[b.type]
//        ) => R[sup[J, Br, k, Sub]]
//      ): R[this.type] =
//        f[j, Subtree](nodeType, subtrees).asInstanceOf[R[this.type]]

//    def ind[I, B[_ <: I], R[_ <: 𝕎[I, B]]](
//      alg: [j <: I, Subtree[_ <: B[j]] <: 𝕎[I, B]] => (
//        nodeType: j,
//        subtrees: (b: B[j]) => Subtree[b.type],
//        ih: (b: B[j]) => R[Subtree[b.type]]
//      ) => R[sup[I, B, j, Subtree]]
//    ): ℿ[𝕎[I, B], R] = (w: 𝕎[I, B]) =>
//      w.eliminate[R](
//        [j <: I, Subtree[_ <: B[j]] <: 𝕎[I, B]] => (
//          nodeType: j,
//          subtrees: (b: B[j]) => Subtree[b.type]
//        ) =>
//          val ih: (b: B[j]) => R[Subtree[b.type]] = (b: B[j]) =>
//            val child: Subtree[b.type] = subtrees(b)
//            ind[I, B, R](alg)(child).asInstanceOf[R[Subtree[b.type]]]
//
//          alg[j, Subtree](nodeType, subtrees, ih)
//      )

    def rec[I, B[_ <: I], R] = ind1[I, B, Const[R]]

    def mkInductor1[I, B[_ <: I]]: Inductor[I, B, 𝕎[I, B]] =
      [R[_ <: 𝕎[I, B]]] => (alg: 𝒜𝓁ℊ𝒟[I, B, 𝕎[I, B]][R]) =>
        [tt <: 𝕎[I, B]] => (w: tt) =>
          val ih = [b <: B[w.Node]] => (x: b) =>
            mkInductor1[I, B][R](alg)[w.Child[b]](w.subtrees[b](x))
          alg[w.Node, w.Child, tt](w.nodeType)(w.subtrees)(ih)

    def ind1[I, B[_ <: I], R[_ <: 𝕎[I, B]]](
      alg: [j <: I, Subtree[_ <: B[j]] <: 𝕎[I, B]] => (
        nodeType: j,
        subtrees: (b: B[j]) => Subtree[b.type],
        ih: (b: B[j]) => R[Subtree[b.type]]
      ) => R[sup[I, B, j, Subtree]]
    ): ℿ[𝕎[I, B], R] =
      val alg1: 𝒜𝓁ℊ𝒟[I, B, 𝕎[I, B]][R] =
        [i <: I, Subtree[_ <: B[i]] <: 𝕎[I, B], t <: 𝕎[I, B]] =>
          nodeType => subtrees => ih =>
            val plainSubtrees = (b: B[i]) => subtrees[b.type](b)
            val plainIh = (b: B[i]) => ih[b.type](b)
            alg[i, Subtree](nodeType, plainSubtrees, plainIh).asInstanceOf[R[t]]
      (w: 𝕎[I, B]) => mkInductor1[I, B][R](alg1)[w.type](w)

  end 𝕎

  object test:

    type Bool = Boolean & Singleton

    enum TreeIndex[+A, +B]:
      case Leaf extends TreeIndex[Nothing, Nothing]
      case Node0(a: A)
      case Node1(b: B)
    export TreeIndex.*

    type Ind = TreeIndex[Int, Boolean]

    type TreeArity[A, B] = [I <: TreeIndex[A, B]] =>> I match
      case TreeIndex.Leaf.type => Nothing
      case Node0[A, B] => Unit
      case Node1[A, B] => Bool

    type Tree[A, B] = 𝕎[TreeIndex[A, B], TreeArity[A, B]]

    type IntBoolTree = Tree[Int, Boolean]
    type IntBoolArity = TreeArity[Int, Boolean]

    val emptyLeaf: 𝕎.sup[Ind, IntBoolArity, TreeIndex.Leaf.type, [_ <: IntBoolArity[TreeIndex.Leaf.type]] =>> Nothing] =
      𝕎.sup[Ind, IntBoolArity, TreeIndex.Leaf.type, [_ <: IntBoolArity[TreeIndex.Leaf.type]] =>> Nothing](
        Leaf, [Branch <: Nothing] => (b: Branch) => b
      )

    def intNode[T <: IntBoolTree](v: Int, subtree: T) = 𝕎.sup[Ind, IntBoolArity,
      Node0[Int, Boolean],
      [_ <: IntBoolArity[Node0[Int, Boolean]]] =>> T
    ](Node0(v), [Branch <: IntBoolArity[Node0[Int, Boolean]]] => (_: Branch) => subtree)

    type BoolNode[T0 <: IntBoolTree, T1 <: IntBoolTree] = [b <: Bool] =>> b match
      case false => T0
      case true  => T1

    def boolNode[T0 <: IntBoolTree, T1 <: IntBoolTree](v: Boolean, subtree0: T0, subtree1: T1) = 𝕎.sup[Ind, IntBoolArity,
      Node1[Nothing, Boolean],
      [b <: Bool] =>> BoolNode[T0, T1][b]
    ](
      Node1(v),
      [Branch <: IntBoolArity[Node1[Nothing, Boolean]]] => (b: Branch) => (b match
        case false => subtree0
        case true  => subtree1
        ).asInstanceOf[BoolNode[T0, T1][Branch]]
    )

    val tree1 = boolNode(false, intNode(42, emptyLeaf), emptyLeaf)
    val tree2 = intNode(42, boolNode(false, emptyLeaf, emptyLeaf))
    val tree3 = intNode(43, boolNode(true, emptyLeaf, emptyLeaf))

    val toStr =
      𝕎.rec[Ind, IntBoolArity, String]:
        [j <: Ind, Subtree[_ <: IntBoolArity[j]] <: 𝕎[Ind, IntBoolArity]] =>
          (nodeType, _, ih) =>
            // мотив постоянный (Const[String]): домен IH на результат не влияет,
            // поэтому хватает одного сужения домена на все ветки
            val rec1 = ih.asInstanceOf[Any => String]
            nodeType match
              case Leaf => "∅"
              case Node0(i) => s"$i -> ${rec1(())}"
              case Node1(b) => s"$b => (${rec1(false)}, ${rec1(true)})"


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
    type PathAlg = 𝒜𝓁ℊ𝒟[Ind, IntBoolArity, IntBoolTree][Path]

    val algPath: PathAlg =
      [i <: Ind, Subtree[_ <: IntBoolArity[i]] <: IntBoolTree, t <: IntBoolTree] =>
        nodeType => _ => (ih: InductionHypothesis[Ind, IntBoolArity, IntBoolTree][i, Subtree][Path]) => (nodeType match
          case Leaf => EmptyTuple

          case Node0(_) =>
            type S[_ <: Unit] <: IntBoolTree
            val ih0 = ih.asInstanceOf[Unit => Path[S[Unit]]]
            () *: ih0(())

          case Node1(_) =>
            type S[_ <: Bool] <: IntBoolTree
            val ihBool = ih.asInstanceOf[(b: Bool) => Path[S[b.type]]]
            false *: ihBool(false)
        ).asInstanceOf[Path[t]]

    val findLeftmostLeaf = 𝕎.mkInductor1[Ind, IntBoolArity][Path](algPath)

    // Типы выводятся АВТОМАТИЧЕСКИ без ручных аннотаций и без предупреждений:
    val p0 = findLeftmostLeaf[emptyLeaf.type](emptyLeaf)
    val p1 = findLeftmostLeaf[tree1.type](tree1)
    val p2 = findLeftmostLeaf[tree2.type](tree2)

    // Статические доказательства того, что компилятор вывел именно эти типы:
//    summon[p0.type <:< EmptyTuple]
//    summon[p1.type <:< (Boolean, Unit)]
//    summon[p2.type <:< (Unit, Boolean)]

    println(s"========== пути ==========") // ()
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
    type SummaryAlg = 𝒜𝓁ℊ𝒟[Ind, IntBoolArity, IntBoolTree][NodeSummary]

    val algSummary: SummaryAlg =
      [i <: Ind, Subtree[_ <: IntBoolArity[i]] <: IntBoolTree, t <: IntBoolTree] =>
        nodeType => _ => ih => (nodeType match
          case Leaf => "∅"
          case Node0(v) => v + extractMetric(ih.asInstanceOf[Unit => Any](()))
          case Node1(b) =>
            val ihBool = ih.asInstanceOf[Bool => Any]
            (b, 1 + extractMetric(ihBool(false)) + extractMetric(ihBool(true)))
        ).asInstanceOf[NodeSummary[t]]

    val summarize = 𝕎.mkInductor1[Ind, IntBoolArity][NodeSummary](algSummary)


    println(s"========== пути ==========") // ()
    // 3. Проверка редукции match type на конкретных деревьях:
    val r0 = summarize[emptyLeaf.type](emptyLeaf)
    val r1 = summarize[tree1.type](tree1)
    val r2 = summarize[tree2.type](tree2)

    println(s"r0 = $r0") // ∅
    println(s"r1 = $r1") // (false,2)
    println(s"r2 = $r2") // 43

  end test



  object testNat:

    type NatArity[I <: 𝔹] = I match
      case false => Nothing
      case true => Unit
    type ℕ = 𝕎[𝔹, NatArity]

    type NatZero = 𝕎.sup[𝔹, NatArity, false, Const[Nothing]]
//    opaque type NatZero <: 𝕎.sup[𝔹, NatArity, false, Const[Nothing]] =
//      𝕎.sup[𝔹, NatArity, false, Const[Nothing]]
    type NatSucc[P <: ℕ] = 𝕎.sup[𝔹, NatArity, true, Const[P]]

    type NatPrev[N <: ℕ] <: ℕ = N match
      //case 𝕎.sup[𝔹, NatArity, false, _] => Nothing
      //case 𝕎.sup[𝔹, NatArity, true, p] => p[NatArity[true]] & ℕ
      case 𝕎.sup[_, _, _, p] => p[Unit] & ℕ

    object ℕ:
      val zero: NatZero = 𝕎.sup(false, [Branch <: Nothing] => (b: Branch) => b)
      def succ[P <: ℕ](p: P): NatSucc[P] = 𝕎.sup(true, [Branch <: NatArity[true]] => (_: Branch) => p)

      def ind[R[_ <: ℕ]](
        default: R[NatZero],
        next: (n: ℕ) => R[n.type] => R[NatSucc[n.type]]
      ): ℿ[ℕ, R] =
        val alg: 𝒜𝓁ℊ𝒟[𝔹, NatArity, ℕ][R] =
          [i <: 𝔹, Subtree[_ <: NatArity[i]] <: ℕ, t <: ℕ] =>
            nodeType => subtrees => ih => (nodeType match
              case false => default
              case true =>
                val prev = subtrees.asInstanceOf[Unit => ℕ](())
                val prevIh  = ih.asInstanceOf[Unit => R[prev.type]](())
                next(prev)(prevIh)
            ).asInstanceOf[R[t]]
        val induct = 𝕎.mkInductor1[𝔹, NatArity][R](alg)
        (n: ℕ) => induct[n.type](n)

    type TupleFamily[I <: ℕ] <: Tuple = I match
      case 𝕎.sup[𝔹, NatArity, false, _] => EmptyTuple
      case 𝕎.sup[𝔹, NatArity, true, p] => Int *: TupleFamily[p[NatArity[true]]]

    val n0 = ℕ.zero
    val n1 = ℕ.succ(n0)
    val n2: NatSucc[NatSucc[NatZero]] = ℕ.succ(n1)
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



