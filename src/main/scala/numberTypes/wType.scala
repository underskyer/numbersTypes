package numberTypes

import numberTypes.piTypes.ℿ

object wType:

  sealed trait 𝕎[I, B[_ <: I]]:
    type Node <: I
    type Children[_ <: B[Node]] <: 𝕎[I, B]

    def eliminate[R[_ <: 𝕎[I, B]]](
      f: [j <: I, Subtree[_ <: B[j]] <: 𝕎[I, B]] => (
        nodeType: j,
        subtrees: (b: B[j]) => Subtree[b.type]
      ) => R[𝕎.Sup[I, B, j, Subtree]]
    ): R[this.type]

  object 𝕎:
    final case class Sup[J, Br[_ <: J], j <: J, Subtree[_ <: Br[j]] <: 𝕎[J, Br]](
      nodeType: j,
      subtrees: (b: Br[j]) => Subtree[b.type]
    ) extends 𝕎[J, Br]:
      type Node = j
      type Children[b <: Br[j]] = Subtree[b]

      override def eliminate[R[_ <: 𝕎[J, Br]]](
        f: [k <: J, Sub[_ <: Br[k]] <: 𝕎[J, Br]] => (
          nodeType: k,
          subtrees: (b: Br[k]) => Sub[b.type]
        ) => R[Sup[J, Br, k, Sub]]
      ): R[this.type] =
        f[j, Subtree](nodeType, subtrees).asInstanceOf[R[this.type]]

    def ind[I, B[_ <: I], R[_ <: 𝕎[I, B]]](
      alg: [j <: I, Subtree[_ <: B[j]] <: 𝕎[I, B]] => (
        nodeType: j,
        subtrees: (b: B[j]) => Subtree[b.type],
        ih: (b: B[j]) => R[Subtree[b.type]]
      ) => R[Sup[I, B, j, Subtree]]
    ): ℿ[𝕎[I, B], R] = (w: 𝕎[I, B]) =>
      w.eliminate[R](
        [j <: I, Subtree[_ <: B[j]] <: 𝕎[I, B]] => (
          nodeType: j,
          subtrees: (b: B[j]) => Subtree[b.type]
        ) =>
          val ih: (b: B[j]) => R[Subtree[b.type]] = (b: B[j]) =>
            val child: Subtree[b.type] = subtrees(b)
            ind[I, B, R](alg)(child).asInstanceOf[R[Subtree[b.type]]]

          alg[j, Subtree](nodeType, subtrees, ih)
      )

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
      case Leaf.type   => Nothing
      case Node0[A, B] => Unit
      case Node1[A, B] => Bool

    type Tree[A, B] = 𝕎[TreeIndex[A, B], TreeArity[A, B]]

    type IntBoolTree = Tree[Int, Boolean]
    type IntBoolArity = TreeArity[Int, Boolean]

    val emptyLeaf: 𝕎.Sup[Ind, IntBoolArity, Leaf.type, [_ <: IntBoolArity[Leaf.type]] =>> Nothing] =
      𝕎.Sup[Ind, IntBoolArity, Leaf.type, [_ <: IntBoolArity[Leaf.type]] =>> Nothing](
        Leaf, (n: Nothing) => n
      )

    def intNode[T <: IntBoolTree](v: Int, subtree: T) = 𝕎.Sup[Ind, IntBoolArity,
      Node0[Int, Boolean],
      [_ <: IntBoolArity[Node0[Int, Boolean]]] =>> T
    ](Node0(v), _ => subtree)

    type BoolNode[T0 <: IntBoolTree, T1 <: IntBoolTree] = [b <: Bool] =>> b match
      case false => T0
      case true  => T1

    def boolNode[T0 <: IntBoolTree, T1 <: IntBoolTree](v: Boolean, subtree0: T0, subtree1: T1) = 𝕎.Sup[Ind, IntBoolArity,
      Node1[Nothing, Boolean],
      [b <: Bool] =>> BoolNode[T0, T1][b]
    ](
      Node1(v),
      (b: Bool) => (b match
        case false => subtree0
        case true  => subtree1
        ).asInstanceOf[BoolNode[T0, T1][b.type]]
    )

    val tree1 = boolNode(false, intNode(42, emptyLeaf), emptyLeaf)
    val tree2 = intNode(42, boolNode(false, emptyLeaf, emptyLeaf))
    val tree3 = intNode(43, boolNode(true, emptyLeaf, emptyLeaf))

    def toString(w: IntBoolTree): String = w match
      case 𝕎.Sup(Node0(i), s) =>
        val f = s.asInstanceOf[Unit => IntBoolTree]
        s"$i -> ${toString(f(()))}"
      case 𝕎.Sup(Node1(b), s) =>
        val f = s.asInstanceOf[Bool => IntBoolTree]
        s"$b => (${toString(f(false))}, ${toString(f(true))})"
      case 𝕎.Sup(TreeIndex.Leaf, _) =>
        "∅"

    println(toString(tree1))
    println(toString(tree2))
    println(toString(tree3))

    // =========================================================================
    // ЗАВИСИМАЯ ИНДУКЦИЯ С НЕКОНСТАНТНЫМ МОТИВОМ (MATCH TYPE)
    // =========================================================================

    // это только путь - последовательность выбора веток в узлах
    type Path[w <: IntBoolTree] <: Tuple = w match
      case 𝕎.Sup[Ind, IntBoolArity, Leaf.type, sub] => EmptyTuple
      case 𝕎.Sup[Ind, IntBoolArity, Node1[Nothing, Boolean], sub] => Boolean *: Path[sub[false]]
      case 𝕎.Sup[Ind, IntBoolArity, Node0[Int, Boolean], sub] => Unit *: Path[sub[Unit]]


    val findLeftmostLeaf: ℿ[IntBoolTree, Path] =
      𝕎.ind[Ind, IntBoolArity, Path](
        [j <: Ind, Subtree[_ <: IntBoolArity[j]] <: 𝕎[Ind, IntBoolArity]] => (
          nodeType,
          subtrees,
          ih
        ) =>
          (nodeType match
            case Leaf =>
              EmptyTuple

            case Node0(_) =>
              type S[_ <: Unit] <: 𝕎[Ind, IntBoolArity]
              val ih0 = ih.asInstanceOf[Unit => Path[S[Unit]]]
              () *: ih0(())

            case Node1(_) =>
              type S[_ <: Bool] <: 𝕎[Ind, IntBoolArity]
              val ihBool = ih.asInstanceOf[(b: Bool) => Path[S[b.type]]]
              false *: ihBool(false)
            ).asInstanceOf[Path[𝕎.Sup[Ind, IntBoolArity, j, Subtree]]]
      )

    // Типы выводятся АВТОМАТИЧЕСКИ без ручных аннотаций и без предупреждений:
    val p0 = findLeftmostLeaf(emptyLeaf)
    val p1 = findLeftmostLeaf(tree1)
    val p2 = findLeftmostLeaf(tree2)

    // Статические доказательства того, что компилятор вывел именно эти типы:
//    summon[p0.type <:< EmptyTuple]
//    summon[p1.type <:< (Boolean, Unit)]
//    summon[p2.type <:< (Unit, Boolean)]

    println(s"p0 = $p0") // ()
    println(s"p1 = $p1") // (false,())
    println(s"p2 = $p2") // ((),false)


    // 1. НЕКОНСТАНТНЫЙ МОТИВ (match type):
    // Тип результата зависит от того, какой узел находится в корне дерева w!
    type NodeSummary[w <: IntBoolTree] = w match
      case 𝕎.Sup[Ind, IntBoolArity, Leaf.type, sub] => String
      case 𝕎.Sup[Ind, IntBoolArity, Node0[Int, Boolean], sub] => Int
      case 𝕎.Sup[Ind, IntBoolArity, Node1[Nothing, Boolean], sub] => (Boolean, Int)

    // Вспомогательная функция для извлечения метрики из результата индуктивной гипотезы
    def extractMetric(res: Any): Int = res match
      case _: String      => 0
      case n: Int         => n
      case (_, size: Int) => size

    // 2. Вызов зависимого индуктора 𝕎.ind:
    val summarize: ℿ[IntBoolTree, NodeSummary] =
      𝕎.ind[Ind, IntBoolArity, NodeSummary](
        [j <: Ind, Subtree[_ <: IntBoolArity[j]] <: 𝕎[Ind, IntBoolArity]] => (
          nodeType,
          subtrees,
          ih
        ) =>
          (nodeType match
            case Leaf =>
              "∅"

            case Node0(v) =>
              val ih0 = ih.asInstanceOf[Unit => Any]
              v + extractMetric(ih0(()))

            case Node1(b) =>
              val ihBool = ih.asInstanceOf[Bool => Any]
              val total = 1 + extractMetric(ihBool(false)) + extractMetric(ihBool(true))
              (b, total)
            ).asInstanceOf[NodeSummary[𝕎.Sup[Ind, IntBoolArity, j, Subtree]]]
      )

    // 3. Проверка редукции match type на конкретных деревьях:
    val r0 = summarize(emptyLeaf)
    val r1 = summarize(tree1)
    val r2 = summarize(tree2)

    println(s"r0 = $r0") // ∅
    println(s"r1 = $r1") // (false,2)
    println(s"r2 = $r2") // 43



