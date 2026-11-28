package numberTypes

import numberTypes.piTypes.ℿ


object wType:

  enum 𝕎[I, B[_ <: I]]:
    case Sup[J, Br[_ <: J], j <: J, Subtree[_ <: Br[j]] <: 𝕎[J, Br]](
      nodeType: j,
      subtrees: (b: Br[j]) => Subtree[b.type]
    ) extends 𝕎[J, Br]

  object 𝕎:

    def ind[I, B[_ <: I], R[_ <: 𝕎[I, B]]](
      step: (w: 𝕎[I, B]) => ℿ[𝕎[I, B], R] => R[w.type]
    ): ℿ[𝕎[I, B], R] = ???

  end 𝕎

  object test:

    println("==================================================")
    println("        ДЕРЕВЬЯ   T = 1 + A × T + B × T₁ × T₂     ")
    println("==================================================")


    type Bool = Boolean & Singleton

    enum TreeIndex[+A, +B]:
      case Leaf extends TreeIndex[Nothing, Nothing]
      case Node0(a: A)
      case Node1(b: B)
    export TreeIndex.*

    type Ind = TreeIndex[Int, Boolean]


    type TreeArity[A, B] = [I <: TreeIndex[A, B]] =>> I match
      case Leaf.type   => Nothing // нет поддеревьев
      case Node0[A, B] => Unit    // одно поддерево
      case Node1[A, B] => Bool    // два поддерева

    type Tree[A, B] = 𝕎[TreeIndex[A, B], TreeArity[A, B]]

    type IntBoolTree = Tree[Int, Boolean]
    type IntBoolArity = TreeArity[Int, Boolean]

    val emptyLeaf: 𝕎.Sup[Ind, IntBoolArity, Leaf.type, [_ <: IntBoolArity[Leaf.type]] =>> Nothing] = 𝕎.Sup[Ind, IntBoolArity, Leaf.type, [_ <: IntBoolArity[Leaf.type]] =>> Nothing](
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
    val tree3 = intNode(42, boolNode(false, emptyLeaf, emptyLeaf))
    val tree4 = intNode(42, boolNode(true, emptyLeaf, emptyLeaf))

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


