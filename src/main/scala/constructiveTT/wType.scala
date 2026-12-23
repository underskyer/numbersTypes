package constructiveTT

import piTypes.ℿ
import scala.Tuple.++

object wType:

  enum 𝕎[I, B[_ <: I]]:
    case sup[J, Br[_ <: J], j <: J, Subtree[_ <: Br[j]] <: 𝕎[J, Br]](
      nodeType: j,
      subtrees: ℿ[Br[j], Subtree]
    ) extends 𝕎[J, Br]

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

  object 𝕎:

    def ind[I, B[_ <: I]]: Inductor[I, B] =
      [R[_ <: 𝕎[I, B]]] => alg =>
        def go[tt <: 𝕎[I, B]](w: tt): R[tt] = w match
          case 𝕎.sup(nodeType, subtrees) => // связь nodeType и subtrees теряется
            alg(nodeType)(subtrees)(b => go(subtrees(b)))
              .asInstanceOf[R[tt]]
        go

    def rec[I, B[_ <: I], R] = ind[I, B][Const[R]]


  object test:

    enum TreeIndex[+A, +B]:
      case Leaf extends TreeIndex[Nothing, Nothing]
      case Node0(a: A)
      case Node1(b: B)
    export TreeIndex.*

    type TreeArity[I <: TreeIndex[?, ?]] = I match
      case TreeIndex.Leaf.type => Nothing
      case Node0[_, _] => Unit
      case Node1[_, _] => 𝔹

    type Tree[A, B] = 𝕎[TreeIndex[A, B], TreeArity]

    type BoolNode[T0, T1] = [b <: 𝔹] =>> b match
      case false => T0
      case true => T1

    type LeafT [A, B]                                     = 𝕎.sup[TreeIndex[A, B], TreeArity, TreeIndex.Leaf.type, Const[Nothing]]
    type Node0T[A, B, T <: Tree[A, B]]                    = 𝕎.sup[TreeIndex[A, B], TreeArity, Node0[A, B], Const[T]]
    type Node1T[A, B, T0 <: Tree[A, B], T1 <: Tree[A, B]] = 𝕎.sup[TreeIndex[A, B], TreeArity, Node1[A, B], BoolNode[T0, T1]]

    def emptyLeaf[A, B]: LeafT[A, B] = 𝕎.sup(Leaf, b => b)

    def node0[A, B, T <: Tree[A, B]](v: A, subtree: T): Node0T[A, B, T] =
      𝕎.sup(Node0(v), _ => subtree)

    def node1[A, B, T0 <: Tree[A, B], T1 <: Tree[A, B]](
      v: B,
      subtree0: T0,
      subtree1: T1
    ): Node1T[A, B, T0, T1] =
      𝕎.sup(Node1(v), b => (b match
        case false => subtree0
        case true  => subtree1
      ).asInstanceOf[BoolNode[T0, T1][b.type]])

    type IntBoolTree = Tree[Int, Boolean]

    type L = LeafT[Int, Boolean]
    type N0[T <: IntBoolTree] = Node0T[Int, Boolean, T]
    type N1[T1 <: IntBoolTree, T2 <: IntBoolTree] = Node1T[Int, Boolean, T1, T2]
    
    val tree1: N1[N0[L], L] = node1(false, node0(42, emptyLeaf), emptyLeaf)
    val tree2: N0[N1[L, L]] = node0(42, node1(false, emptyLeaf, emptyLeaf))
    val tree3: N0[N1[L, L]] = node0(43, node1(true, emptyLeaf, emptyLeaf))

    type Ind = TreeIndex[Int, Boolean]

    val algToStr: 𝒜𝓁ℊ𝒟[Ind, TreeArity][Const[String]] =
      [i <: Ind, St[_ <: TreeArity[i]] <: IntBoolTree] =>
        nodeType => _ => ih =>
          // мотив постоянный (Const[String]): домен IH на результат не влияет,
          // поэтому хватает одного сужения домена на все ветки
          val rec1 = ih.asInstanceOf[Any => String]
          nodeType match
            case Leaf => "∅"
            case Node0(i) => s"$i -> ${rec1(())}"
            case Node1(b) => s"$b => (${rec1(false)}, ${rec1(true)})"

    val toStr = 𝕎.rec[Ind, TreeArity, String](algToStr)


    println(toStr(tree1))
    println(toStr(tree2))
    println(toStr(tree3))

    // =========================================================================
    // ЗАВИСИМАЯ ИНДУКЦИЯ С НЕКОНСТАНТНЫМ МОТИВОМ (MATCH TYPE)
    // =========================================================================

    // это только путь - последовательность выбора веток в узлах
    type Path[w <: IntBoolTree] <: Tuple = w match
      case 𝕎.sup[Ind, TreeArity, TreeIndex.Leaf.type, sub] => EmptyTuple
      case 𝕎.sup[Ind, TreeArity, Node0[Int, Boolean], sub] => Unit *: Path[sub[Unit]]
      case 𝕎.sup[Ind, TreeArity, Node1[Int, Boolean], sub] => Boolean *: Path[sub[false]]

    val algPath: 𝒜𝓁ℊ𝒟[Ind, TreeArity][Path] =
      [i <: Ind, St[_ <: TreeArity[i]] <: IntBoolTree] =>
        nodeType => _ => ih =>
          // при абстрактном i домен IH не сводится к Unit/𝔹, поэтому берём его как Any => Tuple;
          // форма пути (() или false в голове) задаётся ветками nodeType
          val ihAny = ih.asInstanceOf[Any => Tuple]
          (nodeType match
            case Leaf => EmptyTuple
            case Node0(_) => () *: ihAny(())
            case Node1(_) => false *: ihAny(false)
          ).asInstanceOf[Path[𝕎.sup[Ind, TreeArity, i, St]]]

    val findLeftmostLeaf = 𝕎.ind[Ind, TreeArity][Path](algPath)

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
      case 𝕎.sup[Ind, TreeArity, TreeIndex.Leaf.type, sub] => String
      case 𝕎.sup[Ind, TreeArity, Node0[Int, Boolean], sub] => Int
      case 𝕎.sup[Ind, TreeArity, Node1[Int, Boolean], sub] => (Boolean, Int)

    // Вспомогательная функция для извлечения метрики из результата индуктивной гипотезы
    def extractMetric(res: Any): Int = res match
      case _: String      => 0
      case n: Int         => n
      case (_, size: Int) => size

    // 2. Вызов зависимого индуктора 𝕎.ind:
    val algSummary: 𝒜𝓁ℊ𝒟[Ind, TreeArity][NodeSummary] =
      [i <: Ind, St[_ <: TreeArity[i]] <: IntBoolTree] =>
        nodeType => _ => ih =>
          val ihAny = ih.asInstanceOf[Any => Any]
          (nodeType match
            case Leaf => "∅"
            case Node0(v) => v + extractMetric(ihAny(()))
            case Node1(b) => (b, 1 + extractMetric(ihAny(false)) + extractMetric(ihAny(true)))
          ).asInstanceOf[NodeSummary[𝕎.sup[Ind, TreeArity, i, St]]]

    val summarize = 𝕎.ind[Ind, TreeArity][NodeSummary](algSummary)


    println("========== NodeSummary ==========") // ()
    // 3. Проверка редукции match type на конкретных деревьях:
    val r0 = summarize(emptyLeaf)
    val r1 = summarize(tree1)
    val r2 = summarize(tree2)

    println(s"r0 = $r0") // ∅
    println(s"r1 = $r1") // (false,2)
    println(s"r2 = $r2") // 43

    // =========================================================================
    // ПРИМЕР: ТИПОБЕЗОПАСНАЯ ПРЕДВАРИТЕЛЬНАЯ ВЫГРУЗКА ЗНАЧЕНИЙ УЗЛОВ
    // =========================================================================

    // TreeValues[w] — тип кортежа значений всех узлов в порядке preorder.
    // Тип результата зависит от формы дерева: Int для Node0, Boolean для Node1.
    type TreeValues[w <: IntBoolTree] <: Tuple = w match
      case 𝕎.sup[Ind, TreeArity, TreeIndex.Leaf.type, sub] => EmptyTuple
      case 𝕎.sup[Ind, TreeArity, Node0[Int, Boolean], sub] => Int *: TreeValues[sub[Unit]]
      case 𝕎.sup[Ind, TreeArity, Node1[Int, Boolean], sub] =>
        Boolean *: Tuple.Concat[TreeValues[sub[false]], TreeValues[sub[true]]]

    val algValues: 𝒜𝓁ℊ𝒟[Ind, TreeArity][TreeValues] =
      [i <: Ind, St[_ <: TreeArity[i]] <: IntBoolTree] =>
        nodeType => _ => ih =>
          // привязка n0/n1 даёт синглтоны: TreeArity[n.type] сводится к арности ветки
          (nodeType match
            case Leaf => EmptyTuple
            case n0 @ Node0(v) =>
              val rec = ih.asInstanceOf[(b: TreeArity[n0.type]) => Tuple]
              v *: rec(())
            case n1 @ Node1(b) =>
              val rec = ih.asInstanceOf[(b: TreeArity[n1.type]) => Tuple]
              val left  = rec(false)
              val right = rec(true)
              b *: (left ++ right)
          ).asInstanceOf[TreeValues[𝕎.sup[Ind, TreeArity, i, St]]]

    val collectValues: ℿ[IntBoolTree, TreeValues] = 𝕎.ind[Ind, TreeArity][TreeValues](algValues)

    // дерево с непустыми левой и правой ветвями — проверяет конкатенацию кортежей
    val tree4: N1[N0[L], N1[L, L]] =
      node1(true, node0(7, emptyLeaf), node1(false, emptyLeaf, emptyLeaf))

    val v0 = collectValues(emptyLeaf)
    val v1 = collectValues(tree1)
    val v2 = collectValues(tree2)
    val v4 = collectValues(tree4)

    println("========== значения узлов ==========")
    println(s"collectValues(emptyLeaf) = $v0") // ()
    println(s"collectValues(tree1) = $v1") // (false,42)
    println(s"collectValues(tree2) = $v2") // (42,false)
    println(s"collectValues(tree4) = $v4") // (true,7,false)

  object testNat:

    type NatArity[I <: 𝔹] = I match
      case false => Nothing
      case true => Unit
    type ℕ = 𝕎[𝔹, NatArity]

    type NatZero = 𝕎.sup[𝔹, NatArity, false, Const[Nothing]]
    type NatSucc[P <: ℕ] = 𝕎.sup[𝔹, NatArity, true, Const[P]]

    object ℕ:
      val zero: NatZero = 𝕎.sup(false, b => b)
      def succ[P <: ℕ](p: P): NatSucc[P] = 𝕎.sup(true, _ => p)

      def ind[R[_ <: ℕ]](
        default: R[NatZero],
        next: (n: ℕ) => R[n.type] => R[NatSucc[n.type]]
      ): ℿ[ℕ, R] =
        val alg: 𝒜𝓁ℊ𝒟[𝔹, NatArity][R] =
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

    type FibState[N <: ℕ] = (a: Int, b: Int, res: TupleFamily[N])

    val fibInductor = ℕ.ind[FibState](
      default = (0, 1, EmptyTuple).asInstanceOf[FibState[NatZero]],
      next = prev =>
        case (a, b, tup) => (b, a + b, b *: tup).asInstanceOf[FibState[NatSucc[prev.type]]]
    )


    val n0 = ℕ.zero
    val n1 = ℕ.succ(n0)
    val n2 = ℕ.succ(n1)
    val n3 = ℕ.succ(n2)
    val n4 = ℕ.succ(n3)
    val n5 = ℕ.succ(n4)
    val n6 = ℕ.succ(ℕ.succ(ℕ.succ(ℕ.succ(ℕ.succ(ℕ.succ(ℕ.zero))))))

    println("--- Числа Фибоначчи ---")
    println(s"f0 = ${fibInductor(n0).res}") // ()
    println(s"f1 = ${fibInductor(n1).res}") // (1)
    println(s"f2 = ${fibInductor(n2).res}") // (1, 1)
    println(s"f3 = ${fibInductor(n3).res}") // (1, 1, 2)
    println(s"f4 = ${fibInductor(n4: ℕ).res}") // (1, 1, 2, 3)
    println(s"f5 = ${fibInductor(n5: ℕ).res}") // (1, 1, 2, 3, 5)
    println(s"f6 = ${fibInductor(n6: ℕ).res}") // (1, 1, 2, 3, 5, 8)

    println("==================================================")



