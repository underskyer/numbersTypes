package reversibleComputing

import constructiveTT.*

import scala.annotation.tailrec


object reversibleTypes:

  // https://share.google/aimode/ois5OKBq8Au1ipOmN

  // Почему Inv[B] = B?
  // В операционной семантике (R. James, A. Sabry, "Negative and Fractional Types")
  // тип \(1/B\) — это запомненное эталонное значение
  // (или адрес ячейки, в которую записали ожидаемое значение).
  // Когда мы «берём в кредит» переменную \(b : B\), система должна запомнить,
  // что именно она выдала в кредит, чтобы в конце проверить, что вернулось ровно то же самое.

  // 1. Дробный тип 1 / B (Inv[B]) решает задачу
  // безопасного управления ресурсами/памятью
  // в обратимых и квантовых схемах (Qiskit, Quipper, Silq).
  // В квантовых вычислениях нельзя просто «выкинуть» вспомогательный кубит (анциллу) —
  // если вы его не обнулите перед освобождением,
  // он останется запутанным с результатом и разрушит интерференцию.
  // Конструкция (1 / B) * B — это статический протокол:
  // «выделили чистый кубит -> поработали -> обязаны вернуть его в состояние |0⟩,
  // чтобы закрыть тип».

  // 2. Отрицательный тип -B (Neg[B]) решает задачу построения циклов
  // и обратной связи в языках без рекурсии и изменяемых переменных
  // (например, при компиляции функционального кода
  // в аппаратные логические схемы FPGA или обратимые вентили).

  // Частичный изоморфизм: либо обратимо переводит A в B, либо обрывается (None при неудачной проверке)
  case class Iso[A, B](forward: A => Option[B], backward: B => Option[A]):
    def inverse: Iso[B, A] = Iso(backward, forward)

    def >>>[C](that: Iso[B, C]): Iso[A, C] = Iso(
      a => forward(a).flatMap(that.forward),
      c => that.backward(c).flatMap(backward)
    )

  // ДРОБНЫЙ ТИП (1 / B): хранит эталонное значение B, с которым обязана сойтись переменная при закрытии блока.
  opaque type Inv[B] = B

  // Аксиома: 1 <-> (1 / B) * B
  // В прямую сторону: фиксируем конкретное значение v, выдаем "долговую расписку" Inv(v) и рабочее значение v.
  // В обратную сторону: проверяем, что пришедшее b совпадает с распиской debt. Если нет — вычисление обрывается (None).
  def withLocalVar[B](initialValue: B): Iso[Unit, (Inv[B], B)] = Iso(
    forward = _ => Some((initialValue, initialValue)),
    backward = {
      case (debt, b) => if debt == b then Some(()) else None
    }
  )

  // ОТРИЦАТЕЛЬНЫЙ ТИП (-B) В ЧИСТОМ CPS:
  // Значение типа -B — это продолжение (канал возврата), которое принимает B и прерывает текущий поток (Nothing).
  type Neg[B] = B => Nothing

  infix type -[A, B] = A + Neg[B]
  infix type /[A, B] = A × Inv[B]


  object neg:

    println("==================================================")
    println("            отрицательный тип                     ")
    println("==================================================")

    // Вот как отрицательный тип Neg[B] реализует цикл
    // через настоящий CPS (boundary / break в Scala 3 —
    // это и есть типизированные одноразовые продолжения):
    // Задача: Вычислить факториал N!, имея только один шаг цикла
    // Either[Int, (Int, Int)] <-> Either[Int, (Int, Int)]
    // (вход: либо начальное N, либо текущее состояние (счетчик, аккумулятор);
    // выход: либо готовый ответ, либо новое состояние).

    import scala.util.boundary, scala.util.boundary.break

    // Шаг вычисления: принимает вход (A или B) и два канала вывода (-C и -B)
    type Step[A, B, C] = (Either[A, B], Neg[C], Neg[B]) => Nothing

    def trace[A, B, C](step: Step[A, B, C]): A => C =
      @tailrec
      def loop(state: Either[A, B]): C =
        // На каждом рекурсивном шаге открываем boundary, который ловит прыжок в -C или -B
        val next: Either[C, B] = boundary[Either[C, B]] { label ?=>
          val outC: Neg[C] = (c: C) => break(Left(c)) // C => Nothing
          val outB: Neg[B] = (b: B) => break(Right(b)) // B => Nothing

          step(state, outC, outB)
        }
        next match
          case Left(c) => c // Попали в -C: рекурсия завершается, возвращаем результат
          case Right(b) => loop(Right(b)) // Попали в -B: хвостовой рекурсивный вызов с новым B

      (initA: A) => loop(Left(initA))

    // --- ПРИМЕР ИСПОЛЬЗОВАНИЯ ---
    val factorialStep: Step[Int, (Int, Int), Int] = (input, outC, outB) =>
      input match
        case Left(n) => outB((n, 1)) // Прыжок в -(Int, Int)
        case Right((0, acc)) => outC(acc) // Прыжок в -Int
        case Right((i, acc)) => outB((i - 1, acc * i)) // Прыжок в -(Int, Int)

    object test:

      val factorial: Int => Int = trace(factorialStep)

      println("factorial(5) = " + factorial(5)) // 120

  end neg

  object bennett:

    // Возьмём реальную задачу из обратимых вычислений:
    // у нас есть необратимая односторонняя функция hash(x),
    // и нам нужно построить из неё строго обратимый шифр Фейстеля:
    // (L,R) ↔ (R,L ⊕ hash(R))
    // Проблема: чтобы вычислить hash(R) обратимо (на квантовом или обратимом компьютере),
    // схема rawHash неизбежно порождает кучу промежуточных битов (мусор TempState),
    // которые зависят от R. Если этот мусор останется, шифр не расшифруется.
    // Вот как дробный тип Inv[TempState] (1 / TempState) гарантирует, что шифр строго обратится:

    type TempState = (Int, Int) // Промежуточные регистры внутри хеш-функции

    // 1. "Грязный" обратимый хеш: принимает (R, чистые_регистры) -> (R, результат_хеша, мусор)
    val rawHash: Iso[(Int, TempState), (Int, Int, TempState)] = Iso(
      forward = { case (r, (t1, t2)) =>
        val step1 = r * 31 + t1
        val step2 = (step1 ^ (r >>> 3)) + t2
        val digest = step2 & 0xFF
        Some((r, digest, (step1, step2))) // (step1, step2) — это мусор!
      },
      backward = { case (r, digest, (step1, step2)) =>
        // Развычисляем шаги назад:
        val t2 = step2 - (step1 ^ (r >>> 3))
        val t1 = step1 - r * 31
        if (step2 & 0xFF) == digest then Some((r, (t1, t2))) else None
      }
    )

    // 2. Сеть Фейстеля: (L, R) <-> (R, L ^ hash(R))
    // В сигнатуре НЕТ TempState. Вся грязная память скрыта внутри пары (1/TempState) * TempState.
    val feistelRound: Iso[(Int, Int), (Int, Int)] =
      // Вспомогательная обратимая функция вычисления чистого хеша: (R, out) <-> (R, out ^ hash(R))
      val cleanHashXor: Iso[(Int, Int), (Int, Int)] = Iso(
        forward = { case (r, l) =>
          for
            // Берем в кредит чистую память (0, 0) и получаем расписку debt : Inv[TempState]
            (debt, cleanMem)      <- withLocalVar((0, 0)).forward(())
            // Считаем хеш (появляется мусор dirtyMem)
            (r1, digest, dirtyMem) <- rawHash.forward((r, cleanMem))
            // Накладываем хеш на L обратимым XOR
            newL                   = l ^ digest
            // Развычисляем rawHash назад, чтобы превратить dirtyMem обратно в (0, 0)
            (r2, restoredMem)     <- rawHash.backward((r1, digest, dirtyMem))
            // Закрываем кредит: (1/TempState) * TempState -> 1.
            // Если restoredMem != (0, 0), вернется None и шифрование запретится!
            _                     <- withLocalVar((0, 0)).backward((debt, restoredMem))
          yield (r2, newL)
        },
        backward = { case (r, newL) =>
          // Обратный ход абсолютно идентичен (XOR сам себе обратен)
          for
            (debt, cleanMem)      <- withLocalVar((0, 0)).forward(())
            (r1, digest, dirtyMem) <- rawHash.forward((r, cleanMem))
            oldL                   = newL ^ digest
            (r2, restoredMem)     <- rawHash.backward((r1, digest, dirtyMem))
            _                     <- withLocalVar((0, 0)).backward((debt, restoredMem))
          yield (r2, oldL)
        }
      )

      // Финальная перестановка половин (L, R) <-> (R, newL)
      val swap: Iso[(Int, Int), (Int, Int)] = Iso(
        { case (r, newL) => Some((newL, r)) },
        { case (newL, r) => Some((r, newL)) }
      )

      // Композиция: (L, R) -> swap -> (R, L) -> cleanHashXor -> (R, L ^ hash(R))
      swap >>> cleanHashXor

    object test:
      println("==================================================")
      println("                 обратный тип                     ")
      println("==================================================")

      // --- ПРОВЕРКА ---
      // Шифруем пару чисел (42, 100):
      val encrypted = feistelRound.forward((42, 100))
      // Расшифровываем обратно:
      val decrypted = feistelRound.backward(encrypted.get) // Some((42, 100))

      println("encrypted = " + encrypted) // Some((100, 179))
      println("decrypted = " + decrypted) // Some((42, 100))


  end bennett