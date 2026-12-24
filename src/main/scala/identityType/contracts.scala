package identityType

object contracts:

  def sqrt(x: Double): Double = {
    require(x >= 0, "x must be non-negative")
    math.sqrt(x)
  } ensuring (r => math.abs(r * r - x) <= 1e-9)


