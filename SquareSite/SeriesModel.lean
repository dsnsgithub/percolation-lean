module

public import SquareSite.Model

@[expose] public section

namespace SquareSite

/-- Running maximum of corrected diagonal factorial sums. All operations are rational. -/
def factorialLowerBound : ℕ → ℚ
  | 0 => 0
  | n + 1 =>
    let m := moment (n+1) (n+1)
    max (factorialLowerBound n) (m - (1-m) / (n+1 : ℚ))

end SquareSite
