module

public import SquareSite.ExploreBits
public import SquareSite.ExitCriterion

/-! An unconditional lower bound from the 16-site domain found by the search in
`research/scripts/domain_search.py`. The exit polynomial is evaluated in the kernel by the
bitmask exploration of `SquareSite.ExploreBits` (7482 leaves instead of 2^16 masks). -/

public section

open scoped unitInterval

namespace SquareSite.Bits

def d16Order : List Site := [(0, 0), (-1, 0), (0, -1), (0, 1), (1, 0), (-1, -1), (-1, 1), (0, -2), (0, 2), (1, -1), (1, 1), (2, 0), (1, -2), (1, 2), (2, -1), (2, 1)]
def d16Ext : List Site := [(-2, -1), (-2, 0), (-2, 1), (-1, -2), (-1, 2), (0, -3), (0, 3), (1, -3), (1, 3), (2, -2), (2, 2), (3, -1), (3, 0), (3, 1)]
def d16Adj : List ℕ := [30, 97, 673, 1345, 3585, 6, 10, 4100, 8200, 20500, 40984, 49168, 640, 1280, 2560, 3072]
def d16Outs : List ℕ := [32, 2, 64, 160, 320, 128, 256, 4096, 8192, 20480, 40960, 16384, 2048, 32768]

theorem d16_tables : Tables d16Order d16Ext d16Adj d16Outs :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem d16_value : (733/2000 : ℚ) *
    bexplore d16Order.length d16Adj d16Outs (733/2000 : ℚ) d16Order.length 1 0 < 1 := by
  decide +kernel

private theorem cast_exitCost' (d : Finset Site) (q : ℚ) :
    ((exitCost d q : ℚ) : ℝ) = exitCost d (q : ℝ) := by
  simp [exitCost]

end SquareSite.Bits

namespace SquareSite

/-- Sixteen sites: two columns `x = 0, 1` of height five, plus `(-1,·)` and `(2,·)` for
`|y| ≤ 1`. -/
def sixteenSites : Finset Site := Bits.d16Order.toFinset

theorem sixteen_site_exit_bound :
    exitCost sixteenSites ((733/2000 : ℚ) : ℝ) < 1 := by
  rw [sixteenSites, ← Bits.cast_exitCost', Bits.exitCost_eq_bexplore Bits.d16_tables rfl]
  exact_mod_cast Bits.d16_value

/-- Unconditional: `0.3665 ≤ p_c`, and `θ(0.3665) = 0`. -/
theorem sixteen_site_threshold_bound :
    ∃ p : unitInterval, (p : ℝ) = 733/2000 ∧ theta p = 0 ∧ p ≤ criticalProbability := by
  let p : unitInterval := ⟨733/2000, by norm_num, by norm_num⟩
  have h0 : ((0,0) : Site) ∈ sixteenSites := by decide +kernel
  have hc : exitCost sixteenSites (p : ℝ) < 1 := by
    have := sixteen_site_exit_bound
    push_cast at this ⊢
    exact this
  exact ⟨p, rfl, finite_exit_criterion _ h0 p hc⟩

end SquareSite
