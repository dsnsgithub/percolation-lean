import SquareSite.V4.Panels
import SquareSite.V4.Territory
import SquareSite.V4.Data.EdgeReceipts
import SquareSite.V4.Data.WindowReceipts

/-! All statements concern the independent nearest-neighbour site model
in the pinned Statements.lean. The two parameter paths are joined here
to the geometric and numerical proofs. -/
open SquareSite
namespace V4
noncomputable section

theorem verified : Data.Approved :=
  ⟨Data.tiled,Data.allClaims,Data.payments⟩

theorem lower_path : l4s.pass (-1) := verified.low
theorem upper_path : u4s.pass 1 := verified.high

theorem enclosure :
    1603822590943/2708087545455 ≤ (criticalProbability:ℝ) ∧
    (criticalProbability:ℝ) ≤ 17698637349997/29834498999995 :=
  bounds_of_local lower_path upper_path

theorem interval :
    1764204850037/2978896300000 < (criticalProbability:ℝ) ∧
    (criticalProbability:ℝ) < 353972747/596689980 :=
  strict_of_local lower_path upper_path

theorem decimal :
    592234395684/10^12 < (criticalProbability:ℝ) ∧
    (criticalProbability:ℝ) < 593227235021/10^12 :=
  decimal_of_local lower_path upper_path

theorem widths :
    (17698637349997/29834498999995:ℝ) - 1603822590943/2708087545455 =
      3208635735729521502734/3231777406671044464290909 ∧
    (353972747/596689980:ℝ) - 1764204850037/2978896300000 =
      88237482732778537/88873878683453700000 ∧
    (88237482732778537/88873878683453700000:ℝ) < 992839337/10^12 ∧
    (593227235021/10^12:ℝ) - 592234395684/10^12 = 992839337/10^12 ∧
    (992839337/10^12:ℝ) < 1/1000 := by norm_num

theorem under_one_thousandth :
    1764204850037/2978896300000 < (criticalProbability:ℝ) ∧
    (criticalProbability:ℝ) < 353972747/596689980 ∧
    (353972747/596689980:ℝ) - 1764204850037/2978896300000 < 1/1000 :=
  ⟨interval.1,interval.2,by norm_num⟩

end
end V4
