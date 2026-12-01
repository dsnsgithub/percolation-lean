module

public import SquareSite.ExploreBits
public import SquareSite.ExitCriterion

/-! An unconditional lower bound from the 16-site domain found by the search in
`research/scripts/domain_search.py`. The exit polynomial is evaluated in the kernel by the
pure-`ℕ` bitmask exploration of `SquareSite.ExploreBits`, split at depth 6 so both Lean and
nanoda verify it rapidly with minimal memory. -/

public section

open scoped unitInterval

namespace SquareSite.Bits

def d16Order : List Site := [(0, 0), (-1, 0), (0, -1), (0, 1), (1, 0), (-1, -1), (-1, 1), (0, -2), (0, 2), (1, -1), (1, 1), (2, 0), (1, -2), (1, 2), (2, -1), (2, 1)]
def d16Ext : List Site := [(-2, -1), (-2, 0), (-2, 1), (-1, -2), (-1, 2), (0, -3), (0, 3), (1, -3), (1, 3), (2, -2), (2, 2), (3, -1), (3, 0), (3, 1)]
def d16Adj : List ℕ := [30, 97, 673, 1345, 3585, 6, 10, 4100, 8200, 20500, 40984, 49168, 640, 1280, 2560, 3072]
def d16Outs : List ℕ := [32, 2, 64, 160, 320, 128, 256, 4096, 8192, 20480, 40960, 16384, 2048, 32768]

theorem d16_tables : Tables d16Order d16Ext d16Adj d16Outs :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem step_eq {n K C bit vl vr res : ℕ}
    (hb : findBit (K ||| C) K d16Adj 1 = some bit)
    (hl : bexFast d16Adj d16Outs 733 1267 2000 n (K ||| bit) C = vl)
    (hr : bexFast d16Adj d16Outs 733 1267 2000 n K (C ||| bit) = vr)
    (hsum : 733 * vl + 1267 * vr = res) :
    bexFast d16Adj d16Outs 733 1267 2000 (n + 1) K C = res := by
  rw [bexFast, hb]
  dsimp only
  rw [hl, hr, hsum]

private theorem val_10_3_124 : bexFast d16Adj d16Outs 733 1267 2000 10 3 124 = 1024000000000000000000000000000000 := by decide +kernel
private theorem val_10_5_186 : bexFast d16Adj d16Outs 733 1267 2000 10 5 186 = 591435640226121264481232000000000 := by decide +kernel
private theorem val_10_7_120 : bexFast d16Adj d16Outs 733 1267 2000 10 7 120 = 2540298401954121264481232000000000 := by decide +kernel
private theorem val_10_9_342 : bexFast d16Adj d16Outs 733 1267 2000 10 9 342 = 591435640226121264481232000000000 := by decide +kernel
private theorem val_10_11_116 : bexFast d16Adj d16Outs 733 1267 2000 10 11 116 = 2540298401954121264481232000000000 := by decide +kernel
private theorem val_10_13_114 : bexFast d16Adj d16Outs 733 1267 2000 10 13 114 = 2986994737027411893169232000000000 := by decide +kernel
private theorem val_10_15_112 : bexFast d16Adj d16Outs 733 1267 2000 10 15 112 = 4010994737027411893169232000000000 := by decide +kernel
private theorem val_10_17_1550 : bexFast d16Adj d16Outs 733 1267 2000 10 17 1550 = 925479936000000000000000000000000 := by decide +kernel
private theorem val_10_19_108 : bexFast d16Adj d16Outs 733 1267 2000 10 19 108 = 2949026601728000000000000000000000 := by decide +kernel
private theorem val_10_21_170 : bexFast d16Adj d16Outs 733 1267 2000 10 21 170 = 1824205395456000000000000000000000 := by decide +kernel
private theorem val_10_23_104 : bexFast d16Adj d16Outs 733 1267 2000 10 23 104 = 3761363936771740576000000000000000 := by decide +kernel
private theorem val_10_25_326 : bexFast d16Adj d16Outs 733 1267 2000 10 25 326 = 1824205395456000000000000000000000 := by decide +kernel
private theorem val_10_27_100 : bexFast d16Adj d16Outs 733 1267 2000 10 27 100 = 3761363936771740576000000000000000 := by decide +kernel
private theorem val_10_29_98 : bexFast d16Adj d16Outs 733 1267 2000 10 29 98 = 3549701271815481152000000000000000 := by decide +kernel
private theorem val_10_31_96 : bexFast d16Adj d16Outs 733 1267 2000 10 31 96 = 4573701271815481152000000000000000 := by decide +kernel
private theorem val_10_35_92 : bexFast d16Adj d16Outs 733 1267 2000 10 35 92 = 3072000000000000000000000000000000 := by decide +kernel
private theorem val_10_37_154 : bexFast d16Adj d16Outs 733 1267 2000 10 37 154 = 2639435640226121264481232000000000 := by decide +kernel
private theorem val_10_39_88 : bexFast d16Adj d16Outs 733 1267 2000 10 39 88 = 4213002401954121264481232000000000 := by decide +kernel
private theorem val_10_43_84 : bexFast d16Adj d16Outs 733 1267 2000 10 43 84 = 4587388870318400380792616000000000 := by decide +kernel
private theorem val_10_45_82 : bexFast d16Adj d16Outs 733 1267 2000 10 45 82 = 4659698737027411893169232000000000 := by decide +kernel
private theorem val_10_47_80 : bexFast d16Adj d16Outs 733 1267 2000 10 47 80 = 5683698737027411893169232000000000 := by decide +kernel
private theorem val_10_51_76 : bexFast d16Adj d16Outs 733 1267 2000 10 51 76 = 4946615998592000000000000000000000 := by decide +kernel
private theorem val_10_53_138 : bexFast d16Adj d16Outs 733 1267 2000 10 53 138 = 3872205395456000000000000000000000 := by decide +kernel
private theorem val_10_55_72 : bexFast d16Adj d16Outs 733 1267 2000 10 55 72 = 5434067936771740576000000000000000 := by decide +kernel
private theorem val_10_59_68 : bexFast d16Adj d16Outs 733 1267 2000 10 59 68 = 5758953333635740576000000000000000 := by decide +kernel
private theorem val_10_61_66 : bexFast d16Adj d16Outs 733 1267 2000 10 61 66 = 5222405271815481152000000000000000 := by decide +kernel
private theorem val_10_63_64 : bexFast d16Adj d16Outs 733 1267 2000 10 63 64 = 6246405271815481152000000000000000 := by decide +kernel
private theorem val_10_67_60 : bexFast d16Adj d16Outs 733 1267 2000 10 67 60 = 3072000000000000000000000000000000 := by decide +kernel
private theorem val_10_71_56 : bexFast d16Adj d16Outs 733 1267 2000 10 71 56 = 4587388870318400380792616000000000 := by decide +kernel
private theorem val_10_73_278 : bexFast d16Adj d16Outs 733 1267 2000 10 73 278 = 2639435640226121264481232000000000 := by decide +kernel
private theorem val_10_75_52 : bexFast d16Adj d16Outs 733 1267 2000 10 75 52 = 4213002401954121264481232000000000 := by decide +kernel
private theorem val_10_77_50 : bexFast d16Adj d16Outs 733 1267 2000 10 77 50 = 4659698737027411893169232000000000 := by decide +kernel
private theorem val_10_79_48 : bexFast d16Adj d16Outs 733 1267 2000 10 79 48 = 5683698737027411893169232000000000 := by decide +kernel
private theorem val_10_83_44 : bexFast d16Adj d16Outs 733 1267 2000 10 83 44 = 4946615998592000000000000000000000 := by decide +kernel
private theorem val_10_87_40 : bexFast d16Adj d16Outs 733 1267 2000 10 87 40 = 5758953333635740576000000000000000 := by decide +kernel
private theorem val_10_89_262 : bexFast d16Adj d16Outs 733 1267 2000 10 89 262 = 3872205395456000000000000000000000 := by decide +kernel
private theorem val_10_91_36 : bexFast d16Adj d16Outs 733 1267 2000 10 91 36 = 5434067936771740576000000000000000 := by decide +kernel
private theorem val_10_93_34 : bexFast d16Adj d16Outs 733 1267 2000 10 93 34 = 5222405271815481152000000000000000 := by decide +kernel
private theorem val_10_95_32 : bexFast d16Adj d16Outs 733 1267 2000 10 95 32 = 6246405271815481152000000000000000 := by decide +kernel
private theorem val_10_99_28 : bexFast d16Adj d16Outs 733 1267 2000 10 99 28 = 5120000000000000000000000000000000 := by decide +kernel
private theorem val_10_103_24 : bexFast d16Adj d16Outs 733 1267 2000 10 103 24 = 6260092870318400380792616000000000 := by decide +kernel
private theorem val_10_107_20 : bexFast d16Adj d16Outs 733 1267 2000 10 107 20 = 6260092870318400380792616000000000 := by decide +kernel
private theorem val_10_109_18 : bexFast d16Adj d16Outs 733 1267 2000 10 109 18 = 6332402737027411893169232000000000 := by decide +kernel
private theorem val_10_111_16 : bexFast d16Adj d16Outs 733 1267 2000 10 111 16 = 7356402737027411893169232000000000 := by decide +kernel
private theorem val_10_115_12 : bexFast d16Adj d16Outs 733 1267 2000 10 115 12 = 6944205395456000000000000000000000 := by decide +kernel
private theorem val_10_119_8 : bexFast d16Adj d16Outs 733 1267 2000 10 119 8 = 7431657333635740576000000000000000 := by decide +kernel
private theorem val_10_123_4 : bexFast d16Adj d16Outs 733 1267 2000 10 123 4 = 7431657333635740576000000000000000 := by decide +kernel
private theorem val_10_125_2 : bexFast d16Adj d16Outs 733 1267 2000 10 125 2 = 6895109271815481152000000000000000 := by decide +kernel
private theorem val_10_127_0 : bexFast d16Adj d16Outs 733 1267 2000 10 127 0 = 7919109271815481152000000000000000 := by decide +kernel
private theorem val_10_133_58 : bexFast d16Adj d16Outs 733 1267 2000 10 133 58 = 3114935672226121264481232000000000 := by decide +kernel
private theorem val_10_149_42 : bexFast d16Adj d16Outs 733 1267 2000 10 149 42 = 4315770310369344000000000000000000 := by decide +kernel
private theorem val_10_165_26 : bexFast d16Adj d16Outs 733 1267 2000 10 165 26 = 4138935672226121264481232000000000 := by decide +kernel
private theorem val_10_181_10 : bexFast d16Adj d16Outs 733 1267 2000 10 181 10 = 5339770310369344000000000000000000 := by decide +kernel
private theorem val_10_265_86 : bexFast d16Adj d16Outs 733 1267 2000 10 265 86 = 3114935672226121264481232000000000 := by decide +kernel
private theorem val_10_281_70 : bexFast d16Adj d16Outs 733 1267 2000 10 281 70 = 4315770310369344000000000000000000 := by decide +kernel
private theorem val_10_329_22 : bexFast d16Adj d16Outs 733 1267 2000 10 329 22 = 4138935672226121264481232000000000 := by decide +kernel
private theorem val_10_345_6 : bexFast d16Adj d16Outs 733 1267 2000 10 345 6 = 5339770310369344000000000000000000 := by decide +kernel
private theorem val_10_529_1038 : bexFast d16Adj d16Outs 733 1267 2000 10 529 1038 = 2289117952000000000000000000000000 := by decide +kernel
private theorem val_10_1041_526 : bexFast d16Adj d16Outs 733 1267 2000 10 1041 526 = 2289117952000000000000000000000000 := by decide +kernel
private theorem val_10_1553_14 : bexFast d16Adj d16Outs 733 1267 2000 10 1553 14 = 3652755968000000000000000000000000 := by decide +kernel
private theorem val_11_3_60 : bexFast d16Adj d16Outs 733 1267 2000 11 3 60 = 3549184000000000000000000000000000000 :=
  step_eq (bit := 64) (by decide +kernel) val_10_67_60 val_10_3_124 (by norm_num)
private theorem val_11_5_58 : bexFast d16Adj d16Outs 733 1267 2000 11 5 58 = 3032596803908242528962464000000000000 :=
  step_eq (bit := 128) (by decide +kernel) val_10_133_58 val_10_5_186 (by norm_num)
private theorem val_11_7_56 : bexFast d16Adj d16Outs 733 1267 2000 11 7 56 = 6581114117219259121218708472000000000 :=
  step_eq (bit := 64) (by decide +kernel) val_10_71_56 val_10_7_120 (by norm_num)
private theorem val_11_9_86 : bexFast d16Adj d16Outs 733 1267 2000 11 9 86 = 3032596803908242528962464000000000000 :=
  step_eq (bit := 256) (by decide +kernel) val_10_265_86 val_10_9_342 (by norm_num)
private theorem val_11_11_52 : bexFast d16Adj d16Outs 733 1267 2000 11 11 52 = 6306688835908242528962464000000000000 :=
  step_eq (bit := 64) (by decide +kernel) val_10_75_52 val_10_11_116 (by norm_num)
private theorem val_11_13_50 : bexFast d16Adj d16Outs 733 1267 2000 11 13 50 = 7200081506054823786338464000000000000 :=
  step_eq (bit := 64) (by decide +kernel) val_10_77_50 val_10_13_114 (by norm_num)
private theorem val_11_15_48 : bexFast d16Adj d16Outs 733 1267 2000 11 15 48 = 9248081506054823786338464000000000000 :=
  step_eq (bit := 64) (by decide +kernel) val_10_79_48 val_10_15_112 (by norm_num)
private theorem val_11_17_526 : bexFast d16Adj d16Outs 733 1267 2000 11 17 526 = 2850506537728000000000000000000000000 :=
  step_eq (bit := 1024) (by decide +kernel) val_10_1041_526 val_10_17_1550 (by norm_num)
private theorem val_11_19_44 : bexFast d16Adj d16Outs 733 1267 2000 11 19 44 = 7362286231357312000000000000000000000 :=
  step_eq (bit := 64) (by decide +kernel) val_10_83_44 val_10_19_108 (by norm_num)
private theorem val_11_21_42 : bexFast d16Adj d16Outs 733 1267 2000 11 21 42 = 5474727873543481152000000000000000000 :=
  step_eq (bit := 128) (by decide +kernel) val_10_149_42 val_10_21_170 (by norm_num)
private theorem val_11_23_40 : bexFast d16Adj d16Outs 733 1267 2000 11 23 40 = 8986960901444793152000000000000000000 :=
  step_eq (bit := 64) (by decide +kernel) val_10_87_40 val_10_23_104 (by norm_num)
private theorem val_11_25_70 : bexFast d16Adj d16Outs 733 1267 2000 11 25 70 = 5474727873543481152000000000000000000 :=
  step_eq (bit := 256) (by decide +kernel) val_10_281_70 val_10_25_326 (by norm_num)
private theorem val_11_27_36 : bexFast d16Adj d16Outs 733 1267 2000 11 27 36 = 8748819905543481152000000000000000000 :=
  step_eq (bit := 64) (by decide +kernel) val_10_91_36 val_10_27_100 (by norm_num)
private theorem val_11_29_34 : bexFast d16Adj d16Outs 733 1267 2000 11 29 34 = 8325494575630962304000000000000000000 :=
  step_eq (bit := 64) (by decide +kernel) val_10_93_34 val_10_29_98 (by norm_num)
private theorem val_11_31_32 : bexFast d16Adj d16Outs 733 1267 2000 11 31 32 = 10373494575630962304000000000000000000 :=
  step_eq (bit := 64) (by decide +kernel) val_10_95_32 val_10_31_96 (by norm_num)
private theorem val_11_35_28 : bexFast d16Adj d16Outs 733 1267 2000 11 35 28 = 7645184000000000000000000000000000000 :=
  step_eq (bit := 64) (by decide +kernel) val_10_99_28 val_10_35_92 (by norm_num)
private theorem val_11_37_26 : bexFast d16Adj d16Outs 733 1267 2000 11 37 26 = 6378004803908242528962464000000000000 :=
  step_eq (bit := 128) (by decide +kernel) val_10_165_26 val_10_37_154 (by norm_num)
private theorem val_11_39_24 : bexFast d16Adj d16Outs 733 1267 2000 11 39 24 = 9926522117219259121218708472000000000 :=
  step_eq (bit := 64) (by decide +kernel) val_10_103_24 val_10_39_88 (by norm_num)
private theorem val_11_43_20 : bexFast d16Adj d16Outs 733 1267 2000 11 43 20 = 10400869772636800761585232000000000000 :=
  step_eq (bit := 64) (by decide +kernel) val_10_107_20 val_10_43_84 (by norm_num)
private theorem val_11_45_18 : bexFast d16Adj d16Outs 733 1267 2000 11 45 18 = 10545489506054823786338464000000000000 :=
  step_eq (bit := 64) (by decide +kernel) val_10_109_18 val_10_45_82 (by norm_num)
private theorem val_11_47_16 : bexFast d16Adj d16Outs 733 1267 2000 11 47 16 = 12593489506054823786338464000000000000 :=
  step_eq (bit := 64) (by decide +kernel) val_10_111_16 val_10_47_80 (by norm_num)
private theorem val_11_51_12 : bexFast d16Adj d16Outs 733 1267 2000 11 51 12 = 11357465025085312000000000000000000000 :=
  step_eq (bit := 64) (by decide +kernel) val_10_115_12 val_10_51_76 (by norm_num)
private theorem val_11_53_10 : bexFast d16Adj d16Outs 733 1267 2000 11 53 10 = 8820135873543481152000000000000000000 :=
  step_eq (bit := 128) (by decide +kernel) val_10_181_10 val_10_53_138 (by norm_num)
private theorem val_11_55_8 : bexFast d16Adj d16Outs 733 1267 2000 11 55 8 = 12332368901444793152000000000000000000 :=
  step_eq (bit := 64) (by decide +kernel) val_10_119_8 val_10_55_72 (by norm_num)
private theorem val_11_59_4 : bexFast d16Adj d16Outs 733 1267 2000 11 59 4 = 12743998699271481152000000000000000000 :=
  step_eq (bit := 64) (by decide +kernel) val_10_123_4 val_10_59_68 (by norm_num)
private theorem val_11_61_2 : bexFast d16Adj d16Outs 733 1267 2000 11 61 2 = 11670902575630962304000000000000000000 :=
  step_eq (bit := 64) (by decide +kernel) val_10_125_2 val_10_61_66 (by norm_num)
private theorem val_11_63_0 : bexFast d16Adj d16Outs 733 1267 2000 11 63 0 = 13718902575630962304000000000000000000 :=
  step_eq (bit := 64) (by decide +kernel) val_10_127_0 val_10_63_64 (by norm_num)
private theorem val_11_73_22 : bexFast d16Adj d16Outs 733 1267 2000 11 73 22 = 6378004803908242528962464000000000000 :=
  step_eq (bit := 256) (by decide +kernel) val_10_329_22 val_10_73_278 (by norm_num)
private theorem val_11_89_6 : bexFast d16Adj d16Outs 733 1267 2000 11 89 6 = 8820135873543481152000000000000000000 :=
  step_eq (bit := 256) (by decide +kernel) val_10_345_6 val_10_89_262 (by norm_num)
private theorem val_11_529_14 : bexFast d16Adj d16Outs 733 1267 2000 11 529 14 = 5577782569728000000000000000000000000 :=
  step_eq (bit := 1024) (by decide +kernel) val_10_1553_14 val_10_529_1038 (by norm_num)
private theorem val_12_1_30 : bexFast d16Adj d16Outs 733 1267 2000 12 1 30 = 0 := by decide +kernel
private theorem val_12_3_28 : bexFast d16Adj d16Outs 733 1267 2000 12 3 28 = 10100736000000000000000000000000000000000 :=
  step_eq (bit := 32) (by decide +kernel) val_11_35_28 val_11_3_60 (by norm_num)
private theorem val_12_5_26 : bexFast d16Adj d16Outs 733 1267 2000 12 5 26 = 8517377671816485057924928000000000000000 :=
  step_eq (bit := 32) (by decide +kernel) val_11_37_26 val_11_5_58 (by norm_num)
private theorem val_12_7_24 : bexFast d16Adj d16Outs 733 1267 2000 12 7 24 = 15614412298438518242437416944000000000000 :=
  step_eq (bit := 32) (by decide +kernel) val_11_39_24 val_11_7_56 (by norm_num)
private theorem val_12_9_22 : bexFast d16Adj d16Outs 733 1267 2000 12 9 22 = 8517377671816485057924928000000000000000 :=
  step_eq (bit := 64) (by decide +kernel) val_11_73_22 val_11_9_86 (by norm_num)
private theorem val_12_11_20 : bexFast d16Adj d16Outs 733 1267 2000 12 11 20 = 15614412298438518242437416944000000000000 :=
  step_eq (bit := 32) (by decide +kernel) val_11_43_20 val_11_11_52 (by norm_num)
private theorem val_12_13_18 : bexFast d16Adj d16Outs 733 1267 2000 12 13 18 = 16852347076109647572676928000000000000000 :=
  step_eq (bit := 32) (by decide +kernel) val_11_45_18 val_11_13_50 (by norm_num)
private theorem val_12_15_16 : bexFast d16Adj d16Outs 733 1267 2000 12 15 16 = 20948347076109647572676928000000000000000 :=
  step_eq (bit := 32) (by decide +kernel) val_11_47_16 val_11_15_48 (by norm_num)
private theorem val_12_17_14 : bexFast d16Adj d16Outs 733 1267 2000 12 17 14 = 7700106406912000000000000000000000000000 :=
  step_eq (bit := 512) (by decide +kernel) val_11_529_14 val_11_17_526 (by norm_num)
private theorem val_12_19_12 : bexFast d16Adj d16Outs 733 1267 2000 12 19 12 = 17653038518517248000000000000000000000000 :=
  step_eq (bit := 32) (by decide +kernel) val_11_51_12 val_11_19_44 (by norm_num)
private theorem val_12_21_10 : bexFast d16Adj d16Outs 733 1267 2000 12 21 10 = 13401639811086962304000000000000000000000 :=
  step_eq (bit := 32) (by decide +kernel) val_11_53_10 val_11_21_42 (by norm_num)
private theorem val_12_23_8 : bexFast d16Adj d16Outs 733 1267 2000 12 23 8 = 20426105866889586304000000000000000000000 :=
  step_eq (bit := 32) (by decide +kernel) val_11_55_8 val_11_23_40 (by norm_num)
private theorem val_12_25_6 : bexFast d16Adj d16Outs 733 1267 2000 12 25 6 = 13401639811086962304000000000000000000000 :=
  step_eq (bit := 64) (by decide +kernel) val_11_89_6 val_11_25_70 (by norm_num)
private theorem val_12_27_4 : bexFast d16Adj d16Outs 733 1267 2000 12 27 4 = 20426105866889586304000000000000000000000 :=
  step_eq (bit := 32) (by decide +kernel) val_11_59_4 val_11_27_36 (by norm_num)
private theorem val_12_29_2 : bexFast d16Adj d16Outs 733 1267 2000 12 29 2 = 19103173215261924608000000000000000000000 :=
  step_eq (bit := 32) (by decide +kernel) val_11_61_2 val_11_29_34 (by norm_num)
private theorem val_12_31_0 : bexFast d16Adj d16Outs 733 1267 2000 12 31 0 = 23199173215261924608000000000000000000000 :=
  step_eq (bit := 32) (by decide +kernel) val_11_63_0 val_11_31_32 (by norm_num)
private theorem val_13_1_14 : bexFast d16Adj d16Outs 733 1267 2000 13 1 14 = 5644177996266496000000000000000000000000000 :=
  step_eq (bit := 16) (by decide +kernel) val_12_17_14 val_12_1_30 (by norm_num)
private theorem val_13_3_12 : bexFast d16Adj d16Outs 733 1267 2000 13 3 12 = 25737309746073142784000000000000000000000000 :=
  step_eq (bit := 16) (by decide +kernel) val_12_19_12 val_12_3_28 (by norm_num)
private theorem val_13_5_10 : bexFast d16Adj d16Outs 733 1267 2000 13 5 10 = 20614919491718229937222883776000000000000000 :=
  step_eq (bit := 16) (by decide +kernel) val_12_21_10 val_12_5_26 (by norm_num)
private theorem val_13_7_8 : bexFast d16Adj d16Outs 733 1267 2000 13 7 8 = 34755795982551669374000207268048000000000000 :=
  step_eq (bit := 16) (by decide +kernel) val_12_23_8 val_12_7_24 (by norm_num)
private theorem val_13_9_6 : bexFast d16Adj d16Outs 733 1267 2000 13 9 6 = 20614919491718229937222883776000000000000000 :=
  step_eq (bit := 16) (by decide +kernel) val_12_25_6 val_12_9_22 (by norm_num)
private theorem val_13_11_4 : bexFast d16Adj d16Outs 733 1267 2000 13 11 4 = 34755795982551669374000207268048000000000000 :=
  step_eq (bit := 16) (by decide +kernel) val_12_27_4 val_12_11_20 (by norm_num)
private theorem val_13_13_2 : bexFast d16Adj d16Outs 733 1267 2000 13 13 2 = 35354549712217914212245667776000000000000000 :=
  step_eq (bit := 16) (by decide +kernel) val_12_29_2 val_12_13_18 (by norm_num)
private theorem val_13_15_0 : bexFast d16Adj d16Outs 733 1267 2000 13 15 0 = 43546549712217914212245667776000000000000000 :=
  step_eq (bit := 16) (by decide +kernel) val_12_31_0 val_12_15_16 (by norm_num)
private theorem val_14_1_6 : bexFast d16Adj d16Outs 733 1267 2000 14 1 6 = 22261909508699112975984373807808000000000000000 :=
  step_eq (bit := 8) (by decide +kernel) val_13_9_6 val_13_1_14 (by norm_num)
private theorem val_14_3_4 : bexFast d16Adj d16Outs 733 1267 2000 14 3 4 = 58085169903485045558470151927479184000000000000 :=
  step_eq (bit := 8) (by decide +kernel) val_13_11_4 val_13_3_12 (by norm_num)
private theorem val_14_5_2 : bexFast d16Adj d16Outs 733 1267 2000 14 5 2 = 52033987935062728448037468224000000000000000000 :=
  step_eq (bit := 8) (by decide +kernel) val_13_13_2 val_13_5_10 (by norm_num)
private theorem val_14_7_0 : bexFast d16Adj d16Outs 733 1267 2000 14 7 0 = 75955214448948696214434337088424816000000000000 :=
  step_eq (bit := 8) (by decide +kernel) val_13_15_0 val_13_7_8 (by norm_num)
private theorem val_15_1_2 : bexFast d16Adj d16Outs 733 1267 2000 15 1 2 = 66346752503922756092983665822684736000000000000000 :=
  step_eq (bit := 4) (by decide +kernel) val_14_5_2 val_14_1_6 (by norm_num)
private theorem val_15_3_0 : bexFast d16Adj d16Outs 733 1267 2000 15 3 0 = 129269082458794947047762051577931516256000000000000 :=
  step_eq (bit := 4) (by decide +kernel) val_14_7_0 val_14_3_4 (by norm_num)
private theorem val_16_1_0 : bexFast d16Adj d16Outs 733 1267 2000 16 1 0 = 178815572864766828155819888403965361927648000000000000 :=
  step_eq (bit := 2) (by decide +kernel) val_15_3_0 val_15_1_2 (by norm_num)

theorem d16_value : 733 *
    bexFast d16Adj d16Outs 733 (2000 - 733) 2000 d16Order.length 1 0 <
      2000 ^ (d16Order.length + 1) := by
  have hlen : d16Order.length = 16 := rfl
  have hsub : 2000 - 733 = 1267 := rfl
  rw [hlen, hsub, val_16_1_0]
  norm_num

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
  rw [sixteenSites, ← Bits.cast_exitCost']
  exact_mod_cast Bits.exitCost_lt_one_of_bexFast Bits.d16_tables rfl rfl
    (by decide) (by decide) Bits.d16_value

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
