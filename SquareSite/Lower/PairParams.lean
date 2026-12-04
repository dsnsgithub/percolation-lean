module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! ### Exact rational parameters and coupling kernels for the `0.56275` lower bound

Extends the two-type `(F, L)` FIFO queue exploration with a third correlated pair type `P`
representing two simultaneously succeeding majority children `(y₁, y₂)` of an `F`-parent.
All nonnegativity, normalization, monotonicity, and marginal identities are verified in exact
rational arithmetic via `decide +kernel` at `q₀ = 56275 / 100000 = 0.56275`. -/

@[expose] public section

open scoped BigOperators

namespace SquareSite.Comparison.PairType

/-- Certified rational lower bound `q₀ = 0.56275`. -/
def q₀Rat : ℚ := 56275 / 100000

/-- Dual two-layer density `p₀ = 1 - q₀ = 0.43725`. -/
def p₀Rat : ℚ := 1 - q₀Rat

/-- Conditional `C`-fraction `z_P` given `{S, C}` (shared across `F`, `L`, and `P`). -/
def zPRat : ℚ := 53 / 100

/-- Type `F` (two majority slots allowed) weights `(w, s, c)`. -/
def wRat : ℚ := 420046 / 1000000
def cRat : ℚ := (1 - wRat) * zPRat
def sRat : ℚ := 1 - wRat - cRat

/-- Type `L` (at most one majority slot allowed) weights `(v, t, d)`. -/
def vRat : ℚ := 45 / 100
def dRat : ℚ := (1 - vRat) * zPRat
def tRat : ℚ := 1 - vRat - dRat

/-- Type `P` (correlated pair of two majority siblings) category weights `(a, 2b, cP)`. -/
def aRat : ℚ := 192 / 1000
def bRat : ℚ := 22 / 100
def cPRat : ℚ := 1 - aRat - 2 * bRat

/-- Nonempty retained marks relative to incoming step orientation:
`W` = weak (lower for `+`, upper for `-`), `S` = strong (upper for `+`, lower for `-`), `C` = both. -/
inductive Mark where
  | W | S | C
  deriving DecidableEq, Repr

/-- Retained or failure mark: `zero` denotes failure (no retained layer). -/
inductive Mark0 where
  | zero | W | S | C
  deriving DecidableEq, Repr

/-- Single-site slot type: `F` allows up to 2 majority slots, `L` allows at most 1. -/
inductive SlotType where
  | F | L
  deriving DecidableEq, Repr

/-- Category of a paired mark `(m₁, m₂)` for Stage 1 exposure of the shared child `u`. -/
inductive PairCat where
  | WW | Wbar | bar2
  deriving DecidableEq, Repr

instance : Fintype Mark where
  elems := {.W, .S, .C}
  complete x := by cases x <;> simp

instance : Fintype Mark0 where
  elems := {.zero, .W, .S, .C}
  complete x := by cases x <;> simp

instance : Fintype SlotType where
  elems := {.F, .L}
  complete x := by cases x <;> simp

instance : Fintype PairCat where
  elems := {.WW, .Wbar, .bar2}
  complete x := by cases x <;> simp

def Mark.toMark0 : Mark → Mark0
  | .W => .W
  | .S => .S
  | .C => .C

def Mark.isW : Mark → Bool
  | .W => true
  | .S => false
  | .C => false

def Mark0.toOption : Mark0 → Option Mark
  | .zero => none
  | .W => some .W
  | .S => some .S
  | .C => some .C

/-- Inclusion order on `Mark0`: `zero ≤ W, S ≤ C`. -/
def Mark0.le (a b : Mark0) : Bool :=
  match a, b with
  | .zero, _ => true
  | _, .C => true
  | .W, .W => true
  | .S, .S => true
  | _, _ => false

/-- Category of `(m₁, m₂)` based on how many coordinates are `W`. -/
def pairCat (m₁ m₂ : Mark) : PairCat :=
  match m₁.isW, m₂.isW with
  | true, true => .WW
  | true, false => .Wbar
  | false, true => .Wbar
  | false, false => .bar2

/-- Single-site type law `F = (w, s, c)` or `L = (v, t, d)` on `{W, S, C}`. -/
def typeLaw : SlotType → Mark → ℚ
  | .F, .W => wRat
  | .F, .S => sRat
  | .F, .C => cRat
  | .L, .W => vRat
  | .L, .S => tRat
  | .L, .C => dRat

/-- Joint symmetric mark law `P` on `{W, S, C}²` for a paired item `Pair(y₁, y₂)`. -/
def pairLaw : Mark → Mark → ℚ
  | .W, .W => aRat
  | .W, .S => bRat * (1 - zPRat)
  | .S, .W => bRat * (1 - zPRat)
  | .W, .C => bRat * zPRat
  | .C, .W => bRat * zPRat
  | .S, .S => cPRat * (1 - zPRat) ^ 2
  | .S, .C => cPRat * zPRat * (1 - zPRat)
  | .C, .S => cPRat * zPRat * (1 - zPRat)
  | .C, .C => cPRat * zPRat ^ 2

/-- Single-site target law `ν_J = (p₀, q₀ J_W, q₀ J_S, q₀ J_C)`. -/
def targetLaw (typ : SlotType) : Mark0 → ℚ
  | .zero => p₀Rat
  | .W => q₀Rat * typeLaw typ .W
  | .S => q₀Rat * typeLaw typ .S
  | .C => q₀Rat * typeLaw typ .C

/-- Favorable reachable law `μ_+ = (q₀², p₀q₀, p₀q₀, p₀²)`. -/
def muPlus : Mark0 → ℚ
  | .zero => q₀Rat ^ 2
  | .W => p₀Rat * q₀Rat
  | .S => p₀Rat * q₀Rat
  | .C => p₀Rat ^ 2

/-- Unfavorable reachable law `μ_- = (q₀, p₀q₀, 0, p₀²)`. -/
def muMinus : Mark0 → ℚ
  | .zero => q₀Rat
  | .W => p₀Rat * q₀Rat
  | .S => 0
  | .C => p₀Rat ^ 2

/-- Mixture `μ_z = (1 - z) μ_- + z μ_+`. -/
def muMix (z : ℚ) (r : Mark0) : ℚ :=
  (1 - z) * muMinus r + z * muPlus r

/-- Closed-form monotone joint transport from `μ_z` to `ν_J`. -/
def singleJoint (z : ℚ) (typ : SlotType) (r out : Mark0) : ℚ :=
  let m0 := muMix z .zero
  let mW := muMix z .W
  let mS := muMix z .S
  let mC := muMix z .C
  let tW := targetLaw typ .W
  let tS := targetLaw typ .S
  let tC := targetLaw typ .C
  let defS := max 0 (tS - mS)
  let defW := max 0 (tW - mW)
  match r, out with
  | .zero, .zero => m0
  | .W, .W => min mW tW
  | .W, .zero => max 0 (mW - tW)
  | .S, .S => min mS tS
  | .S, .zero => max 0 (mS - tS)
  | .C, .C => tC
  | .C, .S => defS
  | .C, .W => defW
  | .C, .zero => mC - tC - defS - defW
  | _, _ => 0

/-- Conditional probability kernel `K(r → out)` for a single site. -/
def singleKernel (z : ℚ) (typ : SlotType) (r out : Mark0) : ℚ :=
  if muMix z r = 0 then
    if out = .zero then 1 else 0
  else
    singleJoint z typ r out / muMix z r

/-- Stage 1 kernel for exposing the shared child `u` of a paired item `Pair(y₁, y₂)`:
identity on `WW` and `Wbar`, pure diagonal thinning to `.zero` on `bar2`. -/
def stage1Kernel (cat : PairCat) (r out : Mark0) : ℚ :=
  match cat with
  | .WW | .Wbar => if out = r then 1 else 0
  | .bar2 =>
    match r with
    | .zero => if out = .zero then 1 else 0
    | _ =>
      let keep := (targetLaw .F r - aRat * muMinus r - 2 * bRat * muPlus r) / (cPRat * muPlus r)
      if out = r then keep
      else if out = .zero then 1 - keep
      else 0

/-- Posterior category weights `(a_out, b_out, c_out)` of `(m₁, m₂)` given Stage 1 output `out`. -/
def aPost (out : Mark0) : ℚ := aRat * muMinus out / targetLaw .F out
def bPost (out : Mark0) : ℚ := bRat * muPlus out / targetLaw .F out
def cPost (out : Mark0) : ℚ :=
  (targetLaw .F out - aRat * muMinus out - 2 * bRat * muPlus out) / targetLaw .F out

/-- Target slot type for the remaining majority children `(v₁, v₂)` given Stage 1 output `out`. -/
def stage2Type (out : Mark0) : SlotType :=
  match out with
  | .zero => .F
  | _ => .L

/-- Symmetric input pair law `a μ_-^⊗2 + b (μ_- ⊗ μ_+ + μ_+ ⊗ μ_-) + c μ_+^⊗2`. -/
def pairInputLaw (a b c : ℚ) (r₁ r₂ : Mark0) : ℚ :=
  a * muMinus r₁ * muMinus r₂ +
  b * (muMinus r₁ * muPlus r₂ + muPlus r₁ * muMinus r₂) +
  c * muPlus r₁ * muPlus r₂

/-- Target pair law for two majority children of an `F`-parent (creating `Pair` when both succeed). -/
def fMaj2Target : Mark0 → Mark0 → ℚ
  | .zero, .zero => p₀Rat ^ 2
  | .zero, out₂ => p₀Rat * targetLaw .F out₂
  | out₁, .zero => targetLaw .F out₁ * p₀Rat
  | out₁, out₂ =>
    match out₁.toOption, out₂.toOption with
    | some m₁, some m₂ => q₀Rat ^ 2 * pairLaw m₁ m₂
    | _, _ => 0

/-- Independent product target law `ν_{typ} ⊗ ν_{typ}`. -/
def prodTarget (typ : SlotType) (out₁ out₂ : Mark0) : ℚ :=
  targetLaw typ out₁ * targetLaw typ out₂

/-! #### Flat precomputed exact rational monotone pair kernels -/

def fMaj2Kernel : Mark0 → Mark0 → Mark0 → Mark0 → ℚ
  | .zero, .zero, .zero, .zero => 1
  | .zero, .W, .zero, .W => 1
  | .zero, .S, .zero, .S => 1
  | .zero, .C, .zero, .S => 955692497 / 16421132497
  | .zero, .C, .zero, .C => 15465440000 / 16421132497
  | .W, .zero, .W, .zero => 1
  | .W, .W, .W, .W => 1
  | .W, .S, .zero, .S => 5439993907 / 80639993907
  | .W, .S, .W, .S => 75200000000 / 80639993907
  | .W, .C, .zero, .S => 2272193549 / 10700385498
  | .W, .C, .W, .W => 9753583 / 3566795166
  | .W, .C, .W, .C => 7203200 / 9177003
  | .S, .zero, .S, .zero => 1
  | .S, .W, .S, .zero => 5439993907 / 80639993907
  | .S, .W, .S, .W => 75200000000 / 80639993907
  | .S, .S, .zero, .S => 236710332977 / 1774079865954
  | .S, .S, .S, .zero => 236710332977 / 1774079865954
  | .S, .S, .S, .S => 650329600000 / 887039932977
  | .S, .C, .S, .C => 1
  | .C, .zero, .S, .zero => 955692497 / 16421132497
  | .C, .zero, .C, .zero => 15465440000 / 16421132497
  | .C, .W, .W, .W => 9753583 / 3566795166
  | .C, .W, .S, .zero => 2272193549 / 10700385498
  | .C, .W, .C, .W => 7203200 / 9177003
  | .C, .S, .C, .S => 1
  | .C, .C, .zero, .zero => 5748251792023 / 4678743559000500000
  | .C, .C, .zero, .W => 596850399 / 99077643500000
  | .C, .C, .zero, .S => 41201888326556069 / 9357487118001000000
  | .C, .C, .W, .zero => 596850399 / 99077643500000
  | .C, .C, .S, .zero => 41201888326556069 / 9357487118001000000
  | .C, .C, .S, .C => 4219092095469509 / 88278180358500000
  | .C, .C, .C, .S => 4219092095469509 / 88278180358500000
  | .C, .C, .C, .C => 14917250944 / 16656260445
  | _, _, _, _ => 0

def pUncondMaj2Kernel : Mark0 → Mark0 → Mark0 → Mark0 → ℚ
  | .zero, .zero, .zero, .zero => 1
  | .zero, .W, .zero, .W => 1
  | .zero, .S, .zero, .S => 1
  | .zero, .C, .zero, .S => 439147 / 8171867
  | .zero, .C, .zero, .C => 7732720 / 8171867
  | .W, .zero, .W, .zero => 1
  | .W, .W, .zero, .zero => 597074655361 / 9780981890625
  | .W, .W, .zero, .W => 2640951 / 328083250
  | .W, .W, .W, .zero => 2640951 / 328083250
  | .W, .W, .W, .W => 364542649 / 395015625
  | .W, .S, .W, .S => 1
  | .W, .C, .zero, .zero => 100278502963 / 2533235203125
  | .W, .C, .zero, .S => 3940337 / 50983350
  | .W, .C, .W, .S => 3542206777489 / 253323520312500
  | .W, .C, .W, .C => 4154243656037 / 4779689062500
  | .S, .zero, .S, .zero => 1
  | .S, .W, .S, .W => 1
  | .S, .S, .S, .S => 1
  | .S, .C, .zero, .zero => 1991805743477579 / 109233101958750000
  | .S, .C, .S, .S => 2464813888318979 / 109233101958750000
  | .S, .C, .S, .C => 988457380442957 / 1030500961875000
  | .C, .zero, .S, .zero => 439147 / 8171867
  | .C, .zero, .C, .zero => 7732720 / 8171867
  | .C, .W, .zero, .zero => 100278502963 / 2533235203125
  | .C, .W, .S, .zero => 3940337 / 50983350
  | .C, .W, .S, .W => 3542206777489 / 253323520312500
  | .C, .W, .C, .W => 4154243656037 / 4779689062500
  | .C, .S, .zero, .zero => 1991805743477579 / 109233101958750000
  | .C, .S, .S, .S => 2464813888318979 / 109233101958750000
  | .C, .S, .C, .S => 988457380442957 / 1030500961875000
  | .C, .C, .zero, .zero => 10493438435460719 / 57834237656250000
  | .C, .C, .C, .C => 47340799220789281 / 57834237656250000
  | _, _, _, _ => 0

def pStage2Maj2Kernel_zero : Mark0 → Mark0 → Mark0 → Mark0 → ℚ
  | .zero, .zero, .zero, .zero => 1
  | .zero, .W, .zero, .W => 1
  | .zero, .S, .zero, .S => 1
  | .zero, .C, .zero, .S => 329953521 / 6516129521
  | .zero, .C, .zero, .C => 6186176000 / 6516129521
  | .W, .zero, .W, .zero => 1
  | .W, .W, .zero, .zero => 15630754357547 / 312991420500000
  | .W, .W, .zero, .W => 10710149839 / 787399800000
  | .W, .W, .W, .zero => 10710149839 / 787399800000
  | .W, .W, .W, .W => 364542649 / 395015625
  | .W, .S, .W, .S => 1
  | .W, .C, .zero, .zero => 5500787987702753 / 3343870468125000000
  | .W, .C, .zero, .S => 204599338441120811 / 1671935234062500000
  | .W, .C, .W, .S => 3079076295161 / 450352925000000
  | .W, .C, .W, .C => 4154243656037 / 4779689062500
  | .S, .zero, .S, .zero => 1
  | .S, .W, .S, .W => 1
  | .S, .S, .zero, .S => 14528468512001 / 276720181168750
  | .S, .S, .S, .zero => 14528468512001 / 276720181168750
  | .S, .S, .S, .S => 123831622072374 / 138360090584375
  | .S, .C, .zero, .zero => 207097007156297 / 4160926528928125
  | .S, .C, .S, .C => 3953829521771828 / 4160926528928125
  | .C, .zero, .S, .zero => 329953521 / 6516129521
  | .C, .zero, .C, .zero => 6186176000 / 6516129521
  | .C, .W, .zero, .zero => 5500787987702753 / 3343870468125000000
  | .C, .W, .S, .zero => 204599338441120811 / 1671935234062500000
  | .C, .W, .S, .W => 3079076295161 / 450352925000000
  | .C, .W, .C, .W => 4154243656037 / 4779689062500
  | .C, .S, .zero, .zero => 207097007156297 / 4160926528928125
  | .C, .S, .C, .S => 3953829521771828 / 4160926528928125
  | .C, .C, .zero, .zero => 10493438435460719 / 57834237656250000
  | .C, .C, .C, .C => 47340799220789281 / 57834237656250000
  | _, _, _, _ => 0

def pStage2Maj2Kernel_W : Mark0 → Mark0 → Mark0 → Mark0 → ℚ
  | .zero, .zero, .zero, .zero => 1
  | .zero, .W, .zero, .W => 1
  | .zero, .S, .zero, .S => 1
  | .zero, .C, .zero, .W => 3111328085 / 66811834397
  | .zero, .C, .zero, .S => 13002014936 / 200435503191
  | .zero, .C, .zero, .C => 305488000 / 343800177
  | .W, .zero, .W, .zero => 1
  | .W, .W, .W, .W => 1
  | .W, .S, .W, .S => 1
  | .W, .C, .W, .zero => 350422456762 / 11350136684073
  | .W, .C, .W, .W => 45269861 / 1188931722
  | .W, .C, .W, .S => 33030055253 / 687887071762
  | .W, .C, .W, .C => 900400 / 1019667
  | .S, .zero, .S, .zero => 1
  | .S, .W, .S, .W => 1
  | .S, .S, .S, .S => 1
  | .S, .C, .zero, .zero => 3696589143 / 35715443423
  | .S, .C, .S, .S => 8036646256 / 964316972421
  | .S, .C, .S, .C => 16159856968 / 18194659857
  | .C, .zero, .W, .zero => 3111328085 / 66811834397
  | .C, .zero, .S, .zero => 13002014936 / 200435503191
  | .C, .zero, .C, .zero => 305488000 / 343800177
  | .C, .W, .zero, .W => 350422456762 / 11350136684073
  | .C, .W, .W, .W => 45269861 / 1188931722
  | .C, .W, .S, .W => 33030055253 / 687887071762
  | .C, .W, .C, .W => 900400 / 1019667
  | .C, .S, .zero, .zero => 3696589143 / 35715443423
  | .C, .S, .S, .S => 8036646256 / 964316972421
  | .C, .S, .C, .S => 16159856968 / 18194659857
  | .C, .C, .zero, .zero => 31251119289088037 / 178662501543993093
  | .C, .C, .zero, .W => 2647026095911058 / 59554167181331031
  | .C, .C, .W, .zero => 2647026095911058 / 59554167181331031
  | .C, .C, .C, .C => 20268004 / 27531009
  | _, _, _, _ => 0

def pStage2Maj2Kernel_S : Mark0 → Mark0 → Mark0 → Mark0 → ℚ
  | .zero, .zero, .zero, .zero => 1
  | .zero, .W, .zero, .W => 1
  | .zero, .S, .zero, .zero => 2417836699473 / 21207573027473
  | .zero, .S, .zero, .S => 18789736328000 / 21207573027473
  | .zero, .C, .zero, .W => 2747165419 / 39090949419
  | .zero, .C, .zero, .C => 36343784000 / 39090949419
  | .W, .zero, .W, .zero => 1
  | .W, .W, .W, .W => 1
  | .W, .S, .W, .zero => 5426608577 / 90834500977
  | .W, .S, .W, .S => 85407892400 / 90834500977
  | .W, .C, .zero, .zero => 13064570907241 / 16203854135668518
  | .W, .C, .W, .zero => 57512098619519 / 736538824348569
  | .W, .C, .W, .W => 45269861 / 1188931722
  | .W, .C, .W, .C => 900400 / 1019667
  | .S, .zero, .zero, .zero => 2417836699473 / 21207573027473
  | .S, .zero, .S, .zero => 18789736328000 / 21207573027473
  | .S, .W, .zero, .W => 5426608577 / 90834500977
  | .S, .W, .S, .W => 85407892400 / 90834500977
  | .S, .S, .S, .S => 1
  | .S, .C, .zero, .zero => 4652930756885 / 28885371310686
  | .S, .C, .S, .S => 1300328113115 / 23633485617834
  | .S, .C, .S, .C => 1922531657924 / 2452531526379
  | .C, .zero, .W, .zero => 2747165419 / 39090949419
  | .C, .zero, .C, .zero => 36343784000 / 39090949419
  | .C, .W, .zero, .zero => 13064570907241 / 16203854135668518
  | .C, .W, .zero, .W => 57512098619519 / 736538824348569
  | .C, .W, .W, .W => 45269861 / 1188931722
  | .C, .W, .C, .W => 900400 / 1019667
  | .C, .S, .zero, .zero => 4652930756885 / 28885371310686
  | .C, .S, .S, .S => 1300328113115 / 23633485617834
  | .C, .S, .C, .S => 1922531657924 / 2452531526379
  | .C, .C, .zero, .zero => 7263005 / 27531009
  | .C, .C, .C, .C => 20268004 / 27531009
  | _, _, _, _ => 0

def pStage2Maj2Kernel_C : Mark0 → Mark0 → Mark0 → Mark0 → ℚ
  | .zero, .zero, .zero, .zero => 1
  | .zero, .W, .zero, .W => 1
  | .zero, .S, .zero, .S => 1
  | .zero, .C, .zero, .W => 17909214326250 / 386566111628147
  | .zero, .C, .zero, .S => 91180328329691 / 1159698334884441
  | .zero, .C, .zero, .C => 1740635272000 / 1989190968927
  | .W, .zero, .W, .zero => 1
  | .W, .W, .W, .W => 1
  | .W, .S, .W, .S => 1
  | .W, .C, .W, .W => 181990219850 / 5223679605309
  | .W, .C, .W, .S => 143001971553 / 1741226535103
  | .W, .C, .W, .C => 900400 / 1019667
  | .S, .zero, .S, .zero => 1
  | .S, .W, .S, .W => 1
  | .S, .S, .S, .S => 1
  | .S, .C, .zero, .zero => 4593886896035 / 388117619301346
  | .S, .C, .S, .S => 54089028339895 / 952652338285122
  | .S, .C, .S, .C => 92076994935892 / 98860148312607
  | .C, .zero, .W, .zero => 17909214326250 / 386566111628147
  | .C, .zero, .S, .zero => 91180328329691 / 1159698334884441
  | .C, .zero, .C, .zero => 1740635272000 / 1989190968927
  | .C, .W, .W, .W => 181990219850 / 5223679605309
  | .C, .W, .S, .W => 143001971553 / 1741226535103
  | .C, .W, .C, .W => 900400 / 1019667
  | .C, .S, .zero, .zero => 4593886896035 / 388117619301346
  | .C, .S, .S, .S => 54089028339895 / 952652338285122
  | .C, .S, .C, .S => 92076994935892 / 98860148312607
  | .C, .C, .zero, .zero => 160111712306164096 / 904485347338858659
  | .C, .C, .zero, .W => 20287811469691 / 517144280925591
  | .C, .C, .W, .zero => 20287811469691 / 517144280925591
  | .C, .C, .W, .W => 837269934480449 / 100498371926539851
  | .C, .C, .C, .C => 20268004 / 27531009
  | _, _, _, _ => 0

def pStage2Maj2Kernel : Mark0 → Mark0 → Mark0 → Mark0 → Mark0 → ℚ
  | .zero => pStage2Maj2Kernel_zero
  | .W => pStage2Maj2Kernel_W
  | .S => pStage2Maj2Kernel_S
  | .C => pStage2Maj2Kernel_C

/-! #### Kernel-verified exact rational properties -/

theorem typeLaw_nonneg : ∀ typ : SlotType, ∀ m : Mark, 0 ≤ typeLaw typ m := by
  decide +kernel

theorem typeLaw_sum : ∀ typ : SlotType, ∑ m : Mark, typeLaw typ m = 1 := by
  decide +kernel

theorem pairLaw_nonneg : ∀ m₁ m₂ : Mark, 0 ≤ pairLaw m₁ m₂ := by
  decide +kernel

theorem pairLaw_sum : ∑ m₁ : Mark, ∑ m₂ : Mark, pairLaw m₁ m₂ = 1 := by
  decide +kernel

/-- All 10 single-site `(z, typ)` kernels used across `F`, `L`, `P`, and root expansions. -/
theorem singleKernel_valid :
    ∀ p ∈ ([(1, SlotType.F), (1 - wRat, .F), (1 - vRat, .F),
            (1, .L), (zPRat, .L),
            (1 - aRat - bRat, .F),
            (1 - aPost .zero - bPost .zero, .F),
            (1 - aPost .W - bPost .W, .L),
            (1 - aPost .S - bPost .S, .L),
            (1 - aPost .C - bPost .C, .L)] : List (ℚ × SlotType)),
      (∀ r out : Mark0, 0 ≤ singleKernel p.1 p.2 r out) ∧
      (∀ r : Mark0, ∑ out : Mark0, singleKernel p.1 p.2 r out = 1) ∧
      (∀ r out : Mark0, singleKernel p.1 p.2 r out ≠ 0 → Mark0.le out r = true) ∧
      (∀ out : Mark0, ∑ r : Mark0, muMix p.1 r * singleKernel p.1 p.2 r out = targetLaw p.2 out) := by
  decide +kernel

theorem stage1Kernel_valid :
    (∀ cat : PairCat, ∀ r out : Mark0, 0 ≤ stage1Kernel cat r out) ∧
    (∀ cat : PairCat, ∀ r : Mark0, ∑ out : Mark0, stage1Kernel cat r out = 1) ∧
    (∀ cat : PairCat, ∀ r out : Mark0, stage1Kernel cat r out ≠ 0 → Mark0.le out r = true) ∧
    (∀ out : Mark0,
      aRat * (∑ r : Mark0, muMinus r * stage1Kernel .WW r out) +
      2 * bRat * (∑ r : Mark0, muPlus r * stage1Kernel .Wbar r out) +
      cPRat * (∑ r : Mark0, muPlus r * stage1Kernel .bar2 r out) = targetLaw .F out) := by
  decide +kernel

theorem fMaj2Kernel_valid :
    (∀ r₁ r₂ out₁ out₂ : Mark0, 0 ≤ fMaj2Kernel r₁ r₂ out₁ out₂) ∧
    (∀ r₁ r₂ : Mark0, ∑ out₁ : Mark0, ∑ out₂ : Mark0, fMaj2Kernel r₁ r₂ out₁ out₂ = 1) ∧
    (∀ r₁ r₂ out₁ out₂ : Mark0, fMaj2Kernel r₁ r₂ out₁ out₂ ≠ 0 →
      Mark0.le out₁ r₁ = true ∧ Mark0.le out₂ r₂ = true) ∧
    (∀ out₁ out₂ : Mark0,
      ∑ r₁ : Mark0, ∑ r₂ : Mark0,
        pairInputLaw wRat 0 (1 - wRat) r₁ r₂ * fMaj2Kernel r₁ r₂ out₁ out₂ =
          fMaj2Target out₁ out₂) := by
  decide +kernel

theorem pUncondMaj2Kernel_valid :
    (∀ r₁ r₂ out₁ out₂ : Mark0, 0 ≤ pUncondMaj2Kernel r₁ r₂ out₁ out₂) ∧
    (∀ r₁ r₂ : Mark0, ∑ out₁ : Mark0, ∑ out₂ : Mark0, pUncondMaj2Kernel r₁ r₂ out₁ out₂ = 1) ∧
    (∀ r₁ r₂ out₁ out₂ : Mark0, pUncondMaj2Kernel r₁ r₂ out₁ out₂ ≠ 0 →
      Mark0.le out₁ r₁ = true ∧ Mark0.le out₂ r₂ = true) ∧
    (∀ out₁ out₂ : Mark0,
      ∑ r₁ : Mark0, ∑ r₂ : Mark0,
        pairInputLaw aRat bRat cPRat r₁ r₂ * pUncondMaj2Kernel r₁ r₂ out₁ out₂ =
          prodTarget .F out₁ out₂) := by
  decide +kernel

theorem pStage2Maj2Kernel_valid :
    ∀ outU : Mark0,
      (∀ r₁ r₂ out₁ out₂ : Mark0, 0 ≤ pStage2Maj2Kernel outU r₁ r₂ out₁ out₂) ∧
      (∀ r₁ r₂ : Mark0, ∑ out₁ : Mark0, ∑ out₂ : Mark0, pStage2Maj2Kernel outU r₁ r₂ out₁ out₂ = 1) ∧
      (∀ r₁ r₂ out₁ out₂ : Mark0, pStage2Maj2Kernel outU r₁ r₂ out₁ out₂ ≠ 0 →
        Mark0.le out₁ r₁ = true ∧ Mark0.le out₂ r₂ = true) ∧
      (∀ out₁ out₂ : Mark0,
        ∑ r₁ : Mark0, ∑ r₂ : Mark0,
          pairInputLaw (aPost outU) (bPost outU) (cPost outU) r₁ r₂ *
            pStage2Maj2Kernel outU r₁ r₂ out₁ out₂ =
            prodTarget (stage2Type outU) out₁ out₂) := by
  decide +kernel

end SquareSite.Comparison.PairType
