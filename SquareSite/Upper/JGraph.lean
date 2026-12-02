module

public import SquareSite.Core.Base
public import SquareSite.FiniteRange.Cluster

/-! # The self-matching graph `J` and intermediate graph `H` on `ℤ²`

`J` is obtained from the square lattice `S = (ℤ², E₄)` by adjoining both diagonals of every
unit square `[x, x+1] × [y, y+1]` with `x + y` even. Its matching lattice `J*` adjoins both
diagonals of every unit square with `x + y` odd, which is `J` shifted by `(1, 0)`.

`H` retains only the diagonals of the odd–odd unit squares (`x` and `y` both odd), so:
- `J → H` deletes diagonals strictly interior to the even–even `2×2` tiles `(2k) + {0,1}²`.
- `H → S` deletes diagonals strictly interior to the odd–odd `2×2` tiles `(2k + (1,1)) + {0,1}²`.
-/

@[expose] public section

namespace SquareSite.Upper

/-- The six neighbours of `z` in `J`: the 4 nearest neighbours plus the 2 diagonals of
the two even-parity unit squares incident to `z`. -/
def jNeighbors (z : Site) : Finset Site :=
  if (z.1 + z.2) % 2 = 0 then
    {(z.1 + 1, z.2), (z.1 - 1, z.2), (z.1, z.2 + 1), (z.1, z.2 - 1),
     (z.1 + 1, z.2 + 1), (z.1 - 1, z.2 - 1)}
  else
    {(z.1 + 1, z.2), (z.1 - 1, z.2), (z.1, z.2 + 1), (z.1, z.2 - 1),
     (z.1 - 1, z.2 + 1), (z.1 + 1, z.2 - 1)}

/-- The matching graph `J*`: `J` with diagonals on odd-parity unit squares instead. -/
def jDualNeighbors (z : Site) : Finset Site :=
  if (z.1 + z.2) % 2 = 0 then
    {(z.1 + 1, z.2), (z.1 - 1, z.2), (z.1, z.2 + 1), (z.1, z.2 - 1),
     (z.1 - 1, z.2 + 1), (z.1 + 1, z.2 - 1)}
  else
    {(z.1 + 1, z.2), (z.1 - 1, z.2), (z.1, z.2 + 1), (z.1, z.2 - 1),
     (z.1 + 1, z.2 + 1), (z.1 - 1, z.2 - 1)}

/-- The intermediate graph `H`: nearest neighbours plus both diagonals of odd–odd unit
squares `[2k+1, 2k+2] × [2l+1, 2l+2]`. -/
def hNeighbors (z : Site) : Finset Site :=
  neighbors z ∪
    if z.1 % 2 = 1 ∧ z.2 % 2 = 1 then {(z.1 + 1, z.2 + 1)}
    else if z.1 % 2 = 0 ∧ z.2 % 2 = 0 then {(z.1 - 1, z.2 - 1)}
    else if z.1 % 2 = 0 ∧ z.2 % 2 = 1 then {(z.1 - 1, z.2 + 1)}
    else {(z.1 + 1, z.2 - 1)}

theorem jNeighbors_step_le {v w : Site} (h : w ∈ jNeighbors v) :
    |w.1 - v.1| ≤ 1 ∧ |w.2 - v.2| ≤ 1 := by
  rcases v with ⟨x, y⟩; rcases w with ⟨u, v⟩
  unfold jNeighbors at h
  split_ifs at h <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h <;>
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩

theorem jNeighbors_symm {v w : Site} : w ∈ jNeighbors v ↔ v ∈ jNeighbors w := by
  rcases v with ⟨x, y⟩; rcases w with ⟨u, v⟩
  constructor <;> intro h <;> unfold jNeighbors at h ⊢ <;>
    split_ifs at h ⊢ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢ <;>
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    omega

theorem jDualNeighbors_symm {v w : Site} : w ∈ jDualNeighbors v ↔ v ∈ jDualNeighbors w := by
  rcases v with ⟨x, y⟩; rcases w with ⟨u, v⟩
  constructor <;> intro h <;> unfold jDualNeighbors at h ⊢ <;>
    split_ifs at h ⊢ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢ <;>
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    omega

theorem hNeighbors_symm {v w : Site} : w ∈ hNeighbors v ↔ v ∈ hNeighbors w := by
  rcases v with ⟨x, y⟩; rcases w with ⟨u, v⟩
  constructor <;> intro h <;> unfold hNeighbors neighbors at h ⊢ <;>
    split_ifs at h ⊢ <;>
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢ <;>
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;>
    omega

theorem neighbors_subset_hNeighbors (z : Site) : neighbors z ⊆ hNeighbors z :=
  Finset.subset_union_left

theorem hNeighbors_subset_jNeighbors (z : Site) : hNeighbors z ⊆ jNeighbors z := by
  rcases z with ⟨x, y⟩
  rintro ⟨u, v⟩ hw
  unfold hNeighbors neighbors at hw
  unfold jNeighbors
  split_ifs at hw ⊢ <;>
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hw ⊢ <;>
    rcases hw with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;>
    omega

theorem jNeighbors_shift_dual {v w : Site} :
    w ∈ jDualNeighbors v ↔ (w.1 + 1, w.2) ∈ jNeighbors (v.1 + 1, v.2) := by
  rcases v with ⟨x, y⟩; rcases w with ⟨u, v⟩
  constructor <;> intro h <;> simp only [jDualNeighbors, jNeighbors] at h ⊢ <;>
    split_ifs at h ⊢ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢ <;>
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    omega

theorem jNeighbors_swap {v w : Site} :
    w ∈ jNeighbors v ↔ (w.2, w.1) ∈ jNeighbors (v.2, v.1) := by
  rcases v with ⟨x, y⟩; rcases w with ⟨u, v⟩
  constructor <;> intro h <;> unfold jNeighbors at h ⊢ <;>
    split_ifs at h ⊢ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢ <;>
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    omega

/-- Automorphism group element for `J`: `(flip, shift)` acting as
`(x, y) ↦ ((if flip then -x else x) + shift.1, y + shift.2)`, where
`(shift.1 + shift.2) % 2 = if flip then 1 else 0`. -/
structure JAut where
  flip : Bool
  shift : Site
  parity : (shift.1 + shift.2) % 2 = if flip then 1 else 0

namespace JAut

def apply (g : JAut) (z : Site) : Site :=
  ((if g.flip then -z.1 else z.1) + g.shift.1, z.2 + g.shift.2)

def inv (g : JAut) : JAut :=
  ⟨g.flip, (if g.flip then g.shift.1 else -g.shift.1, -g.shift.2), by
    rcases g with ⟨gf, ⟨gx, gy⟩, gp⟩
    cases gf <;> simp at gp ⊢ <;> omega⟩

def comp (g h : JAut) : JAut :=
  ⟨xor g.flip h.flip,
   ((if g.flip then -h.shift.1 else h.shift.1) + g.shift.1, h.shift.2 + g.shift.2), by
    rcases g with ⟨gf, ⟨gx, gy⟩, gp⟩
    rcases h with ⟨hf, ⟨hx, hy⟩, hp⟩
    cases gf <;> cases hf <;> simp at gp hp ⊢ <;> omega⟩

/-- An automorphism sending `t` to `(0, 0)`. -/
def toOrigin (t : Site) : JAut :=
  if h : (t.1 + t.2) % 2 = 0 then
    ⟨false, (-t.1, -t.2), by simp; omega⟩
  else
    ⟨true, (t.1, -t.2), by simp; omega⟩

theorem apply_inv (g : JAut) (z : Site) : g.apply (g.inv.apply z) = z := by
  rcases g with ⟨gf, ⟨gx, gy⟩, _⟩; rcases z with ⟨x, y⟩
  cases gf <;> simp [apply, inv]

theorem inv_apply (g : JAut) (z : Site) : g.inv.apply (g.apply z) = z := by
  rcases g with ⟨gf, ⟨gx, gy⟩, _⟩; rcases z with ⟨x, y⟩
  cases gf <;> simp [apply, inv]

theorem apply_injective (g : JAut) : Function.Injective g.apply :=
  Function.LeftInverse.injective (inv_apply g)

theorem apply_comp (g h : JAut) (z : Site) : (g.comp h).apply z = g.apply (h.apply z) := by
  rcases g with ⟨gf, ⟨gx, gy⟩, _⟩; rcases h with ⟨hf, ⟨hx, hy⟩, _⟩; rcases z with ⟨x, y⟩
  cases gf <;> cases hf <;> simp [apply, comp] <;> omega

theorem toOrigin_self (t : Site) : (toOrigin t).apply t = (0, 0) := by
  rcases t with ⟨tx, ty⟩
  unfold toOrigin
  split_ifs <;> simp [apply]

theorem apply_jNeighbors (g : JAut) {v w : Site} :
    w ∈ jNeighbors v ↔ g.apply w ∈ jNeighbors (g.apply v) := by
  rcases g with ⟨gf, ⟨gx, gy⟩, gp⟩; rcases v with ⟨x, y⟩; rcases w with ⟨u, v⟩
  constructor <;> intro h <;> cases gf <;> simp [apply, jNeighbors] at gp h ⊢ <;>
    split_ifs at h ⊢ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢ <;>
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    omega

end JAut

end SquareSite.Upper
