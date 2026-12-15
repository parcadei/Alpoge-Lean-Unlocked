module

public import P.ClosedFlatFamily_M82827

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace finite_index_family_2

abbrev MarkedLabel := Fin 2 × Bool
abbrev EquivariantResidueModel (g : ℕ) := Fin 2 → Fin g
abbrev PairedFrameCondition (g : ℕ) := Fin 2 × Fin (g + 1) × Fin g
abbrev Moc_101 (g : ℕ) := Fin 2 × Bool × Fin g

variable {g k : ℕ} {Q : Type}

def marked_residue_condition (s : EquivariantResidueModel g) (l : MarkedLabel) : PairedFrameCondition g := (l.1, if l.2 then (s l.1).succ else (s l.1).castSucc, s l.1.rev)

def measure_condition_of_local_transfer (e : Moc_101 g) : PairedFrameCondition g := (e.1, if e.2.1 then Fin.last g else 0, e.2.2)

def marked_label_weight_1 (Q : Type) [DecidableEq Q] (z : MarkedLabel → Q) : ℚ := if ∀ i, z (i, true) = z (i, false) then 1 else 0

def exists_finite_coordinates_of_rel_prime (g : ℕ) (Q : Type) [DecidableEq Q] (x : Moc_101 g → Q) : ℚ :=
  if ∀ i j, x (i, true, j) = x (i, false, j) then 1 else 0

def exists_biquadratic_expansion [Fintype Q] [DecidableEq Q] (B : EquivariantResidueModel g → (MarkedLabel → Q) → ℚ) (x : Moc_101 g → Q) : ℚ :=
  ∑ e : PairedFrameCondition g → Q, if ∀ p, e (measure_condition_of_local_transfer p) = x p then ∏ s, B s fun l => e (marked_residue_condition s l) else 0

def prime_bound_finset_combination (L : Fin 3 → (MarkedLabel → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) (z : MarkedLabel → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if ∀ c, #{i | ω i = c} = τ c then ∏ i, L (ω i) fun l => z l i else 0

def com_108 (L : Fin 3 → (MarkedLabel → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) (M : Finset (Fin k)) (z : MarkedLabel → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ (∀ i ∈ M, ω i = 0) ∧ ∀ i ∉ M, ω i = 0 → ∀ i' ∈ M, i' < i
    then ∏ i ∈ Mᶜ, L (ω i) fun l => z l i else 0

abbrev IntegralityAndDegreeGrowthBounds (g k : ℕ) := EquivariantResidueModel g → Fin 3 → Fin (k + 1)

def bal_100 [Fintype Q] [DecidableEq Q] (L : Fin 3 → (MarkedLabel → Q) → ℚ) (τ : IntegralityAndDegreeGrowthBounds g k) : (Moc_101 g → Fin k → Q) → ℚ :=
  exists_biquadratic_expansion fun s => prime_bound_finset_combination L k fun c => τ s c

def local_derivation_defect_le (g k j A A' : ℕ) : Finset (Fin j → IntegralityAndDegreeGrowthBounds g k) :=
  {τ | (∀ i s, ∑ c, (τ i s c : ℕ) = k) ∧ ∑ i, ∑ s, (τ i s 2 : ℕ) < A ∧ ∑ i, ∑ s, (τ i s 1 : ℕ) < A'}

structure MatrixSplittingConditions [Fintype Q] [DecidableEq Q] (L : Fin 3 → (MarkedLabel → Q) → ℚ) (e b : ℝ) : Prop where
  sum : L 0 + L 1 + L 2 = marked_label_weight_1 Q
  even : ∀ z, ∃ n : ℤ, L 2 z = 2 * n
  small : ∑ z, |(L 1 z : ℝ)| ≤ e
  le_one : e ≤ 1
  one_le : 1 ≤ b
  first : ∑ z, |(L 0 z : ℝ)| ≤ b
  last : ∑ z, |(L 2 z : ℝ)| ≤ b

noncomputable def residue_block_equiv_1 (s : EquivariantResidueModel g) : double_block_equiv := WithLp.toLp 2 fun i => -1 + (2 * (s i : ℝ) + 1) / g

noncomputable def block_equiv_of_measure (e : PairedFrameCondition g) : double_block_equiv :=
  WithLp.toLp 2 fun i => if i = e.1 then -1 + 2 * (e.2.1 : ℝ) / g else -1 + (2 * (e.2.2 : ℝ) + 1) / g

abbrev FiniteSetWithZeroAndFinset (m : ℕ) := Fin 2 → Fin (4 * m + 1)

noncomputable def ball_block_equiv {m : ℕ} (p : FiniteSetWithZeroAndFinset m) : double_block_equiv := WithLp.toLp 2 fun i => (p i : ℝ) / m - 2

def idempotent_glue_mul (m : ℕ) (a b : Bool) : FiniteSetWithZeroAndFinset m := fun i => if ![a, b] i then Fin.last _ else 0

def target {m : ℕ} (α : EquivariantResidueModel (2 * m)) (l : MarkedLabel) : FiniteSetWithZeroAndFinset m := fun i =>
  ⟨if i = l.1 then (if l.2 then α i + 2 * m else α i) else α i + m, by have := (α i).2; split_ifs <;> omega⟩

def split_weight_coordinates {m : ℕ} (e : Moc_101 (2 * m)) : FiniteSetWithZeroAndFinset m := fun i =>
  ⟨if i = e.1 then (if e.2.1 then 3 * m else m) else e.2.2 + m, by have := e.2.2.2; split_ifs <;> omega⟩

def one_le_valuation_of_integral_ratios {a h : ℕ} (s : EquivariantResidueModel (a * h)) : EquivariantResidueModel a := fun i => (s i).divNat

def rescale_ultrascale {a h : ℕ} (e : Moc_101 (a * h)) : Moc_101 a := (e.1, e.2.1, e.2.2.divNat)

def finite_ball_distance_condition {m : ℕ} (d : FiniteSetWithZeroAndFinset m → FiniteSetWithZeroAndFinset m → ℝ) : Prop :=
  ∀ p q, (∀ a b, (p, q) ≠ (idempotent_glue_mul m a b, idempotent_glue_mul m (!a) (!b))) → d p q ≤ dist (ball_block_equiv p) (ball_block_equiv q)

def ball_distance_bound {m : ℕ} (d : FiniteSetWithZeroAndFinset m → FiniteSetWithZeroAndFinset m → ℝ) : ℝ :=
  d (idempotent_glue_mul m true true) (idempotent_glue_mul m false false) + d (idempotent_glue_mul m true false) (idempotent_glue_mul m false true)

end finite_index_family_2

end Ari_102
