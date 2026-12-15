import P.ExistsUniformValuationBoundOfIsAlgebra_M95527

section

noncomputable section
namespace w_arith
open translated_modular_norm

def block_size_condition (blockSize_1 : ℕ → ℕ) : Prop :=
  (∀ k, k ^ 2 ≤ blockSize_1 k) ∧
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k →
      Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → DifferentialHypotheses (ι × Fin d) (κ × Fin d) Unit n s (blockSize_1 k) J₀ Q →
    uniform_parameter_bounds d ι κ n s k J₀ ((Q + 1) * blockSize_1 k)

theorem successors_le_common_bound {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    Fintype.card (IntegralLieBracketBasis r) ≤ pow_mul_unit_identity d r s l m κ ∧ 7 ≤ pow_mul_unit_identity d r s l m κ ∧ d + 1 ≤ pow_mul_unit_identity d r s l m κ ∧ m + 1 ≤
        pow_mul_unit_identity d r s l m κ := by
  have h1 : m + 1 ≤ cross_ratios_in_subfield m * (l + s + 1) + configuration_permutation_subgroup d κ (d + 1) := by
    have : m + 1 ≤ cross_ratios_in_subfield m := by unfold cross_ratios_in_subfield; nlinarith
    nlinarith [Nat.zero_le (configuration_permutation_subgroup d κ (d + 1)), Nat.zero_le (cross_ratios_in_subfield m * (l + s))]
  have h2 : 4 ≤ r ^ 2 := by nlinarith
  have h3 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h4 : Fintype.card (IntegralLieBracketBasis r) = 11 + (3 + 3 * (r ^ 2 + 1)) := by simp
  obtain ⟨X, hX⟩ : ∃ X, X = cross_ratios_in_subfield m * (l + s + 1) + configuration_permutation_subgroup d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r ^ 2 := ⟨_, rfl⟩
  rw [pow_mul_unit_identity, h4, h3, ← hX, ← hy]
  rw [← hX] at h1
  rw [← hy] at h2
  have h5 : 100 * d * (y * y) ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_right _ (by omega)
  have abv_100 : y * y ≤ d * (y * y) := Nat.le_mul_of_pos_left _ hd
  have h7 : d ≤ d * (y * y) := Nat.le_mul_of_pos_right _ (by positivity)
  have h_loc_9582 : X ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_left _ (by positivity)
  have h_loc_102 : 4 * y ≤ y * y := Nat.mul_le_mul_right _ h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem two_le_height_degree_bound (d t : ℕ) : 2 ≤ height_degree_bound_3 d t := by
  have : 0 < 2 ^ (d + 2) := by positivity
  unfold height_degree_bound_3
  nlinarith

theorem logarithmic_radical_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement_1.logarithmicRadical_1 x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
      (Nat.cast_nonneg _)

theorem vanishing_of_opposite_linear_forms (ε A : ℝ) : AbcStatement_1.EtaleSolution 0 ε A := fun F _ _ h => absurd h Module.finrank_pos.ne'

end w_arith
