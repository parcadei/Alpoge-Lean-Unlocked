module

public import P.SubspaceDivisorData_M61141

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1.DirectionalValuationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {D OrthogonalMatrixSplitting : Type} [Fintype D] [Fintype OrthogonalMatrixSplitting]

def rational_bound_of_scaled_adjoint_pair (b : Bool) (p : Fin 5) (g : PairedRepresentationBounds D OrthogonalMatrixSplitting) : PairedRepresentationBounds D OrthogonalMatrixSplitting :=
  let x := (g.1, g.2.2.1, g.2.1, g.2.2.2)
  let y := (g.2.2.1, g.2.1, g.1, g.2.2.2)
  cond b (![y, g, y, y, x] p) g
lemma pair_transform_involutive (b p) : Function.Involutive (rational_bound_of_scaled_adjoint_pair (D := D) (OrthogonalMatrixSplitting := OrthogonalMatrixSplitting) b p) := by
  intro g; cases b <;> fin_cases p <;> rfl
def sd (b : Bool) : Fin 5 → Bool × Bool :=
  ![(false, false), (true, !b), (false, true), (false, true), (true, false)]
abbrev filtered_power_submodule := (ℕ × ℕ) × (Bool → ℕ)
def eval_eq_zero_of_aeval_eq_zero_of_indep (s : ℕ × ℕ) := min s.1 s.2 / 4
def algebraic_dependence_over_tower (b : Bool) (s : filtered_power_submodule) : Fin 5 → ℕ :=
  ![eval_eq_zero_of_aeval_eq_zero_of_indep s.1 * 4, eval_eq_zero_of_aeval_eq_zero_of_indep s.1 * 4, s.2 (!b), s.1.1 - eval_eq_zero_of_aeval_eq_zero_of_indep s.1 * 4, s.1.2 - eval_eq_zero_of_aeval_eq_zero_of_indep s.1 * 4]
def fiber_support_card (μ : PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule) (b : Bool) (g : PairedRepresentationBounds D OrthogonalMatrixSplitting) : ℝ :=
  ∑ p, ((if (sd b p).1 = (sd b p).2 then 0 else algebraic_dependence_over_tower b (μ (rational_bound_of_scaled_adjoint_pair b p g)) p : ℕ) : ℝ)
def submodule_dimension_bound_of_span (μ : PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule) (b : Bool) : ℝ := ∑ g, fiber_support_card μ b g ^ 2
def opt (μ : PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule) : Bool := decide (submodule_dimension_bound_of_span μ true < submodule_dimension_bound_of_span μ false)
lemma bounded_presentation_mono (s : ℕ × ℕ) : eval_eq_zero_of_aeval_eq_zero_of_indep s * 4 ≤ min s.1 s.2 := by
  exact Nat.div_mul_le_self _ _
lemma optimal_choice_le (μ : PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule) (b : Bool) : submodule_dimension_bound_of_span μ (opt μ) ≤ submodule_dimension_bound_of_span μ b := by
  by_cases h : submodule_dimension_bound_of_span μ true < submodule_dimension_bound_of_span μ false <;> cases b <;> simp [opt, h] <;> linarith
lemma quadratic_form_comparison {c J w s : ℝ} (blo_104 : 0 ≤ J) (hc : J ≤ c) (hw : 0 ≤ w) (hs : 0 ≤ s) (h : s ≤ 4 ∨ w ≤ 4) :
    316 * (8 * c - J + w + s) ^ 2 +
      17 / 2 * ((4 * c) ^ 2 + (3 * c + 5 * J) ^ 2 + 16 * (w ^ 2 + s ^ 2)) ≤
      1279 / 2 * ((4 * c + w) ^ 2 + (4 * c + s) ^ 2) + 10240 := by
  rcases h with h | h <;>
    nlinarith [mul_nonneg blo_104 (sub_nonneg.2 hc), mul_nonneg blo_104 hw, mul_nonneg blo_104 hs,
    mul_nonneg (blo_104.trans hc) blo_104, mul_nonneg (blo_104.trans hc) hw, mul_nonneg (blo_104.trans hc) hs,
    mul_nonneg (sub_nonneg.2 h) hw, mul_nonneg (sub_nonneg.2 h) hs, sq_nonneg (w - 8),
    sq_nonneg (s - 8),
    sq_nonneg c, sq_nonneg w, sq_nonneg s]
lemma energy_le_sum_squares (μ : PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule) :
    4 * submodule_dimension_bound_of_span μ true ≤ ∑ g, 17 / 2 * ((algebraic_dependence_over_tower true (μ g) 1 : ℝ) ^ 2 +
      ((algebraic_dependence_over_tower true (μ g) 2 : ℝ) ^ 2 + 16 * (algebraic_dependence_over_tower true (μ g) 3 : ℝ) ^ 2) +
      16 * (algebraic_dependence_over_tower true (μ g) 4 : ℝ) ^ 2) := by
  have cs (a b c d x : ℝ) (h : x = a + b + c + d) :
      4 * x ^ 2 ≤ 17 / 2 * (a ^ 2 + b ^ 2 + 16 * c ^ 2 + 16 * d ^ 2) := by
    subst h
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - 16 * c), sq_nonneg (a - 16 * d),
      sq_nonneg (b - 16 * c), sq_nonneg (b - 16 * d), sq_nonneg (c - d)]
  rw [submodule_dimension_bound_of_span, Finset.mul_sum]
  refine (Finset.sum_le_sum fun g _ => cs (algebraic_dependence_over_tower true (μ g) 1) (algebraic_dependence_over_tower true (μ (rational_bound_of_scaled_adjoint_pair true 2 g)) 2)
    (algebraic_dependence_over_tower true (μ (rational_bound_of_scaled_adjoint_pair true 3 g)) 3) (algebraic_dependence_over_tower true (μ (rational_bound_of_scaled_adjoint_pair true 4 g)) 4) _ ?_).trans_eq ?_
  · simp [fiber_support_card, Fin.sum_univ_five, sd, rational_bound_of_scaled_adjoint_pair]
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc,
      fun p => (pair_transform_involutive (D := D) (OrthogonalMatrixSplitting := OrthogonalMatrixSplitting) true p).bijective.sum_comp
        fun g => (algebraic_dependence_over_tower true (μ g) p : ℝ) ^ 2]
lemma sum_sq_window_le (μ : PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule)
    (h : ∀ g, ∃ J : ℕ, J ≤ eval_eq_zero_of_aeval_eq_zero_of_indep (μ g).1 ∧ (μ g).2 true + J = 8 * eval_eq_zero_of_aeval_eq_zero_of_indep (μ g).1 ∧
    (μ g).2 false = 3 * eval_eq_zero_of_aeval_eq_zero_of_indep (μ g).1 + 5 * J) : submodule_dimension_bound_of_span μ (opt μ) / 1279 ≤
      (∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (PairedRepresentationBounds D OrthogonalMatrixSplitting) := by
  have mul_106 : 316 * submodule_dimension_bound_of_span μ false + 4 * submodule_dimension_bound_of_span μ true ≤
      ∑ g, (1279 / 2 * (((μ g).1.1 : ℝ) ^ 2 + ((μ g).1.2 : ℝ) ^ 2) + 10240) := by
    refine (add_le_add le_rfl (energy_le_sum_squares μ)).trans ?_
    rw [submodule_dimension_bound_of_span, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    obtain ⟨J, blo_104, h1, h2⟩ := h g
    have := quadratic_form_comparison (c := eval_eq_zero_of_aeval_eq_zero_of_indep (μ g).1) (J := J) (w := ((μ g).1.1 - eval_eq_zero_of_aeval_eq_zero_of_indep (μ g).1 * 4 : ℕ))
      (s := ((μ g).1.2 - eval_eq_zero_of_aeval_eq_zero_of_indep (μ g).1 * 4 : ℕ)) (by positivity) (by exact_mod_cast blo_104) (by positivity)
      (by positivity) (by unfold eval_eq_zero_of_aeval_eq_zero_of_indep; norm_cast; omega)
    simp [fiber_support_card, Fin.sum_univ_five, sd, algebraic_dependence_over_tower, rational_bound_of_scaled_adjoint_pair, h2, show (μ g).2 true = 8 * eval_eq_zero_of_aeval_eq_zero_of_indep (μ g).1 - J by omega,
      Nat.cast_sub (by omega : J ≤ 8 * eval_eq_zero_of_aeval_eq_zero_of_indep (μ g).1),
      Nat.cast_sub ((bounded_presentation_mono (μ g).1).trans (min_le_left _ _)),
      Nat.cast_sub ((bounded_presentation_mono (μ g).1).trans (min_le_right _ _))] at this ⊢
    linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at mul_106
  linarith [optimal_choice_le μ true, optimal_choice_le μ false, (by positivity : (0 : ℝ) ≤ card (PairedRepresentationBounds D OrthogonalMatrixSplitting))]
def lattice_height_data_2 (s : filtered_power_submodule) (f : ℕ) : filtered_power_submodule := (s.1, fun row => cond row (s.2 true) (s.2 false - 5 * f))

lemma translated_coordinate_identity (μ : PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule) (f : PairedRepresentationBounds D OrthogonalMatrixSplitting → ℕ) (b g) :
    fiber_support_card μ b g ≤ fiber_support_card (fun g => lattice_height_data_2 (μ g) (f g)) b g + 5 * f (rational_bound_of_scaled_adjoint_pair b 2 g) := by
  unfold fiber_support_card
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  norm_cast
  cases b <;> simp [Fin.sum_univ_five, sd, algebraic_dependence_over_tower, lattice_height_data_2] <;> omega
lemma valuation_add_sq_le {δ a b : ℝ} (hδ : 0 < δ) : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  nlinarith [mul_nonneg (inv_pos.2 hδ).le (sq_nonneg (δ * a - b)), (by
    linear_combination (δ * a ^ 2 - 2 * a * b) * inv_mul_cancel₀ hδ.ne' :
      δ⁻¹ * (δ * a - b) ^ 2 = δ * a ^ 2 - 2 * a * b + δ⁻¹ * b ^ 2)]
lemma paired_coordinate_estimate {δ : ℝ} (hδ : 0 < δ) (μ : PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule) (f : PairedRepresentationBounds D OrthogonalMatrixSplitting → ℕ)
    (h : ∀ g, ∃ J : ℕ, J ≤ eval_eq_zero_of_aeval_eq_zero_of_indep (μ g).1 ∧ (μ g).2 true + J = 8 * eval_eq_zero_of_aeval_eq_zero_of_indep (μ g).1 ∧
      (μ g).2 false = 3 * eval_eq_zero_of_aeval_eq_zero_of_indep (μ g).1 + 5 * J + 5 * f g) : submodule_dimension_bound_of_span μ (opt μ) / 1279 ≤
      (1 + δ) * ((∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (PairedRepresentationBounds D OrthogonalMatrixSplitting)) +
        (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by
  have shifted_commutator_sandwich_eq_zero := sum_sq_window_le (fun g => lattice_height_data_2 (μ g) (f g)) fun g => by
    obtain ⟨J, h1, h2, h3⟩ := h g
    exact ⟨J, h1, h2, by simp only [lattice_height_data_2, cond_false]; omega⟩
  have mul_106 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => (pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (translated_coordinate_identity μ f (opt fun g => lattice_height_data_2 (μ g) (f g)) g) 2).trans
    (valuation_add_sq_le hδ)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := optimal_choice_le μ (opt fun g => lattice_height_data_2 (μ g) (f g))
  simp only [submodule_dimension_bound_of_span, lattice_height_data_2, Finset.sum_add_distrib, ← Finset.mul_sum, mul_pow,
    fun b => (pair_transform_involutive (D := D) (OrthogonalMatrixSplitting := OrthogonalMatrixSplitting) b 2).bijective.sum_comp fun g => (f g : ℝ) ^ 2]
    at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection ⊢
  nlinarith [mul_106, mul_le_mul_of_nonneg_left shifted_commutator_sandwich_eq_zero (by linarith : (0 : ℝ) ≤ 1 + δ),
    mul_nonneg (by linarith [inv_pos.2 hδ] : (0 : ℝ) ≤ 1 + δ⁻¹)
      (by positivity : (0 : ℝ) ≤ ∑ g, (f g : ℝ) ^ 2)]
end
end Ari_102.PolynomialEliminationData.dedekind_bound_1.DirectionalValuationData
