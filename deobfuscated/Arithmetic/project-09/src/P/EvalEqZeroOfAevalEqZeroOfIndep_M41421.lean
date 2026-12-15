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
lemma pair_transform_involutive (b p) : Function.Involutive (rational_bound_of_scaled_adjoint_pair (D := D) (OrthogonalMatrixSplitting := OrthogonalMatrixSplitting) b p) := fun g => by
  cases b <;> fin_cases p <;> rfl
def sd (b : Bool) : Fin 5 → Bool × Bool := ![(false, false), (true, !b), (false, true), (false, true), (true, false)]
abbrev filtered_power_submodule := (ℕ × ℕ) × (Bool → ℕ)
def eval_eq_zero_of_aeval_eq_zero_of_indep (s : ℕ × ℕ) := min s.1 s.2 / 4
def algebraic_dependence_over_tower (b : Bool) (s : filtered_power_submodule) : Fin 5 → ℕ := ![eval_eq_zero_of_aeval_eq_zero_of_indep s.1 * 4, eval_eq_zero_of_aeval_eq_zero_of_indep s.1 * 4, s.2 (!b), s.1.1 - eval_eq_zero_of_aeval_eq_zero_of_indep s.1 * 4, s.1.2 - eval_eq_zero_of_aeval_eq_zero_of_indep s.1 * 4]
def fiber_support_card (μ : PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule) (b : Bool) (g : PairedRepresentationBounds D OrthogonalMatrixSplitting) : ℝ :=
  ∑ p, ((if (sd b p).1 = (sd b p).2 then 0 else algebraic_dependence_over_tower b (μ (rational_bound_of_scaled_adjoint_pair b p g)) p : ℕ) : ℝ)
def submodule_dimension_bound_of_span (μ : PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule) (b : Bool) : ℝ := ∑ g, fiber_support_card μ b g ^ 2
def opt (μ : PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule) : Bool := decide (submodule_dimension_bound_of_span μ true < submodule_dimension_bound_of_span μ false)
lemma bounded_presentation_mono (s : ℕ × ℕ) : eval_eq_zero_of_aeval_eq_zero_of_indep s * 4 ≤ min s.1 s.2 := Nat.div_mul_le_self ..
lemma optimal_choice_le (μ : PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule) (b : Bool) : submodule_dimension_bound_of_span μ (opt μ) ≤ submodule_dimension_bound_of_span μ b := by
  by_cases h : submodule_dimension_bound_of_span μ true < submodule_dimension_bound_of_span μ false <;> cases b <;> simp only [opt, h, decide_true, decide_false] <;> linarith

lemma quadratic_form_comparison {c J w s : ℝ} (blo_104 : 0 ≤ J) (hc : J ≤ c) (hw : 0 ≤ w) (hs : 0 ≤ s) (h : s ≤ 4 ∨ w ≤ 4) :
    316 * (8 * c - J + w + s) ^ 2 + 17 / 2 * ((4 * c) ^ 2 + (3 * c + 5 * J) ^ 2 + 16 * (w ^ 2 + s ^ 2)) ≤
      1279 / 2 * ((4 * c + w) ^ 2 + (4 * c + s) ^ 2) + 10240 := by
  have h0 : 0 ≤ c := by linarith
  have a1 : (8 * c - J + w + s) ^ 2 ≤ (8 * c + w + s) ^ 2 - 12 * c * J := by
    nlinarith [mul_nonneg blo_104 (by linarith : 0 ≤ 4 * c + 2 * (w + s) - J)]
  have a2 : (3 * c + 5 * J) ^ 2 ≤ 12 * c ^ 2 + 64 * c * J := by
    nlinarith [mul_nonneg blo_104 (sub_nonneg.2 hc), mul_nonneg blo_104 h0]
  have a3 : 2 * (w * s) ≤ (w ^ 2 + s ^ 2) / 2 + 32 := by
    rcases h with h | h <;> nlinarith [sq_nonneg (w - 2 * s), sq_nonneg (s - 2 * w)]
  nlinarith [mul_nonneg h0 blo_104, mul_nonneg h0 hw, mul_nonneg h0 hs, sq_nonneg w, sq_nonneg s, sq_nonneg c]

lemma energy_le_sum_squares (μ : PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule) : 4 * submodule_dimension_bound_of_span μ true ≤ ∑ g, 17 / 2 * ((algebraic_dependence_over_tower true (μ g) 1 : ℝ) ^ 2 +
    ((algebraic_dependence_over_tower true (μ g) 2 : ℝ) ^ 2 + 16 * (algebraic_dependence_over_tower true (μ g) 3 : ℝ) ^ 2) + 16 * (algebraic_dependence_over_tower true (μ g) 4 : ℝ) ^ 2) := by
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← (pair_transform_involutive true 2).bijective.sum_comp (fun g => _ + _),
    ← (pair_transform_involutive true 4).bijective.sum_comp (fun g => _ * _)]
  simp only [← sum_add_distrib, mul_sum, submodule_dimension_bound_of_span, fiber_support_card]
  refine sum_le_sum fun g _ => ?_
  simp [Fin.sum_univ_five, sd, rational_bound_of_scaled_adjoint_pair]
  generalize (algebraic_dependence_over_tower _ _ 1 : ℝ) = x, (algebraic_dependence_over_tower _ _ 2 : ℝ) = y, (algebraic_dependence_over_tower _ _ 3 : ℝ) = u, (algebraic_dependence_over_tower _ _ 4 : ℝ) = v
  nlinarith [sq_nonneg (x - y), sq_nonneg (u - v),
    sq_nonneg (x - 16 * u), sq_nonneg (x - 16 * v), sq_nonneg (y - 16 * u), sq_nonneg (y - 16 * v)]

lemma sum_sq_window_le (μ : PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule) (h : ∀ g, ∃ J : ℕ, J ≤ eval_eq_zero_of_aeval_eq_zero_of_indep (μ g).1 ∧ (μ g).2 true + J = 8 * eval_eq_zero_of_aeval_eq_zero_of_indep (μ g).1 ∧
    (μ g).2 false = 3 * eval_eq_zero_of_aeval_eq_zero_of_indep (μ g).1 + 5 * J) : submodule_dimension_bound_of_span μ (opt μ) / 1279 ≤
      (∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (PairedRepresentationBounds D OrthogonalMatrixSplitting) := by
  have h2 : 316 * submodule_dimension_bound_of_span μ false + 4 * submodule_dimension_bound_of_span μ true ≤
      ∑ g, (1279 / 2 * (((μ g).1.1 : ℝ) ^ 2 + ((μ g).1.2 : ℝ) ^ 2) + 10240) := by
    refine (add_le_add_right (energy_le_sum_squares μ) _).trans ?_
    rw [submodule_dimension_bound_of_span, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    obtain ⟨J, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := h g
    have h_loc_2074 : ((μ g).2 true : ℝ) = 8 * eval_eq_zero_of_aeval_eq_zero_of_indep (μ g).1 - J := by rw [eq_sub_iff_add_eq]; exact_mod_cast deriv_eq_sub_base_value
    have shifted_commutator_sandwich_eq_zero := bounded_presentation_mono (μ g).1
    have mul_106 : min _ _ < eval_eq_zero_of_aeval_eq_zero_of_indep (μ g).1 * 4 + 4 := Nat.lt_div_mul_add (by omega)
    simp [fiber_support_card, Fin.sum_univ_five, sd, rational_bound_of_scaled_adjoint_pair, algebraic_dependence_over_tower, h_loc_2074, tensor_valuation_bound]
    generalize eval_eq_zero_of_aeval_eq_zero_of_indep (μ g).1 = c, (μ g).1.1 = a, (μ g).1.2 = b at *
    obtain ⟨w, rfl⟩ : ∃ w, a = c * 4 + w := ⟨a - c * 4, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ w, b = c * 4 + w := ⟨b - c * 4, by omega⟩
    simp only [Nat.add_sub_cancel_left]; push_cast
    linarith [quadratic_form_comparison J.cast_nonneg (Nat.cast_le.2 derivation_coordinate_eq_sum) w.cast_nonneg s.cast_nonneg (by norm_cast; omega)]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h2
  have : (0 : ℝ) ≤ card (PairedRepresentationBounds D OrthogonalMatrixSplitting) := by positivity
  linarith [optimal_choice_le μ false, optimal_choice_le μ true]

def lattice_height_data_2 (s : filtered_power_submodule) (f : ℕ) : filtered_power_submodule := (s.1, fun row => cond row (s.2 true) (s.2 false - 5 * f))

lemma translated_coordinate_identity (μ : PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule) (f : PairedRepresentationBounds D OrthogonalMatrixSplitting → ℕ) (b g) :
    fiber_support_card μ b g ≤ fiber_support_card (fun g => lattice_height_data_2 (μ g) (f g)) b g + 5 * f (rational_bound_of_scaled_adjoint_pair b 2 g) := by
  unfold fiber_support_card
  norm_cast
  cases b <;> simp [Fin.sum_univ_five, sd, algebraic_dependence_over_tower, lattice_height_data_2] <;> omega
lemma valuation_add_sq_le {δ a b : ℝ} (hδ : 0 < δ) : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  have := mul_nonneg (inv_pos.2 hδ).le (sq_nonneg (δ * a - b))
  have e : δ⁻¹ * (δ * a - b) ^ 2 = δ * a ^ 2 - 2 * a * b + δ⁻¹ * b ^ 2 := by field_simp; ring
  linarith
lemma paired_coordinate_estimate {δ : ℝ} (hδ : 0 < δ) (μ : PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule) (f : PairedRepresentationBounds D OrthogonalMatrixSplitting → ℕ)
    (h : ∀ g, ∃ J : ℕ, J ≤ eval_eq_zero_of_aeval_eq_zero_of_indep (μ g).1 ∧ (μ g).2 true + J = 8 * eval_eq_zero_of_aeval_eq_zero_of_indep (μ g).1 ∧
      (μ g).2 false = 3 * eval_eq_zero_of_aeval_eq_zero_of_indep (μ g).1 + 5 * J + 5 * f g) : submodule_dimension_bound_of_span μ (opt μ) / 1279 ≤
      (1 + δ) * ((∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (PairedRepresentationBounds D OrthogonalMatrixSplitting)) +
        (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by
  obtain ⟨μ', hμ'⟩ : ∃ μ' : PairedRepresentationBounds D OrthogonalMatrixSplitting → filtered_power_submodule, μ' = fun g => lattice_height_data_2 (μ g) (f g) := ⟨_, rfl⟩
  have h1 := sum_sq_window_le μ' fun g => by
    obtain ⟨J, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := h g
    exact ⟨J, by simpa [hμ', lattice_height_data_2] using derivation_coordinate_eq_sum, by simpa [hμ', lattice_height_data_2] using deriv_eq_sub_base_value, by simp [hμ', lattice_height_data_2, tensor_valuation_bound]⟩
  have h2 : submodule_dimension_bound_of_span μ (opt μ') ≤ (1 + δ) * submodule_dimension_bound_of_span μ' (opt μ') + (1 + δ⁻¹) * (25 * ∑ g, (f g : ℝ) ^ 2) := by
    rw [← (pair_transform_involutive (opt μ') 2).bijective.sum_comp fun g => (f g : ℝ) ^ 2]
    simp only [submodule_dimension_bound_of_span, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => le_trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (hμ' ▸ translated_coordinate_identity μ f _ g) 2) ((valuation_add_sq_le hδ).trans (le_of_eq (by ring)))
  have h3 : 0 ≤ (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + δ)
  simp only [show ∀ g, (μ' g).1 = (μ g).1 from fun g => by rw [hμ']; rfl] at h4
  linarith [optimal_choice_le μ (opt μ')]

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1.DirectionalValuationData
