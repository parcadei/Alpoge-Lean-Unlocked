module

public import P.WeightedLinearCombinationBound_M31534
public import P.QuadraticFormSubLe_M88238
import P.EventuallyResidueBoundFive_M44211

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

theorem half_support_integral_estimate_1 (C : ClosedFlatFamily) {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (y : V → double_block_equiv) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {h_loc_230 j h G : ℝ} (parameter_pos_1 : 0 < h_loc_230) (hj : 0 ≤ j)
    (hG : Flat.half_support_integral y ≤ G) (hne_106 : 0 < G) (h_loc_3150 : WronskianValuationBounds T y (C.F.val (is_term_eval_section T y) - h_loc_230) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (z : ℕ → WeightedFiniteSets V) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (is_term_eval_section (exists_bounded_integer_kernel_generators T (z ℓ).exists_ring_model_of_product_independence) y) - is_algebraic_of_mem_adjoin_1 C.F.toMonotoneTensorFunctional ℓ G (exists_bounded_integer_kernel_generators T (z ℓ).exists_ring_model_of_product_independence) y) ≤
      h + j := by
  have _ : Nonempty V := ⟨t⟩
  obtain ⟨w, hw⟩ := WeightedFiniteSets.finite_family_comparison fun ℓ : S => z ℓ
  obtain ⟨ord, h_loc_11950, ht⟩ := FiniteIntegral.valuation_aeval_bound t
  have exists_linear_derivation_matrix : FiniteIntegral.weighted_flat_condition (exists_bounded_integer_kernel_generators T w.exists_ring_model_of_product_independence) y ord (h + 0) (j + 0)
      {F | C.F.val (is_term_eval_section (exists_bounded_integer_kernel_generators T w.exists_ring_model_of_product_independence) y) - h_loc_230 ≤ F.val (is_term_eval_section (exists_bounded_integer_kernel_generators T w.exists_ring_model_of_product_independence) y)} := by
    refine (FiniteIntegral.exists_weighted_differential_bound h_loc_11950 ht A hA (fun F hF => h_loc_3150 F ?_) hh).exists_bounded_integer_kernel_generators (FiniteIntegral.weighted_flat_condition_zero h_loc_11950 w) h0 w.model_ne_zero_of_coeff_ne_zero
    rw [Set.mem_ofPred_eq, C.F.mul _ _ y h0 w.model_ne_zero_of_coeff_ne_zero, F.mul _ _ y h0 w.model_ne_zero_of_coeff_ne_zero, FiniteIntegral.section_evaluation_eq_value F C.F] at hF
    linarith
  rw [add_zero, add_zero] at exists_linear_derivation_matrix
  refine le_trans (sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg ℓ))
    (exists_linear_derivation_matrix.positive_support_estimate C (hT.exists_bounded_integer_kernel_generators w.finite_monomial_family_bound) (siegel_product_ne_zero h0 w.model_ne_zero_of_coeff_ne_zero) parameter_pos_1 hj hG hne_106 hS)
  exact FiniteIntegral.tensor_functional_comparison (hS ℓ hℓ) ((C.F.eval_eq_half_support_integral y).trans_le hG) hne_106 hw h0 ⟨ℓ, hℓ⟩

theorem inertia_action_of_finite_order (C : ClosedFlatFamily) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime) (y : V → double_block_equiv) {G : ℝ} (hG : Flat.half_support_integral y ≤ G)
    (hne_106 : 0 < G) : SublatticeShiftAndTailConditions C.F.toMonotoneTensorFunctional ℓ G y := by
  intro z
  let one : (V → Unit) → ℚ := finite_product_integrality univ
  have bounded_field_representation_one : ∀ x, one x = 1 := fun x => by simp [one, finite_product_integrality]
  have h_loc_3150 : WronskianValuationBounds one y (C.F.val (is_term_eval_section one y) - 1) (Real.log (univ : Finset Unit).card - 0) := fun F _ => by
    simpa using differential_order_of_product (M := Unit) F univ_nonempty y
  have hA := half_support_integral_estimate_1 C (integral_finset_construction _) (finite_assignment_bound _) y (Classical.arbitrary V) univ (fun _ _ => mem_univ _)
    (h := 0) one_pos le_rfl hG hne_106 h_loc_3150 (fun a => by simp [finite_product_integrality]) {ℓ} (by simpa) fun _ => z
  have he : rational_weight_compatibility (exists_bounded_integer_kernel_generators one z.exists_ring_model_of_product_independence) z.exists_ring_model_of_product_independence :=
    rational_weight_compatibility.finite_blowup_sequence_of_relation (fun _ => Equiv.punitProd _) fun x => by simp [exists_bounded_integer_kernel_generators, bounded_field_representation_one]
  have hd := FiniteIntegral.tensor_functional_bound_congr hℓ ((C.F.eval_eq_half_support_integral y).trans_le hG) hne_106 he z.model_ne_zero_of_coeff_ne_zero
  rw [sum_singleton, add_zero, ← FiniteIntegral.tensor_functional_bound_1, hd, FiniteIntegral.tensor_functional_bound_1] at hA
  exact sub_nonpos.1 (nonpos_of_mul_nonpos_right hA (Real.log_pos (by exact_mod_cast hℓ.one_lt)))

theorem half_support_integral_estimate (C : ClosedFlatFamily) {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (y : V → double_block_equiv) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {h_loc_230 j h G : ℝ} (parameter_pos_1 : 0 < h_loc_230) (hj : 0 ≤ j)
    (hG : Flat.half_support_integral y ≤ G) (hne_106 : 0 < G) (h_loc_3150 : WronskianValuationBounds T y (C.F.val (is_term_eval_section T y) - h_loc_230) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (is_term_eval_section T y) - tensor_functional_estimate_1 C.F.toMonotoneTensorFunctional ℓ G T y) ≤ h + j := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, hεδ⟩ := exists_pos_mul_lt hδ (∑ ℓ ∈ S, Real.log ℓ)
  have hz (ℓ : ℕ) : ∃ z : WeightedFiniteSets V, is_algebraic_of_mem_adjoin_1 C.F.toMonotoneTensorFunctional ℓ G (exists_bounded_integer_kernel_generators T z.exists_ring_model_of_product_independence) y - C.F.val (is_term_eval_section z.exists_ring_model_of_product_independence y) <
      tensor_functional_estimate_1 C.F.toMonotoneTensorFunctional ℓ G T y + ε := by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Real.lt_sInf_add_pos
      (s := {r | ∃ z : WeightedFiniteSets V, r = is_algebraic_of_mem_adjoin_1 C.F.toMonotoneTensorFunctional ℓ G (exists_bounded_integer_kernel_generators T z.exists_ring_model_of_product_independence) y - C.F.val (is_term_eval_section z.exists_ring_model_of_product_independence y)})
      ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ hε
    exact ⟨z, hz⟩
  choose z hz using hz
  have hsum : ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (is_term_eval_section T y) - tensor_functional_estimate_1 C.F.toMonotoneTensorFunctional ℓ G T y) ≤ ∑ ℓ ∈ S, (Real.log ℓ *
      (C.F.val (is_term_eval_section (exists_bounded_integer_kernel_generators T (z ℓ).exists_ring_model_of_product_independence) y) - is_algebraic_of_mem_adjoin_1 C.F.toMonotoneTensorFunctional ℓ G (exists_bounded_integer_kernel_generators T (z ℓ).exists_ring_model_of_product_independence) y) + Real.log ℓ * ε) := by
    refine sum_le_sum fun ℓ _ => ?_
    rw [← mul_add, C.F.mul _ _ y h0 (z ℓ).model_ne_zero_of_coeff_ne_zero]
    exact mul_le_mul_of_nonneg_left (by linarith [hz ℓ]) (Real.log_natCast_nonneg ℓ)
  rw [sum_add_distrib, ← sum_mul] at hsum
  linarith [half_support_integral_estimate_1 C hT h0 y t A hA parameter_pos_1 hj hG hne_106 h_loc_3150 hh S hS z]

def _root_.Ari_102.ClosedFlatFamily.normalized_flat_functional (C : ClosedFlatFamily) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime) (y : V → double_block_equiv)
    (hy : 0 < Flat.half_support_integral y) : BoundedTensorFunctional V :=
  FiniteConfigurations.normalized_flat_functional hℓ (C.F.eval_eq_half_support_integral y).le hy (inertia_action_of_finite_order C hℓ y le_rfl hy)

end Ari_102.FiniteConfigurations
