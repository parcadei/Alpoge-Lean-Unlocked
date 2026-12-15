import P.EvenThetaRootOfUnityWitnesses_M56085
import P.ExistsMaximalIdealOfValuation_M21504
import P.HomogeneousRelationsChangeBasis_M56365
import P.TendstoOfFlatValuationTransfer_M35207
import P.ExistsBoundedConjugateFields_M84326

set_option autoImplicit false
namespace UniformBounds_1.AlgebraicSubextensions
open Submodule Set UniformBounds_1.IndependentFieldGenerators
open scoped Pointwise

theorem val {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] {q : ℕ} {C C₁ : R →+ R} (lin : ∀ a b, C (a ^ (q + 1) * b) = a * C b) {u : κ → R} {φ : Ω → R}
    (exists_iterate_close_to_constant : ∀ (c : Ω) (α : κ → Fin (q + 1)), C (c • ∏ i, u i ^ (α i).1) = if ∀ i, (α i).1 + 1 = q + 1 then φ c else 0) (h_loc_16609 : ∀ a b, C₁ (a ^ (q + 1) * b) = a * C₁ b) {ω : R}
    (assemble_modular_levels : ∀ g, C₁ (g * ω) = C g * ω) (wei_121 : ω ≠ 0) {P : MvPolynomial κ Ω} (l : P.totalDegree < q + 1) {β : κ →₀ ℕ} (m : β ∈ P.support) (f : R) (c : Ω) :
    C₁ (c • (P.coeff β)⁻¹ • ((f / ω) ^ (q + 1) * (MvPolynomial.aeval u P * (∏ b, u b ^ (q - β b)) * ω))) = φ c * f := by
  rw [smul_smul, ← mul_smul_comm, h_loc_16609, ← smul_mul_assoc, assemble_modular_levels, smul_aeval_mul_prod_eq_sum, map_sum, Finset.sum_eq_single_of_mem β m fun γ m' ne => ?_]
  · rw [Finset.prod_congr rfl fun b _ => congrArg (u b ^ ·) (Nat.add_sub_cancel' (norm_map_det_le_factorial_mul_pow l m b)), top exists_iterate_close_to_constant, inv_mul_cancel_right₀ (MvPolynomial.mem_support_iff.1 m),
      mul_left_comm, div_mul_cancel₀ _ wei_121]
  · obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 ne
    exact exists_common_exceptional_integer lin exists_iterate_close_to_constant _ (fun b => γ b + (q - β b)) b (mod_shift_ne_of_ne (norm_map_det_le_factorial_mul_pow l m' b) (norm_map_det_le_factorial_mul_pow l m b) hb)

theorem intermediate_field_poly_condition_holds : UniformBounds_1.intermediate_field_polynomial_condition_9 := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C hp f₀ fr hC M n b l N x s X e h θ d m c a q j J is_term_eval_section tr d0 m0 ha hq blo_104 hl H
  obtain ⟨C₀, h₀⟩ := ValuedFieldExtensions_3.DifferentialGeneratingSystem.valuation_extension_condition_holds_3 p k Ω _ _ _ hp f₀
  have homogeneous_relations_change_basis := ValuedFieldExtensions_3.DifferentialGeneratingSystem.homogeneous_relations_change_basis p k R _ _ _ hp fr C
  obtain ⟨Q, eq⟩ : ∃ Q, Q = m * (c * a + 1) * j := ⟨_, rfl⟩
  rw [← eq] at hq
  subst hq
  obtain ⟨-, ch, number_field_evaluation_estimate⟩ := is_term_eval_section
  have E : span Ω {θ ^ a} * map_aeval_eq_zero_of_ker_le Ω s * map_aeval_eq_zero_of_ker_le Ω x ^ a ≤ span Ω ({θ ^ a} * range s * range (X ^ (l + 2)) * ((map_aeval_eq_zero_of_ker_le Ω x ^ N :) : Set R)) := by
    rw [← span_mul_span, ← span_mul_span, ← span_mul_span, span_eq, mul_assoc (span Ω {θ ^ a} * span Ω (range s))]
    exact mul_le_mul' le_rfl (ha ▸ number_field_evaluation_estimate)
  have summand_witt_lift : ∀ {z}, z ∈ range x → z ∈ map_aeval_eq_zero_of_ker_le Ω x := fun z => subset_span z
  have exists_transformed_matrix_data : span Ω {θ} * map_aeval_eq_zero_of_ker_le Ω x ≤ map_aeval_eq_zero_of_ker_le Ω s ^ c := by
    rw [map_aeval_eq_zero_of_ker_le, span_mul_span, span_le]
    rintro _ ⟨_, rfl, _, ⟨i, rfl⟩, rfl⟩
    exact tr i
  intro f hf
  refine lead hC.lin (fun f m₀ => ?_) f (E hf)
  obtain ⟨_, m₁, v, mv, rfl⟩ := Set.mem_mul.1 m₀
  obtain ⟨_, m₂, _, ⟨i, rfl⟩, rfl⟩ := Set.mem_mul.1 m₁
  obtain ⟨_, m₃, _, ⟨z, rfl⟩, rfl⟩ := Set.mem_mul.1 m₂
  rw [mem_singleton_iff.1 m₃]
  obtain ⟨-, mem_span_variables_of_constant_coeff_zero, mul_idempotent_both, o, s0, local_congruence_of_intertwining, sum_range_double_even_odd⟩ := ch i
  obtain ⟨P, γ, A, B, mγ, lt, hB, hA, ad_commutes_with_local_operators⟩ := H i
  have weighted_idempotent_presentation : ValuedFieldExtensions_3.DifferentialGeneratingSystem.exists_section_derivative_matrix D (Sum.elim (algebraMap Ω R ∘ t) (h i)) = (Matrix.of fun a c => D (.inr a) (h i c)).det :=
    det_aeval_ne_zero_of_independent (Matrix.of fun a b => D a (Sum.elim (algebraMap Ω R ∘ t) (h i) b)) fun a b => fr.dual a (.inl b)
  have wei_121 := (div_ne_zero_iff.1 ((pow_ne_zero_iff m0.ne').1 (right_ne_zero_of_mul (sum_range_double_even_odd.symm.trans_ne s0)))).1
  obtain ⟨C', hC', assemble_modular_levels⟩ := homogeneous_relations_change_basis _ hC (weighted_idempotent_presentation.trans_ne wei_121)
  rw [weighted_idempotent_presentation] at assemble_modular_levels
  have analytic_condition_on_extension : X i ^ l * ∏ j, e i j ∈ map_aeval_eq_zero_of_ker_le Ω x ^ l := by
    simpa [Finset.prod_mul_distrib] using pm Finset.univ (fun j => X i * e i j) (fun _ => 1) fun j => summand_witt_lift (mul_idempotent_both j)
  have scaled_pairing_coeff_square_bound : (∏ b, h i b ^ (Q - γ b)) * ∏ b, h i b ^ γ b = (∏ b, h i b) ^ Q := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun b _ => by rw [← pow_add, Nat.sub_add_cancel (norm_map_det_le_factorial_mul_pow lt mγ b)]
  exact ⟨_, smul_mem _ (P.coeff γ)⁻¹ (filtered_span_power_bound exists_transformed_matrix_data d0 m0 ha eq blo_104 hl hB hA (subset_span ⟨z, rfl⟩) (summand_witt_lift mem_span_variables_of_constant_coeff_zero) analytic_condition_on_extension (summand_witt_lift (local_congruence_of_intertwining z)) mv s0 sum_range_double_even_odd scaled_pairing_coeff_square_bound ad_commutes_with_local_operators), fun c =>
    (val hC'.lin (ValuedFieldExtensions_3.DifferentialGeneratingSystem.exists_iterate_close_to_constant h₀ hC') hC.lin assemble_modular_levels wei_121 lt mγ _ c).trans (congrArg (· * _) (top (ValuedFieldExtensions_3.DifferentialGeneratingSystem.exists_iterate_close_to_constant h₀ hC) c).symm)⟩
end UniformBounds_1.AlgebraicSubextensions
