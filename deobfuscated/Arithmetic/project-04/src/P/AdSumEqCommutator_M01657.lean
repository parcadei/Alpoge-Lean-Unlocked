import P.IndependentResidueFamily_M00897
import P.DerivationFrameBaseChange_M74901
import P.ExistsExponentialCountingParameters_M13548

set_option autoImplicit false
set_option linter.all false
namespace UniformPoints_1.AlgebraicSubextension.V
open IntermediateField Set Filter UniformBounds_1 UniformBounds_1.IntermediateFieldBases_1 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J ValuedSubmodule_1.FieldSpecialization
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily)
open ValuedFieldExtensions_3.valuation_tuple_relation.intermediate_field_analyticity_2
open DynamicalSetting_1 (base_field)

theorem ad_sum_eq_commutator (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (pow : UniformBounds_1.differential_span_height_comparison) (analytic_pullback_of_unit_mul : UniformBounds_1.polynomial_method_condition_1) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) (uniform_bounds_of_local_certificates : UniformPoints_1.V.extension_valuation_hypothesis) : UniformPoints_1.V.monodromy_comparison_of_valuation_extension := by
  intro va Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_loc_11233 tb hD exists_iterate_stable_prime_subset gt
  have : Algebra.IsAlgebraic ℚ base_field := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨W, hW⟩ := ValuedFieldExtensions_3.valuation_tuple_relation.is_integral_quotient_of_prime_tests (k := base_field)
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field Ω
  have top := va (Fintype.card κ) Ω R (y ∘ (Fintype.equivFin κ).symm) (D ∘ (Fintype.equivFin κ).symm) hD.fg exists_iterate_stable_prime_subset
    (hD.tb.comp_equiv _) (Matrix.ext fun a b => (hD.dual _ _).trans
      ((if_congr (Fintype.equivFin κ).symm.apply_eq_iff_eq rfl rfl).trans Matrix.one_apply.symm)) gt _ le_rfl
  have nm := exists_exponential_counting_parameters (Fintype.card κ)
  have analytic_at_of_local_condition : 0 < 2 ^ 2 ^ (Fintype.card κ + 12) := Nat.two_pow_pos _
  generalize 2 ^ 2 ^ (Fintype.card κ + 12) = l at top nm analytic_at_of_local_condition
  obtain ⟨g, z, symmetric_shear_conjugation, hz, tendsto_padic_of_pow_dvd_sub, specialize_integer_variables⟩ := adjoin_ratios_of_span hD.fg hD.tb (ThetaAdditionLaw D l) (eq_top_iff.2 (top.ge.trans (adjoin.mono _ _ _ (by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact ⟨a, derivation_frame_base_change _ ha, b, derivation_frame_base_change _ hb, rfl⟩)))) fun sj => mem_valuation_submodule_iff.2 fun O o => (mul_le_small_rpow o.1 sj o.2).elim
  obtain ⟨s, s1, F, ⟨hF, hM⟩, hh⟩ := uniform_bounds_of_local_certificates Ω R τ κ t y D h_loc_11233 tb hD exists_iterate_stable_prime_subset gt W hW z l analytic_at_of_local_condition g symmetric_shear_conjugation (is_transcendence_basis_tower tb tendsto_padic_of_pow_dvd_sub) hz
  obtain ⟨r, ψ, h, li, hψ, h0, h1, H⟩ := exists_quartic_duplication_matrix exists_homogeneous_of_bounded_polynomial pow analytic_pullback_of_unit_mul h_loc_11233 tb hD exists_iterate_stable_prime_subset hW (uniform_algebra_bounds_of_dehomogenization Ω R hD.fg κ y D hD _).1 s1 hF hh hM
  refine ⟨_, Nat.succ_pos _, nm, r, ψ, homogeneous_descent_of_ratio_generation li specialize_integer_variables h0 (mul_one h ▸ h1 1 (Or.inl rfl)) fun i => h1 _ (Or.inr ⟨i, rfl⟩), hψ, ?_⟩
  rw [zero_add]
  exact H

end UniformPoints_1.AlgebraicSubextension.V
