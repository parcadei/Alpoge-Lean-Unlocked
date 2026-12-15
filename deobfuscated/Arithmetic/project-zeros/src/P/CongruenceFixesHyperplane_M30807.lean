module

public import P.LocalPrimeConditionOfGluing_M26387
public import P.AlgebraicIndependentOfAdjoinEqTop_M28404
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.ExistsRootReflectionMatrix_M22305
public import P.AevalPreservesCongruence_M00706

@[expose] public section

open Filter
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

namespace transformed_unit_action_fixed_point_condition

variable {p m : ℕ}

theorem stabilizer_fixes_lie_equations {s : fib_100 p m} {i a : ℕ} (hs : is_coordinate_automorphism s i) (ha0 : a ≠ 0) (hai : a ≠ i) : s.1 (lie_preservation_equations a) = lie_preservation_equations a := by
  rw [hs, Equiv.swap_apply_of_ne_of_ne ha0 hai]

variable [Fact p.Prime]

theorem congruence_fixes_hyperplane {s : fib_100 p m} {i a : ℕ} (hs : is_coordinate_automorphism s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    aeval_preserves_congruence s (hyp 1 a) = hyp 1 a := by
  have hsa : Equiv.swap 0 i a = a := Equiv.swap_apply_of_ne_of_ne ha0 hai
  have ne : ∀ l, l ≠ a → Equiv.swap 0 i l ≠ a := fun l hl h =>
    hl ((Equiv.swap 0 i).injective (h.trans hsa.symm))
  rw [congruence_hyp, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨Equiv.swap 0 i l, ne l hl, (hs l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, ne l hl, ?_⟩
    change s.1 (lie_preservation_equations _) = lie_preservation_equations l
    rw [hs, Equiv.swap_apply_self]

variable {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ}

theorem translate_level_set_eq_self (X : EquivariantPrimeFamily m Ω κ) {s : fib_100 p m} {i a : ℕ} (hs : is_coordinate_automorphism s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    X.translate_level_set s (X.padic_value_prime_zpow a) = X.padic_value_prime_zpow a := by
  refine Sig_100.ext ?_ ?_
  · change X.act.adjoint_sub_eq_smul_imaginary_unit s (X.padic_value_prime_zpow a).up = (X.padic_value_prime_zpow a).up
    rw [X.padic_value_prime_zpow_up, X.modular_action_equivariance s _ (.inl (Submodule.fg_span_singleton _)), map_aeval_eq_zero_of_ker_le, map_span_eq_span_image, Set.image_singleton,
      stabilizer_fixes_lie_equations hs ha0 hai]
  · change X.act.adjoint_sub_eq_smul_imaginary_unit s (X.padic_value_prime_zpow a).exi_145 = (X.padic_value_prime_zpow a).exi_145
    rw [X.prime_power_component_eq_zeta, X.modular_action_equivariance s _ (.inr (FinitelySupportedSubmodules.hyp_stabilizer_finite_index a)), congruence_fixes_hyperplane hs ha0 hai]

end transformed_unit_action_fixed_point_condition

open transformed_unit_action_fixed_point_condition in
theorem prime_finset_estimate_holds : transformed_unit_action_fixed_point_condition := by
  intro h_loc_4797 p _ m Ω κ X s i a t y y' hs ha0 hai hy hT
  have comm : ∀ D, X.a s • unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • y =
      unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • y := fun D => by
    rw [smul_smul, X.torsion_action_translate, translate_level_set_eq_self X hs ha0 hai, mul_smul, hy]
  have hT' : filtration_converges_at_prime p (fun D => unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • y) (X.a s • y') := by
    obtain ⟨c, hc⟩ := hT
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have h := hD.smul (X.a s)
    rwa [comm D] at h
  exact ((h_loc_4797 p Ω _).2.1 _ _ hT hT').symm

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
