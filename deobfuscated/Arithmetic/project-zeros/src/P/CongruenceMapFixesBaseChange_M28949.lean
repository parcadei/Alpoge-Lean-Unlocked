module

public import P.LocalPrimeConditionOfGluing_M26387
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

namespace coordinate_automorphism_fixes_glued_point

variable {p m : ℕ}

theorem coordinate_automorphism_fixes_of_zero {g : fib_100 p m} {i : ℕ} {a : weighted_polynomial_submodule_of_lattice_pairs p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : is_coordinate_automorphism g i) :
    g.1 a = a := by
  conv_lhs => rw [← Finsupp.sum_single a]
  rw [map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single a]
  refine Finsupp.sum_congr fun l hl => ?_
  have hlo_200 : l ≠ 0 := fun e => Finsupp.mem_support_iff.1 hl (e ▸ h0)
  have hli : l ≠ i := fun e => Finsupp.mem_support_iff.1 hl (e ▸ hi)
  have hs : Finsupp.single l (a l) = a l • lie_preservation_equations (p := p) (j := m) l := by simp [lie_preservation_equations]
  rw [hs, map_smul, hg l, Equiv.swap_apply_of_ne_of_ne hlo_200 hli]

theorem congruence_map_fixes_base_change {g : fib_100 p m} {i : ℕ} {a : weighted_polynomial_submodule_of_lattice_pairs p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : is_coordinate_automorphism g i) (j : ℕ) :
    aeval_preserves_congruence g (homogeneous_gluing_base_change a j) = homogeneous_gluing_base_change a j := by
  rw [aeval_preserves_congruence, homogeneous_gluing_base_change, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, map_smul, coordinate_automorphism_fixes_of_zero h0 hi hg]

end coordinate_automorphism_fixes_glued_point

theorem finite_prime_bound_holds : coordinate_automorphism_fixes_glued_point := by
  intro p _ m Ω κ X g i a j h0 hi hg
  rw [X.smul_zeta_eq g (Or.inl (homogeneous_base_change_fg a j)), coordinate_automorphism_fixes_glued_point.congruence_map_fixes_base_change h0 hi hg]

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
