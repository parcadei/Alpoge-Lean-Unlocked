module

public import P.LocalPrimeConditionOfGluing_M26387
public import P.OtherChartLeHyperplane_M83263
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.ExistsRootReflectionMatrix_M22305
public import P.ExistsBoundAfterMatrixMap_M80787
public import P.EtaleSolutionProductRatio_M96269
public import P.SmulEqLeftMulMatrix_M44585
public import P.ExistsFractionOfAdjoinEq_M60767
public import P.TendstoOfFlatValuationTransfer_M24690
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

namespace square_corner_estimate_1

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {X : EquivariantPrimeFamily m Ω κ}

theorem integer_weight_of_fiber_irreducibility {N : WeightedIrreducibilityBounds p m} (h : fiber_irreducibility_condition 1 0 N) : finsupp_integer_weight_compatibility (Finsupp.single 0 1) N := by
  rcases h with ⟨-, le⟩ | ⟨-, mem⟩
  · simpa using PrimeIdealTheory_1.integer_weight_single (N' := ⊥) le bot_le 1
  · have line : map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0) ≤ N := (Submodule.span_singleton_le_iff_mem _ _).2 mem
    have split : N = hyp 1 0 ⊓ N ⊔ map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0) := by
      rw [sup_comm, ← sup_inf_assoc_of_le _ line, (PrimeIdealTheory_1.linearized_chart_is_compl (p := p) (m := m) 0).sup_eq_top,
        top_inf_eq]
    rw [split]
    exact PrimeIdealTheory_1.integer_weight_single inf_le_left le_rfl 1

theorem weighted_matrix_at_zero {x : Ω.F} (hx : X.Over {N | fiber_irreducibility_condition 1 0 N} x) : (X.padic_value_prime_zpow 0).weighted_witt_matrix_condition x := by
  have the_104 := hx Ω (int_102.Hom.analytic_at_matrix_of Ω.toint_102) (Fin_101.is_measure_preserving.analytic_at_matrix_of Ω) (X.padic_value_prime_zpow 0) fun N hN =>
    X.weighted_matrix_condition_of_integer_weight hN.weighted_bound_of_irreducibility (integer_weight_of_fiber_irreducibility hN)
  have sta_101 : induced_element_map (Fin_101.is_measure_preserving.analytic_at_matrix_of Ω) x = x := Mri_100.ext rfl
  rwa [sta_101] at the_104

theorem weighted_matrix_gluing (k : ℕ) : (X.padic_value_prime_zpow 0).weighted_witt_matrix_condition (X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) k)) := by
  have exists_homogeneous_substitution := PrimeIdealTheory_1.integer_weight_single (p := p) (m := m) (N := ⊥) bot_le (PrimeIdealTheory_1.gluing_le_chart (lie_preservation_equations 0) k) 1
  rw [bot_sup_eq] at exists_homogeneous_substitution
  exact X.weighted_matrix_condition_of_integer_weight (.inl (homogeneous_base_change_fg _ _)) exists_homogeneous_substitution

end square_corner_estimate_1

open square_corner_estimate_1 in
theorem square_corner_bound : square_corner_estimate_1 := by
  intro p _ m Ω κ X x y k c hk hx hy h
  have hz : Mri_100.compatible_ring_filtrations (X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))) (X.padic_value_prime_zpow 0).exi_145 := X.padic_value_prime_zpow_up 0 ▸ (X.padic_value_prime_zpow 0).adj_100
  have scale_eq_2 := (X.padic_value_prime_zpow 0).adj_100.weighted_matrix_condition_add_2 (weighted_matrix_at_zero hx) (weighted_matrix_gluing k)
  have parameter_eq_3 := (X.padic_value_prime_zpow 0).adj_100.weighted_matrix_condition_add_2 (weighted_matrix_at_zero hy) (weighted_matrix_gluing k)
  rw [X.padic_value_prime_zpow_up 0] at scale_eq_2 parameter_eq_3
  have mab_100 := h.presentation_support_restriction hz scale_eq_2 parameter_eq_3
  have sup : (⊥ : WeightedIrreducibilityBounds p m) ⊔ homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq 1 0) k = homogeneous_gluing_base_change (lie_preservation_equations 0) k := bot_sup_eq _
  rw [← sup] at mab_100
  have h_loc_23192 := EquivariantPrimeFamily.square_corner_bounds_translate (g := 1) (l := 0) hk Submodule.fg_bot bot_le hx hy mab_100
  simpa [X.exists_bihomogeneous_coordinates.bot, box_zero_eq_top] using h_loc_23192

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
