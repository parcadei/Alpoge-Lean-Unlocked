module

public import P.LocalPrimeConditionOfGluing_M26387
public import P.ExistsRescaledParameterBounds_M35835
public import P.OtherChartLeHyperplane_M83263
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.ExistsRootReflectionMatrix_M22305
public import P.TendstoOfFlatValuationTransfer_M24690
public import P.ExistsUniformTraceBound_M39365
public import P.SquareCornerBounds_M94311

@[expose] public section

open Filter
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {X : EquivariantPrimeFamily m Ω κ}

private theorem update_mul_smul_eq_smul_update (c s : witt_vector_ring p) (v : prime_residue_space_3 p) (a : ℕ) :
    (c • v).update a (s * (c • v) a) = c • v.update a (s * v a) := by
  ext l
  rcases eq_or_ne l a with rfl | h
  · simp [mul_left_comm]
  · simp [Finsupp.update_apply, h]

private theorem weighted_condition_of_fg {a : ℕ} (ha : a ≠ 0) {N : WeightedIrreducibilityBounds p m} (hN : N.FG) (h : N ≤ map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) :
    (X.padic_value_prime_zpow a).weighted_witt_matrix_condition (X.ζ N) := by
  have exists_homogeneous_substitution := PrimeIdealTheory_1.integer_weight_single (N := N) (N' := ⊥) (a := a)
    (h.trans (PrimeIdealTheory_1.other_chart_le_hyperplane 1 (Ne.symm ha))) bot_le 1
  rw [sup_bot_eq] at exists_homogeneous_substitution
  exact X.weighted_matrix_condition_of_integer_weight (.inl hN) exists_homogeneous_substitution

private theorem torsion_unit_action {a : ℕ} (ha : a ≠ 0) (D : ℕ) (r : (padic_matrix_set_transform p)ˣ) {y : Ω.F} (hy : X.Over {N | fiber_irreducibility_condition 1 0 N} y) :
    X.Over {N | fiber_irreducibility_condition 1 0 N} (unit_action_hom ((X.padic_value_prime_zpow a).tor p D r) • y) := by
  refine EquivariantPrimeFamily.Over.exists_adjoin_coeffs_of_valuation_cover ?_ hy
  rw [Sig_100.tor_fst]
  refine EquivariantPrimeFamily.admissible_valuation_transfer.fif_100 ?_ ?_ _
  · rw [X.padic_value_prime_zpow_up]
    exact EquivariantPrimeFamily.Over.zeta (PrimeIdealTheory_1.fiber_irreducibility_pair ha).1
  · rw [X.prime_power_component_eq_zeta]
    exact EquivariantPrimeFamily.Over.zeta (PrimeIdealTheory_1.fiber_irreducibility_pair ha).2

theorem prime_submodule_criterion_2 : finite_prime_condition_19 := by
  intro lim cancel h_arg_1782 p _ m Ω κ X O a t v j y ha height_cons_one_le_sum hj ⟨hy, orbit_height⟩
  have hk : m + 1 - j ≤ m + 1 := Nat.sub_le _ _
  have h_loc_23122 : ∀ D, unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) (m + 1 - j)) =
      X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) (m + 1 - j)) := fun D =>
    ResidueCoordinateRatios.torus_unit_fixes (weighted_condition_of_fg ha (homogeneous_base_change_fg _ _) (PrimeIdealTheory_1.gluing_le_chart _ _)) D _
  have weighted_trace_comparison : ∀ D, unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) = X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) := fun D =>
    ResidueCoordinateRatios.torus_unit_fixes (weighted_condition_of_fg ha (Submodule.fg_span_singleton _) le_rfl) D _
  have exists_full_root_presentation : ∀ D, (unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • y ⊞₂ X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) (m + 1 - j))) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) =
      unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • O.pt ((p : witt_vector_ring p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) := by
    intro D
    calc _ = unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) •
          ((y ⊞₂ X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) (m + 1 - j))) ⊞₂ X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))) := by
          rw [lattice_automorphism_subgroup.smul_metric_cone_box, lattice_automorphism_subgroup.smul_metric_cone_box, h_loc_23122, weighted_trace_comparison]
      _ = _ := by rw [orbit_height, lattice_automorphism_subgroup.smul_metric_cone_box, weighted_trace_comparison]
  have h0 : ((p : witt_vector_ring p) ^ (m + 1 - j) • v) 0 = 0 := by simp [height_cons_one_le_sum]
  obtain ⟨c, hc⟩ := O.witt_transform_of_linear_independent a t _ ha h0
  rw [update_mul_smul_eq_smul_update] at hc
  have tendsto_abs_eval_sub : ∀ᶠ D in atTop, SquareCornerBounds ((unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • y ⊞₂ X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) (m + 1 - j))) ⊞₂
      X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))) (O.pt ((p : witt_vector_ring p) ^ (m + 1 - j) • v.update a (WittVector.teichmuller p (t : padic_matrix_set_transform p) * v a)) ⊞₂
      X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))) (|c| / (p : ℝ) ^ D) := hc.mono fun D hD => by
    rw [exists_full_root_presentation]
    refine (hD.box (SquareCornerBounds.exists_root_reflection_matrix _ le_rfl)).mono ?_
    rw [add_zero]
    exact div_le_div_of_nonneg_right (le_abs_self c) (pow_nonneg (Nat.cast_nonneg p) D)
  obtain ⟨D₀, h_loc_8654⟩ := eventually_atTop.1 tendsto_abs_eval_sub
  have analytic_bound_half_ball : ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D, SquareCornerBounds (unit_action_hom ((X.padic_value_prime_zpow a).tor p D (transform_padic_unit D t)) • y)
      (unit_action_hom ((X.padic_value_prime_zpow a).tor p D' (transform_padic_unit D' t)) • y) (c / (p : ℝ) ^ D) := by
    refine ⟨2 * |c|, eventually_atTop.2 ⟨D₀, fun D hD D' hD' => ?_⟩⟩
    refine cancel p m Ω κ X _ _ (m + 1 - j) _ hk (torsion_unit_action ha D _ hy) (torsion_unit_action ha D' _ hy) ?_
    refine ((h_loc_8654 D hD).trans (h_loc_8654 D' (hD.trans hD')).symm).mono ?_
    have one : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have le : |c| / (p : ℝ) ^ D' ≤ |c| / (p : ℝ) ^ D :=
      div_le_div_of_nonneg_left (abs_nonneg c) (pow_pos (by linarith) D) (pow_le_pow_right₀ one hD')
    rw [mul_div_assoc]
    linarith
  obtain ⟨y', hy'⟩ := (lim p Ω _).1 analytic_bound_half_ball
  refine ⟨y', ⟨h_arg_1782 p m Ω κ X _ _ y' (fun D => torsion_unit_action ha D _ hy) hy', ?_⟩, hy'⟩
  obtain ⟨c', hc'⟩ := hy'
  refine (lim p Ω _).2.1 _ _ ⟨c', hc'.mono fun D hD => ?_⟩ ⟨|c|, tendsto_abs_eval_sub⟩
  simpa using (hD.box (SquareCornerBounds.exists_root_reflection_matrix (X.ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) (m + 1 - j))) le_rfl)).box (SquareCornerBounds.exists_root_reflection_matrix (X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))) le_rfl)

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
