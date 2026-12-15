module
public import P.IsTranscendenceBasisSumElim_M90161
import P.SublatticeWeightTop_M83406
import P.FiltrationDegreeResidual_M68759
import P.LintegralWeightedMeasureLe_M36691
import P.BoundedFiltration_M26432
import P.GeneratedSublatticeSinf_M46035
import P.ResiduePairingLowerBound_M19234
import P.ResidueMapPreservesInvariants_M93060
import P.MapToResidueFieldSmul_M56492
import P.FiniteRangeScaledSteps_M38890
import P.PrimeWeightBoundOfUniformEstimate_M61067

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.NormalizedMeasureAction_1
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis

namespace ArithmeticDistribution_3

def normalized_action_condition {K : Type} [Field K] (W : NormalizedMeasureAction K) (y : W.M.F) : Prop := ∀ c, y.step c ∈ W.arithmetic_bounds_of_common_scale

theorem normalized_action_of_eventual_residue_model {K : Type} [Field K] {W : NormalizedMeasureAction K} {x : configuration_space prime_measure_index} (hx : x.EventualResidueModel) : normalized_action_condition W (W.F x) :=
  fun c => ⟨x, c, hx, rfl⟩

theorem normalized_action_condition.modular_transition {K : Type} [Field K] {W : NormalizedMeasureAction K} {y : W.M.F} (h : normalized_action_condition W y) (δ θ : ℝ)
    (hδ : 0 < δ) : normalized_action_condition W (y.modular_transition δ θ hδ) :=
  fun a => h _

theorem normalized_action_condition.prime_weight_bound_of_uniform_estimate {K : Type} [Field K] {W : NormalizedMeasureAction K} {y : W.M.F} (h : normalized_action_condition W y) (R : ℝ≥0) :
    normalized_action_condition W (y.prime_weight_bound_of_uniform_estimate R) := by
  intro a
  show (if a ≤ -(R : ℝ) then ⊤ else if a ≤ (R : ℝ) then y.step a else ⊥) ∈ W.arithmetic_bounds_of_common_scale
  split_ifs
  · exact W.top_mem_place_system
  · exact h a
  · exact W.bottom_satisfies_arithmetic_bounds

theorem exists_finite_step_approximation {K : Type} [Field K] {W : NormalizedMeasureAction K} (hm : paired_integrals_eq_diagonal (W.M.Sub Unit) = 1) {y : W.M.F}
    (h : normalized_action_condition W y) {ε : ℝ} (hε : 0 < ε) :
    ∃ y' : W.M.F, (Set.range y'.step).Finite ∧ normalized_action_condition W y' ∧ dist y y' < ε := by
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (Mri_100.tendsto_dist_approx_zero (y.modular_transition (ε / 2) 0 hδ))).2 (ε / 2) hδ).exists
  refine ⟨(y.modular_transition (ε / 2) 0 hδ).prime_weight_bound_of_uniform_estimate n, Mri_100.finite_step_range y 0 hδ n, (h.modular_transition _ _ _).prime_weight_bound_of_uniform_estimate _, ?_⟩
  have h1 : dist y (y.modular_transition (ε / 2) 0 hδ) ≤ ε / 2 := by
    simpa [hm] using Mri_100.dist_discretization_le (θ := 0) hδ y
  calc dist y ((y.modular_transition (ε / 2) 0 hδ).prime_weight_bound_of_uniform_estimate n)
      ≤ dist y (y.modular_transition (ε / 2) 0 hδ) + dist (y.modular_transition (ε / 2) 0 hδ) ((y.modular_transition (ε / 2) 0 hδ).prime_weight_bound_of_uniform_estimate n) :=
        dist_triangle _ _ _
    _ < ε := by linarith

end ArithmeticDistribution_3

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L) (p : PadicComplexValuation L) {y z : h.W.M.F}

theorem ordered_iso_filtration_mem (g : configuration_permutation_subgroup prime_measure_index) (y : h.W.M.F) (hy : (Set.range y.step).Finite) :
    (h.exists_alg_closed_valuation_extension p).filtration_point (h.W.aeval_preserves_congruence g y) = (h.exists_universal_polynomial_system p).ordered_iso_apply_mem g ((h.exists_alg_closed_valuation_extension p).filtration_point y) := by
  have h_cont_63 : (Set.range (h.W.aeval_preserves_congruence g y).step).Finite := by
    have e : Set.range (h.W.aeval_preserves_congruence g y).step = (fun S => (h.W.act.hom g).app Unit S) '' Set.range y.step := by
      ext U; simp [h.W.action_step]
    rw [e]; exact hy.image _
  have hu := (h.exists_alg_closed_valuation_extension p).finite_range_condition y hy
  have hw := (h.exists_alg_closed_valuation_extension p).finite_range_condition _ h_cont_63
  have h_loc_10686 : ∀ (S : h.W.M.Sub Unit) (β : ℝ), (h.eval_sum_elim_eq_algebra_map_mul p).T.exists_uniform_valuation_bound_of_is_algebraic β ((h.eval_sum_elim_eq_algebra_map_mul p).disjoint_average_norm_dist_bounds S) ∈ (h.eval_sum_elim_eq_algebra_map_mul p).T.C Unit :=
    fun S β => (h.eval_sum_elim_eq_algebra_map_mul p).T.iterate_mem_ratio_closure β _ ((h.eval_sum_elim_eq_algebra_map_mul p).prime_congruence_1 S).1.1
  have key : ∀ β : ℝ, (h.eval_sum_elim_eq_algebra_map_mul p).T.exists_uniform_valuation_bound_of_is_algebraic (-β) ((h.eval_sum_elim_eq_algebra_map_mul p).disjoint_average_norm_dist_bounds ((h.W.aeval_preserves_congruence g y).step β)) =
      (h.exists_universal_polynomial_system p).app g ((h.eval_sum_elim_eq_algebra_map_mul p).T.exists_uniform_valuation_bound_of_is_algebraic (-β) ((h.eval_sum_elim_eq_algebra_map_mul p).disjoint_average_norm_dist_bounds (y.step β))) := by
    intro β
    rw [h.W.action_step, ← h.average_equivariant p g]
    exact ((h.exists_universal_polynomial_system p).exists_uniform_valuation_bound_of_is_algebraic g (-β) _ ((h.eval_sum_elim_eq_algebra_map_mul p).prime_congruence_1 _).1.1).symm
  set u := ((h.exists_alg_closed_valuation_extension p).filtration_point y).pt.1 with h_arg_6372
  set w := ((h.exists_alg_closed_valuation_extension p).filtration_point (h.W.aeval_preserves_congruence g y)).pt.1 with h_arg_482
  have theta_coefficient_1 : u ∈ (h.eval_sum_elim_eq_algebra_map_mul p).T.C Unit := (h.eval_sum_elim_eq_algebra_map_mul p).T.matrix_card_le Unit ((h.exists_alg_closed_valuation_extension p).filtration_point y).pt.2
  have lifted_complex_coordinate : w ∈ (h.eval_sum_elim_eq_algebra_map_mul p).T.C Unit := (h.eval_sum_elim_eq_algebra_map_mul p).T.matrix_card_le Unit ((h.exists_alg_closed_valuation_extension p).filtration_point (h.W.aeval_preserves_congruence g y)).pt.2
  have h_le_3549 : w ≤ (h.exists_universal_polynomial_system p).app g u := by
    refine hw.2 ?_
    rintro _ ⟨β, rfl⟩
    show (h.eval_sum_elim_eq_algebra_map_mul p).T.exists_uniform_valuation_bound_of_is_algebraic (-β) ((h.eval_sum_elim_eq_algebra_map_mul p).disjoint_average_norm_dist_bounds ((h.W.aeval_preserves_congruence g y).step β)) ≤ _
    rw [key, (h.exists_universal_polynomial_system p).valuation_le_iff_inv_mul_mem_comap g (h_loc_10686 _ _) theta_coefficient_1]
    exact hu.1 ⟨β, rfl⟩
  have h_mem_2251 : (h.exists_universal_polynomial_system p).app g⁻¹ w ∈ (h.eval_sum_elim_eq_algebra_map_mul p).T.C Unit := (h.exists_universal_polynomial_system p).mem g⁻¹ _ lifted_complex_coordinate
  have h_loc_10168 : (h.exists_universal_polynomial_system p).app g u ≤ w := by
    have e := (h.exists_universal_polynomial_system p).action_inv_cancel g lifted_complex_coordinate
    have : u ≤ (h.exists_universal_polynomial_system p).app g⁻¹ w := by
      refine hu.2 ?_
      rintro _ ⟨β, rfl⟩
      show (h.eval_sum_elim_eq_algebra_map_mul p).T.exists_uniform_valuation_bound_of_is_algebraic (-β) ((h.eval_sum_elim_eq_algebra_map_mul p).disjoint_average_norm_dist_bounds (y.step β)) ≤ _
      rw [← (h.exists_universal_polynomial_system p).valuation_le_iff_inv_mul_mem_comap g (h_loc_10686 _ _) h_mem_2251, e, ← key]
      exact hw.1 ⟨β, rfl⟩
    rw [← e]
    exact ((h.exists_universal_polynomial_system p).valuation_le_iff_inv_mul_mem_comap g theta_coefficient_1 h_mem_2251).2 this
  have heq : w = (h.exists_universal_polynomial_system p).app g u := le_antisymm h_le_3549 h_loc_10168
  exact ProjectiveKobayashiChain.ext (Subtype.ext heq)

theorem pairing_action_perm (g : configuration_permutation_subgroup prime_measure_index) (y : h.W.M.F) (n : (h.exists_alg_closed_valuation_extension p).T.toCommensurableSublatticeFamily.X) :
    (h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (h.W.aeval_preserves_congruence g y) = (h.exists_universal_polynomial_system p).ordered_iso_apply_mem g ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent y) ∧
      (h.exists_alg_closed_valuation_extension p).b (h.W.aeval_preserves_congruence g y) ((h.exists_universal_polynomial_system p).ordered_iso_apply_mem g n) = (h.exists_alg_closed_valuation_extension p).b y n := by
  refine (h.exists_alg_closed_valuation_extension p).filtration_transport_of_isometry ((h.exists_universal_polynomial_system p).ordered_iso_apply_mem g) ((h.exists_universal_polynomial_system p).isometry_action g) (h.W.aeval_preserves_congruence g)
    (h.W.isometry_configuration_permutation g).continuous (fun ξ y => h.W.permutation_smul g ξ y) (fun y => ?_)
    (fun y hy => ordered_iso_filtration_mem h p g y hy) y n
  show h.W.aeval_preserves_congruence g (y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average)) = (h.W.aeval_preserves_congruence g y).represents_ultralimit_scalar_action (-(h.W.aeval_preserves_congruence g y).mul_volume_ball_le_lintegral_of_circle_average)
  rw [h.W.permutation_scalar_action, h.W.projection_coloring_invariant]

theorem equivariant_permutation (g : configuration_permutation_subgroup prime_measure_index) (y : h.W.M.F) :
    (h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (h.W.aeval_preserves_congruence g y) = (h.exists_universal_polynomial_system p).ordered_iso_apply_mem g ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent y) :=
  (pairing_action_perm h p g y ProjectiveKobayashiChain.o).1

theorem pairing_action_invariant (g : configuration_permutation_subgroup prime_measure_index) (z : h.W.M.F) (n : (h.exists_alg_closed_valuation_extension p).T.toCommensurableSublatticeFamily.X) :
    (h.exists_alg_closed_valuation_extension p).b (h.W.aeval_preserves_congruence g z) ((h.exists_universal_polynomial_system p).ordered_iso_apply_mem g n) = (h.exists_alg_closed_valuation_extension p).b z n :=
  (pairing_action_perm h p g z n).2

theorem dist_eq_coordinate_dist {x x' : configuration_space prime_measure_index} (hx : x.EventualResidueModel) (hx' : x'.EventualResidueModel) :
    dist ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (h.W.F x)) ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (h.W.F x')) = dist (h.W.F x).exists_maximal_ideal_of_valuation (h.W.F x').exists_maximal_ideal_of_valuation := by
  set v := h.exists_alg_closed_valuation_extension p with wed_100
  have hex : ∀ {a b : h.W.M.F}, ArithmeticDistribution_3.normalized_action_condition h.W a → ArithmeticDistribution_3.normalized_action_condition h.W b → ∀ c c',
      v.disjoint_average_norm_dist_bounds (a.step c ⊔ b.step c') = v.disjoint_average_norm_dist_bounds (a.step c) ⊔ v.disjoint_average_norm_dist_bounds (b.step c') := by
    intro a b ha hb c c'
    exact h.galois_compatibility_3 p _ (ha c) _ (hb c')
  have ha : ArithmeticDistribution_3.normalized_action_condition h.W (h.W.F x).exists_maximal_ideal_of_valuation := fun c => ArithmeticDistribution_3.normalized_action_of_eventual_residue_model hx _
  have hb : ArithmeticDistribution_3.normalized_action_condition h.W (h.W.F x').exists_maximal_ideal_of_valuation := fun c => ArithmeticDistribution_3.normalized_action_of_eventual_residue_model hx' _
  show dist (v.filtration_point (h.W.F x).exists_maximal_ideal_of_valuation) (v.filtration_point (h.W.F x').exists_maximal_ideal_of_valuation) = _
  have exists_eval_growth_lipschitz : ∀ y z : h.W.M.F, dist (v.filtration_point y) (v.filtration_point z) ≤ dist y z := fun y z => by
    simpa using v.filtration_point_lipschitz.dist_le_mul y z
  refine le_antisymm (exists_eval_growth_lipschitz _ _) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨a', fa, pa, adjoin_bound_of_polynomial_relation⟩ := ArithmeticDistribution_3.exists_finite_step_approximation v.pairing_singleton_eq_integral ha (ε := ε / 4) (by positivity)
  obtain ⟨b', fb, pb, pulled_back_operator_condition⟩ := ArithmeticDistribution_3.exists_finite_step_approximation v.pairing_singleton_eq_integral hb (ε := ε / 4) (by positivity)
  have e := CoordinateFrameHypotheses.dist_filtration_point v fa fb (hex pa pb)
  have l1 := exists_eval_growth_lipschitz (h.W.F x).exists_maximal_ideal_of_valuation a'
  have exists_square_decomposition_of_quartic := exists_eval_growth_lipschitz (h.W.F x').exists_maximal_ideal_of_valuation b'
  have t1 := dist_triangle4 (h.W.F x).exists_maximal_ideal_of_valuation a' b' (h.W.F x').exists_maximal_ideal_of_valuation
  have t2 := dist_triangle4 (v.filtration_point a') (v.filtration_point (h.W.F x).exists_maximal_ideal_of_valuation) (v.filtration_point (h.W.F x').exists_maximal_ideal_of_valuation) (v.filtration_point b')
  have c1 := dist_comm (v.filtration_point a') (v.filtration_point (h.W.F x).exists_maximal_ideal_of_valuation)
  have c2 := dist_comm b' (h.W.F x').exists_maximal_ideal_of_valuation
  linarith

theorem valuation_extension_weight_eq (y z : h.W.M.F) : matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation ≤ (h.exists_alg_closed_valuation_extension p).b y ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent z) :=
  ((h.exists_alg_closed_valuation_extension p).pairing_le_and_dist_sq_le y z).1

theorem bilinear_form_le_residue (y z : h.W.M.F) : matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation ≤ matrix_family_bilinear_form (h.map_105 p y).exists_maximal_ideal_of_valuation (h.map_105 p z).exists_maximal_ideal_of_valuation := by
  have e := GradedCoefficientSystem.pairing_le_residue_pairing (h.res p) y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation
  rw [GradedCoefficientSystem.map_residue_centered, GradedCoefficientSystem.map_residue_centered] at e
  exact e

end com_125.Field.NormalizedMeasureAction_1
