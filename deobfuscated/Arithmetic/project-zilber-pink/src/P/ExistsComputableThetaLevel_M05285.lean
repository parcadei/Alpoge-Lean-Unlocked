module

public import P.PairingAddOfComplementary_M69292
public import P.ReduceLieEquation_M95857
import P.FinsetSumCharacterCongr_M31861

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (weighted_pairing weighted_pairing_smul sum_pairing_le_modified_pairing)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}
variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}

namespace PrimeLinearIndependence_1
omit [W.IsDense] in
theorem sum_pairing_le_place_factor {M : Fin_101.{0} (padic_matrix_set_transform p)} (C : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) : ∑ v ∈ C, matrix_family_bilinear_form (z v) u ≤ matrix_family_bilinear_form (real_place_factor p C z s) u := by
  simpa only [real_place_factor, Finset.sum_map, Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective _] using
    sum_pairing_le_modified_pairing p (C.map (exists_intermediate_field_with_indep_generators p)) (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators p) v)) (exists_intermediate_field_with_indep_generators p s) u
omit [W.IsDense] in
theorem projective_combination_basis_ne_zero (v : OnePoint (ZMod p)) :
    projective_linear_combination_1 p (Finsupp.single 0 1) (Finsupp.single 1 1) v ≠ 0 := by
  intro e
  cases v with
  | infty => simpa [projective_linear_combination_1] using DFunLike.congr_fun e 1
  | coe s => simpa [projective_linear_combination_1] using DFunLike.congr_fun e 0
omit [W.IsDense] in
theorem projective_infinity_coordinate_square {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M) (c : ℝ≥0) :
    B.nonnegative_scale c = isi_100 (real_place_factor p Finset.univ
      (fun v => B.F (c • 1) (projective_linear_combination_1 p (Finsupp.single 0 1) (Finsupp.single 1 1) v))
      OnePoint.infty) ^ 2 := by
  rw [NormalizedActionData.nonnegative_scale, PrimeMeasureEstimates_1.real_place_factor_congr_1 _ fun v _ =>
    (B.map_smul_of_ne_zero (show measurable_bounded_on_fundamental_interval p 1 from measurable_bounded_on_fundamental_interval.const 1) c (projective_combination_basis_ne_zero v)).symm]
omit [W.IsDense] in
theorem uniformization_reindex_1 : siegel_uniformization_1 (exi_114 (even_coordinate_form (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p j)) (even_coordinate_form (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p j))) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv (uniformization_even_coordinates (1 : fib_100 p j) Fin.valEmbedding)
    (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1)))
theorem coefficient_bound_smul (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) {L : characteristic_locus → ZMod (p ^ (j + 1))}
    (hL : siegel_uniformization_1 L) :
    coefficient_bound_of_algebraic_independence D η l j c (c • γ) L = c • coefficient_bound_of_algebraic_independence D η l j 1 γ L := by
  have hp := measurable_bounded_transform (η := η) (l := l) (j := j) (ϱ := 1) hγ
  rw [coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, ← (residue_profile_add_smul hp hp c hL).2.1]
  congr 1
  funext i μ
  simp only [localized_weight_1, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  split_ifs <;> simp [mul_add, mul_assoc]
def fiber_difference_values (G : ReductionCompatible W j) (c : ℝ≥0) : OnePoint (ZMod p) → W.M.F :=
  scaled_pair_sum (fun L => c • reduction_compatible_succ G L) (fun L => c • G.up (j + 1) L) (even_coordinate_form (lie_preservation_equations 0)) (even_coordinate_form (lie_preservation_equations 1))

omit [W.IsDense] in
theorem even_coordinate_up_decomposition (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    fiber_difference_values G c v = c • reduction_compatible_succ G (even_coordinate_form (projective_line_vector j v)) ⊞₂ c • G.up (j + 1) (even_coordinate_form (finite_point_indicator j v)) := by
  rw [even_form_projective_line_vector, even_form_finite_point_indicator]
  rfl
variable (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
include h hG

theorem residue_distance_estimate (c : ℝ≥0) : isi_100 (real_place_factor p Finset.univ (fiber_difference_values G c) OnePoint.infty) ^ 2 ≤
    2 * ((Finset.univ : Finset (OnePoint (ZMod p))).card * c) ^ 2 * (j * det_scaled_evaluations_eq_smul η) +
      (D.B even_embedding).nonnegative_scale c := by
  have one : measurable_bounded_on_fundamental_interval p (1 : ℝ → ℝ≥0) := measurable_bounded_on_fundamental_interval.const 1
  have exists_bezout_on_zero_locus : ∀ {Ξ x y : W.M.F}, SquareCornerBounds Ξ x y → SquareCornerBounds Ξ (c • x) (c • y) := fun e => by
    rw [SquareCornerBounds, weighted_pairing_smul, show weighted_pairing _ _ _ = 0 from e, mul_zero]
  refine (uniformization_coefficient_estimate h (one.smul c)
    (fun g E hE => by beta_reduce; rw [smul_comm, (hG.filtration_assignment_equivariant h).eqv g E hE])
    (fun g E hE => by beta_reduce; rw [smul_comm, (equivariant_filtration_of_le h hG).eqv g E hE])
    (fun L hL => by rw [coefficient_bound_smul c one hL]; exact exists_bezout_on_zero_locus (hG.square_corner_bounds_succ h hL).1) (fun L hL => by
      have e := coefficient_bound_smul (D := D) (η := η) (l := l) c (show measurable_bounded_on_fundamental_interval p 0 from measurable_bounded_on_fundamental_interval.const 0) hL
      rw [_root_.smul_zero] at e
      exact e ▸ exists_bezout_on_zero_locus (hG.square_corner_bounds_succ h hL).2) uniformization_reindex_1 _ _).1.trans (add_le_add le_rfl (le_of_eq ?_))
  rw [projective_infinity_coordinate_square,
    (exists_integrable_majorant _).choose_spec.2.2 _ (D.B even_embedding) _ _ (linear_independent_single_pair zero_ne_one) _ (one.smul c),
    D.multiplicity_eq_commutator_entry, D.measure_eq_real_line (le_trans (by norm_num) h.meromorphic_data)]
theorem even_coordinate_step (g : fib_100 p j) (i : ℕ) (c : ℝ≥0) :
    fiber_weight_condition_1 G g (Finsupp.single i c) (c • reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) ∧
    fiber_weight_condition_1 G g (Finsupp.single i c) (c • G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) := by
  rw [← (by simp : (c : ℝ) • Finsupp.single i (1 : ℝ) = Finsupp.single i (c : ℝ))]
  constructor <;> refine fiber_weight_condition_1.smul h hG ?_ c
  · simpa using fiber_single_of_pairing_eq h hG g i (hG.filtration_assignment_equivariant h).eqv (ϱ := 1) (by simpa using hG.measure_le_matrix_condition h)
      (by simpa using fun _ hL => (hG.exists_compatible_cone_pencil h hL).1)
  · simpa using fiber_single_of_pairing_eq h hG g i (equivariant_filtration_of_le h hG).eqv (ϱ := 1)
      (by simpa using (hG.lifted_filtration_properties h j.le_succ).2.2.1)
      (by simpa [pairing_self_eq_norm_sq] using fun L (hL : siegel_uniformization_1 L) =>
        hG.norm_sq_eq_step_sum h (hL.comp (residue_map_of_le j.le_succ)))
theorem fiber_difference_weight (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    fiber_weight_condition_1 G 1 (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ)) (fiber_difference_values G c v) := by
  obtain ⟨g, h0, h1, hs⟩ := span_first_two_fractions (j := j) v
  have hu := (even_coordinate_step h hG g 0 c).1.box h hG (even_coordinate_step h hG g 1 c).2
  rw [h0, h1, ← even_coordinate_up_decomposition] at hu
  refine hu.congr h hG (fiber_weight_of_span_eq h hG g 1 {0, 1} {0, 1} hs c _ _ ?_ ?_) <;>
    intro i <;> rcases i with _ | _ | i <;> simp [Finsupp.single_apply] <;> omega
end PrimeLinearIndependence_1

namespace PrimeLinearModel
variable (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
open PrimeLinearIndependence_1
include h hG

omit h hG [W.IsDense] in
def conjugate_coordinates (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.T.N.F := c • (O.G' (finite_point_indicator j v) ⊞₂ O.G' (projective_line_vector j v))

private theorem conjugate_coordinates_eq_smul (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.conjugate_coordinates c v = c • O.transfer_invariant_valuation_predicate (lifting_coefficient_condition G 2) := by
  obtain ⟨g, h0, h1, hs⟩ := span_first_two_fractions (j := j) v
  rw [conjugate_coordinates, ← h0, ← h1, smul_metric_cone_box, ← O.T.map_nnreal_smul_1, ← O.T.map_nnreal_smul_1, ← (fiber_map_dist_and_add h hG O.T
      (subset_closure ⟨_, (even_coordinate_step h hG g 1 c).2⟩)
      (subset_closure ⟨_, (even_coordinate_step h hG g 0 c).2⟩)).2.1,
    ← smul_metric_cone_box, O.T.map_nnreal_smul_1, binary_sum_comm, lifting_coefficient_condition, (by decide : Finset.range 2 = {0, 1}),
    fiber_reduction_congr h hG 1 g _ _ hs.symm, fiber_reduction_term,
    sum_character_erase g (i := 0) (by simp) fun l => up_even_mem_polar_and_bounded h hG (reduce_fiber_coordinate_ne_zero g l),
    Finset.erase_insert (by simp), PrimeMeasureTheory_1.finset_sum_character_singleton]

theorem projective_conjugate_decomposition (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.Z.independence_condition (O.conjugate_coordinates c v) ∧ O.transfer_invariant_valuation_predicate (fiber_difference_values G c v) =
    O.Z.F (c • 1) (projective_linear_combination_1 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) ⊞₂ O.conjugate_coordinates c v := by
  obtain ⟨g, h0, h1, -⟩ := span_first_two_fractions (j := j) v
  have k := fun i => O.image_condition_of_nonzero_reduction h hG (reduce_fiber_coordinate_ne_zero g i)
  have one : measurable_bounded_on_fundamental_interval p (1 : ℝ → ℝ≥0) := measurable_bounded_on_fundamental_interval.const 1
  obtain ⟨φ, hφ, h_diff_31⟩ := exists_auxiliary_of_orbit_approximation (reduce_fiber_coordinate_ne_zero g 0)
  have cone := O.Z.admissible_locus_structure.cone
  rw [conjugate_coordinates, even_coordinate_up_decomposition, ← projective_line_combination (j := j), ← h0, ← h1]
  refine ⟨cone.smul c _ (cone.box _ (k 1) _ (k 0)), ?_⟩
  simp only [(fiber_map_dist_and_add h hG O.T (subset_closure ⟨_, (even_coordinate_step h hG g 0 c).1⟩)
    (subset_closure ⟨_, (even_coordinate_step h hG g 1 c).2⟩)).2.1, O.T.map_nnreal_smul_1, O.exponential_bound_of_coefficient_estimate h hG (reduce_fiber_coordinate_ne_zero g 0),
    O.Z.map_smul_of_ne_zero one c (reduce_fiber_coordinate_ne_zero g 0)]
  rw [← smul_metric_cone_box, ← smul_metric_cone_box]
  exact congrArg _ ((binary_sum_comm _ _).trans (((O.Z.adj_100 one hφ h_diff_31).independent_sum_assoc (k 1 _ φ hφ h_diff_31)
    (k 0 _ φ hφ h_diff_31)).symm.trans (binary_sum_comm _ _)))
theorem linear_coeff_quadratic_bound (c : ℝ≥0) (C : Finset (OnePoint (ZMod p))) (s) :
    2 * (C.card * c) ^ 2 * (j * det_scaled_evaluations_eq_smul η) ≤ isi_100 (real_place_factor p C (O.conjugate_coordinates c) s) ^ 2 := by
  have hP : j * det_scaled_evaluations_eq_smul η = isi_100 (O.transfer_invariant_valuation_predicate (lifting_coefficient_condition G 2)) ^ 2 / 2 := by
    rw [O.transfer_preserves_size, ← pairing_self_eq_norm_sq, lifting_coefficient_eq h hG]
    norm_num
  have lo := sum_pairing_le_place_factor C (O.conjugate_coordinates c) s (O.transfer_invariant_valuation_predicate (lifting_coefficient_condition G 2))
  simp only [O.conjugate_coordinates_eq_smul h hG, bilinear_form_smul_left, pairing_self_eq_norm_sq, Finset.sum_const, nsmul_eq_mul] at lo
  rw [hP]
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg C.card) c.coe_nonneg)
    (sub_nonneg.2 (lo.trans ((le_abs_self _).trans (abs_bilinear_form_le_1 _ _)))),
    sq_nonneg (isi_100 (real_place_factor p C (O.conjugate_coordinates c) s) - C.card * c * isi_100 (O.transfer_invariant_valuation_predicate (lifting_coefficient_condition G 2)))]
theorem nonnegative_scale_le_frame (c : ℝ≥0) : O.Z.nonnegative_scale c ≤ (D.B even_embedding).nonnegative_scale c := by
  have one : measurable_bounded_on_fundamental_interval p (1 : ℝ → ℝ≥0) := measurable_bounded_on_fundamental_interval.const 1
  have sp := O.Z.bounded_parameter_restriction (linear_independent_single_pair zero_ne_one) (one.smul c) Finset.univ
    (O.conjugate_coordinates c) (fun v _ => (O.projective_conjugate_decomposition h hG c v).1) OnePoint.infty
  have up := residue_distance_estimate h hG c
  have e := transfer_pair_sum_eq_card_smul h hG O.T Finset.univ (fun v _ => fiber_difference_weight h hG c v) OnePoint.infty
  rw [← O.transfer_preserves_size] at up
  rw [show O.transfer_invariant_valuation_predicate (real_place_factor p Finset.univ (fiber_difference_values G c) OnePoint.infty) = _ from e,
    PrimeMeasureEstimates_1.real_place_factor_congr_1 _ (fun v _ => (O.projective_conjugate_decomposition h hG c v).2), sp.1, norm_add_sq_1, sp.2] at up
  rw [projective_infinity_coordinate_square]
  linarith [O.linear_coeff_quadratic_bound h hG c Finset.univ OnePoint.infty]
theorem exists_computable_theta_level : O.Z.m = rea_101 p := by
  rw [← D.measure_eq_real_line (le_trans (by norm_num) h.meromorphic_data), ← D.multiplicity_eq_commutator_entry even_embedding]
  refine O.Z.measure_eq_of_scale_le (D.B even_embedding) ?_ (O.nonnegative_scale_le_frame h hG)
  have dot_product_singleton_words : (D.B even_embedding).m.real Set.univ = Real.log p := by
    rw [D.multiplicity_eq_commutator_entry]
    exact D.fundamental_measure_spec.2.2
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    ((O.total_mass_eq_log_prime h hG).trans dot_product_singleton_words.symm)
end PrimeLinearModel

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
