module

public import P.PairingAddOfComplementary_M62245
public import P.ReduceLieEquation_M12329
import P.FinsetSumCharacterCongr_M91656

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}
variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}

namespace PrimeLinearIndependence_1
omit [W.IsDense] in
theorem sum_pairing_le_place_factor {M : Fin_101.{0} (padic_matrix_set_transform p)} (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, matrix_family_bilinear_form (z v) u ≤ matrix_family_bilinear_form (real_place_factor p C z s) u := by
  refine le_trans (le_of_eq ?_) (sum_pairing_le_modified_pairing p _ _ _ u)
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ => by rw [Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective v]

omit [W.IsDense] in
theorem projective_combination_basis_ne_zero (v : OnePoint (ZMod p)) : projective_linear_combination_1 p (Finsupp.single 0 1) (Finsupp.single 1 1) v ≠ 0 := by
  obtain ⟨g, hg, -⟩ := span_first_two_fractions (j := 0) v
  rw [← projective_line_combination (j := 0), ← hg]
  exact reduce_fiber_coordinate_ne_zero g 0

omit [W.IsDense] in
theorem projective_infinity_coordinate_square {M : Fin_101.{0} (padic_matrix_set_transform p)} (B : NormalizedActionData p M) (c : ℝ≥0) : B.nonnegative_scale c = isi_100 (real_place_factor p Finset.univ
    (fun v => B.F (c • 1) (projective_linear_combination_1 p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) OnePoint.infty) ^ 2 := by
  have one : measurable_bounded_on_fundamental_interval p 1 := measurable_bounded_on_fundamental_interval.const 1
  simp only [B.map_smul_of_ne_zero one c (projective_combination_basis_ne_zero _), NormalizedActionData.nonnegative_scale]

omit [W.IsDense] in
theorem uniformization_reindex_1 : siegel_uniformization_1 (exi_114 (even_coordinate_form (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p j)) (even_coordinate_form (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p j))) :=
  (uniformization_even_coordinates (1 : fib_100 p j) (Fin.valEmbedding (n := 2))).comp (uniform_fibers_of_equiv (piFinTwoEquiv fun _ => _))

theorem coefficient_bound_smul (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) {L : characteristic_locus → ZMod (p ^ (j + 1))} (hL : siegel_uniformization_1 L) :
    coefficient_bound_of_algebraic_independence D η l j c (c • γ) L = c • coefficient_bound_of_algebraic_independence D η l j 1 γ L := by
  have e : localized_weight_1 η l j c (c • γ) = c • localized_weight_1 η l j 1 γ := by
    funext i μ
    simp only [localized_weight_1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [mul_add, mul_assoc]
  rw [coefficient_bound_of_algebraic_independence, e]
  have frame_vanishing_and_independence := measurable_bounded_transform (η := η) (l := l) (j := j) (ϱ := 1) hγ
  exact (residue_profile_add_smul frame_vanishing_and_independence frame_vanishing_and_independence c hL).2.1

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
    2 * ((Finset.univ : Finset (OnePoint (ZMod p))).card * c) ^ 2 * (j * det_scaled_evaluations_eq_smul η) + (D.B even_embedding).nonnegative_scale c := by
  have one : measurable_bounded_on_fundamental_interval p 1 := measurable_bounded_on_fundamental_interval.const 1
  have eqv : ∀ {x : ReductionCompatible W (j + 1)}, Eqv x → Eqv fun L => c • x L := fun hx g L hL => by
    rw [smul_comm, hx g L hL]
  have mab_100 : ∀ {Ξ x y : W.M.F}, SquareCornerBounds Ξ x y → SquareCornerBounds Ξ (c • x) (c • y) := fun hn => by
    rw [SquareCornerBounds, weighted_pairing_smul, hn, mul_zero]
  have zero : ∀ L, siegel_uniformization_1 L → coefficient_bound_of_algebraic_independence D η l j c 0 L = c • coefficient_bound_of_algebraic_independence D η l j 1 0 L := fun L hL => by
    rw [← coefficient_bound_smul (γ := 0) c (measurable_bounded_on_fundamental_interval.const 0) hL, _root_.smul_zero]
  have := (uniformization_coefficient_estimate (D := D) h (one.smul c) (eqv (hG.filtration_assignment_equivariant h).eqv) (eqv (equivariant_filtration_of_le h hG).eqv)
    (fun L hL => coefficient_bound_smul (D := D) c one hL ▸ mab_100 (hG.square_corner_bounds_succ h hL).1)
    (fun L hL => zero L hL ▸ mab_100 (hG.square_corner_bounds_succ h hL).2)
    uniformization_reindex_1 Finset.univ OnePoint.infty).1
  rwa [projective_infinity_coordinate_square, (exists_integrable_majorant _).choose_spec.2.2 _ _ _ _ (linear_independent_single_pair zero_ne_one) _ (one.smul c), D.multiplicity_eq_commutator_entry,
    D.measure_eq_real_line (by linarith [h.meromorphic_data])]

theorem even_coordinate_step (g : fib_100 p j) (i : ℕ) (c : ℝ≥0) : fiber_weight_condition_1 G g (Finsupp.single i c) (c • reduction_compatible_succ G (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) ∧
    fiber_weight_condition_1 G g (Finsupp.single i c) (c • G.up (j + 1) (even_coordinate_form (exists_fraction_of_adjoin_eq g i))) := by
  have eqv : ∀ {x : ReductionCompatible W (j + 1)}, Eqv x → Eqv fun L => c • x L := fun hx g L hL => by
    rw [smul_comm, hx g L hL]
  refine ⟨fiber_single_of_pairing_eq h hG g i (eqv (hG.filtration_assignment_equivariant h).eqv) ((hG.measure_le_matrix_condition h).smul c) fun L hL => ?_,
    fiber_single_of_pairing_eq h hG g i (eqv (equivariant_filtration_of_le h hG).eqv) ((hG.lifted_filtration_properties h j.le_succ).2.2.1.smul c) fun L hL => ?_⟩
  · rw [bilinear_form_smul_left, (hG.exists_compatible_cone_pencil h hL).1]
  · rw [bilinear_form_smul_left, pairing_self_eq_norm_sq, ReductionCompatible.up, hG.norm_sq_eq_step_sum h (hL.comp (residue_map_of_le j.le_succ))]

theorem fiber_difference_weight (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    fiber_weight_condition_1 G 1 (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ)) (fiber_difference_values G c v) := by
  obtain ⟨g, h₀, h₁, span⟩ := span_first_two_fractions (j := j) v
  have β : ∀ i, (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ) : ℕ →₀ ℝ) i =
      if i ∈ ({0, 1} : Finset ℕ) then (c : ℝ) else 0 := fun i => by
    rcases i with _ | _ | i <;> simp
  rw [even_coordinate_up_decomposition, ← h₀, ← h₁]
  exact ((even_coordinate_step h hG g 0 c).1.box h hG (even_coordinate_step h hG g 1 c).2).congr h hG
    (fiber_weight_of_span_eq h hG g 1 _ _ span c _ _ β β)
end PrimeLinearIndependence_1

namespace PrimeLinearModel
variable (O : PrimeLinearModel D η l G) (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G)
open PrimeLinearIndependence_1
include h hG

omit h hG [W.IsDense] in
def conjugate_coordinates (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.T.N.F := c • (O.G' (finite_point_indicator j v) ⊞₂ O.G' (projective_line_vector j v))

theorem projective_conjugate_decomposition (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.Z.independence_condition (O.conjugate_coordinates c v) ∧ O.transfer_invariant_valuation_predicate (fiber_difference_values G c v) =
    O.Z.F (c • 1) (projective_linear_combination_1 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) ⊞₂ O.conjugate_coordinates c v := by
  obtain ⟨g, h₀, h₁, -⟩ := span_first_two_fractions (j := j) v
  have one : measurable_bounded_on_fundamental_interval p 1 := measurable_bounded_on_fundamental_interval.const 1
  have k₀ := O.image_condition_of_nonzero_reduction h hG (reduce_fiber_coordinate_ne_zero g 0)
  have k₁ := O.image_condition_of_nonzero_reduction h hG (reduce_fiber_coordinate_ne_zero g 1)
  have cone := O.Z.admissible_locus_structure.cone
  rw [O.Z.map_smul_of_ne_zero one c (projective_combination_basis_ne_zero v), ← projective_line_combination (j := j), conjugate_coordinates, even_coordinate_up_decomposition, ← h₀, ← h₁]
  refine ⟨cone.smul c _ (cone.box _ k₁ _ k₀), ?_⟩
  obtain ⟨φ, hφ, hd⟩ := exists_auxiliary_of_orbit_approximation (reduce_fiber_coordinate_ne_zero g 0)
  have adj_100 := O.Z.adj_100 one hφ hd
  rw [transfer_invariant_valuation_predicate, (fiber_map_dist_and_add h hG O.T (subset_closure ⟨_, (even_coordinate_step h hG g 0 c).1⟩)
    (subset_closure ⟨_, (even_coordinate_step h hG g 1 c).2⟩)).2.1, O.T.map_nnreal_smul_1, O.T.map_nnreal_smul_1, ← smul_metric_cone_box, ← smul_metric_cone_box]
  congr 1
  rw [binary_sum_comm, binary_sum_comm (O.Z.F _ _),
    HomogeneousEliminationData.indep_pair_reassoc adj_100 ((adj_100.filtration_split_iff _).1 (k₁ _ φ hφ hd)) ((adj_100.filtration_split_iff _).1 (k₀ _ φ hφ hd)),
    ← O.exponential_bound_of_coefficient_estimate h hG (reduce_fiber_coordinate_ne_zero g 0)]

theorem linear_coeff_quadratic_bound (c : ℝ≥0) (C : Finset (OnePoint (ZMod p))) (s) :
    2 * (C.card * c) ^ 2 * (j * det_scaled_evaluations_eq_smul η) ≤ isi_100 (real_place_factor p C (O.conjugate_coordinates c) s) ^ 2 := by
  have h_ne_212 : isi_100 (O.transfer_invariant_valuation_predicate (lifting_coefficient_condition G 2)) ^ 2 = 2 * (j * det_scaled_evaluations_eq_smul η) := by
    rw [O.transfer_preserves_size, ← pairing_self_eq_norm_sq, lifting_coefficient_eq h hG, Nat.cast_ofNat]
  have h_loc_4220 : ∀ a : weighted_polynomial_submodule_of_lattice_pairs p j, reduce_finsupp_mod_prime a ≠ 0 → a.support ⊆ Finset.range 2 → j * det_scaled_evaluations_eq_smul η ≤ matrix_family_bilinear_form (O.transfer_invariant_valuation_predicate (lifting_coefficient_condition G 2)) (O.G' a) :=
    fun a ha ha' => by
      refine le_trans (ge_of_eq ?_) (O.bilinear_form_le_transfer_1 _ _)
      rw [← residue_set_bot h hG, period_pairing_successor h hG bot_le ha ha']
  have scaled_pair_sum : ∀ v, c * isi_100 (O.transfer_invariant_valuation_predicate (lifting_coefficient_condition G 2)) ^ 2 ≤ matrix_family_bilinear_form (O.conjugate_coordinates c v) (O.transfer_invariant_valuation_predicate (lifting_coefficient_condition G 2)) := fun v => by
    obtain ⟨g, h₀, h₁, -⟩ := span_first_two_fractions (j := j) v
    have := pairing_box_add_of_opposite (O.transfer_invariant_valuation_predicate (lifting_coefficient_condition G 2)) (O.G' (finite_point_indicator j v)) (O.G' (projective_line_vector j v))
    have := h_loc_4220 _ (h₀ ▸ reduce_fiber_coordinate_ne_zero g 0) (point_support_subset v).1
    have := h_loc_4220 _ (h₁ ▸ reduce_fiber_coordinate_ne_zero g 1) (point_support_subset v).2
    rw [conjugate_coordinates, bilinear_form_smul_left, matrix_family_pairing_comm, h_ne_212]
    exact mul_le_mul_of_nonneg_left (by linarith) c.2
  have pos := (Finset.card_nsmul_le_sum C _ _ fun v _ => scaled_pair_sum v).trans ((sum_pairing_le_place_factor C _ s _).trans
    ((le_abs_self _).trans (abs_bilinear_form_le_1 _ _)))
  rw [mul_right_comm, mul_assoc 2, mul_comm (j * det_scaled_evaluations_eq_smul η), ← mul_assoc, mul_right_comm, ← h_ne_212, mul_comm, ← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (by positivity) (matrix_norm_nonneg _)) ?_ 2
  rcases (matrix_norm_nonneg (O.transfer_invariant_valuation_predicate (lifting_coefficient_condition G 2))).eq_or_lt with e | e
  · rw [← e, mul_zero]
    exact matrix_norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ e
    rw [nsmul_eq_mul] at pos
    linarith

theorem nonnegative_scale_le_frame (c : ℝ≥0) : O.Z.nonnegative_scale c ≤ (D.B even_embedding).nonnegative_scale c := by
  have one : measurable_bounded_on_fundamental_interval p 1 := measurable_bounded_on_fundamental_interval.const 1
  have le := residue_distance_estimate h hG c
  obtain ⟨split, ske_100⟩ := O.Z.bounded_parameter_restriction (linear_independent_single_pair zero_ne_one) (one.smul c) Finset.univ (O.conjugate_coordinates c)
    (fun v _ => (O.projective_conjugate_decomposition h hG c v).1) OnePoint.infty
  rw [← O.transfer_preserves_size, transfer_invariant_valuation_predicate, transfer_pair_sum_eq_card_smul h hG O.T _ fun v _ => fiber_difference_weight h hG c v, funext fun v => (O.projective_conjugate_decomposition h hG c v).2, split,
    norm_add_sq_1, ske_100, ← projective_infinity_coordinate_square] at le
  linarith [O.linear_coeff_quadratic_bound h hG c Finset.univ OnePoint.infty]

theorem exists_computable_theta_level : O.Z.m = rea_101 p := by
  rw [← D.measure_eq_real_line (by linarith [h.meromorphic_data]), ← D.multiplicity_eq_commutator_entry even_embedding]
  refine O.Z.measure_eq_of_scale_le _ ?_ (O.nonnegative_scale_le_frame h hG)
  rw [← measureReal_eq_measureReal_iff, O.total_mass_eq_log_prime h hG, D.multiplicity_eq_commutator_entry, D.fundamental_measure_spec.2.2]
end PrimeLinearModel

end Ari_102.PrimeLocalAnalysis
