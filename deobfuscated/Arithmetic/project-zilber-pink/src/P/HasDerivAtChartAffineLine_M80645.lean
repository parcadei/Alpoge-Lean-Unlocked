module
public import P.WeightedIrreducibilityBounds_M47776
public import P.SpecialLinearIntertwining_M92491
public import P.ExistsBoundedEliminantOfInvariantFamil_M83550
public import P.MapAevalEqZeroOfKerLe_M70199
import P.FixedPairDecomposition_M88096

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeResidueArithmetic
open _root_.Ari_102
open MetricCone Had_100 PrimeLocalAnalysis IntegrablePrimeWeights
variable {p : ℕ} [Fact p.Prime]

open Classical in
def projective_residue_points (p : ℕ) [Fact p.Prime] : Finset (OnePoint (ZMod p)) :=
  {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
open Classical in
def exists_independent_subfamily_span_eq {α : Type} (a b c : α) (v : OnePoint (padic_matrix_set_transform p)) : α :=
  if v = ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) then a
  else if v = ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) then b else c

theorem one_point_map_zero :
    exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) :=
  congrArg Option.some (map_zero _)

theorem exists_polynomial_multiplier_of_growth :
    exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) :=
  congrArg Option.some (map_one _)

private theorem representative_infty : exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p OnePoint.infty = OnePoint.infty := rfl

theorem projective_residue_finset_eq_map : projective_residue_finset p = (projective_residue_points p).map (exists_intermediate_field_with_indep_generators p) := by
  ext v; simp [projective_residue_finset, projective_residue_points, one_point_map_zero, exists_polynomial_multiplier_of_growth, representative_infty, eq_comm]

theorem card_projective_residue_points : (projective_residue_points p).card = 3 := by simp [projective_residue_points]

theorem sum_basis_coordinates {α : Type} [AddCommMonoid α] (a b c : α) :
    ∑ v ∈ projective_residue_finset p, exists_independent_subfamily_span_eq a b c v = a + b + c := by
  simp [projective_residue_finset, exists_independent_subfamily_span_eq, Finset.sum_insert, add_assoc]

abbrev deriv_adjoint_exponential (j : ℕ) (s : OnePoint (ZMod p)) : finite_coordinate_space p := IntegrablePrimeWeights.det_linear_evaluations_eq_det_mul_det (1 : fib_100 p j) s

variable {W : prime_measure_space_2 p} {j : ℕ} {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j} [W.IsDense]

def ControlledDifferential (O : PrimeLinearModel D η l G) (g : fib_100 p j) (γ : ℝ → ℝ≥0) (w : finite_coordinate_space p × ℝ≥0 × ℝ≥0) (u : W.M.F) :
    Prop :=
  w.1 ≠ 0 ∧ fiber_weight_condition_1 G g (Finsupp.single 0 (w.2.1 : ℝ) + Finsupp.single 1 (w.2.2 : ℝ)) u ∧
    O.transfer_invariant_valuation_predicate u = O.Z.F γ w.1 ⊞₂ w.2.2 • O.G' (exists_fraction_of_adjoin_eq g 1) ⊞₂ w.2.1 • O.G' (exists_fraction_of_adjoin_eq g 0)

def GaloisEquivariantPlaneData (g : fib_100 p j) : Prop := PrimeIndexedMeasures.GermExpressionBound g {0, 1} = PrimeIndexedMeasures.GermExpressionBound 1 {0, 1}

variable {O : PrimeLinearModel D η l G} (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) {c : ℝ≥0}
  {γ : ℝ → ℝ≥0} {q : ReductionCompatible W (j + 1)} {g : fib_100 p j}
include h hG

theorem even_coordinate_left_bound (hq : O.Lift c γ q) (g : fib_100 p j) :
    ControlledDifferential O g γ (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0), c, 0) (q (even_coordinate_form (exists_fraction_of_adjoin_eq g 0))) := by
  refine ⟨PrimeIndexedMeasures.reduce_fiber_coordinate_ne_zero g 0, by simpa using hq.lift_single_coordinate_1 h hG g 0, ?_⟩
  rw [hq.transfer_even_coordinate_form h hG (PrimeIndexedMeasures.reduce_fiber_coordinate_ne_zero g 0), MetricCone.nnreal_zero_smul, box_zero_eq_top, binary_sum_comm]

theorem even_coordinate_right_bound (hq : O.Lift c γ q) (g : fib_100 p j) :
    ControlledDifferential O g γ (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 1), 0, c) (q (even_coordinate_form (exists_fraction_of_adjoin_eq g 1))) := by
  refine ⟨PrimeIndexedMeasures.reduce_fiber_coordinate_ne_zero g 1, by simpa using hq.lift_single_coordinate_1 h hG g 1, ?_⟩
  rw [hq.transfer_even_coordinate_form h hG (PrimeIndexedMeasures.reduce_fiber_coordinate_ne_zero g 1), MetricCone.nnreal_zero_smul, box_zero_eq_top, binary_sum_comm]

theorem plane_value_eq_identity (hg : GaloisEquivariantPlaneData g) : V' O g = V' O 1 := by
  rw [V', V', PrimeIndexedMeasures.transfer_pair_reduction O h hG g zero_ne_one, PrimeIndexedMeasures.transfer_pair_reduction O h hG 1 zero_ne_one,
    fiber_reduction_congr h hG g 1 _ _ hg]

theorem fiber_weight_iff_identity (hg : GaloisEquivariantPlaneData g) {u : W.M.F} : fiber_weight_condition_1 G g (single_scale_weight c) u ↔ fiber_weight_condition_1 G 1 (single_scale_weight c) u := by
  rw [single_scale_weight, ← PrimeIndexedMeasures.pair_weight_eq_add_single zero_ne_one]
  exact ⟨PrimeIndexedMeasures.transfer_condition_of_germ_eq h hG hg, PrimeIndexedMeasures.transfer_condition_of_germ_eq h hG hg.symm⟩

theorem fiber_difference_diagonal_bound (hq : O.Lift c γ q) (hg : GaloisEquivariantPlaneData g) (s) :
    ControlledDifferential O g γ (deriv_adjoint_exponential j s, c, c) (fiber_difference_values q (fun E => c • G.up (j + 1) E) 1 s) := by
  obtain ⟨mem, transfer_invariant_valuation_predicate⟩ := lift_fiber_transfer_formula h hG hq 1 s
  refine ⟨coordinate_derivative_ne_zero_1 1 s, (fiber_weight_iff_identity h hG hg).2 mem, ?_⟩
  rw [transfer_invariant_valuation_predicate, ← plane_value_eq_identity h hG hg]
  exact (exists_rescaled_parameter_bounds O h hG g).shift (residue_image_mem_fiber O h hG g hq.frame_vanishing_and_independence (coordinate_derivative_ne_zero_1 1 s)).1 c

def prime_model_filtration (O : PrimeLinearModel D η l G) (γ : ℝ → ℝ≥0) (s : OnePoint (padic_matrix_set_transform p)) : O.T.N.F :=
  finite_point_modification p (projective_residue_finset p)
    (fun v => O.Z.F γ (exists_independent_subfamily_span_eq (deriv_adjoint_exponential j (0 : ZMod p)) (deriv_adjoint_exponential j (1 : ZMod p)) (deriv_adjoint_exponential j OnePoint.infty) v)) s

omit h hG [W.IsDense] in
theorem eliminant_fixed_representative (s : OnePoint (ZMod p)) : prime_model_filtration O γ (exists_intermediate_field_with_indep_generators p s) = exists_bounded_eliminant_of_invariant_family O γ 1 (projective_residue_points p) s := by
  rw [prime_model_filtration, projective_residue_finset_eq_map, real_place_factor_reindex_1]
  refine real_place_factor_congr_1 _ s fun v wed_100 => ?_
  simp only [projective_residue_points, Finset.mem_insert, Finset.mem_singleton] at wed_100
  rcases wed_100 with rfl | rfl | rfl <;> simp [exists_independent_subfamily_span_eq, one_point_map_zero, exists_polynomial_multiplier_of_growth, representative_infty]

theorem has_100 (hγ : measurable_bounded_on_fundamental_interval p γ) (hg : GaloisEquivariantPlaneData g) {a₀ a₁ a₂ b₀ b₁ b₂ e : ℝ≥0} {u₀ u₁ finite_index_system_data : W.M.F}
    (h₀ : ControlledDifferential O g γ (deriv_adjoint_exponential j (0 : ZMod p), a₀, b₀) u₀) (h₁ : ControlledDifferential O g γ (deriv_adjoint_exponential j (1 : ZMod p), a₁, b₁) u₁)
    (h₂ : ControlledDifferential O g γ (deriv_adjoint_exponential j OnePoint.infty, a₂, b₂) finite_index_system_data) (ha : a₀ + a₁ + a₂ = e)
    (hb : b₀ + b₁ + b₂ = e)
    {s : OnePoint (padic_matrix_set_transform p)} (hs : s ∉ projective_residue_finset p ∨ ∃ t, exists_intermediate_field_with_indep_generators p t = s) :
    finite_point_modification p (projective_residue_finset p) (theta_triple_profile u₀ u₁ finite_index_system_data) s ∈ local_model_submodule_2 G 1 ∧
      O.transfer_invariant_valuation_predicate (finite_point_modification p (projective_residue_finset p) (theta_triple_profile u₀ u₁ finite_index_system_data) s) = prime_model_filtration O γ s ⊞₂ e • V' O 1 := by
  have T := exists_rescaled_parameter_bounds O h hG g
  have polynomial_action_on_eigenvector : ∀ v ∈ projective_residue_finset p, ControlledDifferential O g γ (exists_independent_subfamily_span_eq (deriv_adjoint_exponential j (0 : ZMod p)) (deriv_adjoint_exponential j (1 : ZMod p))
      (deriv_adjoint_exponential j OnePoint.infty) v, exists_independent_subfamily_span_eq a₀ a₁ a₂ v, exists_independent_subfamily_span_eq b₀ b₁ b₂ v) (theta_triple_profile u₀ u₁ finite_index_system_data v) := by
    simp only [projective_residue_finset, Finset.mem_insert, Finset.mem_singleton]
    rintro v (rfl | rfl | rfl) <;> simpa [exists_independent_subfamily_span_eq, theta_triple_profile]
  have fintype_matrix_fiber := fun v wed_100 => residue_image_mem_fiber O h hG g hγ (polynomial_action_on_eigenvector v wed_100).1
  have hz : ∀ v ∈ projective_residue_finset p, fiber_weight_condition_1 G g (Finsupp.single 0 ((exists_independent_subfamily_span_eq a₀ a₁ a₂ v : ℝ≥0) : ℝ) +
      Finsupp.single 1 ((exists_independent_subfamily_span_eq b₀ b₁ b₂ v : ℝ≥0) : ℝ)) (theta_triple_profile u₀ u₁ finite_index_system_data v) :=
    fun v wed_100 => (polynomial_action_on_eigenvector v wed_100).2.1
  have sum := fiber_weight_finite_modification h hG hz s
  rw [Finset.sum_add_distrib, ← Finsupp.single_finsetSum, ← Finsupp.single_finsetSum,
    ← NNReal.coe_sum, ← NNReal.coe_sum, sum_basis_coordinates, sum_basis_coordinates, ha, hb] at sum
  refine ⟨fiber_weight_condition_1.mem_fiber_of_mem_restriction ((fiber_weight_iff_identity h hG hg).1 sum), ?_⟩
  rw [projective_residue_finset_eq_map] at hz hs
  rw [projective_residue_finset_eq_map,
    hs.elim (finite_modification_reindex h hG O card_projective_residue_points.ge hz) fun ⟨t, e⟩ => e ▸ finite_modification_map h hG O hz t,
    ← projective_residue_finset_eq_map, finite_point_modification_congr p _ _ _ _ fun v wed_100 => (polynomial_action_on_eigenvector v wed_100).2.2,
    special_linear_intertwining T.binary_sum_eq_zero (fun v wed_100 => .box T.binary_sum_eq_zero (fintype_matrix_fiber v wed_100).1 (T.keep.smul _)),
    special_linear_intertwining T.sum_eq_zero_1 (fun v wed_100 => (fintype_matrix_fiber v wed_100).2), sum_basis_coordinates, sum_basis_coordinates, ha, hb, ← plane_value_eq_identity h hG hg]
  exact (T.shift (elimination_data_finite_modification T.binary_sum_eq_zero (fun v wed_100 => (fintype_matrix_fiber v wed_100).1) s) e).symm

end Ari_102.CompatibleLevelOperators.Ari_102.Pri_101.PrimeResidueArithmetic
