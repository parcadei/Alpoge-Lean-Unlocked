import P.DotProductSingletonWords_M27608
import P.AevalPderivPolynomialAeval_M46940
import P.ExistsAnalyticInverseAdd_M75429

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.C.analytic_derivative_condition_21
open SiegelGeometry PolynomialMatrix_4 PolynomialMatrix_4.P Matrix Complex Filter Topology Finset
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison weight_submonoid)
variable {g M : ℕ}

def exists_bounded_conjugate_cocharacter (ν : (ConjugatePeriodLattice g → ℂ) → invariant_forms_submodule g → ℂ) (F : ConjugatePeriodLattice g → ℂ) (p : invariant_forms_submodule g × ConjugatePeriodLattice g) : ℂ := ν (fun u => F u * specialize_integer_variables p.2 u) p.1
def period_pairing_condition_1 (ν : (ConjugatePeriodLattice g → ℂ) → invariant_forms_submodule g → ℂ) : Prop := ∀ F (p : invariant_forms_submodule g × ConjugatePeriodLattice g), bounded_correction_condition F → p.1 ∈ weight_submonoid g → AnalyticAt ℂ (exists_bounded_conjugate_cocharacter ν F) p ∧
  ∀ ξ, fderiv ℂ (exists_bounded_conjugate_cocharacter ν F) p ξ = ∑ q : Fin g × Fin g, Real.pi * I * sym ξ.1 q.1 q.2 * exists_bounded_conjugate_cocharacter ν (fun u => F u * u q.1 * u q.2) p +
    ∑ k, ξ.2 k * exists_bounded_conjugate_cocharacter ν (fun u => F u * u k) p
def eq_zero_of_pairing_vanishes (g : ℕ) : invariant_forms_submodule g × ConjugatePeriodLattice g →L[ℂ] invariant_forms_submodule g × ConjugatePeriodLattice g := (ContinuousLinearMap.fst ℂ _ _).prod 0
def joint_observable_filtration (i j : Option (Fin g)) (u : ConjugatePeriodLattice g) : ℂ := exi_136 i u * exi_136 j u
def sum_sq_norm_inner_matrix_mul_vec_eq (M : ℕ) (ν : (ConjugatePeriodLattice g → ℂ) → invariant_forms_submodule g → ℂ) (F : ConjugatePeriodLattice g → ℂ) (p : invariant_forms_submodule g × ConjugatePeriodLattice g) : ℂ := exists_bounded_conjugate_cocharacter ν F p / adjoint_relation_of_local_coordinates M p.1
def den (M : ℕ) : (Option (Fin g) × Option (Fin g)) × FiniteRelationWitnesses g M ⊕ Bool → invariant_forms_submodule g × ConjugatePeriodLattice g → ℂ
  | .inl k => fun p => sum_sq_norm_inner_matrix_mul_vec_eq M (EvenAutomorphicFunctionConditions M (eval_product_coeff_relation k.1.1 + eval_product_coeff_relation k.1.2) fun i => k.2 i) (joint_observable_filtration none none) (eq_zero_of_pairing_vanishes g p)
  | .inr false => fun p => (of fun i j => sum_sq_norm_inner_matrix_mul_vec_eq M (EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some i)) 0) (joint_observable_filtration (some j) none) (eq_zero_of_pairing_vanishes g p)).det
  | .inr true => sum_sq_norm_inner_matrix_mul_vec_eq M (EvenAutomorphicFunctionConditions M 0 0) (joint_observable_filtration none none)
def period_function_space (g M : ℕ) : Set (invariant_forms_submodule g × ConjugatePeriodLattice g → ℂ) :=
  {f | (∃ c i j, f = fun p => sum_sq_norm_inner_matrix_mul_vec_eq M (relation_witness_compatible M c) (joint_observable_filtration i j) (eq_zero_of_pairing_vanishes g p)) ∨ ∃ c i, f = sum_sq_norm_inner_matrix_mul_vec_eq M (relation_witness_compatible M c) (joint_observable_filtration i none)}
def extend_with_witnesses (g M : ℕ) : Set (invariant_forms_submodule g × ConjugatePeriodLattice g → ℂ) := period_function_space g M ∪ Set.range fun a p => (den M a p)⁻¹

theorem joint_filtration_holds : joint_observable_filtration (g := g) none none = 1 := funext fun _ => one_mul _
theorem joint_observable_some_none (j : Fin g) : joint_observable_filtration (some j) none = fun u => u j := funext fun _ => mul_one _
theorem factorial_exp_estimate (a : MonomialPhaseOperator g M) (p : invariant_forms_submodule g × ConjugatePeriodLattice g) : local_congruence_of_intertwining M a p = sum_sq_norm_inner_matrix_mul_vec_eq M (relation_witness_compatible M a.1) (joint_observable_filtration a.2.1 a.2.2) p := by
  unfold local_congruence_of_intertwining sum_sq_norm_inner_matrix_mul_vec_eq exists_bounded_conjugate_cocharacter joint_observable_filtration; rfl
theorem conjugate_cocharacter_apply (ν : (ConjugatePeriodLattice g → ℂ) → invariant_forms_submodule g → ℂ) (F : ConjugatePeriodLattice g → ℂ) (p : invariant_forms_submodule g × ConjugatePeriodLattice g) : exists_bounded_conjugate_cocharacter ν F (eq_zero_of_pairing_vanishes g p) = ν F p.1 :=
  congrArg (ν · p.1) (funext fun u => by simp [specialize_integer_variables, eq_zero_of_pairing_vanishes])
theorem normalized_form_apply (ν : (ConjugatePeriodLattice g → ℂ) → invariant_forms_submodule g → ℂ) (F : ConjugatePeriodLattice g → ℂ) (p : invariant_forms_submodule g × ConjugatePeriodLattice g) : sum_sq_norm_inner_matrix_mul_vec_eq M ν F (eq_zero_of_pairing_vanishes g p) = ν F p.1 / adjoint_relation_of_local_coordinates M p.1 := by
  rw [sum_sq_norm_inner_matrix_mul_vec_eq, conjugate_cocharacter_apply]; rfl
theorem observable_specialization_apply (ν : (ConjugatePeriodLattice g → ℂ) → invariant_forms_submodule g → ℂ) (p : invariant_forms_submodule g × ConjugatePeriodLattice g) : exists_bounded_conjugate_cocharacter ν (joint_observable_filtration none none) p = ν (specialize_integer_variables p.2) p.1 :=
  congrArg (ν · p.1) (funext fun u => by simp [joint_filtration_holds])
theorem factorial_bound_congr {ν : (ConjugatePeriodLattice g → ℂ) → invariant_forms_submodule g → ℂ} {F F' : ConjugatePeriodLattice g → ℂ} (h : ∀ u, F u = F' u) (p : invariant_forms_submodule g × ConjugatePeriodLattice g) :
    sum_sq_norm_inner_matrix_mul_vec_eq M ν F p = sum_sq_norm_inner_matrix_mul_vec_eq M ν F' p := by rw [funext h]
theorem adjoint_relation_of_comparison (eval_sum_smul_basis : ratio_multiplier_analytic_polynomial_condition) (hM : RationalMatrixFamilyBounds g M) {v : invariant_forms_submodule g} (wed_100 : v ∈ ReductionCompatible g) : adjoint_relation_of_local_coordinates M v ≠ 0 := automorphic_norm_ne_zero_1 eval_sum_smul_basis hM wed_100 0
theorem local_coordinates_eq_conjugate (p : invariant_forms_submodule g × ConjugatePeriodLattice g) : adjoint_relation_of_local_coordinates M p.1 = exists_bounded_conjugate_cocharacter (EvenAutomorphicFunctionConditions M 0 0) 1 (eq_zero_of_pairing_vanishes g p) := (conjugate_cocharacter_apply (EvenAutomorphicFunctionConditions M 0 0) 1 p).symm
theorem weight_orthogonality_symm (i j : Fin g) : sym (0 : invariant_forms_submodule g) i j = 0 := by simp [sym]

section
variable (exists_eq_of_mixed_moments : analytic_polynomial_data_condition)
include exists_eq_of_mixed_moments

theorem balancing_correction_bounded (i : Option (Fin g)) : bounded_correction_condition (exi_136 i) := by
  cases i
  exacts [one_satisfies_period_condition exists_eq_of_mixed_moments, bounded_correction_coordinate exists_eq_of_mixed_moments _]

theorem period_pairing_of_coordinate_powers (continuous_matrix_principle : paired_transform_analytic_at_and_fderiv) {Λ : ℕ} (hΛ : 0 < Λ) (a b : Fin g → ℝ) : period_pairing_condition_1 (cont_diff_at_smul_fderiv_apply Λ a b) := fun F p hF hp => by
  have f : AnalyticLinearTransform (cont_diff_at_smul_fderiv_apply Λ a b) := (exists_eq_of_mixed_moments g).2.2.2.2.2.2.1 _ _ _ hΛ
  have t1 := fun k => hasse_deriv_mul exists_eq_of_mixed_moments (hasse_deriv_mul exists_eq_of_mixed_moments hF (bounded_correction_coordinate exists_eq_of_mixed_moments k)) (bounded_correction_specialize exists_eq_of_mixed_moments p.2)
  have t2 := fun q : Fin g × Fin g => hasse_deriv_mul exists_eq_of_mixed_moments (hasse_deriv_mul exists_eq_of_mixed_moments (hasse_deriv_mul exists_eq_of_mixed_moments hF (bounded_correction_coordinate exists_eq_of_mixed_moments q.1)) (bounded_correction_coordinate exists_eq_of_mixed_moments q.2)) (bounded_correction_specialize exists_eq_of_mixed_moments p.2)
  refine ⟨(continuous_matrix_principle g Λ a b F p hΛ hF hp).1, fun ξ => ((continuous_matrix_principle g Λ a b F p hΛ hF hp).2 ξ).trans ?_⟩
  simp only [exists_bounded_conjugate_cocharacter]
  rw [← f.pol_100 exists_eq_of_mixed_moments hp _ _ t1, ← f.pol_100 exists_eq_of_mixed_moments hp _ _ t2, ← f.add' hp (bounded_correction_sum exists_eq_of_mixed_moments _ fun q => hasse_deriv_mul exists_eq_of_mixed_moments (exp_condition_const exists_eq_of_mixed_moments _) (t2 q))
    (bounded_correction_sum exists_eq_of_mixed_moments _ fun q => hasse_deriv_mul exists_eq_of_mixed_moments (exp_condition_const exists_eq_of_mixed_moments _) (t1 q))]
  refine congrArg (cont_diff_at_smul_fderiv_apply Λ a b · p.1) (funext fun u => ?_)
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, mul_sum, sum_mul, add_mul]
  exact congrArg₂ _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring) (sum_congr rfl fun _ _ => by ring)

theorem period_pairing_of_relation_witnesses (continuous_matrix_principle : paired_transform_analytic_at_and_fderiv) (c : FiniteRelationWitnesses g M) : period_pairing_condition_1 (relation_witness_compatible M c) := fun F p hF hp => by
  obtain ⟨a, b⟩ := period_pairing_of_coordinate_powers exists_eq_of_mixed_moments continuous_matrix_principle one_pos (fun j => -((c (.inr j) : ℕ) : ℝ) / M) (fun j => ((c (.inl j) : ℕ) : ℝ) / M) F p hF hp
  refine ⟨analyticAt_const.mul a, fun ξ => (DFunLike.congr_fun (fderiv_const_mul a.differentiableAt _) ξ).trans ?_⟩
  rw [ContinuousLinearMap.smul_apply, b, smul_eq_mul, mul_add, mul_sum, mul_sum]
  exact congrArg₂ _ (sum_congr rfl fun _ _ => mul_left_comm _ _ _) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem fderiv_single_second_coordinate {ν : (ConjugatePeriodLattice g → ℂ) → invariant_forms_submodule g → ℂ} (h : period_pairing_condition_1 ν) {F : ConjugatePeriodLattice g → ℂ} (hF : bounded_correction_condition F) {p : invariant_forms_submodule g × ConjugatePeriodLattice g} (hp : p.1 ∈ ReductionCompatible g) (k : Fin g)
    (ε : ℂ) : fderiv ℂ (exists_bounded_conjugate_cocharacter ν F) p (0, ε • Pi.single k 1) = ε * exists_bounded_conjugate_cocharacter ν (fun u => F u * u k) p := by
  rw [(h F p hF (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments hp)).2]
  simp [weight_orthogonality_symm, Pi.single_apply]

theorem period_pairing_of_matrix_bounds (continuous_matrix_principle : paired_transform_analytic_at_and_fderiv) (hM : RationalMatrixFamilyBounds g M) : period_pairing_condition_1 (EvenAutomorphicFunctionConditions (g := g) M 0 0) :=
  period_pairing_of_coordinate_powers exists_eq_of_mixed_moments continuous_matrix_principle (by have := Nat.le_of_dvd hM.localized_indicator_weight_sub_eq hM.2; omega) _ _

theorem homogeneous_quotient_span_eq_iff (i j : Option (Fin g)) : bounded_correction_condition (joint_observable_filtration i j) := hasse_deriv_mul exists_eq_of_mixed_moments (balancing_correction_bounded exists_eq_of_mixed_moments i) (balancing_correction_bounded exists_eq_of_mixed_moments j)

attribute [local irreducible] cont_diff_at_smul_fderiv_apply relation_witness_compatible EvenAutomorphicFunctionConditions P.adjoint_relation_of_local_coordinates

theorem exists_glued_residue_data {ν : (ConjugatePeriodLattice g → ℂ) → invariant_forms_submodule g → ℂ} (h : period_pairing_condition_1 ν) {v : invariant_forms_submodule g} (wed_100 : v ∈ ReductionCompatible g) : AnalyticCoordinateData fun i j t => exists_bounded_conjugate_cocharacter ν (joint_observable_filtration i j) (v, t) := by
  refine ⟨fun i => by simp only [show joint_observable_filtration none i = joint_observable_filtration i none from funext fun _ => mul_comm _ _], fun i j t ε => ?_⟩
  have transform_complex_function := homogeneous_quotient_span_eq_iff exists_eq_of_mixed_moments i none
  refine ((h _ (v, t) transform_complex_function (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100)).1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const 0 v).prodMk
    ((((hasDerivAt_id' (0 : ℂ)).const_mul ε).smul_const (Pi.single j 1 : ConjugatePeriodLattice g)).const_add t)) (by simp)).congr_deriv ?_
  rw [mul_one, fderiv_single_second_coordinate exists_eq_of_mixed_moments h transform_complex_function wed_100, show (fun u => joint_observable_filtration i none u * u j) = joint_observable_filtration i (some j) from funext fun u => by simp [joint_observable_filtration, exi_136]]

variable {G : Set (invariant_forms_submodule g × ConjugatePeriodLattice g → ℂ)} {b : ℕ}

theorem period_lattice_transform {ν : (ConjugatePeriodLattice g → ℂ) → invariant_forms_submodule g → ℂ} (h : period_pairing_condition_1 ν) {F : ConjugatePeriodLattice g → ℂ} (hF : bounded_correction_condition F) (π : invariant_forms_submodule g × ConjugatePeriodLattice g → invariant_forms_submodule g × ConjugatePeriodLattice g)
    (hπ : ∀ p, (π p).1 = p.1) (η : invariant_forms_submodule g × ConjugatePeriodLattice g) (h1 : ∀ k, Q (valuation_level_ideal g M) G b fun p => sum_sq_norm_inner_matrix_mul_vec_eq M ν (fun u => F u * u k) (π p))
    (h2 : η.1 = 0 ∨ ∀ k l, Q (valuation_level_ideal g M) G b fun p => sum_sq_norm_inner_matrix_mul_vec_eq M ν (fun u => F u * u k * u l) (π p)) :
    Q (valuation_level_ideal g M) G b fun p => fderiv ℂ (exists_bounded_conjugate_cocharacter ν F) (π p) η / adjoint_relation_of_local_coordinates M p.1 := by
  refine ((Q.pol_100 univ (F := fun (q : Fin g × Fin g) p => Real.pi * I * sym η.1 q.1 q.2 *
    sum_sq_norm_inner_matrix_mul_vec_eq M ν (fun u => F u * u q.1 * u q.2) (π p)) fun q _ => ?_).add
      (Q.pol_100 univ fun k _ => (h1 k).coeff_mul_sub_extremes_mem (η.2 k))).congr fun p hp => ?_
  · exact h2.elim (fun e => (Q.c b 0).congr fun _ _ => by rw [e, weight_orthogonality_symm, mul_zero, zero_mul]) fun h => (h _ _).coeff_mul_sub_extremes_mem _
  · rw [(h F _ hF (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments (hπ p ▸ hp.1))).2]
    simp only [add_div, sum_div, mul_div_assoc, sum_sq_norm_inner_matrix_mul_vec_eq, hπ]

variable (scaled_ratio_mem_valuation_subring : number_field_analytic_bound_criterion) (eval_sum_smul_basis : ratio_multiplier_analytic_polynomial_condition) (hM : RationalMatrixFamilyBounds g M)
include hM

include eval_sum_smul_basis in
theorem period_pairing_projection (continuous_matrix_principle : paired_transform_analytic_at_and_fderiv) {ν : (ConjugatePeriodLattice g → ℂ) → invariant_forms_submodule g → ℂ} (h : period_pairing_condition_1 ν) {F : ConjugatePeriodLattice g → ℂ} (hF : bounded_correction_condition F) (π : invariant_forms_submodule g × ConjugatePeriodLattice g →L[ℂ] invariant_forms_submodule g × ConjugatePeriodLattice g)
    (hπ : ∀ p, (π p).1 = p.1) {p : invariant_forms_submodule g × ConjugatePeriodLattice g} (hp : p ∈ valuation_level_ideal g M) :
    AnalyticAt ℂ (fun p => sum_sq_norm_inner_matrix_mul_vec_eq M ν F (π p)) p ∧ ∀ ξ, fderiv ℂ (fun p => sum_sq_norm_inner_matrix_mul_vec_eq M ν F (π p)) p ξ =
      fderiv ℂ (exists_bounded_conjugate_cocharacter ν F) (π p) (π ξ) / adjoint_relation_of_local_coordinates M p.1 -
        sum_sq_norm_inner_matrix_mul_vec_eq M ν F (π p) * (fderiv ℂ (exists_bounded_conjugate_cocharacter (EvenAutomorphicFunctionConditions M 0 0) 1) (eq_zero_of_pairing_vanishes g p) (eq_zero_of_pairing_vanishes g ξ) / adjoint_relation_of_local_coordinates M p.1) := by
  have a1 := (h F (π p) hF (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments (hπ p ▸ hp.1))).1
  have a2 := (period_pairing_of_matrix_bounds exists_eq_of_mixed_moments continuous_matrix_principle hM 1 (eq_zero_of_pairing_vanishes g p) (one_satisfies_period_condition exists_eq_of_mixed_moments) (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments hp.1)).1
  have n : exists_bounded_conjugate_cocharacter (EvenAutomorphicFunctionConditions M 0 0) 1 (eq_zero_of_pairing_vanishes g p) ≠ 0 := local_coordinates_eq_conjugate (M := M) p ▸ adjoint_relation_of_comparison eval_sum_smul_basis hM hp.1
  simp only [sum_sq_norm_inner_matrix_mul_vec_eq, hπ]
  simp only [local_coordinates_eq_conjugate]
  refine ⟨(a1.comp (π.analyticAt p)).div (a2.comp ((eq_zero_of_pairing_vanishes g).analyticAt p)) n, fun ξ => ?_⟩
  simp only [div_eq_mul_inv]
  rw [HasFDerivAt.fderiv (f := fun p => exists_bounded_conjugate_cocharacter ν F (π p) * (exists_bounded_conjugate_cocharacter (EvenAutomorphicFunctionConditions M 0 0) 1 (eq_zero_of_pairing_vanishes g p))⁻¹)
    ((a1.differentiableAt.hasFDerivAt.comp p π.hasFDerivAt).mul ((hasDerivAt_inv n).comp_hasFDerivAt p
      (a2.differentiableAt.hasFDerivAt.comp p (eq_zero_of_pairing_vanishes g).hasFDerivAt)))]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    Function.comp]
  ring

omit exists_eq_of_mixed_moments in
include eval_sum_smul_basis in
theorem derivation_cross_mul_of_cyclic {p : invariant_forms_submodule g × ConjugatePeriodLattice g} (wed_100 : p.1 ∈ ReductionCompatible g) : (∀ i, sum_sq_norm_inner_matrix_mul_vec_eq M (EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some i)) 0) (joint_observable_filtration none none) (eq_zero_of_pairing_vanishes g p) ≠ 0) ∧
    den M (.inr false) p = (∏ i, sum_sq_norm_inner_matrix_mul_vec_eq M (EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some i)) 0) (joint_observable_filtration none none) (eq_zero_of_pairing_vanishes g p)) * (transpose_pair_matrix_mul_self M p.1).det := by
  have n : ∀ i, EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some i)) 0 1 p.1 ≠ 0 := fun i => by simpa [eval_product_coeff_relation] using ((eval_sum_smul_basis g M hM).2.2 _ wed_100).1 (some i) none 0
  simp only [den, normalized_form_apply, joint_filtration_holds, joint_observable_some_none]
  refine ⟨fun i => div_ne_zero (n i) (adjoint_relation_of_comparison eval_sum_smul_basis hM wed_100), ?_⟩
  rw [← det_diagonal, ← det_mul]
  refine congrArg det (Matrix.ext fun i j => ?_)
  rw [diagonal_mul, transpose_pair_matrix_mul_self, of_apply, of_apply, mul_comm, div_mul_div_cancel₀ (n i)]

omit exists_eq_of_mixed_moments in
include eval_sum_smul_basis in
theorem det_den_ne_zero (a) {p : invariant_forms_submodule g × ConjugatePeriodLattice g} (hp : p ∈ valuation_level_ideal g M) : den M a p ≠ 0 := by
  have k := (eval_sum_smul_basis g M hM).2.2 _ hp.1
  rcases a with k' | _ | _
  · simp only [den, normalized_form_apply, joint_filtration_holds]
    exact div_ne_zero (k.1 _ _ _) (adjoint_relation_of_comparison eval_sum_smul_basis hM hp.1)
  · rw [(derivation_cross_mul_of_cyclic eval_sum_smul_basis hM hp.1).2]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun i _ => (derivation_cross_mul_of_cyclic eval_sum_smul_basis hM hp.1).1 i) k.2.1
  · simp only [den, sum_sq_norm_inner_matrix_mul_vec_eq, observable_specialization_apply]
    exact div_ne_zero hp.2 (adjoint_relation_of_comparison eval_sum_smul_basis hM hp.1)

theorem is_open_valuation_level_ideal (continuous_matrix_principle : paired_transform_analytic_at_and_fderiv) : IsOpen (valuation_level_ideal g M) :=
  isOpen_iff_mem_nhds.2 fun p hp => inter_mem (((exists_eq_of_mixed_moments g).2.2.2.2.1.preimage continuous_fst).mem_nhds hp.1)
    (((period_pairing_of_matrix_bounds exists_eq_of_mixed_moments continuous_matrix_principle hM _ p (homogeneous_quotient_span_eq_iff exists_eq_of_mixed_moments none none) (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments hp.1)).1.continuousAt.eventually_ne
      ((observable_specialization_apply (EvenAutomorphicFunctionConditions M 0 0) p).trans_ne hp.2)).mono fun q h => (observable_specialization_apply (EvenAutomorphicFunctionConditions M 0 0) q).symm.trans_ne h)

include scaled_ratio_mem_valuation_subring
theorem factorial_expansion_linear_combination (k : Fin g → ℤ) (c : power_series_order_ideal g → ℕ) : ∃ z : FiniteRelationWitnesses g M → ℂ, ∀ F, bounded_correction_condition F → ∀ p : invariant_forms_submodule g × ConjugatePeriodLattice g, p.1 ∈ ReductionCompatible g →
    sum_sq_norm_inner_matrix_mul_vec_eq M (EvenAutomorphicFunctionConditions M k c) F p = ∑ d, z d * sum_sq_norm_inner_matrix_mul_vec_eq M (relation_witness_compatible M d) F p := by
  obtain ⟨z, -, hz⟩ := scaled_ratio_mem_valuation_subring g M k c hM.localized_indicator_weight_sub_eq hM.exists_rescaled_parameter_bounds
  refine ⟨z, fun F hF p hp => ?_⟩
  simp only [sum_sq_norm_inner_matrix_mul_vec_eq, exists_bounded_conjugate_cocharacter, hz _ (hasse_deriv_mul exists_eq_of_mixed_moments hF (bounded_correction_specialize exists_eq_of_mixed_moments p.2)) _ (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments hp), sum_div, mul_div_assoc]

theorem factorial_exponential_estimate_1 (k : Fin g → ℤ) (c : power_series_order_ideal g → ℕ) {F : ConjugatePeriodLattice g → ℂ} (hF : bounded_correction_condition F) (π : invariant_forms_submodule g × ConjugatePeriodLattice g → invariant_forms_submodule g × ConjugatePeriodLattice g)
    (hπ : ∀ p, (π p).1 = p.1) (h : ∀ d, Q (valuation_level_ideal g M) G b fun p => sum_sq_norm_inner_matrix_mul_vec_eq M (relation_witness_compatible M d) F (π p)) :
    Q (valuation_level_ideal g M) G b fun p => sum_sq_norm_inner_matrix_mul_vec_eq M (EvenAutomorphicFunctionConditions M k c) F (π p) := by
  obtain ⟨z, hz⟩ := factorial_expansion_linear_combination exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM k c
  exact (Q.pol_100 univ fun d _ => (h d).coeff_mul_sub_extremes_mem (z d)).congr fun p hp => hz F hF _ (hπ p ▸ hp.1)

theorem period_pairing_condition (k : Fin g → ℤ) (c : power_series_order_ideal g → ℕ) (i j : Option (Fin g)) :
    Q (valuation_level_ideal g M) (period_function_space g M) 1 fun p => sum_sq_norm_inner_matrix_mul_vec_eq M (EvenAutomorphicFunctionConditions M k c) (joint_observable_filtration i j) (eq_zero_of_pairing_vanishes g p) :=
  factorial_exponential_estimate_1 exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM k c (homogeneous_quotient_span_eq_iff exists_eq_of_mixed_moments i j) (eq_zero_of_pairing_vanishes g) (fun _ => rfl) fun d => .gen (.inl ⟨d, i, j, rfl⟩)

theorem period_function_single_coordinate (i : Option (Fin g)) : Q (valuation_level_ideal g M) (period_function_space g M) 1 (sum_sq_norm_inner_matrix_mul_vec_eq M (EvenAutomorphicFunctionConditions M 0 0) (joint_observable_filtration i none)) :=
  factorial_exponential_estimate_1 exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM 0 0 (homogeneous_quotient_span_eq_iff exists_eq_of_mixed_moments i none) (fun p => p) (fun _ => rfl) fun d => .gen (.inr ⟨d, i, rfl⟩)

attribute [local irreducible] sum_sq_norm_inner_matrix_mul_vec_eq

theorem period_function_denominator (a) : Q (valuation_level_ideal g M) (period_function_space g M) (g + 1) (den M a) := by
  rcases a with k | _ | _
  · exact (period_pairing_condition exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM _ _ none none).mono (by omega)
  · exact (Q.det (d := 1) (A := fun p => of fun i j => sum_sq_norm_inner_matrix_mul_vec_eq M (EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some i)) 0) (joint_observable_filtration (some j) none) (eq_zero_of_pairing_vanishes g p)) fun i j =>
      period_pairing_condition exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM _ _ (some j) none).mono (by rw [Fintype.card_fin]; omega)
  · exact (period_function_single_coordinate exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM none).mono (by omega)

include eval_sum_smul_basis
theorem invariant_form_functional_bound (a) : Q (valuation_level_ideal g M) (extend_with_witnesses g M) (6 * g + 3) fun p => invariant_form_functional M a p.1 := by
  have up : ∀ {d f}, Q (valuation_level_ideal g M) (period_function_space g M) d f → Q (valuation_level_ideal g M) (extend_with_witnesses g M) d f := Q.le Set.subset_union_left
  have exists_uniform_adjoint_residual_bound : ∀ a, Q (valuation_level_ideal g M) (extend_with_witnesses g M) 1 fun p => (den M a p)⁻¹ := fun a => .gen (.inr ⟨a, rfl⟩)
  have a0 : ∀ c i, Q (valuation_level_ideal g M) (extend_with_witnesses g M) 1 fun p => sum_sq_norm_inner_matrix_mul_vec_eq M (relation_witness_compatible M c) (joint_observable_filtration i none) (eq_zero_of_pairing_vanishes g p) := fun c i => up (.gen (.inl ⟨c, i, _, rfl⟩))
  have B : ∀ i j, Q (valuation_level_ideal g M) (extend_with_witnesses g M) 2 fun p => transpose_pair_matrix_mul_self M p.1 i j := fun i j =>
    ((up (period_pairing_condition exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM (eval_product_coeff_relation (some i)) 0 (some j) none)).mul
      (exists_uniform_adjoint_residual_bound (.inl ((some i, none), fun _ => ⟨0, hM.localized_indicator_weight_sub_eq⟩)))).congr fun p hp => by
        show _ = _ * (sum_sq_norm_inner_matrix_mul_vec_eq M (EvenAutomorphicFunctionConditions M (eval_product_coeff_relation (some i) + 0) 0) _ _)⁻¹
        rw [add_zero, normalized_form_apply, normalized_form_apply, joint_filtration_holds, joint_observable_some_none, ← div_eq_mul_inv, div_div_div_cancel_right₀ (adjoint_relation_of_comparison eval_sum_smul_basis hM hp.1), transpose_pair_matrix_mul_self, of_apply]
  have D : ∀ i j, Q (valuation_level_ideal g M) (extend_with_witnesses g M) (Fintype.card (Fin g) * 2) fun p => ((transpose_pair_matrix_mul_self M p.1).updateRow j (Pi.single i 1)).det :=
    fun i j => Q.det fun k l => by
      simp only [updateRow_apply]; split_ifs
      exacts [Q.c _ _, B k l]
  have A : ∀ i j, Q (valuation_level_ideal g M) (extend_with_witnesses g M) (3 * g + 1) fun p => (transpose_pair_matrix_mul_self M p.1)⁻¹ i j := fun i j =>
    ((((exists_uniform_adjoint_residual_bound (.inr false)).mul (Q.witt_filtration_finset_prod univ (k := fun _ => 1) fun i => up (period_pairing_condition exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM (eval_product_coeff_relation (some i)) 0 none none))).mul
      (D i j)).mono (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; omega)).congr fun p hp => by
      rw [algebraic_size_matrix_entry, (derivation_cross_mul_of_cyclic eval_sum_smul_basis hM hp.1).2, mul_inv, mul_right_comm _⁻¹,
        inv_mul_cancel₀ (prod_ne_zero_iff.2 fun i _ => (derivation_cross_mul_of_cyclic eval_sum_smul_basis hM hp.1).1 i), one_mul]
  rcases a with (c | ⟨c, i⟩ | k) | k | k <;> simp only [invariant_form_functional, normalized_coordinate_ratio, Sum.elim_inl, Sum.elim_inr]
  · exact ((a0 c none).mono (by omega)).congr fun p _ => by rw [normalized_form_apply, joint_filtration_holds]
  · refine ((Q.pol_100 univ fun j _ => (A j i).mul (a0 c (some j))).mono (by omega)).congr fun p hp => ?_
    simp only [normalized_form_apply, joint_observable_some_none, ← mul_div_assoc, ← sum_div]
    rw [← (analytic_relation_transform exists_eq_of_mixed_moments M c).pol_100 exists_eq_of_mixed_moments (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments hp.1) _ _ (bounded_correction_coordinate exists_eq_of_mixed_moments)]
    exact congrArg (relation_witness_compatible M c · p.1 / _) (funext fun u => by simp [invariant_form_period, vecMul, dotProduct, mul_comm])
  · exact ((exists_uniform_adjoint_residual_bound (.inl k)).mono (by omega)).congr fun p _ => by simp only [den, normalized_form_apply, joint_filtration_holds, inv_div]
  · exact (B _ _).mono (by omega)
  · refine ((Q.pol_100 univ fun l _ => (Q.pol_100 univ fun m _ => (A m k.1).mul
      (up (period_pairing_condition exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM 0 0 (some m) (some l)))).mul (A l k.2)).mono (by omega)).congr fun p _ => ?_
    simp only [transfer_derivation_bounds, local_number_field_estimate, Matrix.mul_apply, transpose_apply, of_apply, normalized_form_apply]
    rfl

theorem joint_filtration_growth_bound (analytic_polynomial_condition_holds_4 : analytic_polynomial_condition_12) (continuous_matrix_principle : paired_transform_analytic_at_and_fderiv) (c i j) : Q (valuation_level_ideal g M) (extend_with_witnesses g M) 8 (sum_sq_norm_inner_matrix_mul_vec_eq M (relation_witness_compatible M c) (joint_observable_filtration i j)) := by
  have up : ∀ {d f}, Q (valuation_level_ideal g M) (period_function_space g M) d f → Q (valuation_level_ideal g M) (extend_with_witnesses g M) d f := Q.le Set.subset_union_left
  have exists_uniform_adjoint_residual_bound : ∀ a, Q (valuation_level_ideal g M) (extend_with_witnesses g M) 1 fun p => (den M a p)⁻¹ := fun a => .gen (.inr ⟨a, rfl⟩)
  have a1 : ∀ c i, Q (valuation_level_ideal g M) (extend_with_witnesses g M) 1 (sum_sq_norm_inner_matrix_mul_vec_eq M (relation_witness_compatible M c) (joint_observable_filtration i none)) := fun c i => up (.gen (.inr ⟨c, i, rfl⟩))
  have a0 : ∀ c i j, Q (valuation_level_ideal g M) (extend_with_witnesses g M) 1 fun p => sum_sq_norm_inner_matrix_mul_vec_eq M (relation_witness_compatible M c) (joint_observable_filtration i j) (eq_zero_of_pairing_vanishes g p) :=
    fun c i j => up (.gen (.inl ⟨c, i, j, rfl⟩))
  rcases j with _ | j
  · exact (a1 c i).mono (by omega)
  rcases i with _ | i
  · exact ((a1 c j).mono (by omega)).congr fun p _ => factorial_bound_congr (fun _ => mul_comm _ _) p
  have evr_100 := fun k => up (period_function_single_coordinate exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM k)
  have H : ∀ c, Q (valuation_level_ideal g M) (extend_with_witnesses g M) 5 fun p => sum_sq_norm_inner_matrix_mul_vec_eq M (relation_witness_compatible M c) (joint_observable_filtration i j) p * sum_sq_norm_inner_matrix_mul_vec_eq M (EvenAutomorphicFunctionConditions M 0 0) (joint_observable_filtration none none) p -
      sum_sq_norm_inner_matrix_mul_vec_eq M (relation_witness_compatible M c) (joint_observable_filtration i none) p * sum_sq_norm_inner_matrix_mul_vec_eq M (EvenAutomorphicFunctionConditions M 0 0) (joint_observable_filtration j none) p - sum_sq_norm_inner_matrix_mul_vec_eq M (relation_witness_compatible M c) (joint_observable_filtration j none) p * sum_sq_norm_inner_matrix_mul_vec_eq M (EvenAutomorphicFunctionConditions M 0 0) (joint_observable_filtration i none) p +
      sum_sq_norm_inner_matrix_mul_vec_eq M (relation_witness_compatible M c) (joint_observable_filtration none none) p * sum_sq_norm_inner_matrix_mul_vec_eq M (EvenAutomorphicFunctionConditions M 0 0) (joint_observable_filtration i j) p := fun c => by
    obtain ⟨z, hz⟩ := exists_admissible_scale_index exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring analytic_polynomial_condition_holds_4 hM c
    refine ((exists_uniform_adjoint_residual_bound (.inl ((none, none), c))).mul (Q.pol_100 univ fun d _ => (((a1 (d.2 0) none).mul (a1 (d.2 1) none)).coeff_mul_sub_extremes_mem (z d)).mul
      (((((a0 (d.2 2) i j).mul (a0 (d.2 3) none none)).add ((a0 (d.2 2) i none).mul (a0 (d.2 3) j none))).add
        ((a0 (d.2 2) j none).mul (a0 (d.2 3) i none))).add ((a0 (d.2 2) none none).mul (a0 (d.2 3) i j))))).congr fun p hp => ?_
    have := analytic_coordinate_comparison (exists_glued_residue_data exists_eq_of_mixed_moments (period_pairing_of_relation_witnesses exists_eq_of_mixed_moments continuous_matrix_principle c) hp.1) (exists_glued_residue_data exists_eq_of_mixed_moments (period_pairing_of_matrix_bounds exists_eq_of_mixed_moments continuous_matrix_principle hM) hp.1)
      (fun d : (FiniteRelationWitnesses g M × FiniteRelationWitnesses g M × FiniteRelationWitnesses g M) × (Fin 4 → FiniteRelationWitnesses g M) => exists_glued_residue_data exists_eq_of_mixed_moments (period_pairing_of_relation_witnesses exists_eq_of_mixed_moments continuous_matrix_principle (d.2 2)) hp.1)
      (fun d => exists_glued_residue_data exists_eq_of_mixed_moments (period_pairing_of_relation_witnesses exists_eq_of_mixed_moments continuous_matrix_principle (d.2 3)) hp.1)
      (z := fun d => z d * (exists_bounded_conjugate_cocharacter (relation_witness_compatible M (d.2 0)) (joint_observable_filtration none none) p * exists_bounded_conjugate_cocharacter (relation_witness_compatible M (d.2 1)) (joint_observable_filtration none none) p))
      (K := EvenAutomorphicFunctionConditions M 0 (fun i => c i) 1 p.1 * adjoint_relation_of_local_coordinates M p.1) (s := p.2)
      (fun t => by
        have := hz _ (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments hp.1) (p.2 + t) (p.2 - t)
        rw [show (1 / 2 : ℂ) • (p.2 + t + (p.2 - t)) = p.2 by module,
          show (1 / 2 : ℂ) • (p.2 + t - (p.2 - t)) = t by module] at this
        simp only [observable_specialization_apply, ← mul_assoc] at this ⊢
        exact this) i j
    have n1 := adjoint_relation_of_comparison eval_sum_smul_basis hM hp.1
    have e := congrArg (· / adjoint_relation_of_local_coordinates M p.1 ^ 4) this
    simp only [sum_div, Prod.mk.eta] at e
    rw [eq_inv_mul_iff_mul_eq₀ (det_den_ne_zero eval_sum_smul_basis hM _ hp)]
    refine Eq.trans ?_ (e.trans (sum_congr rfl fun d _ => ?_))
    · show sum_sq_norm_inner_matrix_mul_vec_eq M (EvenAutomorphicFunctionConditions M (0 + 0) _) _ _ * _ = _
      rw [add_zero, normalized_form_apply, congrArg (EvenAutomorphicFunctionConditions M 0 _ · p.1) joint_filtration_holds]
      simp only [sum_sq_norm_inner_matrix_mul_vec_eq]; field_simp
    · simp only [sum_sq_norm_inner_matrix_mul_vec_eq, show eq_zero_of_pairing_vanishes g p = (p.1, 0) from rfl]; ring
  obtain ⟨z, hz⟩ := factorial_expansion_linear_combination exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM 0 0
  have blm_100 : Q (valuation_level_ideal g M) (extend_with_witnesses g M) 6 (sum_sq_norm_inner_matrix_mul_vec_eq M (EvenAutomorphicFunctionConditions M 0 0) (joint_observable_filtration i j)) := ((exists_uniform_adjoint_residual_bound (.inr true)).mul
    (((Q.pol_100 univ fun d _ => (H d).coeff_mul_sub_extremes_mem (z d)).coeff_mul_sub_extremes_mem (1 / 2)).add (((evr_100 i).mul (evr_100 j)).mono (by omega)))).congr fun p hp => by
      rw [eq_inv_mul_iff_mul_eq₀ (det_den_ne_zero eval_sum_smul_basis hM _ hp), den]
      simp only [mul_add (z _), mul_sub (z _), ← mul_assoc (z _), sum_add_distrib, sum_sub_distrib, ← sum_mul,
        ← hz _ (homogeneous_quotient_span_eq_iff exists_eq_of_mixed_moments _ _) p hp.1]
      ring
  exact ((exists_uniform_adjoint_residual_bound (.inr true)).mul (((((H c).mono (by omega)).add (((a1 c i).mul (evr_100 j)).mono (by omega))).add
    (((a1 c j).mul (evr_100 i)).mono (by omega))).fg_adjoin_and_is_transcendence_basis ((a1 c none).mul blm_100))).congr fun p hp => by
      rw [eq_inv_mul_iff_mul_eq₀ (det_den_ne_zero eval_sum_smul_basis hM _ hp), den]; ring

theorem vanishing_of_monomial_relations (analytic_polynomial_condition_holds_4 : analytic_polynomial_condition_12) (derivative_condition_of_polynomial_bounds : analytic_derivative_condition_17) (continuous_matrix_principle : paired_transform_analytic_at_and_fderiv) (ξ : invariant_forms_submodule g × ConjugatePeriodLattice g) (hb : 100 * (6 * g + 3) ≤ b)
    (h3 : ξ.1 = 0 ∨ ∀ c i k l, Q (valuation_level_ideal g M) (extend_with_witnesses g M) b fun p => sum_sq_norm_inner_matrix_mul_vec_eq M (relation_witness_compatible M c) (fun u => joint_observable_filtration i none u * u k * u l) p) :
    ∀ f ∈ extend_with_witnesses g M, AnalyticOnNhd ℂ f (valuation_level_ideal g M) ∧ Q (valuation_level_ideal g M) (extend_with_witnesses g M) (g + 4 + b) fun p => fderiv ℂ f p ξ := by
  have u4 : ∀ c i j k l F, (∀ u, F u = exi_136 i u * exi_136 j u * exi_136 k u * exi_136 l u) →
      Q (valuation_level_ideal g M) (extend_with_witnesses g M) b fun p => sum_sq_norm_inner_matrix_mul_vec_eq M (relation_witness_compatible M c) F (eq_zero_of_pairing_vanishes g p) := fun c i j k l F e => by
    obtain ⟨P, p1, p2⟩ := derivative_condition_of_polynomial_bounds g M hM c i j k l
    exact ((Q.eval (invariant_form_functional_bound exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring eval_sum_smul_basis hM) p1).mono hb).congr fun p hp => by rw [normalized_form_apply, funext e]; exact p2 _ hp.1
  have d0 : Q (valuation_level_ideal g M) (extend_with_witnesses g M) b fun p => fderiv ℂ (exists_bounded_conjugate_cocharacter (EvenAutomorphicFunctionConditions M 0 0) 1) (eq_zero_of_pairing_vanishes g p) (eq_zero_of_pairing_vanishes g ξ) / adjoint_relation_of_local_coordinates M p.1 :=
    period_lattice_transform exists_eq_of_mixed_moments (period_pairing_of_matrix_bounds exists_eq_of_mixed_moments continuous_matrix_principle hM) (one_satisfies_period_condition exists_eq_of_mixed_moments) (eq_zero_of_pairing_vanishes g) (fun _ => rfl) _
      (fun k => factorial_exponential_estimate_1 exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM 0 0 (hasse_deriv_mul exists_eq_of_mixed_moments (one_satisfies_period_condition exists_eq_of_mixed_moments) (bounded_correction_coordinate exists_eq_of_mixed_moments k)) (eq_zero_of_pairing_vanishes g) (fun _ => rfl) fun d =>
        u4 d none k none none _ fun u => by simp [exi_136])
      (.inr fun k l => factorial_exponential_estimate_1 exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM 0 0 (hasse_deriv_mul exists_eq_of_mixed_moments (hasse_deriv_mul exists_eq_of_mixed_moments (one_satisfies_period_condition exists_eq_of_mixed_moments) (bounded_correction_coordinate exists_eq_of_mixed_moments k)) (bounded_correction_coordinate exists_eq_of_mixed_moments l)) (eq_zero_of_pairing_vanishes g) (fun _ => rfl)
        fun d => u4 d none k l none _ fun u => by simp [exi_136])
  have symmetric_shear_conjugation : ∀ f ∈ period_function_space g M, AnalyticOnNhd ℂ f (valuation_level_ideal g M) ∧ Q (valuation_level_ideal g M) (extend_with_witnesses g M) (1 + b) fun p => fderiv ℂ f p ξ := by
    rintro _ (⟨c, i, j, rfl⟩ | ⟨c, i, rfl⟩)
    · have d := fun p => period_pairing_projection exists_eq_of_mixed_moments eval_sum_smul_basis hM continuous_matrix_principle (period_pairing_of_relation_witnesses exists_eq_of_mixed_moments continuous_matrix_principle c) (homogeneous_quotient_span_eq_iff exists_eq_of_mixed_moments i j) (eq_zero_of_pairing_vanishes g) (fun _ => rfl) (p := p)
      exact ⟨fun p hp => (d p hp).1, (((period_lattice_transform exists_eq_of_mixed_moments (period_pairing_of_relation_witnesses exists_eq_of_mixed_moments continuous_matrix_principle c) (homogeneous_quotient_span_eq_iff exists_eq_of_mixed_moments i j) (eq_zero_of_pairing_vanishes g) (fun _ => rfl) (eq_zero_of_pairing_vanishes g ξ) (fun k =>
        u4 c i j k none _ fun u => (mul_one _).symm) (.inr fun k l => u4 c i j k l _ fun u => rfl)).mono
          (by omega)).fg_adjoin_and_is_transcendence_basis ((Q.gen (.inl (.inl ⟨c, i, j, rfl⟩))).mul d0)).congr fun p hp => (d p hp).2 ξ⟩
    · have d := fun p => period_pairing_projection exists_eq_of_mixed_moments eval_sum_smul_basis hM continuous_matrix_principle (period_pairing_of_relation_witnesses exists_eq_of_mixed_moments continuous_matrix_principle c) (homogeneous_quotient_span_eq_iff exists_eq_of_mixed_moments i none) (.id ℂ _) (fun _ => rfl) (p := p)
      simp only [ContinuousLinearMap.id_apply] at d
      exact ⟨fun p hp => (d p hp).1, (((period_lattice_transform exists_eq_of_mixed_moments (period_pairing_of_relation_witnesses exists_eq_of_mixed_moments continuous_matrix_principle c) (homogeneous_quotient_span_eq_iff exists_eq_of_mixed_moments i none) (fun p => p) (fun _ => rfl) ξ (fun k =>
        ((joint_filtration_growth_bound exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring eval_sum_smul_basis hM analytic_polynomial_condition_holds_4 continuous_matrix_principle c i k).mono (by omega)).congr fun p _ => factorial_bound_congr (fun u => by simp [joint_observable_filtration, exi_136]) p)
          (h3.imp id fun h => h c i)).mono (by omega)).fg_adjoin_and_is_transcendence_basis ((Q.gen (.inl (.inr ⟨c, i, rfl⟩))).mul d0)).congr
            fun p hp => (d p hp).2 ξ⟩
  rintro f (h | ⟨a, rfl⟩)
  · exact (symmetric_shear_conjugation f h).imp id fun h => h.mono (by omega)
  · exact (Q.exi_104 (Q.aev_100 (is_open_valuation_level_ideal exists_eq_of_mixed_moments hM continuous_matrix_principle) Set.subset_union_left ξ symmetric_shear_conjugation (period_function_denominator exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM a)) (fun _ => det_den_ne_zero eval_sum_smul_basis hM a)
      (.inr ⟨a, rfl⟩)).imp id fun h => h.mono (by omega)

theorem invariant_form_extension_bound (analytic_polynomial_condition_holds_4 : analytic_polynomial_condition_12) (derivative_condition_of_polynomial_bounds : analytic_derivative_condition_17) (continuous_matrix_principle : paired_transform_analytic_at_and_fderiv) (ξ : invariant_forms_submodule g × ConjugatePeriodLattice g) : ∀ f ∈ extend_with_witnesses g M, AnalyticOnNhd ℂ f (valuation_level_ideal g M) ∧
    Q (valuation_level_ideal g M) (extend_with_witnesses g M) (g + 4 + (8 + (g + 4 + 100 * (6 * g + 3)))) fun p => fderiv ℂ f p ξ := by
  refine vanishing_of_monomial_relations exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring eval_sum_smul_basis hM analytic_polynomial_condition_holds_4 derivative_condition_of_polynomial_bounds continuous_matrix_principle ξ (by omega) (.inr fun c i k l => (Q.aev_100 (is_open_valuation_level_ideal exists_eq_of_mixed_moments hM continuous_matrix_principle) subset_rfl _
    (vanishing_of_monomial_relations exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring eval_sum_smul_basis hM analytic_polynomial_condition_holds_4 derivative_condition_of_polynomial_bounds continuous_matrix_principle (0, (1 : ℂ) • Pi.single l 1) le_rfl (.inl rfl))
      (joint_filtration_growth_bound exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring eval_sum_smul_basis hM analytic_polynomial_condition_holds_4 continuous_matrix_principle c i k)).2.congr fun p hp => ?_)
  have d := (period_pairing_projection exists_eq_of_mixed_moments eval_sum_smul_basis hM continuous_matrix_principle (period_pairing_of_relation_witnesses exists_eq_of_mixed_moments continuous_matrix_principle c) (homogeneous_quotient_span_eq_iff exists_eq_of_mixed_moments i k) (.id ℂ _) (fun _ => rfl) hp).2 (0, (1 : ℂ) • Pi.single l 1)
  simp only [ContinuousLinearMap.id_apply] at d
  rw [show eq_zero_of_pairing_vanishes g (0, (1 : ℂ) • Pi.single l 1) = 0 from rfl, map_zero, zero_div, mul_zero, sub_zero,
    fderiv_single_second_coordinate exists_eq_of_mixed_moments (period_pairing_of_relation_witnesses exists_eq_of_mixed_moments continuous_matrix_principle c) (homogeneous_quotient_span_eq_iff exists_eq_of_mixed_moments i k) hp.1, one_mul, ← sum_sq_norm_inner_matrix_mul_vec_eq] at d
  exact (factorial_bound_congr (fun u => by simp [joint_observable_filtration, exi_136]) p).trans d.symm
end

theorem analytic_derivative_of_continuity (exists_eq_of_mixed_moments : analytic_polynomial_data_condition) (scaled_ratio_mem_valuation_subring : number_field_analytic_bound_criterion) (analytic_polynomial_condition_holds_4 : analytic_polynomial_condition_12) (eval_sum_smul_basis : ratio_multiplier_analytic_polynomial_condition) (derivative_condition_of_polynomial_bounds : analytic_derivative_condition_17) (continuous_matrix_principle : paired_transform_analytic_at_and_fderiv) : C.analytic_derivative_condition_21 := fun g M hM => by
  have s0 : period_function_space g M ⊆ Set.range (dot_product_singleton_words M) := by
    rintro _ (⟨c, i, j, rfl⟩ | ⟨c, i, rfl⟩)
    exacts [⟨.inl (c, i, j), funext fun p => factorial_exp_estimate (c, i, j) (eq_zero_of_pairing_vanishes g p)⟩, ⟨.inr (c, i, none), funext (factorial_exp_estimate (c, i, none))⟩]
  have hb : 4096 * (g + 1) ≤ M := by
    have h1 : g < 2 ^ g := Nat.lt_two_pow_self
    have h2 : 2 ^ (12 + g) ≤ exists_ring_maps_with_nilpotent_images 2 (g + 8) := Nat.pow_le_pow_right two_pos (by show _ ≤ 2 ^ (g + 8); rw [pow_add]; omega)
    have h3 := (refinement_mono_left (show 2 ≤ 3 by norm_num) (g + 8)).trans hM.1
    rw [pow_add] at h2
    omega
  have hb' : 8 + (g + 4 + (8 + (g + 4 + 100 * (6 * g + 3)))) ≤ M := by linarith
  refine ⟨_, inferInstance, den M, by simp [sq, two_mul], fun a => ⟨((period_function_denominator exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring hM a).le s0).map_pow_and_aeval_of_map_mul_right, fun _ => det_den_ne_zero eval_sum_smul_basis hM a⟩,
    fun a => ?_⟩
  have q : Q (valuation_level_ideal g M) (extend_with_witnesses g M) 8 (Sum.elim (dot_product_singleton_words M) (fun a p => (den M a p)⁻¹) a) := by
    rcases a with (a | a) | a
    · exact ((Q.gen (.inl (.inl ⟨a.1, a.2.1, a.2.2, rfl⟩))).mono (by omega)).congr fun p _ => factorial_exp_estimate a (eq_zero_of_pairing_vanishes g p)
    · exact (joint_filtration_growth_bound exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring eval_sum_smul_basis hM analytic_polynomial_condition_holds_4 continuous_matrix_principle _ _ _).congr fun p _ => factorial_exp_estimate a p
    · exact (Q.gen (.inr ⟨a, rfl⟩)).mono (by omega)
  have k := fun ξ => Q.aev_100 (is_open_valuation_level_ideal exists_eq_of_mixed_moments hM continuous_matrix_principle) subset_rfl ξ (invariant_form_extension_bound exists_eq_of_mixed_moments scaled_ratio_mem_valuation_subring eval_sum_smul_basis hM analytic_polynomial_condition_holds_4 derivative_condition_of_polynomial_bounds continuous_matrix_principle ξ) q
  refine ⟨(k 0).1, fun ξ => (((k ξ).2.mono hb').le ?_).map_pow_and_aeval_of_map_mul_right⟩
  rintro f (h | ⟨a, rfl⟩)
  · obtain ⟨a, rfl⟩ := s0 h
    exact ⟨.inl a, rfl⟩
  · exact ⟨.inr a, rfl⟩

end differentiable_function_integral_estimate.C.analytic_derivative_condition_21
