import P.LeExpandedBoundOfLevelLe_M87340
import P.ValuationPowMulLe_M74584
import P.ScalarEqZeroOfTangentRelation_M58352
import P.LocalCongruenceOfIntertwining_M77392

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.ContinuousPolynomialMaps
open finite_scale_index PolynomialMethods.K MvPolynomial
theorem eval_mul_of_is_homogeneous {σ : Type} [Fintype σ] {j : ℕ} {P : MvPolynomial σ ℂ} (p : P.IsHomogeneous j) (s : ℂ) (x : σ → ℂ) :
    eval (fun i => s * x i) P = s ^ j * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = j := by rw [← p (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem dependent_eval {Z r : ℕ} {P : MvPolynomial (Fin r) ℂ} (z : ContainsSpecialLinear_1 Z) (l : r ≤ Z) (p : ZeroFreePolydisc Z P) {x : Fin r → ℂ} (s : ∀ i, is_dependent_over_set Z (x i)) :
    is_dependent_over_set (A 1 Z) (eval x P) := by
  have : ScaleDominates (det_102 z) r 0 := ⟨l⟩
  have : BoundedProjectionData ℂ (det_102 z) x 0 := ⟨fun y => s y.1⟩
  have := PadicComplexValuation.flat_step_of_bounded_projectors (s := det_102 z) p
  exact is_dependent_over_set_mono (K.exists_uniform_bound_of_small_sq_integral (K := ℂ) (det_102 z) 99 (b := eval x P) (by decide) ()) (special_linear_bound_aux z 99)
theorem indexed_product_dependence_bound {Z j r : ℕ} (z : ContainsSpecialLinear_1 Z) (l : j ≤ Z) {x : Fin r → ℂ} (s : ∀ i, is_dependent_over_set Z (x i)) (I : Fin j → Fin r) :
    is_dependent_over_set (A 1 Z) (∏ l, x (I l)) := by
  have : ScaleDominates (det_102 z) j 0 := ⟨l⟩
  have : ∀ i, BoundedProjectionData ℂ (det_102 z) (x i) 0 := fun i => ⟨fun _ => s i⟩
  exact is_dependent_over_set_mono (K.exists_uniform_bound_of_small_sq_integral (K := ℂ) (det_102 z) 99 (b := ∏ l, x (I l)) (by decide) ()) (special_linear_bound_aux z 99)
theorem polynomial_bound_of_analytic_regularity (bounded_aeval_int : absolute_value_hypothesis) (exists_integral_commutator_expansion : polynomial_differential_condition_15.unit_valuation_locus_realization) (pr : polynomial_differentiation_condition_1.minor_vanishing_differential_condition) (norm_leading_coeff_mul_le : intermediate_valuation_bound_3) {F : ℕ → ℕ} (g : GradedFractionGenerators F) (wr : analytic_regularity_3 F) : base_change_compatibility_transfer F := by
  intro D R q h B l M m v m0 mul_pair_indexed_matrix_apply
  obtain ⟨w, r, η, d, sz, transform_polynomial_pair, va⟩ := h B l M m v m0 mul_pair_indexed_matrix_apply
  obtain ⟨β, hβ⟩ := (exists_integral_commutator_expansion D).1
  obtain ⟨cd, c⟩ := polynomial_differential_condition_15.K.ex exists_integral_commutator_expansion hβ
  obtain ⟨t, P, t0, hP⟩ := wr D R q h (F B) (l.trans (indicator_transform_le_smul g B)) M w r η β (arithmetic_family_mono_3 v (indicator_transform_le_smul g B)) sz transform_polynomial_pair
    (fun B' b => va B' ((indicator_transform_le_smul g B).trans b)) hβ
  have polynomial_coordinate_error : GradedFractionGenerators (mem_succ_of_bounded_iteration F) := graded_fraction_generators_iterate g (j := 99) (by omega)
  have evaluate_relation_family : ∀ x, F x ≤ mem_succ_of_bounded_iteration F x := map_mul_eq_trace_mul g (j := 1) (k := 99) (by omega)
  generalize mem_succ_of_bounded_iteration F = G at hP polynomial_coordinate_error evaluate_relation_family ⊢
  have a1 : ∀ x, A 1 x ≤ G x := fun x => (stage_bound_mono_1 (by omega) x).trans (polynomial_coordinate_error.le x)
  have top : ∀ x, G (G (G x)) ≤ mem_succ_of_bounded_iteration G x := map_mul_eq_trace_mul polynomial_coordinate_error (j := 3) (k := 99) (by omega)
  have nz : ∀ y ∈ D.X, ∃ I, eval (η y) (P I) ≠ 0 := fun y x => (PolynomialCharts.scalar_eq_zero_of_tangent_relation c bounded_aeval_int v.1 v.2.1 transform_polynomial_pair.2 x).imp fun I n =>
    right_ne_zero_of_mul (((hP I).2.2 y x).symm.trans_ne (pow_ne_zero w n))
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, e, u, θ, u0, recursive_bound_iff_norm_le, hθ⟩ := PolynomialCharts.exists_normalized_inverse_family norm_leading_coeff_mul_le v.1 v.2.1 transform_polynomial_pair.2 (Nat.succ_pos _) (Q := P) (fun I => ⟨(hP I).1, fun t' =>
    PolynomialCharts.valuation_pow_mul_le (pr D M w r η β I v.1 v.2.1 (PolynomialCharts.differential_height_coordinate transform_polynomial_pair.2) hβ).2.1 (t' / t) fun y x =>
      ((congrArg (t' / t * ·) ((hP I).2.2 y x)).trans (by rw [← mul_assoc, div_mul_cancel₀ _ t0])).symm⟩) nz
  have b : ContainsSpecialLinear_1 (F B) := q.sd.1.trans (l.trans (indicator_transform_le_smul g B))
  have : ScaleDominates (det_102 b) w 0 := ⟨le_of_add_le_left sz⟩
  have : ScaleDominates (det_102 b) r 0 := ⟨le_of_add_le_right sz⟩
  have : ScaleDominates (det_102 b) (W.differential_anticommutes_with_action D) 0 := ⟨((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans (q.sd.2.1.1.trans (l.trans (indicator_transform_le_smul g B)))⟩
  have n1 : w * (W.differential_anticommutes_with_action D + 1) + 1 ≤ A 1 (F B) := bound_of_contains_special_linear b _
  have power_growth_estimate_of_le_pow : w * (w * (W.differential_anticommutes_with_action D + 1) + 1) + (Fintype.card (Fin (W.differential_anticommutes_with_action D + 1) → Fin r) + r ^ (w * (W.differential_anticommutes_with_action D + 1) + 1)) ≤ A 1 (F B) := bound_of_contains_special_linear b _
  refine ⟨_, k, θ, d.mul_right _, (((Nat.add_le_add_left shifted_commutator_sandwich_eq_zero _).trans power_growth_estimate_of_le_pow).trans (a1 _)).trans
    ((polynomial_coordinate_error.mono ((evaluate_relation_family B).trans (indicator_transform_le_smul polynomial_coordinate_error _))).trans (top B)), recursive_bound_iff_norm_le, fun B' l' y cm => ⟨fun z => ?_, ?_⟩⟩
  · obtain ⟨I, n⟩ := nz y cm.1.1
    obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := recursive_bound_iff_norm_le.1.2.2.2.2 1 (fun y => eval (η y) (P I)) (by rw [mul_one]; exact PolynomialCharts.homogeneous_eval_weight (PolynomialCharts.differential_height_coordinate transform_polynomial_pair.2) (hP I).1)
    refine n ((definable_formula_exists_arrays y cm.1.1).trans ?_)
    rw [z, eval_zero]
    exact bracket_quadratic_form_le.coeff_eq_zero (by simp)
  obtain ⟨-, s, s0, hs⟩ := va B' l' y cm
  have m1 : G (F B) ≤ G (F B') := polynomial_coordinate_error.mono (g.mono l')
  have z : ContainsSpecialLinear_1 (G (F B')) := b.trans ((indicator_transform_le_smul polynomial_coordinate_error _).trans m1)
  have hs' := fun i => is_dependent_over_set_mono (hs i) (indicator_transform_le_smul polynomial_coordinate_error _)
  refine ⟨s ^ (w * (W.differential_anticommutes_with_action D + 1) + 1) / u, div_ne_zero (pow_ne_zero _ s0) u0, fun i =>
    is_dependent_over_set_mono (R := A 1 (G (F B'))) ?_ ((a1 _).trans ((polynomial_coordinate_error.mono (polynomial_coordinate_error.mono (evaluate_relation_family B'))).trans (top B')))⟩
  rw [hθ, ← mul_assoc, div_mul_cancel₀ _ u0]
  rcases e i with I | I
  · rw [Sum.elim_inl, ← eval_mul_of_is_homogeneous (hP I).1]
    exact dependent_eval z ((le_of_add_le_right sz).trans ((indicator_transform_le_smul polynomial_coordinate_error _).trans m1))
      ⟨(hP I).1.totalDegree_le.trans (n1.trans ((a1 _).trans m1)), fun μ => is_dependent_over_set_mono ((hP I).2.1 μ) m1⟩ hs'
  · have := indexed_product_dependence_bound z (n1.trans ((a1 _).trans m1)) hs' I
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] at this
    simpa only [Sum.elim_inr, map_prod, eval_X] using this

end PolynomialMethods.AdjointGeneratingTriple.ContinuousPolynomialMaps
