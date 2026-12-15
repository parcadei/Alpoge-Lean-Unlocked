import P.EvenHeightInequalities_M73985
import P.TrdegOfIndependentCoordinatePolynomial_M93026
import P.LocalCongruenceOfIntertwining_M77392
import P.IsIntegralOfPrimeLocalTests_M25709
import P.FieldRangeLeOfRatiosGenerate_M17013

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.weighted_residue_bound.ArithmeticPlaces
open finite_scale_index Matrix NormedSpace Filter Topology finite_scale_index.L finite_scale_index.is_adjoint_weight_basis finite_scale_index.is_adjoint_weight_basis.int_102 finite_scale_index.is_adjoint_weight_basis.MinimalPolynomial_2 finite_scale_index.polynomial_differentiation_condition_1.A PolynomialMethods.K
open W (bifiltration_and_deriv_compatibility_of_over BoundedCentralizerWitness)
open polynomial_differentiation_condition_1 (quadratic_forms_eq_sum_embeddings ModularDivisibilityData)
variable {D : IsHypersurfacePresentation} {m n : ℕ} {Q g g' u : transform_compatible D.n ℝ} {y : complex_coordinate_condition D.n ℝ}

def NormalizedWeightCoordinates (Q g g' : transform_compatible n ℝ) : Prop := ∀ (μ : ℝ) (w : complex_coordinate_condition n ℝ), gᵀ * Q = Q * g' ∧ g * g' = g' * g ∧ ((g + g') *ᵥ w = μ • w → ¬ w = 0 → 0 < μ)
theorem galois_valuation_estimate (h : y ∈ D.X) (a : N.ProductFieldAutomorphism D g) (k : NormalizedWeightCoordinates (D.exists_exponential_summability y) g g') : g ∈ BoundedCentralizerWitness D := by
  obtain ⟨n1, d⟩ := AdmissibleHeightParameters.exists_invertible_matrix_of_composition (AdmissibleHeightParameters.pos_of_finite_size (mem_homogeneous_system_1 h)) (c := AdmissibleHeightParameters.complex_of_rooted_direction_system g) (c' := AdmissibleHeightParameters.complex_of_rooted_direction_system g') (by
    rw [AdmissibleHeightParameters.complex_cast_conj_transpose, ← map_mul, ← map_mul]; exact congrArg _ (k 0 0).1) (by rw [← map_mul, (k 0 0).2.1, map_mul])
  have re : ∀ a ∈ AdmissibleHeightParameters.IntegralMatrixHypotheses (AdmissibleHeightParameters.complex_of_rooted_direction_system g), 0 < a.re := fun a ⟨v, v0, e⟩ => by
    have e' : AdmissibleHeightParameters.complex_of_rooted_direction_system (g + g') *ᵥ v = ((2 * a.re : ℝ) : ℂ) • v := by rw [map_add, add_mulVec, e, n1 a v e, ← add_smul, ← Complex.add_conj]; rfl
    refine pos_of_mul_pos_right (a := 2) (by_contra fun c => v0 (funext fun i => Complex.ext
      (congrFun (not_not.1 (mt ((k _ fun j => (v j).re).2.2 (funext fun j => ?_)) c)) i)
      (congrFun (not_not.1 (mt ((k _ fun j => (v j).im).2.2 (funext fun j => ?_)) c)) i))) zero_le_two
    · simpa [mulVec, dotProduct] using congrArg Complex.re (congrFun e' j)
    · simpa [mulVec, dotProduct] using congrArg Complex.im (congrFun e' j)
  have z : ∀ a ∈ AdmissibleHeightParameters.IntegralMatrixHypotheses (AdmissibleHeightParameters.complex_of_rooted_direction_system g), a ≠ 0 := fun a h e => (re a h).ne' (congrArg _ e)
  have ar := fun a h => abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl (re a h)))
  obtain ⟨Z, a1, a2⟩ := AdmissibleHeightParameters.aev_100 (mem_homogeneous_system_1 h) (AdmissibleHeightParameters.parabolic_lie_automorphism_transform a.2) d (ψ := Complex.log) (fun a ha b hb => (Complex.log_mul_eq_add_log_iff (z a ha) (z b hb)).2
    ⟨by linarith [(ar a ha).1, (ar b hb).1], by linarith [(ar a ha).2, (ar b hb).2]⟩) (g := 1) (fun x => by simp) (mul_one _) fun a h =>
    ⟨star a, Complex.log_conj a (by linarith [(ar a h).2, Real.pi_pos]), fun v e => by
      rw [map_one, one_mulVec, ← star_smul, ← e, AdmissibleHeightParameters.star_mul_vec, AdmissibleHeightParameters.map_conj_eq_self]⟩
  rw [map_one, one_mulVec] at a1
  obtain ⟨Z, rfl⟩ := AdmissibleHeightParameters.logarithmic_size_estimate a1
  exact AdmissibleHeightParameters.valuation_estimate_injective (d.ext fun a ha v e => by rw [AdmissibleHeightParameters.complex_cast_exp_ad, a2 a v e, Complex.exp_log (z a ha), e] : AdmissibleHeightParameters.complex_of_rooted_direction_system g = AdmissibleHeightParameters.complex_of_rooted_direction_system (exp (ad D.L ℝ Z))) ▸ exp_ad_mem_centralizer Z
theorem isolate_weight_component {S g g' : transform_compatible n ℝ} (p : S.PosDef) {μ : ℝ} {w} (a : ¬ w = 0 → 0 < w ⬝ᵥ S *ᵥ g *ᵥ w ∧ 0 < w ⬝ᵥ S *ᵥ g' *ᵥ w) (e : (g + g') *ᵥ w = μ • w)
    (z : ¬ w = 0) : 0 < μ := by
  have := add_pos (a z).1 (a z).2
  rw [← dotProduct_add, ← mulVec_add, ← add_mulVec, e, mulVec_smul, dotProduct_smul] at this
  exact pos_of_mul_pos_left this (p.dotProduct_mulVec_pos z).le
theorem ope_100 {S : transform_compatible n ℝ} (p : S.PosDef) (v w : complex_coordinate_condition n ℝ) : v ⬝ᵥ S *ᵥ w = w ⬝ᵥ S *ᵥ v := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, show Sᵀ = S from p.1]
theorem analytic_condition_of_polynomial_estimate : eventually_exists_paired_representation_at_point := fun D y g g' h a b c k => galois_valuation_estimate h a fun _ w => ⟨b, c, isolate_weight_component (local_approximation_bound.matrix_pos_def_of_mem h) fun z => ⟨k w z, by
  rw [mulVec_mulVec, ← b, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ope_100 (local_approximation_bound.matrix_pos_def_of_mem h)]; exact k w z⟩⟩
variable (D Q u) in
def normalized_weight_factorization : Prop := ∃ a b b' : transform_compatible D.n ℝ, N.ProductFieldAutomorphism D a ∧ N.ProductFieldAutomorphism D b ∧ NormalizedWeightCoordinates Q a a ∧ NormalizedWeightCoordinates Q b b' ∧ u = a * b
theorem regular_away_from_pole_criterion (h : y ∈ D.X) (m : u ∈ BoundedCentralizerWitness D) (k : (D.exists_exponential_summability y * u + (D.exists_exponential_summability y * u)ᵀ).PosDef) : normalized_weight_factorization D (D.exists_exponential_summability y) u := by
  have p := local_approximation_bound.matrix_pos_def_of_mem h
  have k' : ∀ w, ¬ w = 0 → 0 < w ⬝ᵥ D.exists_exponential_summability y *ᵥ u *ᵥ w := fun w z => by
    have := k.dotProduct_mulVec_pos z
    rw [star_trivial, add_mulVec, dotProduct_add, mulVec_transpose, dotProduct_comm w (_ ᵥ* _), ← dotProduct_mulVec, ← mulVec_mulVec] at this
    linarith
  obtain ⟨v, complex_coordinate_components, e, -⟩ := exists_polynomial_inverse_family h ((finite_family_of_mem_centralizer m).2 y h)
  have q : (D.exists_exponential_summability y * exp (ad D.L ℝ v)).PosDef := by
    have := (subset_polynomial.ex (mem_homogeneous_system_1 h) (Y := -v) ((mulVec_neg _ _).trans (congrArg _ complex_coordinate_components))).2.2.1
    rwa [ad_neg_2, neg_neg] at this
  have map_tensor_action_1 := exp_ad_mem_centralizer (D := D) v
  generalize exp (ad D.L ℝ v) = a at e q map_tensor_action_1
  obtain ⟨b, combine_algebra_blocks, rfl⟩ : ∃ b ∈ BoundedCentralizerWitness D, u = a * b := ⟨_, bounded_centralizer_mul_mem (bounded_centralizer_inv map_tensor_action_1) m, by rw [← mul_assoc, (exists_column_submatrix_factorization map_tensor_action_1).1, one_mul]⟩
  have f := analytic_on_complex_ball.P.form_matrix_transform (finite_family_of_mem_centralizer combine_algebra_blocks).1 y
  rw [mulVec_injective_of_isUnit (.of_mul_eq_one _ (exists_column_submatrix_factorization map_tensor_action_1).1) ((mulVec_mulVec y a b).trans e)] at f
  refine ⟨a, b, b⁻¹, (finite_family_of_mem_centralizer map_tensor_action_1).1, (finite_family_of_mem_centralizer combine_algebra_blocks).1, fun _ w => ⟨(congrArg (aᵀ * ·) p.1.symm).trans ((transpose_mul _ a).symm.trans q.1), rfl,
    isolate_weight_component p fun z => and_self_iff.2 (mulVec_mulVec w _ a ▸ q.dotProduct_mulVec_pos z)⟩, fun _ w => ⟨(congrArg (bᵀ * ·) f).trans (by
      rw [← mul_assoc, ← transpose_mul, (exists_column_submatrix_factorization combine_algebra_blocks).2, transpose_one, one_mul]), (exists_column_submatrix_factorization combine_algebra_blocks).1.trans (exists_column_submatrix_factorization combine_algebra_blocks).2.symm, isolate_weight_component q fun z => ⟨?_, ?_⟩⟩, rfl⟩
  · simpa only [← mulVec_mulVec] using k' w z
  have := k' (b⁻¹ *ᵥ w) fun c => z (by rw [← one_mulVec w, ← (exists_column_submatrix_factorization combine_algebra_blocks).1, ← mulVec_mulVec, c, mulVec_zero])
  rwa [mulVec_mulVec w, mul_assoc, (exists_column_submatrix_factorization combine_algebra_blocks).1, mul_one, mulVec_mulVec, ope_100 q] at this
theorem eventually_matrix_factorization (A : transform_compatible m ℝ) : ∀ᶠ B in 𝓝 A, ∃ P Q, A = P * B * Q := by
  obtain ⟨r, e⟩ := (toLin' A).rangeRestrict.exists_rightInverse_of_surjective (toLin' A).range_rangeRestrict
  obtain ⟨b, rfl⟩ := r.exists_extend
  obtain ⟨b, rfl⟩ := toLin'.surjective b
  have i : A * (b * A) = A := ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact congrArg Subtype.val (LinearMap.congr_fun e ⟨_, v, rfl⟩)
  refine (((show Continuous fun B : transform_compatible m ℝ => 1 + b * (B - A) by fun_prop).matrix_det.tendsto' A 1 (by simp)).eventually_ne one_ne_zero).mono
    fun B h => ⟨A * (1 + b * (B - A))⁻¹ * b, b * A, ?_⟩
  rw [mul_assoc, mul_assoc, show b * (B * (b * A)) = (1 + b * (B - A)) * (b * A) by
    rw [add_mul, one_mul, mul_assoc, sub_mul, i, mul_sub, add_sub_cancel], mul_assoc, nonsing_inv_mul_cancel_left _ _ h.isUnit, i]
section
variable (r : Fin n → transform_compatible m ℝ) (ψ a : transform_compatible m ℝ) (t : transform_compatible n ℝ)
def IntegralMatrixRealization (Y : transform_compatible m ℝ) : Prop := ∀ x : complex_coordinate_condition n ℝ, Y * a = a * Y ∧ (t *ᵥ x = x → Y * ∑ k, x k • r k = (∑ k, x k • r k) * Y)
def is_valuation_admissible (E : transform_compatible m ℝ) : Prop := ∀ Y : transform_compatible m ℝ, E * E = E ∧ IntegralMatrixRealization r a t E ∧ (IntegralMatrixRealization r a t Y → E * Y = Y * E)
def AffineLieMorphism (h : transform_compatible n ℝ) (A : transform_compatible m ℝ) : Prop := ∀ x : complex_coordinate_condition n ℝ, Aᵀ * ψ * A = ψ ∧ A * a = a * A ∧ A * ∑ k, x k • r k = (∑ k, (h *ᵥ x) k • r k) * A
end
variable (D Q) in
def bilinear_indexed_matrix (r : Fin D.n → transform_compatible m ℝ) (ψ a : transform_compatible m ℝ) (t : Fin 2 → transform_compatible D.n ℝ) (c : ℝ) : Prop := ∀ l : Fin 2 → transform_compatible D.n ℝ,
  (∀ i, N.ProductFieldAutomorphism D (l i) ∧ l i * l i = 1 ∧ ∀ w : complex_coordinate_condition D.n ℝ, c * ((l i - t i) *ᵥ w) ⬝ᵥ Q *ᵥ (l i - t i) *ᵥ w ≤ w ⬝ᵥ Q *ᵥ w) →
    ∃ (u : Fin 2 → transform_compatible D.n ℝ) (U : Fin 2 → transform_compatible m ℝ) (V : transform_compatible m ℝ), (∀ i, normalized_weight_factorization D Q (u i) ∧ AffineLieMorphism r ψ a (u i) (U i) ∧ l i * u i = u i * t i) ∧
      V * U 1 = 1 ∧ ∀ N E : transform_compatible m ℝ, is_valuation_admissible r a (t 0) N → is_valuation_admissible r a (t 1) E → ∃ P P' : transform_compatible m ℝ, E * N = P * (E * V * U 0 * N) * P'
section
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable (s : K.Sc) [ProductCoordinateModel complex_series_value s] [K.EvenHeightInequalities s D.L 0] [ScaleDominates s m 0] (Q) (r : Fin D.n → transform_compatible m ℝ) (ψ a : transform_compatible m ℝ) [BoundedProjectionData ℝ s Q 20] [BoundedProjectionData ℝ s r 0] [BoundedProjectionData ℝ s ψ 0] [BoundedProjectionData ℝ s a 0]
theorem matrix_relation_complexity_bound : HasBoundedRelationComplexity complex_series_value s (fun _ u => normalized_weight_factorization D Q u) 90 := by
  have : HasBoundedRelationComplexity complex_series_value s (fun _ (p : transform_compatible D.n ℝ × transform_compatible D.n ℝ) => NormalizedWeightCoordinates Q p.1 p.2) 40 := by unfold NormalizedWeightCoordinates; exact HasBoundedRelationComplexity.up inferInstance (by decide)
  have := this.comp₂
  unfold normalized_weight_factorization; exact HasBoundedRelationComplexity.up inferInstance (by decide)
theorem bounded_relation_complexity_of_projection (t : transform_compatible D.n ℝ) [BoundedProjectionData ℝ s t 0] : HasBoundedRelationComplexity complex_series_value s (fun _ E => is_valuation_admissible r a t E) 90 := by
  have : HasBoundedRelationComplexity complex_series_value s (fun _ Y => IntegralMatrixRealization r a t Y) 40 := by unfold IntegralMatrixRealization; exact HasBoundedRelationComplexity.up inferInstance (by decide)
  have := this.comp
  unfold is_valuation_admissible; exact HasBoundedRelationComplexity.up inferInstance (by decide)
theorem bounded_bilinear_relation_complexity (t : Fin 2 → transform_compatible D.n ℝ) [BoundedProjectionData ℝ s t 0] : HasBoundedRelationComplexity complex_series_value s (fun _ c => bilinear_indexed_matrix D Q r ψ a t c) 200 := by
  have : HasBoundedRelationComplexity complex_series_value s (fun _ (p : transform_compatible D.n ℝ × transform_compatible m ℝ) => AffineLieMorphism r ψ a p.1 p.2) 40 := by unfold AffineLieMorphism; exact HasBoundedRelationComplexity.up inferInstance (by decide)
  have := this.comp₂
  have := (matrix_relation_complexity_bound Q s).comp
  have := fun i => (bounded_relation_complexity_of_projection s r a (t i)).comp
  unfold bilinear_indexed_matrix; exact HasBoundedRelationComplexity.up inferInstance (by decide)
end
variable {ρ : Fin D.n → transform_compatible m ℚ} {ψ a : transform_compatible m ℚ} {z A : transform_compatible m ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {e : Fin 2 → transform_compatible m ℚ} (d : ModularDivisibilityData ρ ψ a y z t e)
theorem conjugate_matrix_action_bound {t Y} : IntegralMatrixRealization (fun i => bifiltration_and_deriv_compatibility_of_over (ρ i)) (bifiltration_and_deriv_compatibility_of_over a) (bifiltration_and_deriv_compatibility_of_over t) Y ↔ hypersurface_coefficient_family ρ a Y t := ⟨fun h => ⟨(h 0).1, fun x => (h x).2⟩, fun h x => ⟨h.1, h.2 x⟩⟩
include d
theorem bounded_relation_complexity_of_section_coordinate (i) : analytic_on_complex_ball.differential_height_family_condition D (bifiltration_and_deriv_compatibility_of_over (t i)) :=
  ⟨⟨isUnit_det_of_right_inverse (hom_200 d.pair.1 i), hom_intertwines_ad (d.pair.1.inv i).1.2.2⟩, (d.pair.1.inv i).1.2.2.2⟩
theorem exists_bounded_integer_scaling {i} (h : g ∈ BoundedCentralizerWitness D) (k : g * bifiltration_and_deriv_compatibility_of_over (t i) = bifiltration_and_deriv_compatibility_of_over (t i) * g) (u : Lift ρ ψ a g A) :
    is_valuation_admissible (fun i => bifiltration_and_deriv_compatibility_of_over (ρ i)) (bifiltration_and_deriv_compatibility_of_over a) (bifiltration_and_deriv_compatibility_of_over (t i)) (A * bifiltration_and_deriv_compatibility_of_over (e i) * A⁻¹) := fun Y => by
  have q := d.pair.1
  refine ⟨conjugate_idempotent q u i, conjugate_matrix_action_bound.2 ((show hypersurface_coefficient_family ρ a (bifiltration_and_deriv_compatibility_of_over (e i)) (t i) from ⟨complex_linear_part_basis q i, fun x f => ((NumberFieldLinearAlgebra.fixed_vector_iff_commute (R := ℝ) q i x).1 f).symm⟩).exists_alg_equiv_of_fixed_values u (exists_analytic_local_left_inverse q h u)
    (exists_column_submatrix_factorization h).1 (continuous_at_period_matrix (exists_column_submatrix_factorization h).2 k)), fun z => ?_⟩
  replace z := (conjugate_matrix_action_bound.1 z).exists_alg_equiv_of_fixed_values (exists_analytic_local_left_inverse q h u) u (exists_column_submatrix_factorization h).2 k
  have : bifiltration_and_deriv_compatibility_of_over (e i) * _ = _ * bifiltration_and_deriv_compatibility_of_over (e i) := mem_of_intertwining_equations (W := (Subalgebra.centralizer ℝ {bifiltration_and_deriv_compatibility_of_over (e i)}).toSubmodule)
    (S := (fun b => (b, b)) '' insert a {b | ∃ x, t i *ᵥ x = x ∧ b = ∑ k, x k • ρ k}) (fun c h => by
      rintro _ rfl
      exact Commute.map (d.exists_common_valuation_denominator i c (h _ ⟨a, .inl rfl, rfl⟩) fun x f => h _ ⟨_, .inr ⟨x, f, rfl⟩, rfl⟩).symm rational_matrix_to_real_1) (x := A⁻¹ * Y * A) (by
      rintro _ ⟨_, rfl | ⟨x, f, rfl⟩, rfl⟩
      exacts [z.1, show _ * bifiltration_and_deriv_compatibility_of_over _ = bifiltration_and_deriv_compatibility_of_over _ * _ from extend_sum_smul (ρ := ρ) x ▸ z.2 _ ((lifted_matrix_mul_vec _ x).trans (congrArg cartier_operator_of_perfect_field f))]) _ rfl
  simpa only [mul_assoc, (lift_inverse q u).2.1, mul_one, ← mul_assoc A A⁻¹, one_mul] using congrArg (A * · * A⁻¹) this
theorem nonproportional_of_distinct_unit_residues : ∀ᶠ c in atTop, bilinear_indexed_matrix D (D.exists_exponential_summability y) (fun i => bifiltration_and_deriv_compatibility_of_over (ρ i)) (bifiltration_and_deriv_compatibility_of_over ψ) (bifiltration_and_deriv_compatibility_of_over a) (fun i => bifiltration_and_deriv_compatibility_of_over (t i)) c := by
  have q := d.pair.1
  have hy := d.cut.exists_limit_polynomial_system.2.2.2
  have p := local_approximation_bound.matrix_pos_def_of_mem hy
  have group_action_of_lie_data := fun i => finite_of_commuting_idempotents (S := {E | is_valuation_admissible (fun i => bifiltration_and_deriv_compatibility_of_over (ρ i)) (bifiltration_and_deriv_compatibility_of_over a) (bifiltration_and_deriv_compatibility_of_over (t i)) E}) (fun _ h => (h 0).1) fun _ h y k => (h y).2.2 (k 0).2.1
  have c := (real_linear_combination ρ).continuous_of_finiteDimensional
  obtain ⟨h_loc_21430, h₀, O₁, h₁, hO⟩ := mem_nhds_prod_iff.1 ((eventually_all_finite (group_action_of_lie_data 0)).2 fun N _ => (eventually_all_finite (group_action_of_lie_data 1)).2 fun E _ =>
    ((show Continuous fun x : complex_coordinate_condition D.n ℝ × complex_coordinate_condition D.n ℝ => E * exp (-real_linear_combination ρ x.2) * exp (real_linear_combination ρ x.1) * N from ((continuous_const.mul
      (continuous_matrix_exp.comp (c.comp continuous_snd).neg)).mul (continuous_matrix_exp.comp (c.comp continuous_fst))).mul continuous_const).tendsto'
        (0, 0) (E * N) (by simp)).eventually (eventually_matrix_factorization _))
  choose η eta_pos hη using fun i => coefficient_specialization_nonvanishing p (exists_local_intertwiner (bounded_relation_complexity_of_section_coordinate d i) (hom_200 q i) ((mab_100 (inter_mem h₀ h₁)).and
    (((show Continuous fun u : transform_compatible D.n ℝ => D.exists_exponential_summability y * u + (D.exists_exponential_summability y * u)ᵀ by fun_prop).tendsto' 1 _ (by
      rw [mul_one, show (D.exists_exponential_summability y)ᵀ = _ from p.1])).eventually (ClosedProjectiveEmbedding.symmetric_nearby_matrices_pos_def (p.add p)))))
  refine (eventually_all.2 fun i => eventually_ge_atTop (η i)⁻¹).mono fun c k l h => ?_
  choose u o e using fun i => hη i _ (fun w => (inv_mul_le_iff₀ (eta_pos i)).1 ((mul_le_mul_of_nonneg_right (k i) (Int_101.quadratic_form_nonneg_of_mem hy _)).trans
    ((h i).2.2 w))) (h i).1 (h i).2.1
  choose x o' e' using fun i => (o i).2.1 (finite_family_of_mem_centralizer (o i).1).1
  exact ⟨u, fun i => exp (optional_sum_weight ρ (x i)), exp (-optional_sum_weight ρ (x 1)), fun i => ⟨regular_away_from_pole_criterion hy (o i).1 ((o i).2.2 (by
    rw [transpose_add, transpose_transpose, add_comm])), fun w => have := e' i ▸ lift_exp_ad q (x i); ⟨this.1, this.2.1, this.2.2 w⟩, e i⟩,
    mul_eq_one_comm.1 (exp_mul_exp_neg _), fun N E a b => hO (Set.mk_mem_prod (o' 0).1 (o' 1).2) N a E b⟩

omit d in
theorem weight_pairing_of_twisted_conjugacy {F : ℕ → ℕ} (transfer_invariant_valuation_predicate : GradedFractionGenerators F) : differential_measure_bound_by_function F := fun D m ρ ψ a y z t e R b sl mem_theta_addition_law_iff ay al d => by
  have : K.EvenHeightInequalities (det_102 b) D.L 0 := ⟨⟨sl.1, fun i j k => show _ ≤ (R : ℤ) by simpa [ad, Pi.single_apply] using sl.2 i j k⟩⟩
  have : ScaleDominates (det_102 b) m 0 := ⟨mem_theta_addition_law_iff⟩
  have : BoundedProjectionData ℝ (det_102 b) y 0 := ⟨ay⟩
  have : BoundedProjectionData ℝ (det_102 b) (D.exists_exponential_summability y) 20 := ⟨exists_uniform_bound_of_small_sq_integral (det_102 b) 20⟩
  have : BoundedProjectionData ℝ (det_102 b) (fun i => bifiltration_and_deriv_compatibility_of_over (ρ i)) 0 := ⟨fun j => al (.inl j)⟩
  have : BoundedProjectionData ℝ (det_102 b) (bifiltration_and_deriv_compatibility_of_over ψ) 0 := ⟨fun j => al (.inr (.inl j))⟩
  have : BoundedProjectionData ℝ (det_102 b) (bifiltration_and_deriv_compatibility_of_over a) 0 := ⟨fun j => al (.inr (.inr (.inl j)))⟩
  have : BoundedProjectionData ℝ (det_102 b) (fun i => bifiltration_and_deriv_compatibility_of_over (t i)) 0 := ⟨fun j => al (.inr (.inr (.inr (.inl j))))⟩
  have normalized_coordinate_ratio := (box_parametrization_principle.difference_eq_sum_self_pairings (PolynomialMethods.A 1 R) (b.trans (lt_ack_right 6 R).le)).1 _ (bounded_relation_estimate b (h := bounded_bilinear_relation_complexity _ (det_102 b) _ _ _ _)) (nonproportional_of_distinct_unit_residues d).frequently (F R) (Nat.cast_le.2
    ((Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) (by omega : 2 ≤ 9) R).trans (transfer_invariant_valuation_predicate.le R)))
  obtain ⟨p, mp, p0, pp, gen⟩ := d.gen
  have q := d.pair.1
  refine ⟨p, mp, p0, pp, fun g A h => ?_⟩
  obtain ⟨u, U, V, k, exists_uniform_adjoint_residual_bound, r₄⟩ := normalized_coordinate_ratio (fun i => g i * bifiltration_and_deriv_compatibility_of_over (t i) * (g i)⁻¹) fun i => by
    have m := (h i).1
    have s : g i * bifiltration_and_deriv_compatibility_of_over (t i) * (g i)⁻¹ * (g i * bifiltration_and_deriv_compatibility_of_over (t i) * (g i)⁻¹) = 1 := by
      rw [mul_assoc, mul_assoc (g i) _ _⁻¹, ← mul_assoc _⁻¹, (exists_column_submatrix_factorization m).2, one_mul, mul_assoc, ← mul_assoc (bifiltration_and_deriv_compatibility_of_over _), hom_200 q, one_mul, (exists_column_submatrix_factorization m).1]
    exact ⟨⟨isUnit_det_of_right_inverse s, SurjectiveParabolicLieEndomorphism.mul (SurjectiveParabolicLieEndomorphism.mul (finite_family_of_mem_centralizer m).1.2 (bounded_relation_complexity_of_section_coordinate d i).1.2) (finite_family_of_mem_centralizer (bounded_centralizer_inv m)).1.2⟩, s, (h i).2.2⟩
  have mu : ∀ i, u i ∈ BoundedCentralizerWitness D := fun i => let ⟨_, _, _, a, b, c, f, e⟩ := (k i).1
    e ▸ bounded_centralizer_mul_mem (galois_valuation_estimate d.cut.exists_limit_polynomial_system.2.2.2 a c) (galois_valuation_estimate d.cut.exists_limit_polynomial_system.2.2.2 b f)
  have root_system_element : ∀ i, Lift ρ ψ a (u i) (U i) := fun i => ⟨((k i).2.1 0).1, ((k i).2.1 0).2.1, fun x => ((k i).2.1 x).2.2⟩
  obtain ⟨c, C, w⟩ : ∃ (c : Fin 2 → _) (C : Fin 2 → _), ∀ i, c i ∈ BoundedCentralizerWitness D ∧ c i * bifiltration_and_deriv_compatibility_of_over (t i) = bifiltration_and_deriv_compatibility_of_over (t i) * c i ∧ Lift ρ ψ a (c i) (C i) ∧ A i = U i * C i :=
    ⟨_, _, fun i => ⟨bounded_centralizer_mul_mem (bounded_centralizer_inv (mu i)) (h i).1, by
      rw [← mul_assoc, ← continuous_at_period_matrix (exists_column_submatrix_factorization (mu i)).2 (k i).2.2.symm, mul_assoc, mul_assoc, mul_assoc, (exists_column_submatrix_factorization (h i).1).2, mul_one],
      lift_mul_1 (exists_analytic_local_left_inverse q (mu i) (root_system_element i)) (h i).2.1, by rw [← mul_assoc, (lift_inverse q (root_system_element i)).2.1, one_mul]⟩⟩
  choose com_124 k v e₁ using w
  have r₁ := function_algebra_obstruction (E := fun i => bifiltration_and_deriv_compatibility_of_over (e i)) (fun i => (lift_inverse q (v i)).1) (commute_of_mem_adjoin (v 0).2.1 mp)
  have r₂ := function_algebra_obstruction (E := fun i => C i * bifiltration_and_deriv_compatibility_of_over (e i) * (C i)⁻¹) (fun i => (lift_inverse q (root_system_element i)).1) (commute_of_mem_adjoin (root_system_element 0).2.1 mp)
  have r₃ := gen c C fun i => ⟨com_124 i, k i, .of_mul_eq_one _ (lift_inverse q (v i)).2.1, (v i).2.1, fun j => by
    rw [← weighted_sum_single, (v i).2.2, mulVec_single_one]; rfl⟩
  have c₀ := exists_bounded_integer_scaling d (com_124 0) (k 0) (v 0)
  obtain ⟨P, P', r₅⟩ := r₄ (C 0 * bifiltration_and_deriv_compatibility_of_over (e 0) * (C 0)⁻¹ * p) _ (fun Y => by
    generalize C 0 * bifiltration_and_deriv_compatibility_of_over (e 0) * (C 0)⁻¹ = E at c₀
    have z := conjugate_matrix_action_bound.1 (c₀ 0).2.1
    exact ⟨by rw [mul_assoc, ← mul_assoc p, ← commute_of_mem_adjoin z.1 mp, mul_assoc _ p, pp, ← mul_assoc, (c₀ 0).1], conjugate_matrix_action_bound.2 ⟨z.1.mul_left (commute_of_mem_adjoin rfl mp).symm,
      fun x f => (z.2 x f).mul_left (commute_of_mem_adjoin (commute_of_representation q x) mp).symm⟩, fun k => Commute.mul_left ((c₀ Y).2.2 k) (commute_of_mem_adjoin (k 0).1 mp).symm⟩)
    (exists_bounded_integer_scaling d (com_124 1) (k 1) (v 1))
  have r₆ := (congrArg rank r₅).trans_le ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  simp only [e₁, Matrix.mul_inv_rev, ← inv_eq_left_inv exists_uniform_adjoint_residual_bound, mul_assoc] at r₁ r₂ r₃ r₆ ⊢
  omega

end PolynomialMethods.weighted_residue_bound.ArithmeticPlaces
