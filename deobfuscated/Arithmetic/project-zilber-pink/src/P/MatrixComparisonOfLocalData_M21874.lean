import P.IntegralOfDerivationValuationBounds_M33789
import P.ExistsExponentialCountingParameters_M64142

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.LocalSubgroupData
open Matrix Complex Filter Topology finite_scale_index.analytic_matrix_data.Ab
open analytic_on_complex_ball (local_parameter)
open analytic_on_complex_ball.P (matrix_action_mem_of_maps_le matrix_mul_action_eq_comp_apply)
open holds_after_finite_extension.NaturalScalarFamilyCondition (admissible_of_mem_level)
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} (H : IrreducibleChartCriterion) (lv : F.CanonicalHeights_1) (reindex_sigma_of_admissible : RationalBoxApproximation.paired_indices_of_signed_level_realization) (bs : series_evaluation_algebra) {k w r N M : ℕ} {x y : complex_coordinate_condition D.n ℝ} {c d : RationalAndLocalMatrixData D}
  {β γ : matrix_transformation_group D.n} {e : transform_compatible D.n ℝ} {θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {a a' g : transform_compatible D.n ℚ} {f f' : differential_generation_condition D}

theorem generated_le_of_subset (v : M ∣ N) : D.norm_kronecker_eq_mul N ≤ D.norm_kronecker_eq_mul M :=
  Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 v).trans (h.2 i j)⟩
theorem tripotent_decomposition_change_level (v : M ∣ N) (m : D.OrthogonalTripotentDecomposition M w f) : D.OrthogonalTripotentDecomposition N w f := ⟨m.1, fun γ h => m.2 γ (generated_le_of_subset v h)⟩
theorem matrix_cast_mul_1 (β γ : matrix_transformation_group D.n) : inv_height_bound_iff_mul_mem (β * γ) = inv_height_bound_iff_mul_mem β * inv_height_bound_iff_mul_mem γ := L.lift_mul_eq_lift_add β γ
def PairedAnticommutationRelations (K : ScaledLaurentMonomialData D) (k : ℕ) (θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ) (c : RationalAndLocalMatrixData D) (N : ℕ) (d : RationalAndLocalMatrixData D) : Prop := d.σ = c.σ ∧ K.theta_pair_condition d k θ θ ∧
  ∀ w f f', k ∣ w → FinitelyGeneratedRelAlgClosedBase D w f → D.OrthogonalTripotentDecomposition N w f' → K.J c w f f' → K.J d w f f'
def SubmoduleLimitModel (K : ScaledLaurentMonomialData D) (k : ℕ) (c : RationalAndLocalMatrixData D) (N : ℕ) (g a : transform_compatible D.n ℚ) : Prop := rational_transform_condition_1 D a ∧
  ∀ w f f', k ∣ w → FinitelyGeneratedRelAlgClosedBase D w f → D.OrthogonalTripotentDecomposition N w f' → K.J c w f f' → K.J c w (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio g) w f) (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a) w f')
theorem SubmoduleLimitModel.le (v : M ∣ N) (h : SubmoduleLimitModel K k c N g a) : SubmoduleLimitModel K k c M g a := ⟨h.1, fun w f f' p q m => h.2 w f f' p q (tripotent_decomposition_change_level v m)⟩

theorem inj (contract_wedge : admissible_transform D e) (q : rational_transform_condition_1 D a) (q' : rational_transform_condition_1 D a') (h : e.map ofReal * intermediate_field_of_polynomial_hypotheses D a = e.map ofReal * intermediate_field_of_polynomial_hypotheses D a') : a = a' := by
  replace h : e * exists_positive_trace_ratio a = e * exists_positive_trace_ratio a' := Matrix.map_injective ofReal_injective
    ((Matrix.map_mul (f := ofRealHom)).trans (h.trans (Matrix.map_mul (f := ofRealHom)).symm))
  refine Matrix.map_injective (Rat.cast_injective (α := ℝ)) (Matrix.ext fun i j => ?_)
  obtain ⟨u, hu⟩ : ∃ u, u = exists_positive_trace_ratio a *ᵥ cartier_operator_of_perfect_field (Pi.single j 1) - exists_positive_trace_ratio a' *ᵥ cartier_operator_of_perfect_field (Pi.single j 1) := ⟨_, rfl⟩
  have z : ∀ y ∈ D.X, ad D.L ℝ y *ᵥ u = 0 := fun y hy => by
    have := (contract_wedge.2 u).2 y hy
    rwa [show e *ᵥ u = 0 by rw [hu, mulVec_sub, mulVec_mulVec, mulVec_mulVec, h, sub_self], sub_zero] at this
  have paired_splitting_comparison : u = cartier_operator_of_perfect_field (a *ᵥ Pi.single j 1 - a' *ᵥ Pi.single j 1) := by
    rw [hu, L.lifted_matrix_mul_vec, L.lifted_matrix_mul_vec]
    exact funext fun _ => (Rat.cast_sub _ _).symm
  have key : ∀ b, rational_transform_condition_1 D b → ∀ v, (exists_positive_trace_ratio b *ᵥ v) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ u = v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ u := fun b p v => by
    have : exists_positive_trace_ratio b *ᵥ u = u := by rw [paired_splitting_comparison, L.lifted_matrix_mul_vec, p.2 _ (paired_splitting_comparison ▸ z)]
    conv_rhs => rw [← L.SurjectiveParabolicLieEndomorphism.scaled_mul_mem_filtration (analytic_matrix_data.K.finite_family_of_ordered_iso p.1).1.2 (analytic_matrix_data.K.trace_ratio_mul_inverse p.1), ← mulVec_mulVec, this, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose]
  have u0 : u = 0 := by_contra fun n => (D.mem.2.dotProduct_mulVec_pos n).ne' (by
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, neg_eq_zero]
    nth_rw 1 [hu]
    rw [sub_dotProduct, key a q, key a' q', sub_self])
  have := congrFun (paired_splitting_comparison.symm.trans u0) i
  simpa [cartier_operator_of_perfect_field, sub_eq_zero] using this

include H
theorem automorphy_iff_slash_fixed (m : γ ∈ D.norm_kronecker_eq_mul N) (hy : y ∈ D.X) :
    f (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ w * f y ↔ analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ w f y = f y :=
  (mul_comm (f y) _ ▸ div_eq_iff (pow_ne_zero w (analytic_on_complex_ball.P.valuation_subring_coordinate_criterion H.cn (admissible_of_mem_level m) hy).1)).symm
theorem slash_action_mul_1 (q : rational_transform_condition_1 D a') (hx : x ∈ D.X) : height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a') w (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a) w f) x = height_estimate_of_quartic_duplication D (exists_positive_trace_ratio (a * a')) w f x := by
  rw [analytic_matrix_data.K.weight_action_mul H.cn _ (bounded_relation_complexity_of_section_coordinate H q) hx, L.matrix_transform_mul_1]
theorem mul_mem_add_grading (q : rational_transform_condition_1 D a) (q' : rational_transform_condition_1 D a') : rational_transform_condition_1 D (a * a') := ((H.el D).2.1 a q).2.2.1 a' q'
include reindex_sigma_of_admissible in
theorem regular_function_of_tripotent_decomposition (is_compatible_lie_extension : 0 < N) (m : D.OrthogonalTripotentDecomposition N w f) : FinitelyGeneratedRelAlgClosedBase D w f := by
  obtain ⟨Δ, a1, a2, a3⟩ := analytic_matrix_data.K.exists_theta_addition_numerator (Γ := D.norm_kronecker_eq_mul N) (Λ := D.norm_kronecker_eq_mul 3) fun z => ((reindex_sigma_of_admissible D).1 _ is_compatible_lie_extension).2.index_ne_zero
    (Subgroup.relIndex_eq_zero_of_le_right ((reindex_sigma_of_admissible D).1 3 three_pos).1 z)
  refine ⟨m.1, (a1.image fun γ (y : D.X) => analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ w f y).subset ?_⟩
  rintro _ ⟨γ, b, rfl⟩
  obtain ⟨δ, evr_100, blm_100⟩ := a3 γ b
  refine ⟨δ, evr_100, funext fun y => (slash_action_congr (fun x hx => (automorphy_iff_slash_fixed H blm_100 hx).1 (m.2 _ blm_100 x hx)) (a2 evr_100) y.2).symm.trans ?_⟩
  rw [translate_arithmetic_action H.cn (a2 evr_100) y.2, inv_mul_cancel_right]
include lv
theorem theta_pair_action_constraint {r : ℕ} {ξ η : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (B : AnalyticParametrization N w η) (v : 3 ∣ N) (s : d.σ = c.σ) (p : d.y = c.y) (eval_complexity_bound : K.theta_pair_condition c w ξ η)
    (differentiable_at_jacobian_det : K.theta_pair_condition d w ξ η) (m : β ∈ D.norm_kronecker_eq_mul 3) (z : d.y' = arithmeticAction_1 β c.y') : β ∈ D.norm_kronecker_eq_mul N := by
  obtain ⟨⟨_, b, -⟩, -⟩ := B
  have s0 := pow_ne_zero w d.ok.2.2.2.1
  obtain ⟨γ, n, t⟩ := (b.sep _ c.ok.2.1 _ d.ok.2.1).1 ⟨c.s ^ w / d.s ^ w, div_ne_zero (pow_ne_zero w c.ok.2.2.2.1) s0,
    funext fun i => mul_left_cancel₀ s0 (by
      rw [← (transform_germ_unique H (differentiable_at_jacobian_det i)).2.2.1, s, p, (transform_germ_unique H (eval_complexity_bound i)).2.2.1, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ s0])⟩
  have := analytic_on_complex_ball.P.exists_embedding_transcendental_image lv dvd_rfl c.ok.2.1 ⟨β⁻¹ * γ, mul_mem (inv_mem m) (generated_le_of_subset v n)⟩ (by rw [matrix_mul_action_eq_comp_apply, ← t, z, inverse_action_action])
  rwa [inv_mul_eq_one.1 (congrArg Subtype.val this)]

variable (B : AnalyticParametrization 3 k θ) (contract_wedge : admissible_transform D e)
include B
include reindex_sigma_of_admissible K in
theorem exists_level_multiple_for_transform (q : rational_transform_condition_1 D a) (is_compatible_lie_extension : 0 < N) : ∃ d, 0 < d ∧ ∀ w f, k ∣ w → D.OrthogonalTripotentDecomposition N w f → D.OrthogonalTripotentDecomposition (N * d) w (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a) w f) := by
  obtain ⟨d, d0, h⟩ := analytic_matrix_data.K.conj H.cn lv q.1
  refine ⟨d, d0, fun w f v m => ⟨(regular_function_pullback (K := K) H B v (regular_function_of_tripotent_decomposition H reindex_sigma_of_admissible is_compatible_lie_extension m) q).1, fun γ n y hy => (automorphy_iff_slash_fixed H n hy).2 ?_⟩⟩
  obtain ⟨β, b, z⟩ := h N γ n
  rw [analytic_matrix_data.K.height_estimate_transform, analytic_matrix_data.K.weight_action_mul H.cn _ (analytic_matrix_data.K.lift_satisfies_family_condition H.cn n) hy, ← z, ← analytic_matrix_data.K.weight_action_mul H.cn _ (bounded_relation_complexity_of_section_coordinate H q) hy, ← analytic_matrix_data.K.height_estimate_transform]
  exact congrArg (· / _) ((automorphy_iff_slash_fixed H b ((bounded_relation_complexity_of_section_coordinate H q).2 y hy)).1 (m.2 β b _ ((bounded_relation_complexity_of_section_coordinate H q).2 y hy)))
include contract_wedge
include K in
theorem exists_transform_factorization (c : RationalAndLocalMatrixData D) (q : rational_transform_condition_1 D a) (q' : rational_transform_condition_1 D a') (hx : x ∈ D.X)
    (h : ∀ i, height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a) k (θ · i) =ᶠ[𝓝[D.X] x] height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a') k (θ · i)) : ∃ β ∈ D.norm_kronecker_eq_mul 3, a = inv_height_bound_iff_mul_mem β * a' ∧
      ∀ N w r (η : complex_coordinate_condition D.n ℝ → Fin r → ℂ), AnalyticParametrization N w η → 3 ∣ N →
        (∀ i, height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a) w (η · i) =ᶠ[𝓝[D.X] x] height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a') w (η · i)) → β ∈ D.norm_kronecker_eq_mul N := by
  obtain ⟨m, m1, dot_product_singleton_words, -, number_field_polynomial_data_2, -, linear_independence_eq⟩ := eventually_analytic_orbit_relation K H c q hx
  obtain ⟨n, n1, power_growth_estimate_of_le_pow, -, eight_mul_sq_le_add_three_cube, -, triple_mul_le_cube⟩ := eventually_analytic_orbit_relation K H c q' hx
  have p : ∀ w f, f ∈ D.affine_pullback_mem → height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a) w f =ᶠ[𝓝[D.X] x] height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a') w f →
      K.J n w (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a') w f) f ∧ K.J m w (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a') w f) f := fun w f z y => ⟨triple_mul_le_cube w f (integral_of_derivation_valuation_bounds H z ((bounded_relation_complexity_of_section_coordinate H q').2 x hx)),
    (germ_relation_iff_eventually_equal K H.jacobian_matrix_identity (linear_independence_eq w f (integral_of_derivation_valuation_bounds H z ((bounded_relation_complexity_of_section_coordinate H q).2 x hx)))).2 (dot_product_singleton_words ▸ y)⟩
  obtain ⟨β, evr_100, blm_100, def_100, -⟩ := exists_compatible_local_parameter H B contract_wedge (η := analytic_coordinate_value D a' k θ) (fun i => (p _ _ (B.2.2.1 i).1 (h i)).1) (m1.trans n1.symm)
    (dot_product_singleton_words.trans power_growth_estimate_of_le_pow.symm) fun i => (p _ _ (B.2.2.1 i).1 (h i)).2
  have definable_formula_exists_arrays := mul_mem_add_grading H (rational_matrix_of_level_three H evr_100) q'
  exact ⟨β, evr_100, inj contract_wedge q definable_formula_exists_arrays (by rw [← matrix_intertwines_complexification K H c contract_wedge q, ← matrix_intertwines_complexification K H c contract_wedge definable_formula_exists_arrays, matrix_lift_mul_2, local_parameter_inverse_identity, ← number_field_polynomial_data_2, ← eight_mul_sq_le_add_three_cube, def_100 n1]),
    fun N w r η C v h => theta_pair_action_constraint H lv (ξ := analytic_coordinate_value D a' w η) C v (m1.trans n1.symm) (dot_product_singleton_words.trans power_growth_estimate_of_le_pow.symm)
      (fun i => (p _ _ (C.2.2.1 i).1 (h i)).1) (fun i => (p _ _ (C.2.2.1 i).1 (h i)).2) evr_100 blm_100⟩
include bs reindex_sigma_of_admissible
variable (eval_complexity_bound : K.theta_pair_condition c k θ θ) (t : conjugate_point_condition c.σ (K.theta_pair_condition · k θ θ)) (is_compatible_lie_extension : 0 < N) (v : 3 ∣ N)
include eval_complexity_bound t is_compatible_lie_extension v
theorem coefficient_property_of_finite_expansion (q : rational_transform_condition_1 D a) (q' : rational_transform_condition_1 D a') (h : ∀ w f f', k ∣ w → FinitelyGeneratedRelAlgClosedBase D w f → D.OrthogonalTripotentDecomposition N w f' → K.J c w f f' →
    ∃ F, K.J d w F (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a) w f') ∧ K.J d w F (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a') w f')) : ∃ β ∈ D.norm_kronecker_eq_mul N, a = inv_height_bound_iff_mul_mem β * a' := by
  have p : ∀ w f', k ∣ w → D.OrthogonalTripotentDecomposition N w f' → height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a) w f' =ᶠ[𝓝[D.X] d.y'] height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a') w f' := fun w f' u m => by
    obtain ⟨f, z, -⟩ := exists_prime_le_of_derivative_det_not_mem H B eval_complexity_bound t (ι := Unit) (fun _ => u) fun _ => regular_function_of_tripotent_decomposition H reindex_sigma_of_admissible is_compatible_lie_extension m
    obtain ⟨F, j, j'⟩ := h w _ f' u (z ()).1 m (z ()).2
    exact ((transform_germ_unique H j).2.2.2 _).1 j'
  obtain ⟨β, -, b, z⟩ := exists_transform_factorization (K := K) H lv B contract_wedge c q q' d.ok.2.1 fun i => p _ _ dvd_rfl (tripotent_decomposition_change_level v (B.2.2.1 i))
  obtain ⟨j, r, η, C⟩ := bs D N k is_compatible_lie_extension v B.2.1
  exact ⟨β, z _ _ _ η C v fun i => p _ _ (dvd_mul_right k j) (C.2.2.1 i), b⟩
theorem exists_group_translate (h : SubmoduleLimitModel K k c N g a) (h' : SubmoduleLimitModel K k c N g a') : ∃ β ∈ D.norm_kronecker_eq_mul N, a = inv_height_bound_iff_mul_mem β * a' :=
  coefficient_property_of_finite_expansion H lv reindex_sigma_of_admissible bs B contract_wedge eval_complexity_bound t is_compatible_lie_extension v h.1 h'.1 fun w f f' p q m j => ⟨_, h.2 w f f' p q m j, h'.2 w f f' p q m j⟩
theorem operator_relations_of_anticommutation (hx : x ∈ D.X) : (∃ d, PairedAnticommutationRelations K k θ c N d ∧ d.y = x) ∧ ∃ d, PairedAnticommutationRelations K k θ c N d ∧ d.y' = x := by
  obtain ⟨j, r, η, C⟩ := bs D N k is_compatible_lie_extension v B.2.1
  have R := fun i => regular_function_of_tripotent_decomposition H reindex_sigma_of_admissible is_compatible_lie_extension (C.2.2.1 i)
  obtain ⟨ξ, x1, deformed_anticommutator⟩ := exists_prime_le_of_derivative_det_not_mem H B eval_complexity_bound t (fun _ => dvd_mul_right k j) R
  have key : ∀ d : RationalAndLocalMatrixData D, d.σ = c.σ → K.theta_pair_condition d k θ θ → (∀ i, K.J d (k * j) (ξ i) (η · i)) → PairedAnticommutationRelations K k θ c N d :=
    fun d s differentiable_at_jacobian_det p => ⟨s, differentiable_at_jacobian_det, fun w f f' u m m' J => by
      obtain ⟨F, f1, f2⟩ := exists_prime_le_of_derivative_det_not_mem H B eval_complexity_bound t (w := fun o : Option (Fin r) => o.elim w fun _ => k * j)
        (f' := fun o => o.elim f' fun i => (η · i)) (Option.forall.2 ⟨u, fun _ => dvd_mul_right k j⟩)
        (Option.forall.2 ⟨regular_function_of_tripotent_decomposition H reindex_sigma_of_admissible is_compatible_lie_extension m', R⟩)
      obtain ⟨d', d1, d2, d3, analytic_complexity_bound⟩ := f2 _ d.ok.1
      obtain ⟨β, evr_100, blm_100, -, par_102⟩ := exists_compatible_local_parameter H B contract_wedge d3 (s.trans d1.symm) d2.symm differentiable_at_jacobian_det
      have b := theta_pair_action_constraint H lv (ξ := fun y i => ξ i y) C v (s.trans d1.symm) d2.symm (fun i => relation_congr_on H (analytic_complexity_bound (some i)) (eq_on_of_eventually_eq H
        (f1 _).1.1 (x1 i).1.1 c.ok.1 ((germ_relation_iff_eventually_equal K H.jacobian_matrix_identity (f1 (some i)).2).1 (x1 i).2)) fun _ _ => rfl) p evr_100 blm_100
      exact (par_102 w f f' u).2 (relation_congr_on H (analytic_complexity_bound none) (eq_on_of_eventually_eq H (f1 _).1.1 m.1 c.ok.1 ((germ_relation_iff_eventually_equal K H.jacobian_matrix_identity (f1 none).2).1 J))
        fun y hy => ((automorphy_iff_slash_fixed H b hy).1 (m'.2 β b y hy)).symm)⟩
  obtain ⟨η', mixed_anticommutator_eq_scaled_delta, y2⟩ := up H B eval_complexity_bound (fun x hx => (t x hx).2) (fun _ => dvd_mul_right k j) fun i => (x1 i).1
  exact ⟨(deformed_anticommutator x hx).imp fun d h => ⟨key d h.1 h.2.2.1 h.2.2.2, h.2.1⟩, (y2 x hx).imp fun d h => ⟨key d h.1.1 h.1.2.2 fun i =>
    relation_congr_on H (h.2 i) (fun _ _ => rfl) (eq_on_of_eventually_eq H (mixed_anticommutator_eq_scaled_delta i).1.1 (R i).1 c.ok.2.1 (((transform_germ_unique H (mixed_anticommutator_eq_scaled_delta i).2).2.2.2 _).1 (x1 i).2)), h.1.2.1⟩⟩

omit B contract_wedge eval_complexity_bound t is_compatible_lie_extension v in
theorem matrix_comparison_of_local_data (admissible_polynomial_family_estimate : local_valuation_hypothesis_2) : valuation_condition_1 := by
  intro D K k r θ B e c contract_wedge he eval_complexity_bound t
  classical
  have ex : ∀ N g, ∃ a, rational_transform_condition_1 D g → rational_transform_condition_1 D a ∧ (0 < N → 3 ∣ N → SubmoduleLimitModel K k c N g a) := fun N g => by
    by_cases h : rational_transform_condition_1 D g ∧ 0 < N ∧ 3 ∣ N
    · obtain ⟨d, ⟨d1, d2, d3⟩, analytic_complexity_bound⟩ := (operator_relations_of_anticommutation H lv reindex_sigma_of_admissible bs B contract_wedge eval_complexity_bound t h.2.1 h.2.2 ((bounded_relation_complexity_of_section_coordinate H h.1).2 _ c.ok.1)).1
      obtain ⟨a, q, -, -, p⟩ := (admissible_polynomial_family_estimate D K k r θ B e c contract_wedge he eval_complexity_bound t).2 g d h.1 d1 analytic_complexity_bound d2
      exact ⟨a, fun _ => ⟨q, fun _ _ => ⟨q, by
        rintro _ f f' ⟨j, rfl⟩ m m' J
        exact p j f f' (d3 _ f f' (dvd_mul_right k j) m m' J)⟩⟩⟩
    · exact ⟨g, fun q => ⟨q, fun a b => (h ⟨q, a, b⟩).elim⟩⟩
  choose ν hν using ex
  have U := fun N g a a' (is_compatible_lie_extension : 0 < N) (v : 3 ∣ N) => exists_group_translate (g := g) (a := a) (a' := a') H lv reindex_sigma_of_admissible bs B contract_wedge eval_complexity_bound t is_compatible_lie_extension v
  refine ⟨ν, ⟨fun N g q => ⟨(hν N g q).1, fun N' is_compatible_lie_extension v u => U N g _ _ (Nat.pos_of_dvd_of_pos u is_compatible_lie_extension) v
      (((hν N' g q).2 is_compatible_lie_extension (v.trans u)).le u) ((hν N g q).2 (Nat.pos_of_dvd_of_pos u is_compatible_lie_extension) v)⟩, fun N g g' is_compatible_lie_extension v q q' => ?_,
    fun N is_compatible_lie_extension v γ m => ⟨?_, ?_⟩, fun δ p hp q z => ?_⟩,
    fun N j f f' g is_compatible_lie_extension v q => ((hν N g q).2 is_compatible_lie_extension v).2 _ f f' (dvd_mul_right k j)⟩
  · obtain ⟨d, d0, h⟩ := exists_level_multiple_for_transform (K := K) H lv reindex_sigma_of_admissible B (hν N g q).1 is_compatible_lie_extension
    refine ⟨_, mul_pos is_compatible_lie_extension d0, dvd_mul_right N d, fun M M0 u => ?_⟩
    have p := (hν M g' q').2 M0 ((v.mul_right d).trans u)
    simp only [mul_assoc]
    exact U N _ _ _ is_compatible_lie_extension v ((hν N _ (mul_mem_add_grading H q q')).2 is_compatible_lie_extension v) ⟨mul_mem_add_grading H (hν N g q).1 p.1, fun w f f' s m m' J =>
      relation_congr_on H (p.2 w _ _ s (regular_function_pullback (K := K) H B s m q) (tripotent_decomposition_change_level u (h w f' s m')) (((hν N g q).2 is_compatible_lie_extension v).2 w f f' s m m' J))
        (fun _ => slash_action_mul_1 H q') fun _ => slash_action_mul_1 H p.1⟩
  · have p := (hν N _ (rational_matrix_of_level_three H m)).2 is_compatible_lie_extension v
    have s : ∀ i, ∀ x ∈ D.X, height_estimate_of_quartic_duplication D (exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ)) k (θ · i) x = θ x i := fun i x hx => by rw [height_estimate_transfer, automorphic_evaluation_eq H.cn (B.2.2.1 i) m hx]
    obtain ⟨β, b, z, -⟩ := exists_transform_factorization (K := K) H lv B contract_wedge c p.1 (rational_matrix_of_level_three H m) c.ok.2.1 fun i => ((transform_germ_unique H (p.2 _ _ _ dvd_rfl (regular_column H B i)
      (tripotent_decomposition_change_level v (B.2.2.1 i)) (eval_complexity_bound i))).2.2.2 _).1 (relation_congr_on H (eval_complexity_bound i) (fun x hx => (s i x hx).symm) fun x hx => (s i x hx).symm)
    exact ⟨_, mul_mem b m, z.trans (matrix_cast_mul_1 β γ).symm⟩
  · obtain ⟨u, u1, -, triple_sub_one_mul_eq_zero, -, h_loc_20248⟩ := post K H c (rational_matrix_of_level_three H m)
    obtain ⟨d, ⟨d1, d2, d3⟩, analytic_complexity_bound⟩ := (operator_relations_of_anticommutation H lv reindex_sigma_of_admissible bs B contract_wedge eval_complexity_bound t is_compatible_lie_extension v u.ok.2.1).2
    obtain ⟨-, β, b, -, -, p⟩ := H.un D K k r θ B e u d θ contract_wedge (fun i => (h_loc_20248 _ _ _ (B.2.2.1 i).1).2 (relation_congr_on H (eval_complexity_bound i)
      (fun _ _ => rfl) fun x hx => by rw [height_estimate_transfer, automorphic_evaluation_eq H.cn (B.2.2.1 i) m hx])) (d1.trans u1.symm) analytic_complexity_bound d2
    simp only [matrix_cast_mul_1]
    refine ⟨β, b, U N _ _ _ is_compatible_lie_extension v ((hν N _ (rational_matrix_of_level_three H b)).2 is_compatible_lie_extension v) ⟨rational_matrix_of_level_three H m, ?_⟩⟩
    rintro _ f f' ⟨j, rfl⟩ n n' J
    exact (h_loc_20248 _ _ _ n'.1).1 (height_estimate_transfer (γ := β) ▸ (p j f f').1 (d3 _ f f' (dvd_mul_right k j) n n' J))
  obtain ⟨d, d1, rfl, d3⟩ := (t p hp).1
  have lie_bracket_eq_zero_of_ne : ∀ i j, d.σ (e i j) = e i j := d1 ▸ he
  obtain ⟨δ', q', -, p1, p2⟩ := (admissible_polynomial_family_estimate D K k r θ B e d contract_wedge lie_bracket_eq_zero_of_ne d3 (d1 ▸ t)).2 δ d q rfl z.symm d3
  have ch := (H.f670928 D e contract_wedge).2.2.1 d lie_bracket_eq_zero_of_ne
  refine ⟨δ', d.h, q', d.ok.2.2.1, ch, ?_, fun N is_compatible_lie_extension v => ?_⟩
  · rw [show (e * exists_positive_trace_ratio δ').map ofReal = e.map ofReal * intermediate_field_of_polynomial_hypotheses D δ' from Matrix.map_mul (f := ofRealHom),
      show (e * exists_positive_trace_ratio δ).map ofReal = e.map ofReal * intermediate_field_of_polynomial_hypotheses D δ from Matrix.map_mul (f := ofRealHom), ← matrix_intertwines_complexification K H c contract_wedge q, ← matrix_intertwines_complexification K H c contract_wedge q',
      mul_assoc, ← ch, ← mul_assoc, p1, mul_assoc]
  have p := (hν N δ q).2 is_compatible_lie_extension v
  obtain ⟨n, n0, h⟩ := exists_level_multiple_for_transform (K := K) H lv reindex_sigma_of_admissible B p.1 is_compatible_lie_extension
  obtain ⟨d', ⟨e1, e2, spe_100⟩, finite_prime_condition_of_max_valuation_diff⟩ := (operator_relations_of_anticommutation H lv reindex_sigma_of_admissible bs B contract_wedge eval_complexity_bound t (mul_pos is_compatible_lie_extension n0) (v.mul_right n) hp).1
  obtain ⟨κ, shifted_commutator_sandwich_eq_zero, -, -, mul_106⟩ := exists_compatible_local_parameter H B contract_wedge d3 (e1.trans d1.symm) finite_prime_condition_of_max_valuation_diff e2
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := rational_matrix_of_level_three H shifted_commutator_sandwich_eq_zero
  obtain ⟨β, b, y⟩ := coefficient_property_of_finite_expansion (d := d) H lv reindex_sigma_of_admissible bs B contract_wedge eval_complexity_bound t is_compatible_lie_extension v (mul_mem_add_grading H p.1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection) (mul_mem_add_grading H ad_mul_vec_eq_inclusion_mul_ad_mul_projection q') fun w f f' s m m' J =>
    ⟨height_estimate_of_quartic_duplication D (exists_positive_trace_ratio δ) w f, relation_congr_on H ((mul_106 _ _ _ s).1 (spe_100 _ _ _ s (regular_function_pullback (K := K) H B s m q) (h w f' s m') (p.2 w f f' s m m' J)))
      (fun _ _ => rfl) fun x hx => by rw [← height_estimate_transfer, slash_action_mul_1 H ad_mul_vec_eq_inclusion_mul_ad_mul_projection hx], by
      obtain ⟨j, rfl⟩ := id s
      exact relation_congr_on H (p2 j _ _ ((mul_106 _ _ _ s).1 (spe_100 _ _ _ s m (tripotent_decomposition_change_level (dvd_mul_right N n) m') J))) (fun _ _ => rfl)
        fun x hx => by rw [← height_estimate_transfer, slash_action_mul_1 H q' hx]⟩
  exact ⟨κ, shifted_commutator_sandwich_eq_zero, β, b, by rw [matrix_cast_mul_1, mul_assoc (inv_height_bound_iff_mul_mem β), ← y, mul_assoc, show inv_height_bound_iff_mul_mem κ * inv_height_bound_iff_mul_mem κ⁻¹ = 1 from (L.lift_mul_inv_and_inv_mul κ).1, mul_one]⟩

omit H B contract_wedge eval_complexity_bound t is_compatible_lie_extension v in
theorem valuation_condition_of_analytic_hypotheses (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (complex_of_rooted_direction_system : theta_relations_field_condition) (jacobian_matrix_identity : analytic_continuity_condition_9) (f670928 : analytic_continuity_condition_6) (it : analytic_differentiability_condition_5) (rk : etale_solution_power_invariance) (un : siegel_family_polynomial_condition) (affine_lie_morphism_of_torsion_fixed : compatible_etale_solutions_in_towers) (block_diagonal_adjoint : adjoint_dilate_cover) (el : orthogonal_splitting_polynomial_estimate)
    (admissible_polynomial_family_estimate : local_valuation_hypothesis_2) : valuation_condition_1 := matrix_comparison_of_local_data ⟨cn, complex_of_rooted_direction_system, jacobian_matrix_identity, f670928, it, rk, un, affine_lie_morphism_of_torsion_fixed, block_diagonal_adjoint, el⟩ lv reindex_sigma_of_admissible bs admissible_polynomial_family_estimate

end finite_scale_index.analytic_matrix_data.LocalSubgroupData
