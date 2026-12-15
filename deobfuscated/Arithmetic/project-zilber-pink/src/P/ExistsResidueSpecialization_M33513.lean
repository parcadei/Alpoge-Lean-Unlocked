import P.ImageMemIffOfTransform_M13933
import P.ValueDirectSumGeLogCard_M02817
import P.ValuationComparisonOfLocalAgreement_M26660

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.N
open Matrix Complex Filter Topology Metric MvPolynomial finite_scale_index finite_scale_index.N finite_scale_index.N.AnalyticDerivatives PeriodDomainRepresentation
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal HomogeneousEliminationData complex_family_growth exists_derivation_over_algebraic_extension)
open SiegelGeometry.Count_1 (matrix_intertwines_complexification)
open SiegelGeometry.Count_1.is_dependent_over_set (block_sum_equiv)
open finite_scale_index.N.AnalyticPolynomialMaps (polynomial_function_subalgebra)
open finite_scale_index.N.AnalyticDerivative_5 (transfer_derivation_bounds specialize_at_vanishing_parameter)
open is_admissible_matrix.N (exists_limit_polynomial_system)
variable {g r : ℕ} {B : PeriodDomainRepresentation g} {α β : Type}

abbrev FiniteRelationWitnesses (B : PeriodDomainRepresentation g) (r : ℕ) := ((power_series_order_ideal (g + r) × power_series_order_ideal (g + r)) × power_series_order_ideal (g + r) × power_series_order_ideal (g + r)) ⊕ Fin B.E.n × Fin B.E.n
def homogeneous_eval_ne_zero_and_place {R : Type} (d : FiniteRelationWitnesses B r → R) : transform_compatible B.E.n R := of fun i j => d (.inr (i, j))
def FinitelyGeneratedRelAlgClosedBase (μ : ℕ × ℕ) (d : FiniteRelationWitnesses B r → ℂ) (T : WittCoordinateLift (g + r)) : Prop :=
  is_admissible_matrix.finite_evaluation_comparison (exists_limit_polynomial_system fun e => d (.inl e)) T ≤ μ.1 ∧ is_admissible_matrix.matrix_comparison_of_valuative_condition (exists_limit_polynomial_system fun e => d (.inl e)) T ≤ μ.2
def CanonicalAnticommutationRelations (μ : ℕ × ℕ) (d : FiniteRelationWitnesses B r → ℂ) (x : B.P r) : Prop := FinitelyGeneratedRelAlgClosedBase μ d x.1 ∧ B.E.weighted_witt_matrix_condition (homogeneous_eval_ne_zero_and_place d) (B.image_kernel_factorizations x)
def weight_transform_theta (l : B.L r) (x : B.P r) : ℕ × ℕ := (is_admissible_matrix.finite_evaluation_comparison (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral l.1) x.1, is_admissible_matrix.matrix_comparison_of_valuative_condition (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral l.1) x.1)
structure ModularDivisibilityData (l : B.L r) (Y : ℝ) (v : FiniteRelationWitnesses B r → ℤ) : Prop where
  norm_sq_mul_pow_le_sum_of_squares : ∀ e, |(v e : ℝ)| ≤ Y
  sp : (exists_limit_polynomial_system fun e => (v (.inl e) : ℂ)) = is_admissible_matrix.exists_uniform_bound_of_small_sq_integral l.1
  du : ∃ L : power_series_order_ideal (g + r) × power_series_order_ideal (g + r) → upper_half_plane_relation (g + r) ℤ, (∀ k i j, |(L k i j : ℝ)| ≤ Y) ∧
    ∀ W, W ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral l.1 ↔ ∀ k, (is_admissible_matrix.toC (exists_derivation_over_algebraic_extension (L k)) * W).trace = 0
  pj : ∃ N, B.E.HomogeneousMetricData l.2 N (homogeneous_eval_ne_zero_and_place v)
theorem exists_annihilating_coefficient_matrix (a : EmbeddingWeightHypotheses) (b : LieHeightHypotheses) {l : B.L r} {Y v} (h : ModularDivisibilityData l Y v) {p x : B.P r} (hp : SmallRangeSequence l p) (hx : x ∈ B.X r) :
    CanonicalAnticommutationRelations (weight_transform_theta l p) (fun e => v e) x ↔ SmallRangeSequence l x := by
  obtain ⟨N, pj⟩ := h.pj
  refine and_congr (by rw [FinitelyGeneratedRelAlgClosedBase, h.sp]; exact (((a.l.admissible_matrix_differential g r).1 _ _ hp.1).1 _ hx.1).symm)
    (((b.count_le_succ_height_mul_pi _ _ _ (finite_family_element.small_range_sequence_spec hp.2)).2.2.2.2.2.2.2.2 N _ pj _ (image_mem_iff_of_transform hx)).trans ⟨fun u => ?_, finite_family_element.small_range_sequence_spec⟩)
  exact ((b.polynomial_matrix_data_5 _ _ _).1 hp.2).1 _ (finite_family_element.mem_auxiliary_sequence_of_small_range b.count_le_succ_height_mul_pi b.polynomial_continuity_2 hp.2 u)

abbrev OrthogonalTripotentDecomposition (α β : Type) (δ : ℕ) := {f : β → MvPolynomial α ℂ // ∀ k, ∃ e ≤ δ, (f k).IsHomogeneous e}
variable (Θ : B.P r → α → ℂ) {δ : ℕ}
def IrreducibleChartCriterion (c : ℝ) (f : OrthogonalTripotentDecomposition α β δ) (Y : ℝ) (p : B.P r) (l : B.L r) : Prop :=
  (∀ k, eval (Θ p) (f.1 k) = 0) ∧ is_admissible_matrix.period_matrix_bound_3 c p.1 ∧ SmallRangeSequence l p ∧ ∃ v, ModularDivisibilityData l Y v
def BasedComparisonFamily (f : OrthogonalTripotentDecomposition α β δ) (p : B.P r) (l : B.L r) : Prop := ∃ (Y : ℝ) (v : FiniteRelationWitnesses B r → ℤ) (p' : B.P r) (x : ℂ → B.P r) (d : ℂ → FiniteRelationWitnesses B r → ℂ),
  ModularDivisibilityData l Y v ∧ SmallRangeSequence l p' ∧ PowerSeriesIntegralModel x ∧ x 0 = p ∧ SiegelGeometry.DifferentiablePointGerm d ∧ (d 0 = fun e => (v e : ℂ)) ∧ complex_family_growth 1 d ∧
    ∀ t ∈ ball (0 : ℂ) 1, (∀ k, eval (Θ (x t)) (f.1 k) = 0) ∧ CanonicalAnticommutationRelations (weight_transform_theta l p') (d t) (x t)
variable {Θ}
theorem homogeneous_vanishing_iff_2 (f : OrthogonalTripotentDecomposition α β δ) {x y : α → ℂ} (h : HomogeneousEliminationData x y) : (∀ k, eval x (f.1 k) = 0) ↔ ∀ k, eval y (f.1 k) = 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  refine forall_congr' fun k => ?_
  obtain ⟨e, -, u⟩ := f.2 k
  rw [AnalyticPolynomialMaps.hom u, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]
theorem conjugation_eq_of_commute {D : IsHypersurfacePresentation} {u v G G' : transform_compatible D.n ℂ} (a : ProductFieldAutomorphism D G) (a' : ProductFieldAutomorphism D G') (e : G' = u * G) (c : u * v = v * u) :
    transfer_derivation_bounds G' * v * G' = transfer_derivation_bounds G * v * G := by
  refine matrix_mul_left_cancel_of_det_ne_zero a'.1.ne_zero ?_
  rw [← mul_assoc, ← mul_assoc, specialize_at_vanishing_parameter a', one_mul, e, mul_assoc u, ← mul_assoc G, ← mul_assoc G, specialize_at_vanishing_parameter a, one_mul, ← mul_assoc,
    ← mul_assoc, c]
theorem ad_entry_mem_bot {D : IsHypersurfacePresentation} {x : complex_coordinate_condition D.n ℂ} (h : complex_coordinate_admissibility x) (i j : Fin D.n) : ad D.L ℂ x i j ∈ (⊥ : Subring ℂ) := by
  simp only [finite_scale_index.ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
  exact sum_mem fun k _ => mul_mem (h k) (intCast_mem _ _)

theorem filtered_piece_le_homogeneous_image {K : ℕ} {κ : Type} {Λ : (Fin K → ℂ) →ₗ[ℂ] WittCoordinateLift (g + r)} {Z : (Fin K → ℂ) →ₗ[ℂ] complex_coordinate_condition B.E.n ℂ} {A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ}
    (z : (∀ ζ, complex_coordinate_admissibility ζ → ∀ a b, Λ ζ a b ∈ (⊥ : Subring ℂ)) ∧ linear_map_analytic_condition Z ∧ linear_map_analytic_condition A) {c : ℝ} (hc : 0 ≤ c) : ∃ c' : ℝ, 1 ≤ c' ∧
    ∀ (l : B.L r) Y v, 1 ≤ Y → ModularDivisibilityData l Y v → ∃ A' : (Fin K → ℂ) →ₗ[ℂ] ((power_series_order_ideal (g + r) × power_series_order_ideal (g + r)) ⊕ is_admissible_matrix.double_block_equiv B.E.n) ⊕ κ → ℂ, linear_map_analytic_condition A' ∧
      (∀ s, A' s = 0 → block_sum_equiv (Λ s) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral l.1 ∧ Commute (homogeneous_eval_ne_zero_and_place fun e => (v e : ℂ)) (ad B.E.L ℂ (Z s)) ∧ A s = 0) ∧
      ∀ ζ, ∀ W ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral l.1, ∀ w, (∀ i j, ‖block_sum_equiv (Λ ζ) i j - W i j‖ ≤ c) → Commute (homogeneous_eval_ne_zero_and_place fun e => (v e : ℂ)) (ad B.E.L ℂ w) →
        ‖Z ζ + w‖ ≤ c → (∀ k, ‖A ζ k‖ ≤ c) → ∀ k, ‖A' ζ k‖ ≤ c' * Y := by
  obtain ⟨b, exi_122, hb⟩ := AnalyticPolynomialMaps.valuation_det_le_of_span (D := B.E)
  obtain ⟨m, m0, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ m = (g + r : ℕ) + (g + r : ℕ) := ⟨_, by positivity, rfl⟩
  have p1 : 0 ≤ m * m * c := by positivity
  have p2 : 0 ≤ b * c := by positivity
  refine ⟨m * m * c + b * c + c + 1, by linarith, fun l Y v y h => ?_⟩
  obtain ⟨L, l1, exists_square_decomposition_of_quartic⟩ := h.du
  have half_support_integral : ‖(fun i j => (v (.inr (i, j)) : ℂ) : Mie_100 B.E.n)‖ ≤ Y := (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => (Complex.norm_intCast _).trans_le (h.norm_sq_mul_pow_le_sum_of_squares _)
  replace hb : ∀ w i j, ‖(ad B.E.L ℂ w * (homogeneous_eval_ne_zero_and_place fun e => (v e : ℂ)) - (homogeneous_eval_ne_zero_and_place fun e => (v e : ℂ)) * ad B.E.L ℂ w) i j‖ ≤ _ := fun w => hb w _
  have paired_coordinate_map_2 : ∀ i j, (homogeneous_eval_ne_zero_and_place fun e => (v e : ℂ)) i j ∈ (⊥ : Subring ℂ) := fun _ _ => intCast_mem _ _
  generalize (homogeneous_eval_ne_zero_and_place fun e => (v e : ℂ)) = V at *
  refine ⟨trace_bound_sum_left (trace_bound_sum_left (LinearMap.pi fun k => traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (is_admissible_matrix.toC (exists_derivation_over_algebraic_extension (L k))) ∘ₗ block_sum_equiv ∘ₗ Λ)
    (optional_label_branch ∘ₗ (LinearMap.mulRight ℂ V - LinearMap.mulLeft ℂ V) ∘ₗ finite_family_element.matrix_to_derivation_polynomial B.E.L ℂ ∘ₗ Z)) A, fun ζ u => ?_, fun s u =>
      ⟨(exists_square_decomposition_of_quartic _).2 fun k => congrFun u (.inl (.inl k)), (sub_eq_zero.1 (Matrix.ext fun i j => congrFun u (.inl (.inr (i, j))))).symm,
        funext fun k => congrFun u (.inr k)⟩, fun ζ W tez_100 w twm_100 analytic_tensor_entry invariant_period_coefficient h_le_6298 => ?_⟩
  · rintro ((k | ⟨i, j⟩) | k)
    · exact (is_admissible_matrix.N.coordinate_eq_block_trace (L k) (Λ ζ)).subst (motive := (· ∈ (⊥ : Subring ℂ)))
        (sum_mem fun e _ => mul_mem (intCast_mem _ _) (z.1 ζ u _ _))
    · exact sub_mem (sum_mem (t := Finset.univ) fun e _ => mul_mem (ad_entry_mem_bot (z.2.1 ζ u) i e) (paired_coordinate_map_2 e j))
        (sum_mem (t := Finset.univ) fun e _ => mul_mem (paired_coordinate_map_2 i e) (ad_entry_mem_bot (z.2.1 ζ u) e j))
    · exact z.2.2 ζ u k
  · rintro ((k | ⟨i, j⟩) | k)
    · have := is_admissible_matrix.N.valuation_comparison_of_local_agreement (Y := block_sum_equiv (Λ ζ) - W) (l1 k) twm_100
      rw [Matrix.mul_sub, trace_sub, (exists_square_decomposition_of_quartic W).1 tez_100 k, sub_zero, ← hm] at this
      exact this.trans (by nlinarith)
    · have := (hb (Z ζ + w) i j).trans (mul_le_mul (mul_le_mul_of_nonneg_left invariant_period_coefficient exi_122) half_support_integral (norm_nonneg _) p2)
      rw [finite_family_element.ad_add_3, add_mul, mul_add, analytic_tensor_entry.eq, add_sub_add_right_eq_sub] at this
      exact this.trans (by nlinarith)
    · exact (h_le_6298 k).trans (by nlinarith)

section
variable {K : ℕ} {κ : Type} {X : (Fin K → ℂ) → B.P r} {Λ z₀ G Z} {A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ} {PeriodGrowthBounds 𝔉 c F}
  (h : ThetaCoordinateChart Θ X Λ z₀ G Z A PeriodGrowthBounds 𝔉 c F) (μ : ℕ × ℕ)
def admissible_parameter_pair (_ : ThetaCoordinateChart Θ X Λ z₀ G Z A PeriodGrowthBounds 𝔉 c F) (μ : ℕ × ℕ) (d : FiniteRelationWitnesses B r → ℂ) (ζ : Fin K → ℂ) : Prop :=
  (FinitelyGeneratedRelAlgClosedBase μ d (Λ ζ) ∧ B.E.weighted_witt_matrix_condition (transfer_derivation_bounds (G ζ) * homogeneous_eval_ne_zero_and_place d * G ζ) z₀) ∧ PeriodGrowthBounds ζ
theorem admissible_pair_parametrization (a : EmbeddingWeightHypotheses) : matrix_function_bound (polynomial_function_subalgebra (FiniteRelationWitnesses B r ⊕ Fin K)) fun x => admissible_parameter_pair h μ (fun e => x (.inl e)) fun j => x (.inr j) := by
  obtain ⟨L, _, R, hR⟩ := is_admissible_matrix.N.valuation_estimate_of_local_coordinates a.k (g + r) μ.1 μ.2 (power_series_order_ideal (g + r) × power_series_order_ideal (g + r))
  have p : local_section_family_1 (polynomial_function_subalgebra (FiniteRelationWitnesses B r ⊕ Fin K)) fun x j => x (.inr j) := fun j => projection_mem_polynomial_subalgebra (Sum.inr j)
  obtain ⟨p1, p2⟩ := h.pm _ _ p
  have projection_eq_of_bracket_eq_zero : theta_conjugation_relation (polynomial_function_subalgebra (FiniteRelationWitnesses B r ⊕ Fin K)) fun x => homogeneous_eval_ne_zero_and_place fun e => x (.inl e) := fun i j => projection_mem_polynomial_subalgebra (Sum.inl (Sum.inr (i, j)))
  have transpose_mul_form_eq_form_mul : local_section_family_1 (polynomial_function_subalgebra (FiniteRelationWitnesses B r ⊕ Fin K)) fun x => Sum.elim (fun e => x (.inl (.inl e))) (is_admissible_matrix.zpow_mul_mem_padic_int_iff (Λ fun j => x (.inr j))) := by
    rintro (e | e)
    exacts [projection_mem_polynomial_subalgebra (Sum.inl (Sum.inl e)), local_section_family_linear_map p (optional_label_branch ∘ₗ Λ) e]
  have closed_pair_orbit_bound : matrix_function_bound (polynomial_function_subalgebra (FiniteRelationWitnesses B r ⊕ Fin K)) fun x => FinitelyGeneratedRelAlgClosedBase μ (fun e => x (.inl e)) (Λ fun j => x (.inr j)) :=
    ⟨L, inferInstance, fun x l => eval (Sum.elim (fun e => x (.inl (.inl e))) (is_admissible_matrix.zpow_mul_mem_padic_int_iff (Λ fun j => x (.inr j)))) (R l),
      fun l => eval_polynomial_mem_section_ring transpose_mul_form_eq_form_mul (R l), fun x => (hR _ _).1.symm⟩
  exact (closed_pair_orbit_bound.eve_100 (weighted_matrix_function_bound (((theta_relation_transfer p1).mul projection_eq_of_bracket_eq_zero).mul p1) z₀)).eve_100 p2
variable {μ}
theorem parameter_pair_iff (b : LieHeightHypotheses) {ζ d} (t : real_pair_transform_condition B.E (G ζ) z₀ (B.image_kernel_factorizations (X ζ))) : admissible_parameter_pair h μ d ζ ↔ CanonicalAnticommutationRelations μ d (X ζ) ∧ PeriodGrowthBounds ζ := by
  rw [admissible_parameter_pair, CanonicalAnticommutationRelations, h.fst, (((b.aut _).2.2 _ h.mem).2.2.2 _ _ (h.aut ζ) t).2.2, inv_eq_right_inv (specialize_at_vanishing_parameter (h.aut ζ))]
theorem adjoint_vanishing_relation (a : EmbeddingWeightHypotheses) {l : B.L r} {Y v p} (wed_100 : ModularDivisibilityData l Y v) (hp : SmallRangeSequence l p) {ζ t} (e1 : block_sum_equiv (Λ t) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral l.1)
    (e2 : Commute (homogeneous_eval_ne_zero_and_place fun e => (v e : ℂ)) (ad B.E.L ℂ (Z t))) (spe_100 : A t = 0) (u : admissible_parameter_pair h μ (fun e => v e) ζ) :
    admissible_parameter_pair h μ (fun e => v e) (ζ + t) := by
  obtain ⟨finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := ((a.l.admissible_matrix_differential g r).1 _ _ hp.1).2.1 (Λ ζ) (Λ t) e1
  rw [admissible_parameter_pair, conjugation_eq_of_commute (h.aut ζ) (h.aut _) (h.add ζ t spe_100).1
    (((Commute.one_right _).add_right e2).add_right ((e2.pow_right 2).smul_right _)).eq.symm, FinitelyGeneratedRelAlgClosedBase, wed_100.sp, map_add, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, ← wed_100.sp]
  exact ⟨u.1, (h.add ζ t spe_100).2 u.2⟩
theorem exists_residue_specialization (b : LieHeightHypotheses) {l : B.L r} {Y v p'} (wed_100 : ModularDivisibilityData l Y v) (hp' : SmallRangeSequence l p') (f : OrthogonalTripotentDecomposition α β δ) {p} (hp : p ∈ 𝔉)
    (k : SiegelGeometry.Count_1.Germ (fun d ζ => (∀ k, eval (F (matrix_intertwines_complexification ζ)) (f.1 k) = 0) ∧ admissible_parameter_pair h (weight_transform_theta l p') d ζ) v p) : BasedComparisonFamily Θ f (X p) l := by
  obtain ⟨d, ζ, h1, h2, rfl, h4, h5, abv_100, h7⟩ := k
  choose H H0 hH using h7
  obtain ⟨evr_100, blm_100⟩ := h.analytic_at_orbit_coordinates ζ h2 hp
  obtain ⟨ρ, r1, r2⟩ := AnalyticPolynomialMaps.exists_arithmetic_projector_family (evr_100.eventually_analyticAt.and (h1.eventually_analyticAt.and (blm_100.and
    (abv_100.and (eventually_all.2 fun e => eventually_all.2 (hH e))))))
  have o := AnalyticPolynomialMaps.integral_of_derivation_valuation_bounds (f := fun s => smooth_transition_chain_rule (X (ζ s))) fun t ht => (r1 t ht).1
  refine ⟨Y, v, p', fun t => X (ζ (ρ * t)), fun t => d (ρ * t), wed_100, hp', ⟨⟨fun i => o (.inl i), fun t ht => (r1 t ht).2.2.1.1.1⟩,
      fun i => o (.inr i), fun t ht => (r1 t ht).2.2.1.1.2, by_contra fun n => h5 (r2 (fun s => ζ s = ζ 0) fun t ht =>
        (r1 t ht).2.2.1.2.2.2 (r1 t ht).2.2.2.1.2.2 (by_contra fun m => n ⟨t, ht, by simpa only [mul_zero] using m⟩))⟩,
    by simp only [mul_zero], AnalyticPolynomialMaps.integral_of_derivation_valuation_bounds (f := d) fun t ht => (r1 t ht).2.1, by simp only [mul_zero, h4],
    fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩, fun t ht => ⟨(homogeneous_vanishing_iff_2 f (r1 t ht).2.2.1.2.2.1).1 (r1 t ht).2.2.2.1.1,
      ((parameter_pair_iff h b (r1 t ht).2.2.1.2.1).1 (r1 t ht).2.2.2.1.2).1⟩⟩
  refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2.2 (j 0) (j 1))
  fin_cases i <;> rfl
end

theorem lie_102 (a : EmbeddingWeightHypotheses) (b : LieHeightHypotheses) [Fintype α] [Fintype β] {𝔊} (h : local_section_transform Θ 𝔊) {c₁ ε : ℝ} (hc : 0 < c₁) (hε : 0 < ε) (μ : ℕ × ℕ) :
    prime_transform_condition ε (IrreducibleChartCriterion (β := β) (δ := δ) Θ c₁) (BasedComparisonFamily Θ) {q | q.1 ∈ 𝔊 ∧ weight_transform_theta q.2 q.1 = μ} := by
  classical
  obtain ⟨K, κ, _, X, Λ, z₀, G, Z, A, PeriodGrowthBounds, 𝔉, c, F, h, s⟩ := h
  obtain ⟨C₁, galois_valuation_estimate⟩ := (a.l.admissible_matrix_differential g r).2 c₁ hc
  obtain ⟨C, hC⟩ := analytic_comparison_on_closure a.G.analytic_count_condition δ (((power_series_order_ideal (g + r) × power_series_order_ideal (g + r)) ⊕ is_admissible_matrix.double_block_equiv B.E.n) ⊕ κ) β (fun ζ m => (h.box ζ m).1) h.ana_103
    (admissible_pair_parametrization h μ a) hε
  obtain ⟨x₁, x1⟩ := Finite.exists_le fun e : Fin K × power_series_order_ideal (g + r) × power_series_order_ideal (g + r) => ‖block_sum_equiv (Λ (Pi.single e.1 1)) e.2.1 e.2.2 - 0‖
  obtain ⟨x₂, deformed_anticommutator⟩ := Finite.exists_le fun j : Fin K => ‖Z (Pi.single j 1) + 0‖
  obtain ⟨x₃, cubic_parameter_bound⟩ := Finite.exists_le fun e : Fin K × κ => ‖A (Pi.single e.1 1) e.2‖
  obtain ⟨c₂, c0⟩ := Finite.exists_le ![0, c, C₁, x₁, x₂, x₃]
  obtain ⟨c', integer_ring_criterion_of_saturation, definable_of_prime_presentations⟩ := filtered_piece_le_homogeneous_image h.int (c0 0)
  refine ⟨C * c' ^ ε, fun f Y S l y hS hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := (Finset.subset_set_image_iff (s := 𝔉) (f := X)).1 fun p hp => s (hS p hp).1.1
  replace hS := fun ζ (m : ζ ∈ S') => hS _ (Finset.mem_image_of_mem _ m)
  have rk : ∀ ζ ∈ S', weight_transform_theta (l (X ζ)) (X ζ) = μ := fun ζ m => (hS ζ m).1.2
  choose! v wed_100 using fun ζ m => (hS ζ m).2.2.2.2
  have y' : Y ≤ c' * Y := le_mul_of_one_le_left (by linarith) integer_ring_criterion_of_saturation
  have is_term_eval_section := fun ζ (m : ζ ∈ S') => (h.analytic_at_orbit_coordinates (fun _ => ζ) analyticAt_const (hS' m)).2.self_of_nhds
  have ad : ∀ p' ∈ S', ∀ p ∈ S', CanonicalAnticommutationRelations μ (fun e => v p' e) (X p) ↔ SmallRangeSequence (l (X p')) (X p) := fun p' m' p m => by
    rw [← rk p' m']
    exact exists_annihilating_coefficient_matrix a b (wed_100 p' m') (hS p' m').2.2.2.1 (is_term_eval_section p m).1
  obtain ⟨p, hp, p', hp', k⟩ := hC (c' * Y) S' v f.1 (y.trans y')
    (fun k => (f.2 k).elim fun e u => u.2.totalDegree_le.trans u.1)
    (fun p m => ⟨hS' m, (homogeneous_vanishing_iff_2 f (is_term_eval_section p m).2.2.1).2 (hS p m).2.1, (parameter_pair_iff h b (is_term_eval_section p m).2.1).2 ⟨(ad p m p m).2 (hS p m).2.2.2.1,
      (h.box p (hS' m)).2.2.2⟩, fun e => ((wed_100 p m).norm_sq_mul_pow_le_sum_of_squares e).trans y'⟩)
    (fun p' m' => by
      obtain ⟨A', a1, a2, a3⟩ := definable_of_prime_presentations _ Y _ y (wed_100 p' m')
      refine ⟨A', a1, fun j => a3 _ 0 (zero_mem _) 0 (fun i i' => (x1 (j, i, i')).trans (c0 3))
        (by rw [finite_family_element.eq_zero_of_ad_eq_zero]; exact Commute.zero_right _) ((deformed_anticommutator j).trans (c0 4)) fun k => (cubic_parameter_bound (j, k)).trans (c0 5),
        fun t ζ e => adjoint_vanishing_relation h a (wed_100 p' m') (hS p' m').2.2.2.1 (a2 t e).1 (a2 t e).2.1 (a2 t e).2.2, fun p m u => ?_⟩
      have u1 := ((parameter_pair_iff h b (is_term_eval_section p m).2.1).1 u).1
      obtain ⟨W, tez_100, twm_100⟩ := galois_valuation_estimate _ _ (hS p m).2.2.1 ((ad p' m' p m).1 u1).1
      obtain ⟨-, evr_100, blm_100, -⟩ := h.box p (hS' m)
      rw [h.fst] at twm_100
      refine a3 p W tez_100 _ (fun i j => (twm_100 i j).trans (c0 2)) ?_ (blm_100.trans (c0 1)) fun k => (evr_100 k).trans (c0 1)
      rw [finite_family_element.ad_smul_of_comm_ring]
      exact Commute.smul_right (AnalyticPolynomialMaps.smooth_mollifier_commutator_deriv_bound b.aut (image_mem_iff_of_transform (is_term_eval_section p m).1) (v := homogeneous_eval_ne_zero_and_place (v p')) u1.2) _)
    (by
      rw [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc]
      exact hcard.trans_le (Nat.cast_le.2 Finset.card_image_le))
  rw [← rk p' hp'] at k
  exact ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hp', exists_residue_specialization h b (wed_100 p' hp') (hS p' hp').2.2.2.1 f (hS' hp) k⟩
end ArithmeticMatrix.N
