import P.LieRepresentationOfAdjointGeneration_M35830
import P.ExistsUniformResidueBound_M07294
import P.AutomorphyFactorAction_M72960
import P.HypersurfaceAnalyticMatrixCondition_M88707
import P.FgAdjoinAndIsTranscendenceBasis_M67993

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.filtration_degree_additivity
open Matrix Complex Metric Filter Topology
open W (BoundedCentralizerWitness isi_100 SubspaceDivisorData ThetaLevelHypotheses rational_matrix_point_condition CentralizerChartConditions theta_relation_ideal_1)
open polynomial_differentiation_condition_1 (quadratic_forms_eq_sum_embeddings deriv_div_sub_of_eigenvectors lie_representation_of_adjoint_generation ad_intertwine_mul_vec monomial_parameter_count_condition zilber_pink_height_conjecture prime_power_residue_ring finite_fiber_closure ScaledLaurentMonomialData scale_dominance_valuation_extension lift_residue_array near_identity_common_image_bound)
open analytic_on_complex_ball (differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators smooth_continuity_condition_2)
open analytic_on_complex_ball.P (automorphy_factor_mem automorphy_factor_one)
variable {D : IsHypersurfacePresentation}

def compatible_transform_monoid (gp : prime_power_residue_ring) (D : IsHypersurfacePresentation) : Submonoid (transform_compatible D.n ℝ) where
  carrier := BoundedCentralizerWitness D
  mul_mem' ha hb := ((gp D).2.2.1 _ ha).2.2 _ hb
  one_mem' := by simpa [L.ad_zero_2] using (gp D).2.1 0
theorem bounded_relation_complexity_of_section_coordinate {gp : prime_power_residue_ring} (g : compatible_transform_monoid gp D) : differential_height_family_condition D g.1 := ((gp D).2.2.1 _ g.2).1
instance (gp : prime_power_residue_ring) : Group (compatible_transform_monoid gp D) := { (inferInstance : Monoid (compatible_transform_monoid gp D)) with
  inv g := ⟨g.1⁻¹, ((gp D).2.2.1 _ g.2).2.1⟩
  inv_mul_cancel g := Subtype.ext (nonsing_inv_mul _ (bounded_relation_complexity_of_section_coordinate g).1.1) }
instance (gp : prime_power_residue_ring) : MulAction (compatible_transform_monoid gp D) D.X where
  smul g x := ⟨g.1 *ᵥ x.1, (bounded_relation_complexity_of_section_coordinate g).2 _ x.2⟩
  one_smul _ := Subtype.ext (one_mulVec _)
  mul_smul g h x := Subtype.ext (mulVec_mulVec x.1 g.1 h.1).symm
def frame_residual (D : IsHypersurfacePresentation) : D.X := ⟨D.y₀, mem_connectedComponentIn D.mem⟩

theorem quadratic_form_pos_1 (x : D.X) {v : complex_coordinate_condition D.n ℝ} (h : v ≠ 0) : 0 < quadratic_forms_eq_sum_embeddings D x v :=
  (connectedComponentIn_subset _ _ x.2).2.dotProduct_mulVec_pos h
theorem quadratic_embedding_sum_nonneg (x : D.X) (v : complex_coordinate_condition D.n ℝ) : 0 ≤ quadratic_forms_eq_sum_embeddings D x v := by
  by_cases h : v = 0
  · simp [h, quadratic_forms_eq_sum_embeddings]
  · exact (quadratic_form_pos_1 x h).le
theorem exists_bounded_integral_realization (y a b : complex_coordinate_condition D.n ℝ) : quadratic_forms_eq_sum_embeddings D y (a + b) + quadratic_forms_eq_sum_embeddings D y (a - b) = 2 * quadratic_forms_eq_sum_embeddings D y a + 2 * quadratic_forms_eq_sum_embeddings D y b := by
  simp only [quadratic_forms_eq_sum_embeddings, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
  ring
theorem real_imag_entry_realizations {g : transform_compatible D.n ℝ} (h : differential_height_family_condition D g) : theta_relation_ideal_1 D D g :=
  ⟨(rank_of_isUnit g ((isUnit_iff_isUnit_det g).2 h.1.1)).trans (Fintype.card_fin _), rfl, h.1.2, h.2 _ (frame_residual D).2⟩
theorem base_coordinates_injective {x z : D.X} (h : D.co D.y₀ x = D.co D.y₀ z) : x = z := by
  obtain ⟨a, b, -⟩ := ((L.hypersurface_analytic_matrix_condition D).1 D.y₀ (frame_residual D).2).2 _ x.2
  obtain ⟨-, c, -⟩ := ((L.hypersurface_analytic_matrix_condition D).1 D.y₀ (frame_residual D).2).2 _ z.2
  obtain ⟨-, u, -, v⟩ := (L.zilber_pink_height_bound_holds_2 D).2.2 D.y₀ (frame_residual D).2
  rw [← h] at c
  exact Subtype.ext ((v (D.e2 (D.co D.y₀ x)) z ((L.zilber_pink_height_bound_holds_2 D).1 _ (u _ a)) ⟨c.1, c.2⟩).1 x ⟨b.1, b.2⟩)
theorem projection_sum_smul_eq_self {gp : prime_power_residue_ring} (g : compatible_transform_monoid gp D) {l t : transform_compatible D.n ℝ} (h : l * g.1 = g.1 * t) (x : D.X) : (g • x).1 ∈ ThetaLevelHypotheses D l ↔ x.1 ∈ ThetaLevelHypotheses D t := by
  refine and_congr (iff_of_true (g • x).2 x.2) ?_
  change l *ᵥ g.1 *ᵥ x.1 = g.1 *ᵥ x.1 ↔ _
  rw [mulVec_mulVec, h, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (bounded_relation_complexity_of_section_coordinate g).1.1)).eq_iff

theorem exists_chart_for_parameter_fiber {c d : ℕ} {t : transform_compatible D.n ℝ} {β χ} (h : ScaledLaurentMonomialData c D t D.y₀ (d := d) β χ) {C : ℝ} (h1 : 1 ≤ C) (hc : c ≤ C) :
    ∃ ψ : (Fin d → ℂ) → D.X, ψ 0 = frame_residual D ∧ (∀ a ∈ ball 0 1, (ψ a).1 ∈ ThetaLevelHypotheses D t ∧ D.co D.y₀ (ψ a) = β a ∧ ∀ b ∈ ball 0 1,
      ‖a - b‖ ≤ C * √(deriv_div_sub_of_eigenvectors D (ψ a) (ψ b)) ∧ √(deriv_div_sub_of_eigenvectors D (ψ a) (ψ b)) ≤ ‖a - b‖) ∧
      (∀ x : D.X, x.1 ∈ ThetaLevelHypotheses D t → C * √(deriv_div_sub_of_eigenvectors D D.y₀ x) < 1 → x ∈ ψ '' ball 0 1) ∧
      ∀ f, D.DifferentiablePointGerm f → DifferentiableOn ℂ (fun a => f (ψ a)) (ball 0 1) := by
  have : ∀ a, ∃ x : D.X, a ∈ ball 0 1 → x.1 = χ a := fun a => by
    by_cases ha : a ∈ ball 0 1
    exacts [⟨⟨_, (h.pt a ha).1.1⟩, fun _ => rfl⟩, ⟨frame_residual D, fun n => (ha n).elim⟩]
  choose ψ e using this
  have sq : ∀ x z : D.X, c * deriv_div_sub_of_eigenvectors D x z ≤ (C * √(deriv_div_sub_of_eigenvectors D x z)) ^ 2 := fun x z => by
    have : 0 ≤ deriv_div_sub_of_eigenvectors D x z := quadratic_embedding_sum_nonneg x _
    rw [mul_pow, Real.sq_sqrt this]
    exact mul_le_mul_of_nonneg_right (by nlinarith) this
  refine ⟨ψ, Subtype.ext ((e 0 (mem_ball_self one_pos)).trans h.exists_theta_mem_mul_with_smul_identity.1), fun a ha => ?_, fun x hx l => ?_,
    fun f ⟨φ, p, q⟩ => ?_⟩
  · obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := h.pt a ha
    rw [← e a ha] at p1 p2 projection_eq_of_bracket_eq_zero
    refine ⟨p1, p2, fun b hb => ?_⟩
    have transpose_mul_form_eq_form_mul := projection_eq_of_bracket_eq_zero b hb
    rw [← e b hb] at transpose_mul_form_eq_form_mul
    exact ⟨(abs_le_of_sq_le_sq' (transpose_mul_form_eq_form_mul.1.trans (sq _ _)) (by positivity)).2, Real.sqrt_le_iff.2 ⟨norm_nonneg _, transpose_mul_form_eq_form_mul.2⟩⟩
  · obtain ⟨a, ha, q⟩ := h.exists_theta_mem_mul_with_smul_identity.2 x hx ((sq (frame_residual D) x).trans_lt (pow_lt_one₀ (by positivity) l two_ne_zero))
    exact ⟨a, ha, Subtype.ext ((e a ha).trans q)⟩
  · refine (p.comp β.differentiableOn fun a ha => ⟨_, (h.pt a ha).1.1, (h.pt a ha).2.1⟩).congr fun a ha => ?_
    rw [q _ (ψ a).2, e a ha, (h.pt a ha).2.1]; rfl

theorem map_aeval_eq_zero_of_ker_le (tr : monomial_parameter_count_condition) (norm_lt_one_of_trace_bounds : zilber_pink_height_conjecture) (gp : prime_power_residue_ring) (nu : finite_fiber_closure) (cl : scale_dominance_valuation_extension) {t : Fin 2 → transform_compatible D.n ℝ} (h : lift_residue_array D t) :
    ∃ (e : ℕ) (d : Fin 2 → ℕ) (S : GermExpressionBound (compatible_transform_monoid gp D) D.X e d) (μ : complex_coordinate_condition D.n ℂ →L[ℂ] (Fin e → ℂ)), S.y = frame_residual D ∧
      (∀ x z, S.q x z = √(deriv_div_sub_of_eigenvectors D x z)) ∧ (∀ r u, u ∈ S.N r ↔ ∀ i j, |(u.1 - 1) i j| ≤ r) ∧ (∀ i x, x ∈ S.Λ i ↔ x.1 ∈ ThetaLevelHypotheses D (t i)) ∧
      (∀ x, S.A x = μ (D.co D.y₀ x)) ∧ (∀ f, D.DifferentiablePointGerm f → S.period_action_compatible fun x => f x) ∧
      (smooth_continuity_condition_2 → S.WeightedAutomorphyFactor (fun g x => ad_intertwine_mul_vec D g x) fun x => sum_100 D x) ∧
      ∀ f, D.DifferentiablePointGerm f → DifferentiableOn ℂ (fun a => f (S.χ a)) (ball 0 1) := by
  obtain ⟨c, -, nu⟩ := nu D.n
  obtain ⟨c', -, cl⟩ := cl D.n
  replace nu := nu D le_rfl
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, -⟩ := (gp D).2.2.2.2 _ (frame_residual D).2
  have valuation_bound_weighted_family : ∀ x, ∃ g : compatible_transform_monoid gp D, g • frame_residual D = x := fun x =>
    let ⟨v, _, e, _⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ x.2; ⟨⟨_, (gp D).2.1 v⟩, Subtype.ext e.symm⟩
  have cm : Continuous fun g : transform_compatible D.n ℝ => g *ᵥ D.y₀ := continuous_id.matrix_mulVec continuous_const
  obtain ⟨C₃, h3⟩ := exists_hermitian_quadratic_potential (D.exists_exponential_summability D.y₀) ((shifted_commutator_sandwich_eq_zero 1).image cm)
  obtain ⟨C, C1, card_common_zeros_le_of_not_dvd, vanishing_of_many_curve_points_2, exists_small_kernel_vector_3, curve_point_bound_3⟩ : ∃ C : ℝ, 1 ≤ C ∧ c ≤ C ∧ c' ≤ C ∧ 2 * 2 ^ c ≤ C ∧ 2 ^ c * C₃ ≤ C :=
    ⟨max 1 (max c (max c' (max (2 * 2 ^ c) (2 ^ c * C₃)))), by simp⟩
  obtain ⟨e, -, -, β, χ₀, hχ⟩ := cl D le_rfl 1 D.y₀ ⟨bounded_relation_complexity_of_section_coordinate (1 : compatible_transform_monoid gp D), mul_one _, one_mulVec _, (frame_residual D).2⟩
  choose d _ _ B h_loc_16503 hψ using fun i => cl D le_rfl (t i) D.y₀ (h.1 i)
  obtain ⟨χ, x0, x1, deformed_anticommutator, cubic_parameter_bound⟩ := exists_chart_for_parameter_fiber hχ C1 vanishing_of_many_curve_points_2
  choose ψ p0 p1 p2 projection_eq_of_bracket_eq_zero using fun i => exists_chart_for_parameter_fiber (hψ i) C1 vanishing_of_many_curve_points_2
  have exi_122 : (0 : Fin e → ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  obtain ⟨μ₀, hμ⟩ := (β : (Fin e → ℂ) →ₗ[ℂ] complex_coordinate_condition D.n ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a ha => by
    obtain ⟨s, s1, (s0 : 0 < s)⟩ := ((small ‖a‖ one_pos).and self_mem_nhdsWithin).exists
    have m : (s : ℂ) • a ∈ ball 0 1 := by rwa [mem_ball_zero_iff, norm_smul, Complex.norm_of_nonneg s0.le, mul_comm]
    have := ((x1 _ m).2.2 0 exi_122).1
    rw [base_coordinates_injective ((x1 _ m).2.1.trans (Eq.trans (by rw [map_smul, map_zero, show β a = 0 from ha, smul_zero])
      (x1 0 exi_122).2.1.symm))] at this
    simpa [deriv_div_sub_of_eigenvectors, quadratic_forms_eq_sum_embeddings, s0.ne'] using this)
  let μ := LinearMap.toContinuousLinearMap μ₀
  have μβ : ∀ a, μ (β a) = a := fun a => LinearMap.congr_fun hμ a
  have auxiliary_polynomial_substitution_1 : ∀ x z : D.X, deriv_div_sub_of_eigenvectors D x z = deriv_div_sub_of_eigenvectors D z x := fun x z => ((norm_lt_one_of_trace_bounds D _ x.2).2.2.1 _ z.2).2.2.1
  have cmp : ∀ x z : D.X, √(deriv_div_sub_of_eigenvectors D z x) ≤ 1 → ∀ v, quadratic_forms_eq_sum_embeddings D x v ≤ 2 ^ c * quadratic_forms_eq_sum_embeddings D z v := fun x z l v =>
    ((nu _ x.2 _ z.2).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) c) (quadratic_embedding_sum_nonneg z v))
  have hl : ∀ f, D.DifferentiablePointGerm f → ∀ (g : compatible_transform_monoid gp D) i, DifferentiableOn ℂ (fun a => f (g • ψ i a).1) (ball 0 1) := fun f hf g i =>
    projection_eq_of_bracket_eq_zero i _ (((tr D D _ (real_imag_entry_realizations (bounded_relation_complexity_of_section_coordinate g))).2.2.2.1 f).1 hf)
  refine ⟨e, d, {
    y := frame_residual D, q := fun x z => √(deriv_div_sub_of_eigenvectors D x z), N := fun r => {u | ∀ i j, |(u.1 - 1) i j| ≤ r}, Λ := fun i => {x | x.1 ∈ ThetaLevelHypotheses D (t i)}
    A := fun x => μ (D.co D.y₀ x), χ := χ, ψ := ψ, B := fun i => μ.comp (B i), c := C, c1 := C1
    q0 := fun _ _ => Real.sqrt_nonneg _, integral_matrix_cast_eq := fun x z => ?_, qs := fun x z => congrArg _ (auxiliary_polynomial_substitution_1 x z), real_coordinate := fun g x z => ?_
    definable_chart_fiber_condition := fun x z w l => ?_, qc := ?_, tr := valuation_bound_weighted_family, cp := ?_, cn := ?_, nb := exists_integer_basis_of_coeff_bound _
    nm := fun _ _ l u hu i j => (hu i j).trans l, quadratic_forms_eq_sum_embeddings := fun r tendsto_inv_pow_at_top_zero u hu x l => ?_, chart_zero := x0
    section_dist_bounds := fun a ha => ⟨by rw [(x1 a ha).2.1, μβ], (x1 a ha).2.2⟩, mem_chart_image_of_lt := fun x => deformed_anticommutator x ⟨x.2, one_mulVec _⟩, psi_cast_add := p0
    local_section_bounds := fun i a ha => ⟨(p1 i a ha).1, congrArg μ (p1 i a ha).2.1, ?_⟩, mem_slice_image_of_lt := p2
    hA := fun g i => μ.differentiable.comp_differentiableOn (differentiableOn_pi.2 fun k => hl (fun y => D.co D.y₀ y k)
      ⟨fun ξ => ξ k, (differentiable_apply k).differentiableOn, fun _ _ => rfl⟩ g i)
    lie_bracket_intertwining := fun a => ?_ }, μ, rfl, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, hl, fun cn => ?_, cubic_parameter_bound⟩
  · refine ⟨fun l => Subtype.ext (sub_eq_zero.1 (by_contra fun n => (Real.sqrt_pos.2 (quadratic_form_pos_1 x n)).not_ge l)), ?_⟩
    rintro rfl
    simp [deriv_div_sub_of_eigenvectors, quadratic_forms_eq_sum_embeddings]
  · exact congrArg _ ((congrArg _ (mulVec_sub _ _ _).symm).trans ((tr D D _ (real_imag_entry_realizations (bounded_relation_complexity_of_section_coordinate g))).2.1 _ _))
  · have a : √(deriv_div_sub_of_eigenvectors D x z) ^ 2 = quadratic_forms_eq_sum_embeddings D x (z - x) := Real.sq_sqrt (quadratic_embedding_sum_nonneg x _)
    have b : √(deriv_div_sub_of_eigenvectors D z w) ^ 2 = quadratic_forms_eq_sum_embeddings D z (w - z) := Real.sq_sqrt (quadratic_embedding_sum_nonneg z _)
    have p := exists_bounded_integral_realization x.1 (w - z) (z - x)
    rw [sub_add_sub_cancel] at p
    have u := cmp x z (auxiliary_polynomial_substitution_1 x z ▸ l) (w - z)
    have v : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ one_le_two
    refine sqrt_le_of_le_mul_sq C1 (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right exists_small_kernel_vector_3 (sq_nonneg _)))
    have m : 0 ≤ 2 ^ c * (√(deriv_div_sub_of_eigenvectors D x z) * √(deriv_div_sub_of_eigenvectors D z w)) := by positivity
    rw [add_sq, a, b, deriv_div_sub_of_eigenvectors]
    nlinarith [quadratic_embedding_sum_nonneg x (w - z - (z - x)), mul_le_mul_of_nonneg_right v (quadratic_embedding_sum_nonneg x (z - x))]
  · have := (cm.comp (continuous_subtype_val (p := (· ∈ compatible_transform_monoid gp D)))).sub (continuous_const (y := D.y₀))
    exact (this.dotProduct (continuous_const.matrix_mulVec this)).sqrt
  · rw [Subtype.isCompact_iff]
    convert shifted_commutator_sandwich_eq_zero 1 using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, Real.sqrt_le_one.1 l⟩, fun l => ⟨⟨g, l.1⟩, Real.sqrt_le_one.2 l.2, rfl⟩⟩
  · rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert mul_106 using 1
    exact Set.ext fun g => ⟨fun ⟨u, l, e⟩ => e ▸ ⟨u.2, congrArg Subtype.val l⟩, fun l => ⟨⟨g, l.1⟩, Subtype.ext l.2, rfl⟩⟩
  · obtain ⟨g, rfl⟩ := valuation_bound_weighted_family x
    have := h3 r tendsto_inv_pow_at_top_zero _ hu _ ⟨g.1, ⟨g.2, Real.sqrt_le_one.1 l⟩, rfl⟩
    rw [sub_mulVec, one_mulVec] at this
    refine sqrt_le_of_le_mul_sq C1 tendsto_inv_pow_at_top_zero ((cmp _ _ l _).trans ((mul_le_mul_of_nonneg_left this (by positivity)).trans ?_))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right curve_point_bound_3 (sq_nonneg r)
  · simpa only [p0, zero_sub, norm_neg] using (p1 i 0 (mem_ball_self one_pos)).2.2 a ha
  · obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_rescaled_parameter_bounds (J := ad D.L ℝ D.y₀) (t := t) D.mem.1 (fun i => by
        have := (h.1 i).1.1.2 D.y₀
        rwa [(h.1 i).2.2.1] at this) (fun i => (h.1 i).2.1) (fun v wed_100 e => h.2 v wed_100 (by
      have n : ∀ i, quadratic_forms_eq_sum_embeddings D D.y₀ (t i *ᵥ v) = quadratic_forms_eq_sum_embeddings D D.y₀ v := fun i => by
        have := (tr D D _ (real_imag_entry_realizations (h.1 i).1)).2.1 D.y₀ v
        rwa [(h.1 i).2.2.1] at this
      have e1 : t 0 *ᵥ v + t 1 *ᵥ v = (-2 : ℝ) • v := by linear_combination (norm := module) e
      have p := exists_bounded_integral_realization D.y₀ (t 0 *ᵥ v) (t 1 *ᵥ v)
      have e2 : quadratic_forms_eq_sum_embeddings D D.y₀ ((-2 : ℝ) • v) = 4 * quadratic_forms_eq_sum_embeddings D D.y₀ v := by
        simp only [quadratic_forms_eq_sum_embeddings, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      rw [e1, e2, n, n] at p
      have spe_100 : t 0 *ᵥ v - t 1 *ᵥ v = 0 := by_contra fun m => by
        have : 0 < quadratic_forms_eq_sum_embeddings D D.y₀ _ := quadratic_form_pos_1 (frame_residual D) m
        linarith
      exact Fin.forall_fin_two.2 ⟨by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 + (2⁻¹ : ℝ) • spe_100,
        by linear_combination (norm := module) (2⁻¹ : ℝ) • e1 - (2⁻¹ : ℝ) • spe_100⟩))
      (P := D.pm D.y₀) (by rw [IsHypersurfacePresentation.pm, IsHypersurfacePresentation.complex_structure_intertwine, L.ad_complexification]) ((hχ.mem_adjoin_iff_exists_preimage (β a)).1 ⟨a, rfl⟩).1
    choose b hb using fun i => ((hψ i).mem_adjoin_iff_exists_preimage (z i)).2 (map_zeta_ratio_inv_action i)
    exact ⟨b 0, b 1, by rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hb, hb, ← map_add, determinant_product_equations_of_fintype, μβ]⟩
  · have com_109 : exists_bounded_integer_kernel_generators D D.y₀ = 1 := by
      have := (x1 0 exi_122).2.1
      rw [x0, map_zero] at this
      simp [exists_bounded_integer_kernel_generators, show D.co D.y₀ D.y₀ = 0 from this, IsHypersurfacePresentation.e2, L.ad_zero_2]
    obtain ⟨_, _, symmetric_shear_conjugation, -⟩ := (cn D).2.2.2.2
    refine ⟨fun g g' x => Eq.trans (congrArg (D.automorphy_factor_pow_ne_zero_and_continuous · x.1) (Matrix.map_mul (f := ofRealHom))) ((analytic_matrix_data.K.automorphy_factor_action cn (bounded_relation_complexity_of_section_coordinate g') x.2).2 _),
      fun g x => ?_, fun x => ⟨(symmetric_shear_conjugation _ x.2).1, (symmetric_shear_conjugation _ x.2).2.1, ?_⟩, fun g => hl _ (automorphy_factor_mem cn _).1, fun g => cubic_parameter_bound _ (automorphy_factor_mem cn _).1⟩
    · have := congrArg norm (((norm_lt_one_of_trace_bounds D _ x.2).2.2.1 _ x.2).2.2.2 _ (bounded_relation_complexity_of_section_coordinate g))
      rwa [norm_mul, norm_mul, norm_star, mul_assoc, ← sq] at this
    · have := (nu _ x.2 D.y₀ (frame_residual D).2).2.2.1
      have z : 0 ≤ deriv_div_sub_of_eigenvectors D D.y₀ x := quadratic_embedding_sum_nonneg (frame_residual D) _
      have g1 : sum_100 D D.y₀ = 1 := by rw [analytic_on_complex_ball.sum_100, com_109, automorphy_factor_one cn (y := D.y₀) (frame_residual D).2, norm_one]
      rw [lie_representation_of_adjoint_generation, com_109, g1, automorphy_factor_one cn x.2, norm_one, one_pow, mul_one, div_one] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (symmetric_shear_conjugation _ x.2).1.le)
      change _ ≤ Real.exp (C * √(deriv_div_sub_of_eigenvectors D D.y₀ x) ^ 2)
      rw [Real.sq_sqrt z, add_comm]
      refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) c).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right card_common_zeros_le_of_not_dvd z)

theorem exists_polynomial_inverse_family (tr : monomial_parameter_count_condition) (norm_lt_one_of_trace_bounds : zilber_pink_height_conjecture) (gp : prime_power_residue_ring) (nu : finite_fiber_closure) (cl : scale_dominance_valuation_extension) : near_identity_common_image_bound := fun D t h => by
  obtain ⟨e, d, S, μ, hy, hq, -, hΛ, -⟩ := map_aeval_eq_zero_of_ker_le tr norm_lt_one_of_trace_bounds gp nu cl h
  obtain ⟨C, C0, O, hO, H⟩ := S.exists_polynomial_inverse_family
  obtain ⟨O', h1, h2⟩ := (mem_nhds_subtype _ _ _).1 hO
  refine ⟨2 * C ^ 2, ?_⟩
  filter_upwards [eventually_all.2 fun i : Fin 2 => (continuous_apply i).continuousAt (x := (1 : Fin 2 → transform_compatible D.n ℝ)) h1] with u hu g
  obtain ⟨x, hx, z, hz, e, l⟩ := H ⟨u 0, g 0⟩ (h2 (hu 0)) ⟨u 1, g 1⟩ (h2 (hu 1))
  refine ⟨u 0 *ᵥ x.1, Fin.forall_fin_two.2 ⟨⟨x, (hΛ _ _).1 hx, rfl⟩, ⟨z, (hΛ _ _).1 hz, congrArg Subtype.val e.symm⟩⟩, ?_⟩
  rw [hq, hq, hq, hy] at l
  have l' : deriv_div_sub_of_eigenvectors D D.y₀ (u 0 *ᵥ x.1) ≤ (C * (√(deriv_div_sub_of_eigenvectors D D.y₀ (u 0 *ᵥ D.y₀)) + √(deriv_div_sub_of_eigenvectors D D.y₀ (u 1 *ᵥ D.y₀)))) ^ 2 :=
    (Real.sqrt_le_iff.1 l).2
  have a : ∀ v, √(deriv_div_sub_of_eigenvectors D D.y₀ v) ^ 2 = deriv_div_sub_of_eigenvectors D D.y₀ v := fun v => Real.sq_sqrt (quadratic_embedding_sum_nonneg (frame_residual D) _)
  rw [Fin.sum_univ_two]
  nlinarith [a (u 0 *ᵥ D.y₀), a (u 1 *ᵥ D.y₀), sq_nonneg (C * (√(deriv_div_sub_of_eigenvectors D D.y₀ (u 0 *ᵥ D.y₀)) - √(deriv_div_sub_of_eigenvectors D D.y₀ (u 1 *ᵥ D.y₀))))]
end finite_scale_index.filtration_degree_additivity
