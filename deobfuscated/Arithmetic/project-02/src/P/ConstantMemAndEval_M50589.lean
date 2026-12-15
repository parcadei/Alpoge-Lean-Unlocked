import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2
open scoped NNReal Classical

namespace RationalUltrascale

section Span

variable {R K M : Type} [CommRing R] [Field K] [Algebra R K] [AddCommGroup M] [Module K M] [Module R M]
  [IsScalarTower R K M]

theorem span_smul_image (c : K) (S : Set M) :
    Submodule.span R ((c • ·) '' S) =
      (Submodule.span R S).map (DistribSMul.toLinearMap R M c) := by
  rw [← Submodule.span_image]
  rfl

theorem mem_span_smul_image_iff {c : K} (hc : c ≠ 0) (S : Set M) (w : M) :
    w ∈ Submodule.span R ((c • ·) '' S) ↔ c⁻¹ • w ∈ Submodule.span R S := by
  rw [span_smul_image, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [inv_smul_smul₀ hc] using hy
  · intro h
    exact ⟨_, h, by simp [smul_inv_smul₀ hc]⟩

end Span

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

theorem sup_product_valuation_mul {ι : Type} {V : ValuationSubring F} (s : Finset ι) (a : V.ValueGroup) (f : ι → V.ValueGroup) :
    (s.sup fun i => a * f i) = a * s.sup f := by
  induction s using Finset.induction_on with
  | empty => simp [bot_eq_zero]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih]
    exact (Monotone.map_sup (f := (a * ·)) (fun _ _ h => mul_le_mul_right h a) _ _).symm

theorem constant_mem_and_eval {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {c : Ω} (hc : c ≠ 0) :
    V.valuation (algebraMap Ω F c) = 1 :=
  (V.valuation_eq_one_iff ⟨_, hV c⟩).1
    (IsUnit.of_mul_eq_one (a := (⟨_, hV c⟩ : V)) ⟨_, hV c⁻¹⟩ (by ext; simp [hc]))

variable {c : Ω} (d : Finset (ValuedLinearData Ω F ρ))

theorem basis_values_smul_eq_image : ((eval_sum_smul_basis (d.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c)) : Finset (Fin ρ → Ω)) : Set (Fin ρ → Ω)) =
    (c • ·) '' (eval_sum_smul_basis d : Set (Fin ρ → Ω)) := by
  simp only [eval_sum_smul_basis, Finset.coe_image, Set.image_image]
  rfl

theorem integral_family_smul_eq_image : ((integral_and_residue_independent (d.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c)) : Finset (GermExpressionBound F ρ)) : Set (GermExpressionBound F ρ)) =
    (algebraMap Ω F c • ·) '' (integral_and_residue_independent d : Set (GermExpressionBound F ρ)) := by
  simp only [integral_and_residue_independent, Finset.coe_image, Set.image_image]
  congr 1
  funext i
  exact (algebraMap_smul F c i.g).symm

theorem extension_valuation_smul (V : ValuationSubring F) :
    exists_injective_matrix_extension (d.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c)) V = V.valuation (algebraMap Ω F c) * exists_injective_matrix_extension d V := by
  unfold exists_injective_matrix_extension
  rw [Finset.sup_image, ← sup_product_valuation_mul]
  congr 1
  funext i
  simp [ValuedLinearData.cont_diff_at_smul_fderiv_apply, Algebra.smul_def]

theorem theta_value_smul (V : ValuationSubring F) :
    exists_combined_theta_data (d.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c)) V = V.valuation (algebraMap Ω F c) * exists_combined_theta_data d V := by
  unfold exists_combined_theta_data
  rw [Finset.sup_image, ← sup_product_valuation_mul]
  congr 1
  funext i
  simp [ValuedLinearData.cont_diff_at_smul_fderiv_apply, Algebra.smul_def]

variable {d}

theorem chart_scalar_invariant (b : Valuation Ω ℝ≥0) (hc : c ≠ 0) : exists_ball_differentiable_scaled_chart b (d.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c)) = exists_ball_differentiable_scaled_chart b d := by
  ext v
  simp only [exists_ball_differentiable_scaled_chart, Set.mem_ofPred_eq, Finset.forall_mem_image]
  refine forall₂_congr fun i _ => ?_
  rw [basis_values_smul_eq_image, mem_span_smul_image_iff hc, smul_smul]
  have h : c⁻¹ * (i.cont_diff_at_smul_fderiv_apply c).c = i.c := by simp [ValuedLinearData.cont_diff_at_smul_fderiv_apply, hc]
  rw [h]

theorem bounds_smul {E P : Set (Fin ρ → Ω)} {G : Set (GermExpressionBound F ρ)} {V : ValuationSubring F} {u x σ : F}
    (hc : c ≠ 0) (h : ValuativeRankOneBounds E P G V u x σ) :
    ValuativeRankOneBounds E ((c • ·) '' P) ((algebraMap Ω F c • ·) '' G) V (algebraMap Ω F c * u) x (algebraMap Ω F c * σ) := by
  obtain ⟨p, hp, ⟨c₀, p₀, hp₀, rfl⟩, w, hw⟩ := h
  refine ⟨c₀ • p₀, hp, ⟨c₀ / c, c • p₀, ⟨p₀, hp₀, rfl⟩, ?_⟩, algebraMap Ω F c • w, ?_⟩
  · rw [smul_smul, div_mul_cancel₀ _ hc]
  have key : (fun e => (algebraMap Ω F c * u) • up F e) '' E ∪
      {((algebraMap Ω F c * u) / x) • up F (c₀ • p₀), (algebraMap Ω F c • w, algebraMap Ω F c * σ)} =
      (algebraMap Ω F c • ·) '' ((fun e => u • up F e) '' E ∪ {(u / x) • up F (c₀ • p₀), (w, σ)}) := by
    rw [Set.image_union, Set.image_pair, Set.image_image]
    congr 1
    · congr 1
      funext e
      rw [smul_smul]
    · rw [smul_smul, mul_div_assoc]
      rfl
  rw [key, span_smul_image, span_smul_image, hw]

variable {t : Ω} {E : Ext Ω F ρ r} {n : ℕ} {b : Valuation Ω ℝ≥0}

theorem small_range_sequence_scale (hc : c ≠ 0) (h : SmallRangeSequence E n d) : SmallRangeSequence E n (d.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c)) where
  base := by
    obtain ⟨⟨i, hi, hci⟩, hs⟩ := h.base
    refine ⟨⟨i.cont_diff_at_smul_fderiv_apply c, Finset.mem_image_of_mem _ hi, mul_ne_zero hc hci⟩, ?_⟩
    rw [basis_values_smul_eq_image, eq_top_iff]
    intro v _
    rw [mem_span_smul_image_iff hc, hs]
    trivial
  sec V hV := by
    have h1 := constant_mem_and_eval hV hc
    obtain ⟨h₁, h₂, h₃⟩ := h.sec V hV
    refine ⟨by rw [extension_valuation_smul, h1, one_mul, h₁], by rw [theta_value_smul, h1, one_mul, h₂], ?_⟩
    intro i' hi' j
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    have e : (i.cont_diff_at_smul_fderiv_apply c).g.1 j - (i.cont_diff_at_smul_fderiv_apply c).g.2 * E.transfer_derivation_bounds V j = algebraMap Ω F c * (i.g.1 j - i.g.2 * E.transfer_derivation_bounds V j) := by
      simp only [ValuedLinearData.cont_diff_at_smul_fderiv_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
      simp only [Algebra.smul_def]
      ring
    rw [extension_valuation_smul, h1, one_mul, e, map_mul, h1, one_mul]
    exact h₃ i hi j

theorem approximation_image_smul (hc : c ≠ 0) {V : ValuationSubring F} (h : InvariantPairApproximation t E b d V) : InvariantPairApproximation t E b (d.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c)) V := by
  have hC : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
  obtain ⟨u, x, σ, hu, hx, hσ, hvu, hxV, h_loc_20222, heq⟩ := h
  refine ⟨algebraMap Ω F c * u, x, algebraMap Ω F c * σ, mul_ne_zero hC hu, hx, mul_ne_zero hC hσ,
    by rw [map_mul, hvu, extension_valuation_smul], hxV, ?_, ?_⟩
  · rw [chart_scalar_invariant b hc, basis_values_smul_eq_image, integral_family_smul_eq_image]
    exact bounds_smul hc h_loc_20222
  · rw [map_mul] at heq
    have := congrArg (V.valuation (algebraMap Ω F c) ^ 3 * ·) heq
    simp only [map_mul, mul_pow] at this ⊢
    simpa only [mul_assoc, mul_left_comm] using this

theorem submodule_condition_image_smul (hc : c ≠ 0) {V : ValuationSubring F} (h : adjoint_mem_span_coordinate_derivatives E d V) : adjoint_mem_span_coordinate_derivatives E (d.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c)) V := by
  have hC : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
  intro i' hi'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
  have h_loc_4613 : {ω | ∃ i' ∈ d.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c), ∃ i'' ∈ d.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c), ω = i'.s • det_linear_evaluations_eq_det_mul_det E.a E.X.D i''.φ} =
      (algebraMap Ω F c • ·) '' {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • det_linear_evaluations_eq_det_mul_det E.a E.X.D i''.φ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨ist_101, h1, rfl⟩, _, ⟨ite_101, h2, rfl⟩, rfl⟩
      exact ⟨_, ⟨ist_101, h1, ite_101, h2, rfl⟩, by rw [show (ist_101.cont_diff_at_smul_fderiv_apply c).s = algebraMap Ω F c * ist_101.s from Algebra.smul_def c ist_101.s, mul_smul]; rfl⟩
    · rintro ⟨_, ⟨ist_101, h1, ite_101, h2, rfl⟩, rfl⟩
      exact ⟨_, ⟨ist_101, h1, rfl⟩, _, ⟨ite_101, h2, rfl⟩, by rw [show (ist_101.cont_diff_at_smul_fderiv_apply c).s = algebraMap Ω F c * ist_101.s from Algebra.smul_def c ist_101.s, mul_smul]; rfl⟩
  have hlo_150 : lie_representation_of_adjoint_generation E.κ (i.cont_diff_at_smul_fderiv_apply c).g = algebraMap Ω F c • lie_representation_of_adjoint_generation E.κ i.g := by
    rw [← adjoint_generation_eq, ← adjoint_generation_eq, ← map_smul]
    congr 1
    exact (algebraMap_smul F c i.g).symm
  rw [h_loc_4613, mem_span_smul_image_iff hC, hlo_150, inv_smul_smul₀ hC]
  exact h i hi

theorem valuation_condition_image_smul {μ : Place_1 Ω F → ℝ} (h : place_weight_condition t E b d μ) : place_weight_condition t E b (d.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c)) μ := by
  intro y V hV
  obtain ⟨c₀, hc₀, hl, hle⟩ := h y V hV
  refine ⟨c₀, hc₀, hl, ?_⟩
  rw [extension_valuation_smul, theta_value_smul]
  have := mul_le_mul_right hle (V.valuation (algebraMap Ω F c) ^ 3)
  simp only [mul_pow] at this ⊢
  simpa only [mul_assoc, mul_left_comm] using this

theorem moment_sum_smul_invariant [IsCurveFunctionField Ω F] (hM : intermediate_field_polynomial_condition_52) (hC : place_order_of_nonzero_constant_eq_zero) (X : Frame Ω F) (μ : Place_1 Ω F → ℝ) (m : ℤ)
    {a : Ω} (ha : a ≠ 0) (q : F) : sum_eq_zero_of_moments_eq_zero X μ m (a • q) = sum_eq_zero_of_moments_eq_zero X μ m q := by
  have : hol_100 Ω (a • q) = hol_100 Ω q := by
    unfold hol_100
    congr 1
    funext P
    rw [Algebra.smul_def]
    exact P.valuation_mul_constant hM hC ha q
  rw [sum_eq_zero_of_moments_eq_zero, sum_eq_zero_of_moments_eq_zero, this]

theorem count_scale [IsCurveFunctionField Ω F] (hM : intermediate_field_polynomial_condition_52) (hO : place_order_of_nonzero_constant_eq_zero) (hc : c ≠ 0) {μ : Place_1 Ω F → ℝ}
    {𝒱 : Finset (ValuationSubring F)} {z : ℝ} (h : Count_1 t E n b d μ 𝒱 z) :
    Count_1 t E n b (d.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c)) μ 𝒱 z where
  statement_proved_2 := h.statement_proved_2
  depth := valuation_condition_image_smul h.depth
  top q hq tan_101 wed_100 := by
    have hq' : c⁻¹ • q ≠ 0 := by
      rw [Algebra.smul_def]
      exact mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero hc)) tan_101
    have := h.top (c⁻¹ • q) (Submodule.smul_mem _ _ hq) hq' fun V hV => by
      have e : V.valuation (algebraMap Ω F c⁻¹) * V.valuation (algebraMap Ω F c) = 1 := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]
      rw [Algebra.smul_def, map_mul, wed_100 V hV, theta_value_smul, ← mul_assoc, e, one_mul]
    rwa [moment_sum_smul_invariant hM hO _ _ _ (inv_ne_zero hc)] at this
  twist q hq tan_101 wed_100 := by
    have hq' : c⁻¹ • q ≠ 0 := by
      rw [Algebra.smul_def]
      exact mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero hc)) tan_101
    have := h.twist (c⁻¹ • q) (Submodule.smul_mem _ _ hq) hq' fun V hV => by
      have e : V.valuation (algebraMap Ω F c⁻¹) * V.valuation (algebraMap Ω F c) = 1 := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]
      rw [Algebra.smul_def, map_mul, wed_100 V hV, extension_valuation_smul, ← mul_assoc, e, one_mul]
    rwa [moment_sum_smul_invariant hM hO _ _ _ (inv_ne_zero hc)] at this
  can := h.can

theorem valued_data_image_smul (hc : c ≠ 0) (h : CommonFormallyEtaleHypersurfaceChart L t E n b d) : CommonFormallyEtaleHypersurfaceChart L t E n b (d.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c)) where
  adm := small_range_sequence_scale hc h.adm
  exists_integral_tuple_of_valuation_bound V hV := approximation_image_smul hc (h.exists_integral_tuple_of_valuation_bound V hV)
  log V hV := submodule_condition_image_smul hc (h.log V hV)
  valuation_matrix_eq := by
    rw [chart_scalar_invariant b hc]
    exact h.valuation_matrix_eq

theorem valued_linear_bound_scale (hc : c ≠ 0) {z y : ℝ} (h : valuation_comparison_relation E b d z y) : valuation_comparison_relation E b (d.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c)) z y := by
  unfold valuation_comparison_relation at h ⊢
  rw [chart_scalar_invariant b hc]
  exact h

end RationalUltrascale

open RationalUltrascale in
theorem scheme_valuation_criterion : ultrascale_valuation_submodule_condition := by
  intro k L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ b n d y c hc hG
  obtain ⟨hF, z, μ, 𝒱, hP, hC⟩ := hG
  exact ⟨valued_data_image_smul hc hF, z, μ, 𝒱, valued_linear_bound_scale hc hP, count_scale k.has_100.intermediate_field_polynomial_condition_holds_6 k.has_100.field_algebra_condition hc hC⟩

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
