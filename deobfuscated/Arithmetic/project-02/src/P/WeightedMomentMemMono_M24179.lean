import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2
open scoped NNReal Classical Matrix

namespace MonotoneSubadditiveFunctional

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

theorem valuation_le_of_mem_span (V : ValuationSubring F) (φ : GermExpressionBound F ρ →ₗ[F] F) {S : Set (GermExpressionBound F ρ)} {M : V.ValueGroup}
    (h : ∀ s ∈ S, V.valuation (φ s) ≤ M) {w : GermExpressionBound F ρ} (hw : w ∈ Submodule.span V S) : V.valuation (φ w) ≤ M := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (V.valuation.map_add _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    have e : c • x = (c : F) • x := rfl
    rw [e, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one c)).trans hx

theorem adjoint_image_mem_of_mem_span (V : ValuationSubring F) (κ : Fin ρ → Ω) {S : Set (GermExpressionBound F ρ)} {T : Submodule V (F × F)}
    (h : ∀ s ∈ S, lie_representation_of_adjoint_generation κ s ∈ T) {w : GermExpressionBound F ρ} (hw : w ∈ Submodule.span V S) : lie_representation_of_adjoint_generation κ w ∈ T := by
  rw [← adjoint_generation_eq]
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact T.add_mem hx hy
  | smul c x _ hx =>
    have e : c • x = (c : F) • x := rfl
    rw [e, map_smul]
    exact T.smul_mem c hx

def bivariate_affine_subst (c : F) (j : Fin ρ) : GermExpressionBound F ρ →ₗ[F] F where
  toFun g := g.1 j - g.2 * c
  map_add' g g' := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  map_smul' a g := by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [Field Ω] [Field F] [Algebra Ω F] in
theorem exists_representative_of_mem_germ_image {d : Finset (ValuedLinearData Ω F ρ)} {s : GermExpressionBound F ρ} (h : s ∈ (integral_and_residue_independent d : Set (GermExpressionBound F ρ))) : ∃ i ∈ d, i.g = s := by
  simpa [integral_and_residue_independent] using h

omit [Field Ω] [Field F] [Algebra Ω F] in
theorem integral_residue_family_mono {d d' : Finset (ValuedLinearData Ω F ρ)} (hs : d ⊆ d') : (integral_and_residue_independent d : Set (GermExpressionBound F ρ)) ⊆ integral_and_residue_independent d' :=
  Finset.coe_subset.2 (Finset.image_subset_image hs)

omit [Field Ω] [Field F] [Algebra Ω F] in
theorem basis_values_mono {d d' : Finset (ValuedLinearData Ω F ρ)} (hs : d ⊆ d') : (eval_sum_smul_basis d : Set (Fin ρ → Ω)) ⊆ eval_sum_smul_basis d' :=
  Finset.coe_subset.2 (Finset.image_subset_image hs)

variable {b : Valuation Ω ℝ≥0} {d d' : Finset (ValuedLinearData Ω F ρ)} (hs : d ⊆ d') (hd : ∀ i ∈ d', i ∈ d ∨ BoundedArithmeticTheta b d i)
include hs hd

theorem trace_extension_congr {V : ValuationSubring F} (hH : PolynomialTraceRealization b V) : exists_injective_matrix_extension d' V = exists_injective_matrix_extension d V := by
  unfold exists_injective_matrix_extension
  exact le_antisymm (Finset.sup_le fun i hi => (hd i hi).elim
    (fun h => Finset.le_sup (f := fun i : ValuedLinearData Ω F ρ => V.valuation i.s) h) fun h => (h.1 V hH).2)
    (Finset.sup_mono hs)

theorem normalized_frame_valuation_bound {V : ValuationSubring F} (hH : PolynomialTraceRealization b V) : exists_combined_theta_data d' V = exists_combined_theta_data d V := by
  unfold exists_combined_theta_data
  refine le_antisymm (Finset.sup_le fun i hi => (hd i hi).elim
    (fun h => Finset.le_sup (f := fun i : ValuedLinearData Ω F ρ => V.valuation i.g.2) h) fun h => ?_) (Finset.sup_mono hs)
  have := valuation_le_of_mem_span V (LinearMap.snd F (Fin ρ → F) F) (M := d.sup fun i => V.valuation i.g.2)
    (S := integral_and_residue_independent d) (fun s hs' => by
      obtain ⟨i', hi', rfl⟩ := exists_representative_of_mem_germ_image hs'
      exact Finset.le_sup (f := fun i : ValuedLinearData Ω F ρ => V.valuation i.g.2) hi') (h.1 V hH).1
  simpa using this

theorem germ_span_eq_of_trace {V : ValuationSubring F} (hH : PolynomialTraceRealization b V) :
    Submodule.span V (integral_and_residue_independent d' : Set (GermExpressionBound F ρ)) = Submodule.span V (integral_and_residue_independent d : Set (GermExpressionBound F ρ)) := by
  refine le_antisymm (Submodule.span_le.2 fun s hs' => ?_) (Submodule.span_mono (integral_residue_family_mono hs))
  obtain ⟨i, hi, rfl⟩ := exists_representative_of_mem_germ_image hs'
  rcases hd i hi with h | h
  · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h))
  · exact (h.1 V hH).1

theorem evaluation_span_eq_integer_span : Submodule.span b.integer (eval_sum_smul_basis d' : Set (Fin ρ → Ω)) = Submodule.span b.integer (eval_sum_smul_basis d) := by
  refine le_antisymm (Submodule.span_le.2 fun e he => ?_) (Submodule.span_mono (basis_values_mono hs))
  obtain ⟨i, hi, rfl⟩ : ∃ i ∈ d', i.e = e := by simpa [eval_sum_smul_basis] using he
  rcases hd i hi with h | h
  · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h))
  · exact h.2.1

omit hs hd [Field F] [Algebra Ω F] in
theorem inverse_power_smul_mem {U : Submodule b.integer (Fin ρ → Ω)} {v : Fin ρ → Ω} (h : ∀ i ∈ d, i.c • v ∈ U) {c : Ω}
    (hc : b c ≤ d.sup fun i => b i.c) : c • v ∈ U := by
  rcases d.eq_empty_or_nonempty with rfl | eva_108
  · have : c = 0 := by simpa using hc
    simp [this]
  obtain ⟨i, hi, e⟩ := d.exists_mem_eq_sup eva_108 fun i => b i.c
  rw [e] at hc
  by_cases h0 : i.c = 0
  · have : c = 0 := by simpa [h0] using hc
    simp [this]
  have hmem : c / i.c ∈ b.integer := by
    rw [Valuation.mem_integer_iff, map_div₀]
    exact div_le_one_of_le₀ hc (by simp)
  have key := U.smul_mem (⟨c / i.c, hmem⟩ : b.integer) (h i hi)
  have e2 : (⟨c / i.c, hmem⟩ : b.integer) • (i.c • v) = c • v := by
    change (c / i.c) • (i.c • v) = c • v
    rw [smul_smul, div_mul_cancel₀ _ h0]
  rwa [e2] at key

theorem chart_eq_image_of_valuation_comp : exists_ball_differentiable_scaled_chart b d' = exists_ball_differentiable_scaled_chart b d := by
  ext v
  simp only [exists_ball_differentiable_scaled_chart, Set.mem_ofPred_eq, evaluation_span_eq_integer_span hs hd]
  refine ⟨fun h i hi => h i (hs hi), fun h i hi => ?_⟩
  rcases hd i hi with hi' | hD
  · exact h i hi'
  · exact inverse_power_smul_mem h hD.2.2

variable (E : Ext Ω F ρ r) (n : ℕ)

theorem small_range_sequence_mono (h : SmallRangeSequence E n d) : SmallRangeSequence E n d' := by
  refine ⟨⟨?_, ?_⟩, fun V hV => ?_⟩
  · obtain ⟨i, hi, hc⟩ := h.base.1
    exact ⟨i, hs hi, hc⟩
  · exact top_unique (h.base.2 ▸ Submodule.span_mono (basis_values_mono hs))
  · have hH : PolynomialTraceRealization b V := fun a _ => hV a
    obtain ⟨h1, h2, h3⟩ := h.sec V hV
    rw [trace_extension_congr hs hd hH, normalized_frame_valuation_bound hs hd hH]
    refine ⟨h1, h2, fun i hi j => ?_⟩
    rcases hd i hi with hi' | hD
    · exact h3 i hi' j
    · have := valuation_le_of_mem_span V (bivariate_affine_subst (E.transfer_derivation_bounds V j) j) (S := integral_and_residue_independent d) (fun s hs' => by
        obtain ⟨i', hi', rfl⟩ := exists_representative_of_mem_germ_image hs'
        exact h3 i' hi' j) (hD.1 V hH).1
      exact this

theorem weighted_moment_mem_mono (t : Ω) {V : ValuationSubring F} (hH : PolynomialTraceRealization b V) (h : InvariantPairApproximation t E b d V) : InvariantPairApproximation t E b d' V := by
  obtain ⟨u, x, σ, hu, hx, hσ, wed_100, hxV, ⟨p, hp, ⟨c, p₀, hp₀, hpc⟩, w, hw⟩, he⟩ := h
  refine ⟨u, x, σ, hu, hx, hσ, by rw [trace_extension_congr hs hd hH]; exact wed_100, hxV,
    ⟨p, by rw [chart_eq_image_of_valuation_comp hs hd]; exact hp, ⟨c, p₀, basis_values_mono hs hp₀, hpc⟩, w, ?_⟩, he⟩
  rw [germ_span_eq_of_trace hs hd hH, chart_eq_image_of_valuation_comp hs hd]
  exact hw

theorem valuation_submodule_degree_mono {V : ValuationSubring F} (hH : PolynomialTraceRealization b V) (h : adjoint_mem_span_coordinate_derivatives E d V) : adjoint_mem_span_coordinate_derivatives E d' V := by
  intro i hi
  have hsub : Submodule.span V {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • det_linear_evaluations_eq_det_mul_det E.a E.X.D i''.φ} ≤
      Submodule.span V {ω | ∃ i' ∈ d', ∃ i'' ∈ d', ω = i'.s • det_linear_evaluations_eq_det_mul_det E.a E.X.D i''.φ} :=
    Submodule.span_mono fun ω hω => by
      obtain ⟨i', hi', i'', hi'', e⟩ := hω
      exact ⟨i', hs hi', i'', hs hi'', e⟩
  rcases hd i hi with hi' | hD
  · exact hsub (h i hi')
  · refine hsub (adjoint_image_mem_of_mem_span V E.κ (S := integral_and_residue_independent d) (fun s hs' => ?_) (hD.1 V hH).1)
    obtain ⟨i', hi', rfl⟩ := exists_representative_of_mem_germ_image hs'
    exact h i' hi'

theorem singular_etale_chart_mono_1 (t : Ω) (h : CommonFormallyEtaleHypersurfaceChart L t E n b d) : CommonFormallyEtaleHypersurfaceChart L t E n b d' where
  adm := small_range_sequence_mono hs hd E n h.adm
  exists_integral_tuple_of_valuation_bound V hV := weighted_moment_mem_mono hs hd E t hV (h.exists_integral_tuple_of_valuation_bound V hV)
  log V hV := valuation_submodule_degree_mono hs hd E hV (h.log V hV)
  valuation_matrix_eq := by rw [chart_eq_image_of_valuation_comp hs hd]; exact h.valuation_matrix_eq

theorem valued_linear_bound_mono {z y : ℝ} (h : valuation_comparison_relation E b d z y) : valuation_comparison_relation E b d' z y := by
  unfold valuation_comparison_relation at h ⊢
  rw [chart_eq_image_of_valuation_comp hs hd]
  exact h

omit hs hd in
theorem polynomial_trace_realization_of_integral_eval [IsCurveFunctionField Ω F] (hC : Bou_101) (y : Place_1 Ω F) {V : ValuationSubring F}
    (hV : ∀ f, f ∈ V ↔ y.finrank_le_sum_local_contributions 0 f ∧ b (y.val f) ≤ 1) : PolynomialTraceRealization b V := by
  intro a ha
  rw [hV, y.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]
  exact ⟨y.constant_regular_at_place hC.field_algebra_condition a, ha⟩

theorem valuation_bound_degree_mono [IsCurveFunctionField Ω F] (hC : Bou_101) (t : Ω) {μ : Place_1 Ω F → ℝ} (h : place_weight_condition t E b d μ) :
    place_weight_condition t E b d' μ := fun y V hV => by
  have hH := polynomial_trace_realization_of_integral_eval hC y hV
  rw [trace_extension_congr hs hd hH, normalized_frame_valuation_bound hs hd hH]
  exact h y V hV

theorem count_mono_of_bounded_extension [IsCurveFunctionField Ω F] (hC : Bou_101) (t : Ω) {μ : Place_1 Ω F → ℝ} {𝒱 : Finset (ValuationSubring F)}
    {z : ℝ} (h : Count_1 t E n b d μ 𝒱 z) : Count_1 t E n b d' μ 𝒱 z where
  statement_proved_2 := h.statement_proved_2
  depth := valuation_bound_degree_mono hs hd E hC t h.depth
  top q hq h0 hV := h.top q hq h0 fun V hV' => (hV V hV').trans (normalized_frame_valuation_bound hs hd (h.statement_proved_2 V hV'))
  twist q hq h0 hV := h.twist q hq h0 fun V hV' => (hV V hV').trans (trace_extension_congr hs hd (h.statement_proved_2 V hV'))
  can := h.can

end MonotoneSubadditiveFunctional

theorem polynomial_degree_bound_of_valuation_laws : valuation_extension_condition_3 := by
  intro k L Ω F _ _ _ _ _ _ t ht hg ρ r E η ξ hE b n d d' y hG hs hd
  obtain ⟨hF, z, μ, 𝒱, hP, hC⟩ := hG
  exact ⟨MonotoneSubadditiveFunctional.singular_etale_chart_mono_1 hs hd E n t hF, z, μ, 𝒱, MonotoneSubadditiveFunctional.valued_linear_bound_mono hs hd E hP,
    MonotoneSubadditiveFunctional.count_mono_of_bounded_extension hs hd E n k.has_100 t hC⟩

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
