import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_descent_condition_holds_1

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem exists_distinct_period_parameters (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (x : F)
    (hx : ∀ c : Ω, x ≠ algebraMap Ω F c) (ring_hom_ext_of_surjective_mod : ∀ c, w (algebraMap Ω F c) = b c)
    (h_loc_3002 : PeriodPairCorrespondence b w (Submodule.span Ω ({1, x} : Set F))) :
    ∃ a a' : Ω, a ≠ a' ∧ IntegralValuationPresentation b w (scaled_ball_mean_le_integral x a a') := by
  obtain ⟨r, e, hlo_136, hon⟩ := h_loc_3002
  have h1 : (1 : F) ∈ Submodule.span Ω (Set.range e) := hlo_136 ▸ Submodule.subset_span (by simp)
  have hx' : x ∈ Submodule.span Ω (Set.range e) := hlo_136 ▸ Submodule.subset_span (by simp)
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 h1
  obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hx'
  have hsup : Finset.univ.sup (fun i => b (α i)) = 1 := by
    rw [← hon α, hα, map_one]
  have eva_108 : (Finset.univ : Finset (Fin r)).Nonempty := by
    rcases (Finset.univ : Finset (Fin r)).eq_empty_or_nonempty with h | h
    · rw [h, Finset.sup_empty] at hsup
      exact absurd hsup (by simp)
    · exact h
  obtain ⟨i0, -, mul_vec_mem_kernel⟩ := Finset.exists_mem_eq_sup _ eva_108 fun i => b (α i)
  have hα0 : b (α i0) = 1 := mul_vec_mem_kernel ▸ hsup
  have h_ne_zero_1280 : α i0 ≠ 0 := by
    intro h
    rw [h, map_zero] at hα0
    exact zero_ne_one hα0
  set a := γ i0 / α i0 with ha
  have hsub : ∀ e' : Ω, x - algebraMap Ω F e' = ∑ i, (γ i - e' * α i) • e i := by
    intro e'
    have : ∑ i, (γ i - e' * α i) • e i = ∑ i, γ i • e i - e' • ∑ i, α i • e i := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [sub_smul, mul_smul]
    rw [this, hα, hγ, Algebra.smul_def, mul_one]
  have hei_109 : ∀ e' : Ω, b (a - e') ≤ w (x - algebraMap Ω F e') := by
    intro e'
    rw [hsub, hon]
    have : γ i0 - e' * α i0 = α i0 * (a - e') := by
      rw [ha]
      field_simp
    calc b (a - e') = b (γ i0 - e' * α i0) := by rw [this, map_mul, hα0, one_mul]
      _ ≤ _ := Finset.le_sup (f := fun i => b (γ i - e' * α i)) (Finset.mem_univ i0)
  have hmax : ∀ e' : Ω,
      w (x - algebraMap Ω F e') = max (b (a - e')) (w (x - algebraMap Ω F a)) := by
    intro e'
    apply le_antisymm
    · have : x - algebraMap Ω F e' = (x - algebraMap Ω F a) + algebraMap Ω F (a - e') := by
        rw [map_sub]
        ring
      rw [this]
      refine (Valuation.map_add w _ _).trans ?_
      rw [ring_hom_ext_of_surjective_mod, max_comm]
    · refine max_le (hei_109 e') ?_
      have : x - algebraMap Ω F a = (x - algebraMap Ω F e') - algebraMap Ω F (a - e') := by
        rw [map_sub]
        ring
      rw [this]
      refine (Valuation.map_sub w _ _).trans (max_le le_rfl ?_)
      rw [ring_hom_ext_of_surjective_mod]
      exact hei_109 e'
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ eva_108 fun i => b (γ i - a * α i)
  set d := γ j - a * α j with h_diff_20
  have hd : w (x - algebraMap Ω F a) = b d := by
    rw [hsub, hon, hj]
  have has_matrix_derivative_at_ratio : d ≠ 0 := by
    intro h0
    rw [h0, map_zero, Valuation.zero_iff, sub_eq_zero] at hd
    exact hx a hd
  have noe_100 : b d ≠ 0 := (Valuation.ne_zero_iff b).2 has_matrix_derivative_at_ratio
  refine ⟨a, a + d, ?_, fun c => ⟨ring_hom_ext_of_surjective_mod c, ?_⟩⟩
  · intro h
    apply has_matrix_derivative_at_ratio
    linear_combination -h
  · have hF : algebraMap Ω F d ≠ 0 := (map_ne_zero _).2 has_matrix_derivative_at_ratio
    have : scaled_ball_mean_le_integral x a (a + d) - algebraMap Ω F c =
        (x - algebraMap Ω F (a + d * c)) / algebraMap Ω F d := by
      simp only [scaled_ball_mean_le_integral, add_sub_cancel_left, map_add, map_mul]
      field_simp
      ring
    rw [this, map_div₀, hmax, hd, ring_hom_ext_of_surjective_mod]
    rw [show a - (a + d * c) = -(d * c) by ring, Valuation.map_neg, map_mul]
    rw [show max (b d * b c) (b d) = b d * max (b c) 1 by
      rw [mul_max_of_nonneg _ _ zero_le, mul_one]]
    rw [mul_div_cancel_left₀ _ noe_100, max_comm]

variable {b : Valuation Ω ℝ≥0}

theorem integral_valuation_presentation_diag (k : NormalLevelSubgroup) [IsCurveFunctionField Ω F] (wed_100 : AlgebraicallyClosedValuedExtension L b) (x : F)
    (hx : ∀ c : Ω, x ≠ algebraMap Ω F c) (u : F) :
    ∃ B : Finset Ω, ∀ w, IntegralValuationPresentation b w u → ∃ π ∈ B.offDiag, IntegralValuationPresentation b w (scaled_ball_mean_le_integral x π.1 π.2) := by
  by_cases hu : ∀ c : Ω, u ≠ algebraMap Ω F c
  · have hT := TranscendentalPlaceData.transcendental_of_ne_constants hu
    have hfd := (k.has_100.divisor_degree_1 Ω F u hu).1
    obtain ⟨n, v, -, hl⟩ := k.place_index_condition L Ω F b wed_100 u hT hfd
    have hdisc : ∀ i, ∃ a a' : Ω, a ≠ a' ∧ IntegralValuationPresentation b (v i) (scaled_ball_mean_le_integral x a a') := fun i => by
      have hg : IntegralValuationPresentation b (v i) u := (hl (v i)).2 ⟨i, rfl⟩
      exact exists_distinct_period_parameters b (v i) x hx (fun c => (hg c).1)
        (k.place_submodule_condition L Ω F b wed_100 (v i) u hg _ (Module.Finite.span_of_finite Ω (Set.toFinite _)))
    choose a a' idempotent_1 hg using hdisc
    refine ⟨Finset.univ.biUnion fun i => {a i, a' i}, fun w hw => ?_⟩
    obtain ⟨i, rfl⟩ := (hl w).1 hw
    exact ⟨(a i, a' i), Finset.mem_offDiag.2 ⟨Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp⟩,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp⟩, idempotent_1 i⟩, hg i⟩
  · push Not at hu
    obtain ⟨c, rfl⟩ := hu
    exact ⟨∅, fun w hw => (((k.place_valuation_condition_2 L Ω F b wed_100 w _).2 hw).2.2.1 c rfl).elim⟩

end valuation_descent_condition_holds_1

theorem valuation_descent_condition_holds_1 : valuation_descent_condition_7 := by
  intro k h_loc_15316 L Ω F _ _ _ _ _ _ t ht X b Φ
  have wed_100 : AlgebraicallyClosedValuedExtension L b.1 := k.alg_closed_extension_of_trivial_reduction ht b
  have hx : ∀ c : Ω, X.x ≠ algebraMap Ω F c := fun c h => by
    have := X.hD
    rw [h, Derivation.map_algebraMap] at this
    exact zero_ne_one this
  choose ProductCoordinateModel hBf using fun u => valuation_descent_condition_holds_1.integral_valuation_presentation_diag k wed_100 X.x hx u
  set B : Finset Ω := Φ.biUnion ProductCoordinateModel ∪ X.K.support.image (fun y => y.val X.x) ∪ {0, 1} with h_arg_4920
  have hB : B.offDiag.Nonempty :=
    ⟨(0, 1), Finset.mem_offDiag.2 ⟨by simp [B], by simp [B], zero_ne_one⟩⟩
  have h_loc_19016 : ∀ y : Place_1 Ω F, y.finrank_le_sum_local_contributions 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B := fun y _ hy => by
    simp only [B, Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image.2 ⟨y, Finsupp.mem_support_iff.2 hy, rfl⟩))
  obtain ⟨S, M, hM, h_loc_7376, -⟩ := k.tree L Ω F b.1 wed_100 X B hB h_loc_19016
  have hg : ∀ u ∈ Φ, ∀ w, IntegralValuationPresentation b.1 w u → ∃ i, M.v i = w := fun u hu w hw => by
    obtain ⟨π, hπ, h_loc_12852⟩ := hBf u w hw
    refine (h_loc_7376 w).2 ⟨π, ?_, h_loc_12852⟩
    have hsub : ProductCoordinateModel u ⊆ B := fun a ha => by
      simp only [B, Finset.mem_union]
      exact Or.inl (Or.inl (Finset.mem_biUnion.2 ⟨u, hu, ha⟩))
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hπ
    exact Finset.mem_offDiag.2 ⟨hsub h1, hsub h2, h3⟩
  exact ⟨S, M, hM, fun u hu β => h_loc_15316 L Ω F t ht X b S M hM.pre u (hg u hu) β, hg⟩

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound
