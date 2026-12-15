import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_property_of_ideal_valuation

open w_arith.PolynomialLinearAlgebra_1.Field (regular_at_laurent_place)

theorem constant_mem_and_eval {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (c : F) (hc : c ≠ 0) :
    W.valuation (algebraMap F K c) = 1 := by
  have hu : IsUnit (⟨algebraMap F K c, hW c⟩ : W) := by
    refine ⟨⟨⟨_, hW c⟩, ⟨_, hW c⁻¹⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      change algebraMap F K c * algebraMap F K c⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    · apply Subtype.ext
      change algebraMap F K c⁻¹ * algebraMap F K c = 1
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  exact (W.valuation_eq_one_iff _).mp hu

theorem valuation_eq_one_of_close_to_constant {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s : K) (c : F) (hc : c ≠ 0)
    (h : W.valuation (s - algebraMap F K c) < 1) : W.valuation s = 1 := by
  have h1 := constant_mem_and_eval W hW c hc
  have h2 := Valuation.map_add_eq_of_lt_right (v := W.valuation) (x := s - algebraMap F K c)
    (y := algebraMap F K c) (by rwa [h1])
  rwa [sub_add_cancel, h1] at h2

theorem exists_integral_intertwiner {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s : K) (c : F)
    (h : W.valuation (s - algebraMap F K c) < 1) : s ∈ W := by
  have := add_mem ((W.valuation_le_one_iff _).1 h.le) (hW c)
  rwa [sub_add_cancel] at this

theorem eq_of_valuation_sub_lt_one {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s : K) (c d : F)
    (hc : W.valuation (s - algebraMap F K c) < 1)
    (hd : W.valuation (s - algebraMap F K d) < 1) : c = d := by
  by_contra eva_108
  have h := Valuation.map_sub_lt W.valuation hd hc
  have e : s - algebraMap F K d - (s - algebraMap F K c) = algebraMap F K (c - d) := by
    rw [map_sub]; ring
  rw [e, constant_mem_and_eval W hW _ (sub_ne_zero.mpr eva_108)] at h
  exact lt_irrefl _ h

theorem valuation_estimate_near_unit {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s g : K) (a b : F) (ha : a ≠ 0)
    (hs : W.valuation s = 1) (hsa : W.valuation (s - algebraMap F K a) < 1)
    (qua_113 : W.valuation (s * g - algebraMap F K b) < 1) :
    W.valuation (g - algebraMap F K (b / a)) < 1 := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have ha' : algebraMap F K a ≠ 0 := (map_ne_zero _).mpr ha
  have key : g - algebraMap F K (b / a) = s⁻¹ * ((s * g - algebraMap F K b) -
      algebraMap F K (b / a) * (s - algebraMap F K a)) := by
    rw [map_div₀]; field_simp; ring
  rw [key, map_mul, map_inv₀, hs, inv_one, one_mul]
  refine Valuation.map_sub_lt _ qua_113 ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le ((W.valuation_le_one_iff _).2 (hW _))).trans_lt hsa

end field_property_of_ideal_valuation

theorem field_property_of_ideal_valuation : field_parameter_condition_1 := by
  intro hB h_loc_22387 hV F _ _ C x j hx
  classical
  obtain ⟨h_mem_1663, -, hG, e0, he0⟩ := hB.words' F C
  have h_loc_12620 : sharp_mordell_conjecture F C.field := h_mem_1663.1
  have ht : ∃ t, (j t).order = 1 := hx.1
  have hPL := (hB.absolute_value_extension_laws F C.field C.prime_matrix_condition_of_siegel_geometry j hG ht).1
  obtain ⟨frame_residual, hy0, h_arg_5138⟩ := hB.dedekind_condition_6 F C.field C.prime_matrix_condition_of_siegel_geometry j hG ht
  obtain ⟨n, hn, form_nonneg_of_mem⟩ : ∃ n : ℕ, (j frame_residual).order = -(n : ℤ) ∧ 0 < n :=
    ⟨(-(j frame_residual).order).toNat, by omega, by omega⟩
  obtain ⟨trace_bound_of_entry_bounds, -, hA⟩ := h_loc_22387 F C.field C.prime_matrix_condition_of_siegel_geometry j hG ht frame_residual n hy0 hn form_nonneg_of_mem
  have h_loc_19655 := (hB.valuation_submodule_condition_4 F C.field h_loc_12620 frame_residual trace_bound_of_entry_bounds).1.1
  have h_loc_24236 := hB.dedekind_condition_7 C.field (exists_seq_lift_with_algebraic_extension F frame_residual).toSubring h_loc_19655.is_dedekind_domain h_loc_19655.fraction
  have cancel_mapped_family : Function.Injective j := j.toRingHom.injective
  have mem : ∀ f, Field.regular_at_laurent_place j f → j f ∈ regular_away_from_pole_algebra j :=
    fun f hf => Algebra.subset_adjoin ⟨f, hf, rfl⟩
  have off : ∀ f (a : regular_away_from_pole_algebra j), j f = a.1 → Field.regular_at_laurent_place j f := by
    intro f a h
    obtain ⟨f', hf', h'⟩ := (hPL a.1).1 a.2
    rwa [cancel_mapped_family (h'.trans h.symm)] at hf'
  have hPx : ∀ f, f ∈ (e0 x).1 ↔ 0 ≤ (j f).order := by
    intro f
    rw [hx.2 f, ← he0 x]
    rfl
  have h_loc_3570 : frame_residual ∉ (e0 x).1 := by rw [hPx]; exact not_le.mpr h_arg_5138
  have h_ne_7 : ∀ W ∈ exists_finsupp_finite_place_exponents F C.field, W ≠ ⊤ := by
    rintro W ⟨-, polynomial_compatibility_6⟩ rfl
    obtain ⟨c, hc⟩ := polynomial_compatibility_6 frame_residual (ValuationSubring.mem_top _)
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hc
    rcases hc with hc | hc
    · rw [sub_eq_zero] at hc
      rw [hc] at h_loc_3570
      exact h_loc_3570 ((e0 x).2.1 c)
    · exact hc (ValuationSubring.mem_top _)
  have key : ∀ W : ValuationSubring C.field, (∀ f, Field.regular_at_laurent_place j f → f ∈ W) →
      ∀ g ∈ W, ∃ s, Field.regular_at_laurent_place j s ∧ W.valuation s = 1 ∧ Field.regular_at_laurent_place j (s * g) := by
    intro W hW g hg
    obtain ⟨s, hs, hs1, hsg⟩ :=
      (h_loc_24236.2.2 W (fun f hf => hW f ((hA f).1 hf))).1 g hg
    exact ⟨s, (hA s).1 hs, hs1, (hA _).1 hsg⟩
  have com_102 : ∀ (y : C.FieldValuedPoint) (χ : regular_away_from_pole_algebra j →ₐ[F] F), BoundedPowerSeriesSum j y χ ↔
      ∀ f (hf : Field.regular_at_laurent_place j f),
        (e0 y).1.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1 := by
    intro y χ
    have wed_100 := (hV F C y.exists_balanced_affine_rescaling (e0 y).1 (he0 y)).1
    constructor
    · intro h f hf
      exact (wed_100 _).1 (h f ⟨j f, mem f hf⟩ rfl)
    · intro h f a period_pairing_add_left_1
      have hf := off f a period_pairing_add_left_1
      obtain rfl : a = ⟨j f, mem f hf⟩ := Subtype.ext period_pairing_add_left_1.symm
      exact (wed_100 _).2 (h f hf)
  have dedekind_valuation_condition_1 : ∀ (y : C.FieldValuedPoint) (χ χ' : regular_away_from_pole_algebra j →ₐ[F] F),
      BoundedPowerSeriesSum j y χ → BoundedPowerSeriesSum j y χ' → χ = χ' := by
    intro y χ χ' h h'
    rw [com_102] at h h'
    refine AlgHom.ext fun a => ?_
    obtain ⟨f, hf, period_pairing_add_left_1⟩ := (hPL a.1).1 a.2
    obtain rfl : a = ⟨j f, mem f hf⟩ := Subtype.ext period_pairing_add_left_1.symm
    exact field_property_of_ideal_valuation.eq_of_valuation_sub_lt_one _ (e0 y).2.1 f _ _ (h f hf) (h' f hf)
  have valuation_subring_le_of_center_le : ∀ (W W' : ValuationSubring C.field) (χ : regular_away_from_pole_algebra j →ₐ[F] F),
      (∀ c : F, algebraMap F _ c ∈ W) → (∀ c : F, algebraMap F _ c ∈ W') →
      (∀ f (hf : Field.regular_at_laurent_place j f), W.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1) →
      (∀ f (hf : Field.regular_at_laurent_place j f), W'.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1) →
      W ≤ W' := by
    intro W W' χ hW hW' h h' g hg
    obtain ⟨s, hs, hs1, hsg⟩ :=
      key W (fun f hf => field_property_of_ideal_valuation.exists_integral_intertwiner W hW f _ (h f hf)) g hg
    have ha : χ ⟨j s, mem s hs⟩ ≠ 0 := by
      intro h0
      have := h s hs
      rw [h0, map_zero, sub_zero, hs1] at this
      exact lt_irrefl _ this
    have h_ne_zero_630 := field_property_of_ideal_valuation.valuation_eq_one_of_close_to_constant W' hW' s _ ha (h' s hs)
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs1
    have h_mem_948 : s * g ∈ W' := field_property_of_ideal_valuation.exists_integral_intertwiner W' hW' _ _ (h' _ hsg)
    rw [← W'.valuation_le_one_iff] at h_mem_948 ⊢
    have e : g = s * g * s⁻¹ := by
      rw [mul_comm s g, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
    rw [e, map_mul, map_inv₀, h_ne_zero_630, inv_one, mul_one]
    exact h_mem_948
  let ψ : exists_seq_lift_with_algebraic_extension F frame_residual →ₐ[F] regular_away_from_pole_algebra j :=
    (j.comp (exists_seq_lift_with_algebraic_extension F frame_residual).val).codRestrict (regular_away_from_pole_algebra j)
      (fun a => mem a.1 ((hA a.1).1 a.2))
  have h_loc_554 : Function.Bijective ψ := by
    refine ⟨fun a b h => Subtype.ext (cancel_mapped_family (a₁ := a.1) (a₂ := b.1) (congrArg Subtype.val h)),
      fun a => ?_⟩
    obtain ⟨f, hf, period_pairing_add_left_1⟩ := (hPL a.1).1 a.2
    exact ⟨⟨f, (hA f).2 hf⟩, Subtype.ext period_pairing_add_left_1⟩
  let h_loc_7446 := AlgEquiv.ofBijective ψ h_loc_554
  have decode_assignment : ∀ y : C.FieldValuedPoint, y ≠ x → ∃ χ, BoundedPowerSeriesSum j y χ := by
    intro y hyx
    have h_loc_22970 : ∀ c : F, algebraMap F _ c ∈ (e0 y).1 := (e0 y).2.1
    have h_loc_15565 := (e0 y).2.2
    have eva_108 : (e0 y).1 ≠ (e0 x).1 := fun h => hyx (e0.injective (Subtype.ext h))
    have co_mul_vec_eq_map_of_real_mul_vec := ((hB.marked_subalgebras F C.field h_loc_12620).2.2.2 (e0 y).1 h_loc_22970).1 (h_ne_7 _ (e0 y).2)
    have hnle : ¬ (e0 y).1 ≤ (e0 x).1 :=
      fun h => h_ne_7 _ (e0 x).2 (co_mul_vec_eq_map_of_real_mul_vec.2.2 _ (lt_of_le_of_ne h eva_108))
    obtain ⟨z, h_mem_2367, hzx⟩ := SetLike.not_le_iff_exists.mp hnle
    have hz : (j z).order < 0 := by rw [hPx] at hzx; exact not_le.mp hzx
    have hsub : ∀ f, Field.regular_at_laurent_place j f → f ∈ (e0 y).1 := fun f hf => hf _ h_loc_22970 ⟨z, h_mem_2367, hz⟩
    let W := (e0 y).1
    let ι : F →+* W := (algebraMap F C.field).codRestrict W h_loc_22970
    let r := IsLocalRing.residue W
    have hbij : Function.Bijective (r.comp ι) := by
      refine ⟨(r.comp ι).injective, fun q => ?_⟩
      obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective q
      obtain ⟨c, hc⟩ := h_loc_15565 w.1 w.2
      refine ⟨c, Ideal.Quotient.eq.2 ?_⟩
      rw [W.valuation_lt_one_iff]
      change W.valuation (algebraMap F _ c - w.1) < 1
      rw [Valuation.map_sub_swap]
      exact hc
    let σ := RingEquiv.ofBijective (r.comp ι) hbij
    let ρ : W →+* F := σ.symm.toRingHom.comp r
    have hρ : ∀ w : W, W.valuation (w.1 - algebraMap F _ (ρ w)) < 1 := by
      intro w
      have h1 : r (ι (ρ w)) = r w := σ.apply_symm_apply (r w)
      have h2 := (W.valuation_lt_one_iff _).1 (Ideal.Quotient.eq.1 h1)
      rw [Valuation.map_sub_swap]
      exact h2
    let inc : exists_seq_lift_with_algebraic_extension F frame_residual →+* W :=
      ((exists_seq_lift_with_algebraic_extension F frame_residual).val : exists_seq_lift_with_algebraic_extension F frame_residual →+* C.field).codRestrict W
        (fun a => hsub a.1 ((hA a.1).1 a.2))
    let h_loc_9821 : regular_away_from_pole_algebra j →+* F := ρ.comp (inc.comp h_loc_7446.symm.toAlgHom.toRingHom)
    let χ : regular_away_from_pole_algebra j →ₐ[F] F :=
      { h_loc_9821 with
        commutes' := fun c => by
          change ρ (inc (h_loc_7446.symm (algebraMap F _ c))) = c
          rw [AlgEquiv.commutes]
          exact σ.symm_apply_apply c }
    refine ⟨χ, (com_102 y χ).2 fun f hf => ?_⟩
    have e : h_loc_7446.symm ⟨j f, mem f hf⟩ = ⟨f, (hA f).2 hf⟩ := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    change W.valuation (f - algebraMap F _ (ρ (inc (h_loc_7446.symm ⟨j f, mem f hf⟩)))) < 1
    rw [e]
    exact hρ ⟨f, hsub f hf⟩
  have E2 : ∀ χ : regular_away_from_pole_algebra j →ₐ[F] F, ∃ y : C.FieldValuedPoint, y ≠ x ∧ BoundedPowerSeriesSum j y χ := by
    intro χ
    let section_dist_bounds : exists_seq_lift_with_algebraic_extension F frame_residual →ₐ[F] F := χ.comp ψ
    obtain ⟨B, hAB, h_loc_2541⟩ := Ideal.image_subset_nonunits_valuationSubring
      (A := (exists_seq_lift_with_algebraic_extension F frame_residual).toSubring) (RingHom.ker (section_dist_bounds : exists_seq_lift_with_algebraic_extension F frame_residual →+* F))
      (RingHom.ker_ne_top _)
    have h_loc_490 : ∀ c : F, algebraMap F _ c ∈ B :=
      fun c => hAB ((exists_seq_lift_with_algebraic_extension F frame_residual).algebraMap_mem c)
    have h_loc_19040 : ∀ f (hf : Field.regular_at_laurent_place j f),
        B.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1 := by
      intro f hf
      rw [← ValuationSubring.mem_nonunits_iff]
      refine h_loc_2541 ⟨(⟨f, (hA f).2 hf⟩ - algebraMap F (exists_seq_lift_with_algebraic_extension F frame_residual) (χ ⟨j f, mem f hf⟩) :
        exists_seq_lift_with_algebraic_extension F frame_residual), ?_, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub]
      change section_dist_bounds ⟨f, _⟩ - section_dist_bounds (algebraMap F _ _) = 0
      rw [AlgHom.commutes, sub_eq_zero]
      rfl
    have h_exists_149 : ∀ g ∈ B, ∃ c : F, B.valuation (g - algebraMap F _ c) < 1 := by
      intro g hg
      obtain ⟨s, hs, hs1, hsg⟩ :=
        key B (fun f hf => field_property_of_ideal_valuation.exists_integral_intertwiner B h_loc_490 f _ (h_loc_19040 f hf)) g hg
      have ha : χ ⟨j s, mem s hs⟩ ≠ 0 := by
        intro h0
        have := h_loc_19040 s hs
        rw [h0, map_zero, sub_zero, hs1] at this
        exact lt_irrefl _ this
      exact ⟨_, field_property_of_ideal_valuation.valuation_estimate_near_unit B h_loc_490 s g _ _ ha hs1 (h_loc_19040 s hs) (h_loc_19040 _ hsg)⟩
    let y := e0.symm ⟨B, h_loc_490, h_exists_149⟩
    have hy : (e0 y).1 = B := by simp [y]
    refine ⟨y, fun h => ?_, (com_102 y χ).2 (by rw [hy]; exact h_loc_19040)⟩
    have : frame_residual ∈ (e0 x).1 := by
      rw [← h, hy]; exact hAB ((hA frame_residual).2 hy0)
    exact h_loc_3570 this
  have matrix_inv_and_det_derivative_formulas : ∀ (y y' : C.FieldValuedPoint) (χ : regular_away_from_pole_algebra j →ₐ[F] F),
      BoundedPowerSeriesSum j y χ → BoundedPowerSeriesSum j y' χ → y = y' := by
    intro y y' χ h h'
    rw [com_102] at h h'
    exact e0.injective (Subtype.ext (le_antisymm (valuation_subring_le_of_center_le _ _ χ (e0 y).2.1 (e0 y').2.1 h h')
      (valuation_subring_le_of_center_le _ _ χ (e0 y').2.1 (e0 y).2.1 h' h)))
  choose fwd h_mem_847 using fun y : {y : C.FieldValuedPoint // y ≠ x} => decode_assignment y.1 y.2
  refine ⟨Equiv.ofBijective fwd ⟨fun a b hab => Subtype.ext
    (matrix_inv_and_det_derivative_formulas _ _ _ (h_mem_847 a) (by rw [hab]; exact h_mem_847 b)), fun χ => ?_⟩,
    fun y χ => ⟨fun h => dedekind_valuation_condition_1 _ _ _ h (h_mem_847 y), fun h => by rw [h]; exact h_mem_847 y⟩⟩
  obtain ⟨y, hyx, hy⟩ := E2 χ
  exact ⟨⟨y, hyx⟩, dedekind_valuation_condition_1 _ _ _ (h_mem_847 _) hy⟩

end w_arith.SmoothCurve_1
