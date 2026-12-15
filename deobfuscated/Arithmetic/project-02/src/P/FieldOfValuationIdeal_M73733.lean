import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_of_valuation_ideal

theorem order_and_leading_coeff_map {F : Type} [Field F] {μ : Fˣ} {Φ : LaurentSeries F ≃ₐ[F] LaurentSeries F}
    (hΦ : Genus_1.has_unit_multiplier μ Φ) (y : LaurentSeries F) :
    (Φ y).order = y.order ∧ (Φ y).leadingCoeff = (μ : F) ^ y.order * y.leadingCoeff := by
  by_cases hy : y = 0
  · subst hy
    simp
  have h := hΦ y.order y (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)
  have hc : y.coeff y.order ≠ 0 := by
    rw [← HahnSeries.leadingCoeff_eq]
    exact fun h0 => hy (HahnSeries.leadingCoeff_eq_zero.1 h0)
  have h_cont_19 : (Φ y).coeff y.order ≠ 0 := by
    rw [h.2]
    exact mul_ne_zero (Units.ne_zero _) hc
  have eva_108 : Φ y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero h_cont_19
  have h_loc_11950 : (Φ y).order = y.order := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h_cont_19) ?_
    by_contra hlt
    have h0 := h.1 _ (not_le.1 hlt)
    rw [← HahnSeries.leadingCoeff_eq] at h0
    exact eva_108 (HahnSeries.leadingCoeff_eq_zero.1 h0)
  refine ⟨h_loc_11950, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, h_loc_11950, h.2, HahnSeries.leadingCoeff_eq, Units.val_zpow_eq_zpow_val]

end field_of_valuation_ideal

theorem field_of_valuation_ideal : field_algebraic_condition := by
  intro hB hA hK hF F K _ _ _ _ g w O j hO hG ht T I hI hW
  obtain ⟨V, φ, hfoc, J, blo_104, hfin, h_loc_23147⟩ := hW
  have h_le_267 : local_height_condition_on_valuation_subring g w.1 φ := hfoc.1
  obtain ⟨μ, Φ, hΦ, h_arg_11466, hex⟩ := hA F K g w O j hO hG ht V φ h_le_267
  have h_loc_13863 := (hF F K g w O j hO hG ht V φ hfoc).1
  have eval2_smul_of_is_homogeneous := (hK F K g w O j hO hG ht V φ h_le_267 φ.1 (by simp)).1
  have hPL := (hB.absolute_value_extension_laws F K g j hG ht).1
  have hoff : ∀ f, w_arith.PolynomialLinearAlgebra_1.Field.regular_at_laurent_place j f → j f ∈ regular_away_from_pole_algebra j :=
    fun f hf => Algebra.subset_adjoin ⟨f, hf, rfl⟩
  let e0 : exists_seq_lift_with_algebraic_extension O φ.1 →ₐ[O] regular_away_from_pole_algebra j :=
    { toFun := fun c => ⟨j c.1, hoff _ ((h_loc_13863 c.1).1 c.2).1⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp
      commutes' := fun r => Subtype.ext (j.commutes (r : F)) }
  have he0 : ∀ c, ((e0 c : regular_away_from_pole_algebra j) : LaurentSeries F) = j c.1 := fun c => rfl
  have hinj : Function.Injective e0 := fun a b h =>
    Subtype.ext ((j : K →+* LaurentSeries F).injective (show j a.1 = j b.1 by rw [← he0, ← he0, h]))
  let e := AlgEquiv.ofInjective e0 hinj
  have he : ∀ c, ((e c : regular_away_from_pole_algebra j) : LaurentSeries F) = j c.1 := fun c => rfl
  let ι : regular_away_from_pole_algebra j →ₐ[F] LaurentSeries F :=
    (Φ : LaurentSeries F →ₐ[F] LaurentSeries F).comp (regular_away_from_pole_algebra j).val
  have hι : ∀ a, ι a = Φ a.1 := fun a => rfl
  have h_mem_624 : ∀ a : regular_away_from_pole_algebra j, a ∈ e0.range ↔ ∀ m, w.1 ((ι a).coeff m) ≤ 1 := by
    intro a
    obtain ⟨f, hf, period_pairing_add_left_1⟩ := (hPL a.1).1 a.2
    rw [AlgHom.mem_range, hι, ← period_pairing_add_left_1]
    constructor
    · rintro ⟨c, hc⟩
      have hcf : c.1 = f :=
        (j : K →+* LaurentSeries F).injective (show j c.1 = j f by rw [← he0, hc, period_pairing_add_left_1])
      exact (h_arg_11466 f hf).1 (hcf ▸ ((h_loc_13863 c.1).1 c.2).2)
    · intro hb
      exact ⟨⟨f, (h_loc_13863 f).2 ⟨hf, (h_arg_11466 f hf).2 hb⟩⟩, Subtype.ext period_pairing_add_left_1⟩

  have hIJ : I.comap e0.range.val = J.map (e : exists_seq_lift_with_algebraic_extension O φ.1 →+* e0.range) := by
    have key : ∀ c, e c ∈ I.comap e0.range.val ↔ c ∈ J := fun c => by
      rw [Ideal.mem_comap, blo_104]
      exact hI c.1 _ (he c).symm
    refine le_antisymm (fun b hb => ?_) (Ideal.map_le_iff_le_comap.2 fun c hc => (key c).2 hc)
    have hb' : e (e.symm b) ∈ I.comap e0.range.val := by rwa [e.apply_symm_apply]
    have := Ideal.mem_map_of_mem (e : exists_seq_lift_with_algebraic_extension O φ.1 →+* e0.range) ((key _).1 hb')
    simpa using this
  let q := Ideal.quotientEquivAlg J (I.comap e0.range.val) e hIJ
  have hlo_136 : Submodule.span F (e0.range : Set (regular_away_from_pole_algebra j)) = ⊤ := by
    refine eq_top_iff.2 fun a _ => ?_
    obtain ⟨f, hf, period_pairing_add_left_1⟩ := (hPL a.1).1 a.2
    by_cases eq_zero_of_rat_mul_integral : f = 0
    · have : a = 0 := Subtype.ext (by rw [← period_pairing_add_left_1, eq_zero_of_rat_mul_integral, map_zero]; rfl)
      rw [this]
      exact Submodule.zero_mem _
    obtain ⟨κ, L, _, _, _, ρ, hV, h_loc_462, hcon, hgen, hnr, hfr⟩ := h_le_267
    let D : w_arith.PolynomialLinearAlgebra_1.Field.ResidueFieldSpecialization F K g :=
      { w := w, O := O.toSubring, V := V, κ := κ, L := L, ρ := ρ, φ := φ,
        mem := fun a => ⟨hO a, hV a⟩, exists_theta_mem_mul_with_smul_identity := h_loc_462, constants := hcon, prime_matrix_condition_of_siegel_geometry := ⟨hG, hgen⟩,
        regular := ⟨hnr, hfr⟩ }
    obtain ⟨c, hc⟩ := (hB.regular F K g D).2.2.1 f
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, Valuation.zero_iff] at hc
      exact eq_zero_of_rat_mul_integral hc
    have hf' : w_arith.PolynomialLinearAlgebra_1.Field.regular_at_laurent_place j (algebraMap F K c⁻¹ * f) := fun P hP hy =>
      mul_mem (hP _) (hf P hP hy)
    have hV' : algebraMap F K c⁻¹ * f ∈ V := by
      rw [← ValuationSubring.valuation_le_one_iff, map_mul]
      rw [hc, ← map_mul, ← map_mul, inv_mul_cancel₀ hc0, map_one, map_one]
    have hx : e0 ⟨algebraMap F K c⁻¹ * f, (h_loc_13863 _).2 ⟨hf', hV'⟩⟩ ∈ e0.range := ⟨_, rfl⟩
    have hax : a = c • e0 ⟨algebraMap F K c⁻¹ * f, (h_loc_13863 _).2 ⟨hf', hV'⟩⟩ := by
      rw [Algebra.smul_def]
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, he0, map_mul, j.commutes, ← mul_assoc,
        ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul, period_pairing_add_left_1]
    rw [hax]
    exact Submodule.smul_mem _ c (Submodule.subset_span hx)
  have := eval2_smul_of_is_homogeneous
  refine ⟨ι, μ, O.toSubring, e0.range, ⟨μ.ne_zero, fun f => ?_, fun k hk => ?_⟩, hO, h_mem_624, hlo_136,
    Algebra.Smooth.of_equiv e, Module.Finite.equiv q.toLinearEquiv,
    Algebra.FormallyUnramified.of_equiv q⟩
  · rw [hι, (field_of_valuation_ideal.order_and_leading_coeff_map hΦ f.1).1, (field_of_valuation_ideal.order_and_leading_coeff_map hΦ f.1).2]
    simp
  · obtain ⟨f, hf, h_loc_11950, hlc, -⟩ := hex k hk.1
    exact ⟨Φ (j f.1), Submodule.subset_span ⟨⟨j f.1, hoff _ hf⟩, rfl⟩, h_loc_11950, hlc,
      (h_arg_11466 f.1 hf).1 f.2⟩

end w_arith.SmoothCurve_1
