import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace smooth_curve_field_property

open Polynomial IntermediateField

theorem discr_map_of_monic_1 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] (φ : R →+* S)
    {h : R[X]} (hh : h.Monic) : (h.map φ).discr = φ h.discr := by
  by_cases h0 : h.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hh h0, Polynomial.map_one,
      show (1 : S[X]) = C 1 from C_1.symm, show (1 : R[X]) = C 1 from C_1.symm, discr_C,
      discr_C, map_one]
  · have hpos : 0 < h.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h0)
    have exists_weighted_homogeneous_monic_relation : (h.map φ).natDegree = h.natDegree := hh.natDegree_map φ
    have h_lt_1150 : 0 < (h.map φ).degree := natDegree_pos_iff_degree_pos.mp (by omega)
    have e1 := resultant_deriv hpos
    have e2 := resultant_deriv h_lt_1150
    rw [derivative_map, exists_weighted_homogeneous_monic_relation, resultant_map_map, e1, (hh.map φ).leadingCoeff,
      hh.leadingCoeff] at e2
    simp only [map_mul, map_pow, map_neg, map_one, mul_one] at e2
    have hu : IsUnit ((-1 : S) ^ (h.natDegree * (h.natDegree - 1) / 2)) :=
      isUnit_one.neg.pow _
    exact (hu.mul_left_cancel e2).symm

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem monic_dvd_iff_map_dvd (O : ValuationSubring F) {h p : O[X]} (hh : h.Monic) :
    h ∣ p ↔ h.map (algebraMap O F) ∣ p.map (algebraMap O F) := by
  rw [← modByMonic_eq_zero_iff_dvd hh, ← modByMonic_eq_zero_iff_dvd (hh.map _),
    ← map_modByMonic _ hh, Polynomial.map_eq_zero_iff (IsFractionRing.injective O F)]

theorem localized_quotient_coordinate_map (h_le_5382 : adjoin_root_unramified_iff_discr_unit) (O : ValuationSubring F) (T : Set (ValuationSubring K))
    {y : K} (hy : Transcendental F y) {g : F[X]} (hg : g.Monic)
    (hT : ∀ p : F[X], g ∣ p ↔ ∀ P ∈ T, P.valuation (aeval y p) < 1) :
    subalgebra_valuation_subring_family_condition (Algebra.adjoin O {y}) T ↔
      ∃ h : O[X], h.Monic ∧ h.map (algebraMap O F) = g ∧ IsUnit h.discr := by
  have hinj : Function.Injective (algebraMap O F) := IsFractionRing.injective O F
  have h_mem_1530 : Transcendental O y := fun H => hy (H.extendScalars hinj)
  obtain ⟨e, he⟩ : ∃ e : O[X] ≃ₐ[O] Algebra.adjoin O {y},
      ∀ p : O[X], ((e p : Algebra.adjoin O {y}) : K) = aeval y (p.map (algebraMap O F)) :=
    ⟨algEquivOfTranscendental O y h_mem_1530, fun p => by
      rw [aeval_map_algebraMap, algEquivOfTranscendental_apply, aeval_subalgebra_coe]⟩
  have key : ∀ (J : Ideal (Algebra.adjoin O {y})),
      (∀ f, f ∈ J ↔ ∀ P ∈ T, P.valuation f.1 < 1) →
        ∀ p : O[X], e p ∈ J ↔ g ∣ p.map (algebraMap O F) := by
    intro J blo_104 p
    rw [blo_104, hT, he]
  have quot : ∀ (h : O[X]) (J : Ideal (Algebra.adjoin O {y})), h.Monic →
      h.map (algebraMap O F) = g → (∀ f, f ∈ J ↔ ∀ P ∈ T, P.valuation f.1 < 1) →
        J = Ideal.map e (Ideal.span {h}) := by
    intro h J hh h_loc_23285 blo_104
    have hc : Ideal.comap e J = Ideal.span {h} := by
      ext p
      rw [Ideal.mem_comap, key J blo_104, Ideal.mem_span_singleton, monic_dvd_iff_map_dvd O hh, h_loc_23285]
    rw [← hc, Ideal.map_comap_of_surjective _ e.surjective]
  constructor
  · rintro ⟨J, blo_104, hfin, h_loc_23147⟩
    obtain ⟨q, hq, tan_101⟩ : ∃ q : O[X], q.Monic ∧ e q ∈ J := by
      have hint := Algebra.IsIntegral.of_finite O (Algebra.adjoin O {y} ⧸ J)
      obtain ⟨q, hq, tan_101⟩ :=
        hint.isIntegral (((Ideal.Quotient.mkₐ O J).comp (e : O[X] →ₐ[O] _)) Polynomial.X)
      refine ⟨q, hq, ?_⟩
      rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, aeval_X_left_apply] at tan_101
      exact Ideal.Quotient.eq_zero_iff_mem.mp tan_101
    have hdvd : g ∣ q.map (algebraMap O F) := (key J blo_104 q).mp tan_101
    obtain ⟨h, hh⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd F hq hdvd
    rw [hg.leadingCoeff, C_1, mul_one] at hh
    have h_monic_45 : h.Monic := monic_of_injective hinj (hh ▸ hg)
    refine ⟨h, h_monic_45, hh, ?_⟩
    have matrix_intertwines_complexification : AdjoinRoot h ≃ₐ[O] Algebra.adjoin O {y} ⧸ J :=
      Ideal.quotientEquivAlg _ _ e (quot h J h_monic_45 hh blo_104)
    have : Algebra.FormallyUnramified O (AdjoinRoot h) :=
      Algebra.FormallyUnramified.of_equiv matrix_intertwines_complexification.symm
    exact (h_le_5382 O h h_monic_45).mp this
  · rintro ⟨h, h_monic_45, h_loc_23285, hdisc⟩
    have blo_104 : ∀ f, f ∈ Ideal.comap (e.symm : Algebra.adjoin O {y} →ₐ[O] O[X]) (Ideal.span {h}) ↔
        ∀ P ∈ T, P.valuation f.1 < 1 := by
      intro f
      rw [Ideal.mem_comap, Ideal.mem_span_singleton, monic_dvd_iff_map_dvd O h_monic_45, h_loc_23285, hT, ← he]
      simp
    have matrix_intertwines_complexification : AdjoinRoot h ≃ₐ[O] Algebra.adjoin O {y} ⧸ Ideal.comap
        (e.symm : Algebra.adjoin O {y} →ₐ[O] O[X]) (Ideal.span {h}) :=
      Ideal.quotientEquivAlg _ _ e (quot h _ h_monic_45 h_loc_23285 blo_104)
    have : Algebra.FormallyUnramified O (AdjoinRoot h) := (h_le_5382 O h h_monic_45).mpr hdisc
    have : Module.Finite O (AdjoinRoot h) := h_monic_45.finite_adjoinRoot
    exact ⟨_, blo_104, Module.Finite.equiv matrix_intertwines_complexification.toLinearEquiv, Algebra.FormallyUnramified.of_equiv matrix_intertwines_complexification⟩

theorem shift {T : Set (ValuationSubring K)} {u y : K} {a b c : F} (ha : a ≠ 0) (hc : c ≠ 0)
    (huy : u = algebraMap F K a * y + algebraMap F K b) {f : F[X]}
    (hT : ∀ p : F[X], f ∣ p ↔ ∀ P ∈ T, P.valuation (aeval u p) < 1) :
    ∀ p : F[X], C c * f.comp (C a * Polynomial.X + C b) ∣ p ↔
      ∀ P ∈ T, P.valuation (aeval y p) < 1 := by
  have h1 : (C a * Polynomial.X + C b).comp (C a⁻¹ * (Polynomial.X - C b)) = Polynomial.X := by
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul, sub_add_cancel]
  have h2 : (C a⁻¹ * (Polynomial.X - C b)).comp (C a * Polynomial.X + C b) = Polynomial.X := by
    simp only [mul_comp, sub_comp, C_comp, X_comp]
    rw [add_sub_cancel_right, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
  obtain ⟨σ, hσ⟩ : ∃ σ : F[X] ≃ₐ[F] F[X], ∀ q, σ q = q.comp (C a * Polynomial.X + C b) :=
    ⟨algEquivOfCompEqX _ _ h1 h2, fun q => by rw [algEquivOfCompEqX_apply, comp_eq_aeval]⟩
  have hy : aeval u (C a⁻¹ * (Polynomial.X - C b)) = y := by
    simp only [map_mul, map_sub, aeval_C, aeval_X, huy]
    rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  intro p
  have hp : p = σ (p.comp (C a⁻¹ * (Polynomial.X - C b))) := by
    rw [hσ, comp_assoc, h2, comp_X]
  rw [(isUnit_C.mpr (Ne.isUnit hc)).mul_left_dvd, ← hσ]
  conv_lhs => rw [hp]
  rw [map_dvd_iff, hT, aeval_comp, hy]

end smooth_curve_field_property

namespace smooth_curve_field_property

open Polynomial IntermediateField
open scoped LaurentSeries

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem laurent_coeff_const_mul (r : F) (x : F⸨X⸩) (n : ℤ) :
    (algebraMap F F⸨X⸩ r * x).coeff n = r * x.coeff n := by
  rw [Genus_1.algebra_map_eq_single_zero_3, HahnSeries.coeff_single_zero_mul]

theorem hypersurface_of_finite_trdeg [NumberField F] (hB : SlopeComparisonHypotheses) (h_loc_10339 : rational_generator_simple_pole) {j : K →ₐ[F] F⸨X⸩}
    (hg : rational_bivariate_degree_condition F K 0) (ht : ∃ t, (j t).order = 1) {u y : K} (hu : F⟮u⟯ = ⊤)
    (h_loc_21321 : (j u).order < 0) (hy : F⟮y⟯ = ⊤) (h_loc_10244 : (j y).order < 0) :
    ∃ a b : F, a ≠ 0 ∧ u = algebraMap F K a * y + algebraMap F K b := by
  obtain ⟨polynomial_bound_of_arithmetic_point, hu1⟩ := ((h_loc_10339 F K).2 j hg ht).2 u hu h_loc_21321
  obtain ⟨h_le_4711, hy1⟩ := ((h_loc_10339 F K).2 j hg ht).2 y hy h_loc_10244
  have hu0 : j u ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at h_loc_21321; exact lt_irrefl _ h_loc_21321
  have hy0 : j y ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at h_loc_10244; exact lt_irrefl _ h_loc_10244
  have hβ : (j u).coeff (-1) ≠ 0 := by simpa [hu1] using HahnSeries.coeff_order_eq_zero.not.mpr hu0
  have hα : (j y).coeff (-1) ≠ 0 := by simpa [hy1] using HahnSeries.coeff_order_eq_zero.not.mpr hy0
  obtain ⟨a, h_arg_1638⟩ : ∃ a, a = (j u).coeff (-1) / (j y).coeff (-1) := ⟨_, rfl⟩
  have ha : a ≠ 0 := by rw [h_arg_1638]; exact div_ne_zero hβ hα
  obtain ⟨z, hz⟩ : ∃ z, z = u - algebraMap F K a * y := ⟨_, rfl⟩
  have h_loc_6635 : j z = j u - algebraMap F F⸨X⸩ a * j y := by
    rw [hz, map_sub, map_mul, AlgHom.commutes]
  have h_ne_208 : 0 ≤ (j z).order := by
    by_cases h_loc_8439 : j z = 0
    · rw [h_loc_8439, HahnSeries.order_zero]
    by_contra hneg
    push Not at hneg
    obtain ⟨n, hn⟩ : ∃ n, (j z).order = n := ⟨_, rfl⟩
    have hc := HahnSeries.coeff_order_eq_zero.not.mpr h_loc_8439
    rw [hn, h_loc_6635, HahnSeries.coeff_sub, laurent_coeff_const_mul] at hc
    rw [hn] at hneg
    apply hc
    rcases lt_or_eq_of_le (show n ≤ -1 by omega) with hl | he
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (by rw [hu1]; exact hl),
        HahnSeries.coeff_eq_zero_of_lt_order (by rw [hy1]; exact hl), mul_zero, sub_zero]
    · rw [he, h_arg_1638, div_mul_cancel₀ _ hα, sub_self]
  have szp_100 : ∀ W : ValuationSubring K, (∀ c : F, algebraMap F K c ∈ W) → z ∈ W := by
    intro W hW
    by_cases hex : ∃ x ∈ W, (j x).order < 0
    · rw [hz]
      exact sub_mem (polynomial_bound_of_arithmetic_point W hW hex) (mul_mem (hW a) (h_le_4711 W hW hex))
    · push Not at hex
      exact (hB.absolute_value_extension_laws F K 0 j hg ht).2 W hW hex z h_ne_208
  have h_loc_12620 : sharp_mordell_conjecture F K := by
    obtain ⟨φ, hφ⟩ := hg.1
    exact ⟨φ, (hg.2 φ hφ).1, (hg.2 φ hφ).2.1⟩
  have halg : IsAlgebraic F z := ((hB.marked_subalgebras F K h_loc_12620).2.1 z).mp szp_100
  obtain ⟨b, hb⟩ : z ∈ (algebraMap F K).range := by
    by_contra hz'
    exact (hg.2 z hz').1 halg
  refine ⟨a, b, ha, ?_⟩
  rw [hb, hz]
  ring

theorem order_affine_neg {j : K →ₐ[F] F⸨X⸩} {u : K} (h_loc_21321 : (j u).order < 0) (a b : F) (ha : a ≠ 0) :
    (j (algebraMap F K a⁻¹ * (u - algebraMap F K b))).order < 0 := by
  have hu0 : j u ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at h_loc_21321; exact lt_irrefl _ h_loc_21321
  refine lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero (g := (j u).order) ?_) h_loc_21321
  rw [map_mul, map_sub, AlgHom.commutes, AlgHom.commutes, laurent_coeff_const_mul,
    HahnSeries.coeff_sub]
  have h0 : (algebraMap F F⸨X⸩ b).coeff (j u).order = 0 := by
    rw [Genus_1.algebra_map_eq_single_zero_3, HahnSeries.coeff_single_of_ne h_loc_21321.ne]
  rw [h0, sub_zero]
  exact mul_ne_zero (inv_ne_zero ha) (HahnSeries.coeff_order_eq_zero.not.mpr hu0)

theorem is_unit_iff_finite_place_eq_one [NumberField F] {w : NumberField.FinitePlace F} {O : ValuationSubring F}
    (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (x : O) : IsUnit x ↔ w (x : F) = 1 := by
  have hmul : ∀ a b : F, w (a * b) = w a * w b := fun a b => by
    rw [NumberField.FinitePlace.coe_apply, NumberField.FinitePlace.coe_apply,
      NumberField.FinitePlace.coe_apply, map_mul]
  have bounded_field_representation_one : w (1 : F) = 1 := by rw [NumberField.FinitePlace.coe_apply, map_one]
  have hnn : ∀ a : F, 0 ≤ w a := fun a => by
    rw [NumberField.FinitePlace.coe_apply]; exact AbsoluteValue.nonneg _ _
  constructor
  · rintro ⟨v, rfl⟩
    have hm : ((v : O) : F) * ((v⁻¹ : Oˣ) : O) = 1 := congrArg Subtype.val v.mul_inv
    have h1 := (hO _).mp (v : O).2
    have h2 := (hO _).mp ((v⁻¹ : Oˣ) : O).2
    have h3 := hmul ((v : O) : F) ((v⁻¹ : Oˣ) : O)
    rw [hm, bounded_field_representation_one] at h3
    have := hnn ((v : O) : F)
    have := hnn (((v⁻¹ : Oˣ) : O) : F)
    exact le_antisymm h1 (by nlinarith)
  · intro hx
    have eva_108 : (x : F) ≠ 0 := by
      intro h0
      rw [h0, NumberField.FinitePlace.coe_apply, map_zero] at hx
      exact zero_ne_one hx
    have hmem : (x : F)⁻¹ ∈ O := by
      rw [hO]
      have h3 := hmul (x : F) (x : F)⁻¹
      rw [mul_inv_cancel₀ eva_108, bounded_field_representation_one, hx, one_mul] at h3
      rw [← h3]
    exact IsUnit.of_mul_eq_one ⟨_, hmem⟩ (Subtype.ext (by simp [mul_inv_cancel₀ eva_108]))

end smooth_curve_field_property

theorem smooth_curve_field_property : field_extension_condition_34 := by
  intro hB h_loc_10339 h_le_5382 h_loc_23854 F K _ _ _ _ g w O j hO hg ht hg0 T u f hu h_loc_21321 hf hT
  subst hg0
  have h_loc_21046 := h_loc_23854 F K 0 w O j hO hg ht rfl
  have trace_bound_of_entry_bounds : ∀ y : K, (j y).order < 0 → Transcendental F y := by
    intro y hy dependent_of_height_axioms
    have hmem : y ∈ (algebraMap F K).range := by
      by_contra hn
      exact (hg.2 y hn).1 dependent_of_height_axioms
    obtain ⟨c, rfl⟩ := hmem
    rw [AlgHom.commutes, Genus_1.algebra_map_eq_single_zero_3] at hy
    by_cases hc0 : c = 0
    · subst hc0
      simp at hy
    · rw [HahnSeries.order_single hc0] at hy
      exact lt_irrefl _ hy
  constructor
  · rintro ⟨V, φ, hfoc, het⟩
    obtain ⟨y, hy, h_loc_10244, nonvanishing_on_closed_ball_of_frequently⟩ := h_loc_21046.2 V φ hfoc
    rw [nonvanishing_on_closed_ball_of_frequently] at het
    obtain ⟨a, b, ha, huy⟩ := smooth_curve_field_property.hypersurface_of_finite_trdeg hB h_loc_10339 hg ht hu h_loc_21321 hy h_loc_10244
    have hc : ((a ^ f.natDegree)⁻¹ : F) ≠ 0 := inv_ne_zero (pow_ne_zero _ ha)
    have hgm : (Polynomial.C (a ^ f.natDegree)⁻¹ *
        f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_linear ha]; exact one_ne_zero),
        hf.leadingCoeff, Polynomial.leadingCoeff_linear ha, one_mul,
        inv_mul_cancel₀ (pow_ne_zero _ ha)]
    obtain ⟨h, h_monic_45, h_loc_23285, hdisc⟩ := (smooth_curve_field_property.localized_quotient_coordinate_map h_le_5382 O T (trace_bound_of_entry_bounds y h_loc_10244) hgm
      (smooth_curve_field_property.shift ha hc huy hT)).mp het
    refine ⟨a, b, (a ^ f.natDegree)⁻¹, _, ha, rfl, hgm, ?_, ?_⟩
    · intro i
      rw [← h_loc_23285, Polynomial.coeff_map]
      exact (hO _).mp (h.coeff i).2
    · rw [← h_loc_23285, smooth_curve_field_property.discr_map_of_monic_1 _ h_monic_45]
      exact (smooth_curve_field_property.is_unit_iff_finite_place_eq_one hO h.discr).mp hdisc
  · rintro ⟨a, b, c, g, ha, rfl, hgm, h_loc_16179, hdisc⟩
    have hc : c ≠ 0 := by
      rintro rfl
      simp at hgm
    obtain ⟨y, h_arg_14383⟩ : ∃ y, y = algebraMap F K a⁻¹ * (u - algebraMap F K b) := ⟨_, rfl⟩
    have huy : u = algebraMap F K a * y + algebraMap F K b := by
      rw [h_arg_14383, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, sub_add_cancel]
    have hy : IntermediateField.adjoin F {y} = ⊤ := by
      rw [eq_top_iff, ← hu, IntermediateField.adjoin_simple_le_iff, huy]
      exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ a)
        (IntermediateField.mem_adjoin_simple_self F y)) (IntermediateField.algebraMap_mem _ b)
    have h_loc_10244 : (j y).order < 0 := by
      rw [h_arg_14383]
      exact smooth_curve_field_property.order_affine_neg h_loc_21321 a b ha
    obtain ⟨V, φ, hφ, hfoc, nonvanishing_on_closed_ball_of_frequently⟩ := h_loc_21046.1 y hy h_loc_10244
    refine ⟨V, φ, hfoc, ?_⟩
    rw [hφ, nonvanishing_on_closed_ball_of_frequently]
    refine (smooth_curve_field_property.localized_quotient_coordinate_map h_le_5382 O T (trace_bound_of_entry_bounds y h_loc_10244) hgm
      (smooth_curve_field_property.shift ha hc huy hT)).mpr ?_
    have hlift : Polynomial.C c * f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b) ∈
        Polynomial.lifts (algebraMap O F) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨_, (hO _).mpr (h_loc_16179 n)⟩, rfl⟩
    obtain ⟨h, h_loc_23285, -, h_monic_45⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hgm
    refine ⟨h, h_monic_45, h_loc_23285, ?_⟩
    rw [← h_loc_23285, smooth_curve_field_property.discr_map_of_monic_1 _ h_monic_45] at hdisc
    exact (smooth_curve_field_property.is_unit_iff_finite_place_eq_one hO h.discr).mpr hdisc

end w_arith.SmoothCurve_1
