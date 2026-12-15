import P.ExistsNormalizedGenericPoint_M97703
import P.ExistsComplementaryRankMinor_M14392
import P.ExistsCurveDerivationBound_M22349
import P.ValuationPropertyOfMatrixModel_M48272

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.UniformTestBounds

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 SmoothCurve_1 KaehlerDifferential AlgebraicGeometry IsLocalRing
open Scheme CategoryTheory prime_independence_condition_holds_2 wit_100
open scoped Classical

theorem derivation_scalar_integrality.map {A B E : Type} [CommRing A] [CommRing B] [Field E] {c₀ : Set A} {c : Set B} {δ₀ : A → A} {δ : B → B}
    {Q : ValuationSubring E} (h : derivation_scalar_integrality c₀ δ₀ Q) (σ : A ≃+* B) (h1 : ∀ a, σ (δ₀ a) = δ (σ a))
    (h2 : ∀ b ∈ c, σ.symm b ∈ c₀) : derivation_scalar_integrality c δ Q := fun P R ρ ⟨b, hb⟩ hρ H =>
  h (P.comp σ) R (fun a => ρ (σ a)) ⟨σ.symm b, by simpa [h1] using hb⟩ (fun a => by simp [h1, hρ])
    fun M _ _ D d1 d2 a a' => by
      simpa using H M (D.comp σ.symm.toAddMonoidHom) (fun a b => by simp [d1]) (fun a ha => d2 _ (h2 a ha)) (σ a) (σ a')

section

variable {R K : Type} [CommRing R] [Field K] {𝒳 : Scheme.{0}}

theorem point_ext_of_affine_germs {p q : Spec (.of K) ⟶ 𝒳} {U : 𝒳.Opens} (hU : IsAffineOpen U) (hp : p (closedPoint K) ∈ U)
    (hq : q (closedPoint K) ∈ U) (h : ∀ a, Scheme.stalkClosedPointTo p (𝒳.presheaf.germ U _ hp a) =
      Scheme.stalkClosedPointTo q (𝒳.presheaf.germ U _ hq a)) : p = q := by
  rw [← Scheme.Spec_stalkClosedPointTo_fromSpecStalk p, ← Scheme.Spec_stalkClosedPointTo_fromSpecStalk q]
  erw [← hU.fromSpecStalk_eq_fromSpecStalk hp, ← hU.fromSpecStalk_eq_fromSpecStalk hq]
  rw [IsAffineOpen.fromSpecStalk, IsAffineOpen.fromSpecStalk]
  erw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2
  exact CommRingCat.hom_ext (RingHom.ext h)

variable [IsIntegral 𝒳]

theorem is_unit_at_div {x : 𝒳} {f g : 𝒳.functionField} (hf : is_unit_at x f) (hg : is_unit_at x g) : is_unit_at x (f / g) :=
  ⟨div_ne_zero hf.1 hg.1, div_eq_mul_inv f g ▸ mul_mem hf.2.1 hg.2.2, by
    rw [inv_div, div_eq_mul_inv]; exact mul_mem hg.2.1 hf.2.2⟩

theorem is_unit_at_pow {x : 𝒳} {f : 𝒳.functionField} (hf : is_unit_at x f) (n : ℕ) : is_unit_at x (f ^ n) :=
  ⟨pow_ne_zero n hf.1, pow_mem hf.2.1 n, inv_pow f n ▸ pow_mem hf.2.2 n⟩

variable (hK : Ari_101) (t : 𝒳 ⟶ Spec (.of R)) [IsProper t]
include hK t

theorem mem_open_of_valuation_criterion {U : 𝒳.Opens} (hU : IsAffineOpen U) (g : genericPoint 𝒳 ∈ U) {x : 𝒳}
    (h : ∀ W : ValuationSubring 𝒳.functionField, (∀ f ∈ localRing_1 x, f ∈ W) → exists_polynomial_of_independent_ratios U ⊆ W) : x ∈ U := by
  obtain ⟨W, h1, h2⟩ := exists_factor_valuationRing (algebraMap (𝒳.presheaf.stalk x) 𝒳.functionField)
  have hx : Dominates_1 W (localRing_1 (X := 𝒳) x : Set 𝒳.functionField) := by
    refine ⟨?_, ?_⟩ <;> rintro _ ⟨a, rfl⟩
    · exact h1 a
    · intro ha
      obtain ⟨u, hu⟩ := (h2.1 a ((W.valuation_eq_one_iff ⟨_, h1 a⟩).2 ha)).exists_left_inv
      exact ⟨u, eq_inv_of_mul_eq_one_left (by rw [← map_mul, hu, map_one])⟩
  obtain ⟨y, hy, hy'⟩ := ((hK.sections R 𝒳 t U g).2.2 hU).2 W (h W hx.1)
  exact (hK.centre R 𝒳 t W fun a => hx.1 ⟨_, stalk_constant_eq t x a⟩).unique hy' hx ▸ hy

theorem exists_balanced_affine_rescaling (e : 𝒳.functionField ≃+* K) (V : ValuationSubring K) (hV : ∀ a, e (constants_1 t a) ∈ V) : ∃ x : 𝒳,
    (∀ f ∈ localRing_1 x, e f ∈ V ∧ (e f ∉ V.nonunits ↔ is_unit_at x f)) ∧
      ∀ U, IsAffineOpen U ∧ genericPoint 𝒳 ∈ U → (e '' exists_polynomial_of_independent_ratios U ⊆ V ↔ x ∈ U) := by
  obtain ⟨x, hx, hu⟩ := hK.centre R 𝒳 t (V.comap e.toRingHom) hV
  refine ⟨x, fun f hf => ⟨hx.1 hf, ?_⟩, fun U ⟨hU, g⟩ => ⟨fun h => ?_, ?_⟩⟩
  · rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not, map_eq_zero, ← map_inv₀]
    exact ⟨fun h => ⟨h.1, hf, hx.2 f hf (valuation_eq_one_of_off_boundary _ (hx.1 hf) h.2 h.1)⟩, fun h => ⟨h.1, hx.1 h.2.2⟩⟩
  · obtain ⟨y, hy, hy'⟩ := ((hK.sections R 𝒳 t U g).2.2 hU).2 (V.comap e.toRingHom) fun f hf => h ⟨f, hf, rfl⟩
    exact hu y hy' ▸ hy
  · rintro h _ ⟨f, hf, rfl⟩
    exact hx.1 (((hK.sections R 𝒳 t U g).2.1 f).1 hf x h)

theorem perturbed_intersection_bound (e : 𝒳.functionField ≃+* K) {U U' : 𝒳.Opens} (hU : IsAffineOpen U ∧ genericPoint 𝒳 ∈ U)
    (hU' : IsAffineOpen U' ∧ genericPoint 𝒳 ∈ U') : ideal_relation_condition (e '' exists_polynomial_of_independent_ratios U) (e '' exists_polynomial_of_independent_ratios U') := by
  rintro W h h' _ ⟨a, ha, rfl⟩
  obtain ⟨x, h1, h2⟩ := exists_balanced_affine_rescaling hK t e W fun a => h ⟨_, (hK.sections R 𝒳 t U hU.2).1 a, rfl⟩
  have hx := (h2 U' hU').1 h'
  obtain ⟨-, s1, s2⟩ := hK.sections R 𝒳 t U' hU'.2
  obtain ⟨s, h3, h4, h5, abv_100⟩ := (s2 hU'.1).1 x hx a (((hK.sections R 𝒳 t U hU.2).2.1 a).1 ha x ((h2 U hU).1 h))
  have h7 := (s1 s).1 h3 x hx
  exact ⟨_, ⟨s, h3, rfl⟩, (h1 s h7).2.2 ⟨h4, h7, h5⟩, _, abv_100, map_mul e s a⟩

end

set_option maxHeartbeats 1600000 in
theorem exists_curve_derivation_bound (hK : Ari_101) (hc : Bou_101) (hS : EquivariantVectorCovectorFamily.intermediate_field_valuation_extension_condition_3) (hC : Core) : valuation_index_of_ramification_bound := by
  rintro F _ _ C O μ hO ⟨ν, 𝒳, _, t, i, m, U, ω, c, hN, hch, hA, k, _, o, T, hT, hμ⟩
  have ⟨h_loc_758, h_loc_24413, h_loc_24806, _⟩ := hN
  have := (abs_100 F O hO).1
  have hF := (hK.differential_membership_iff F C).1
  obtain ⟨x₀, hx₀, -⟩ := hF.1
  obtain ⟨d, hdt, -⟩ := absolute_value_bound_condition_holds_1 hK F C x₀ hx₀
  have hd : d ≠ 0 := fun h => by simp [h] at hdt
  obtain ⟨r, p, pi, hp, hμ⟩ : ∃ (r : ℕ) (p : Fin r → (Spec (.of k) ⟶ 𝒳)), p.Injective ∧ (∀ j, p j ∈ T) ∧
      μ ≤ ∑ j, m (p j (closedPoint k)) := ⟨_, fun j => (T.equivFin.symm j).1,
    Subtype.val_injective.comp T.equivFin.symm.injective, fun j => (T.equivFin.symm j).2, hμ.trans_eq (by
      rw [← Finset.sum_coe_sort, ← T.equivFin.symm.sum_comp])⟩
  replace hp := fun j => hT _ (hp j)
  obtain ⟨e, he, hPa⟩ := valuation_property_of_matrix_model hK abs_100 (arithmetic_norm_bound_of_curve_hypotheses hK) (arithmetic_norm_comparison_of_curve_hypotheses hK) valuation_restricts_to_subfield (number_field_abs_value_bound hK) F C O 𝒳 t i hO h_loc_24413 h_loc_24806
  choose B θ hB evr_100 blm_100 def_100 using fun y => hPa d hd (U y) _ (hch y).2.1
  obtain ⟨L, hL⟩ := exists_linear_map_on_differentials e he d
  have vanishing_of_homogeneous_saturation : ∀ y, IsAffineOpen (U y) ∧ genericPoint 𝒳 ∈ U y := fun y => have ⟨_, _, g, h, _⟩ := (hch y).2.1; ⟨h, g⟩
  have sec : ∀ y b, b ∈ B y ↔ e.symm b ∈ exists_polynomial_of_independent_ratios (U y) := fun y b => by
    rw [← SetLike.mem_coe, evr_100]
    exact ⟨fun ⟨f, hf, h⟩ => by rwa [← h, RingEquiv.symm_apply_apply], fun h => ⟨_, h, e.apply_symm_apply b⟩⟩
  have loc := fun y => (hK.sections O 𝒳 t _ (vanishing_of_homogeneous_saturation y).2).2.1
  have hloc : ∀ x y, x ∈ U y → ∀ b ∈ B y, e.symm b ∈ localRing_1 x := fun x y hx b hb => (loc y _).1 ((sec y b).1 hb) x hx
  have hθ : ∀ y, θ y = e (c y) * e (L ω) := fun y => by
    obtain ⟨b, hb, exi_122⟩ : ∃ b ∈ B y, d b ≠ 0 := by
      by_contra! h
      have := (hB y).exists_valuation_extension_adjoin
      refine hd (Derivation.ext fun z => ?_)
      obtain ⟨x, w, hw, rfl⟩ := IsFractionRing.div_surjective (A := B y) z
      have wei_121 : algebraMap (B y) C.field w ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hw
      exact arithmetic_norm_condition_holds.derivation_eq_zero_of_mul_eq d wei_121 (div_mul_cancel₀ _ wei_121) (h _ x.2) (h _ w.2)
    have := congrArg (fun x => e (L x)) (def_100 y _ ((sec y b).1 hb))
    simp only [hL, map_smul, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply] at this
    rw [div_mul_eq_mul_div, eq_div_iff (hB y).ne] at this
    exact mul_left_cancel₀ exi_122 this
  have nonzero_separator_spec : ∀ y, c y • ω ≠ 0 := fun y h => (hB y).ne (by
    rw [hθ, ← map_mul, ← smul_eq_mul, ← map_smul, h, map_zero, map_zero])
  have h_loc_19327 := right_ne_zero_of_mul (hθ _ ▸ (hB (genericPoint 𝒳)).ne)
  have hφ : ∀ s y (w : ℕ), e s * e (L ω) ^ w / θ y ^ w = e (s / c y ^ w) := fun s y w => by
    rw [hθ, map_div₀, map_pow, mul_pow, mul_div_mul_right _ _ (pow_ne_zero w h_loc_19327)]
  have tr : ∀ s y z (w : ℕ), s / c y ^ w = s / c z ^ w / (c y / c z) ^ w := fun s y z w => by
    rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero w (left_ne_zero_of_smul (nonzero_separator_spec z)))]
  have exists_transformed_matrix_data : ∀ s y z (w : ℕ), s / c z ^ w = s / c y ^ w * (c y / c z) ^ w := fun s y z w => by
    rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero w (left_ne_zero_of_smul (nonzero_separator_spec y)))]
  have matrix_specialization_of_nonzero_coord : ∀ s (w : ℕ), (∀ z, s / c z ^ w ∈ localRing_1 z) → ∀ y, s / c y ^ w ∈ exists_polynomial_of_independent_ratios (U y) := fun s w h y =>
    (loc y _).2 fun z hz => by
      rw [tr s y z, div_eq_mul_inv]; exact mul_mem (h z) (is_unit_at_pow ((hch y).2.2.2 z hz) w).2.2
  have exists_common_valuation_denominator := fun (W : ValuationSubring C.field) (hW : ∀ a : O, algebraMap F _ a ∈ W) =>
    exists_balanced_affine_rescaling hK t e W fun a => he a ▸ hW a
  have : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace t
  obtain ⟨S₀, h_loc_5334⟩ := isCompact_univ.elim_finite_subcover (fun x => ((U x : 𝒳.Opens) : Set 𝒳))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, (hch x).1⟩)
  obtain ⟨n, pt, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ : ∃ (n : ℕ) (pt : Fin n → 𝒳), ∀ x ∈ S₀ ∪ Finset.univ.image fun j => p j (closedPoint k),
      ∃ l, pt l = x := ⟨_, fun l => ((Finset.equivFin _).symm l).1, fun x hx => ⟨Finset.equivFin _ ⟨x, hx⟩, by simp⟩⟩
  have local_orbit_comparison : ∀ x, ∃ l, x ∈ U (pt l) := fun x => by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (h_loc_5334 (Set.mem_univ x))
    obtain ⟨l, rfl⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings y (Finset.mem_union_left _ hy)
    exact ⟨l, hxy⟩
  have st : ValuationPatchCover O d (fun l => B (pt l)) (fun l => θ (pt l)) fun l b => ⟨_, (hB _).der_100 _ b.2⟩ := by
    refine ⟨fun l => hB _, fun W hW => ?_, fun _ _ => rfl, fun l Q => ?_, fun l W hW h_mem_1894 => ?_, fun l l' => ⟨?_,
      fun W h h' => ?_⟩, fun W hW => ?_⟩
    · obtain ⟨x, -, hx⟩ := exists_common_valuation_denominator W fun a => (hW a).2 a.2
      exact (local_orbit_comparison x).imp fun l hl => evr_100 _ ▸ (hx _ (vanishing_of_homogeneous_saturation _)).2 hl
    · obtain ⟨V, hUV, g, h_mem_1629, polynomial_degree_condition_holds_11, h_mem_588⟩ := (hch (pt l)).2.1
      let _ := (t.appLE V _ hUV).hom.toAlgebra
      obtain ⟨δ, h_le_2837, h_loc_17525, hδ⟩ := h_mem_588
      have : Nonempty (U (pt l)) := ⟨⟨_, g⟩⟩
      let φ : Γ(𝒳, U (pt l)) →+* B (pt l) := (e.toRingHom.comp (𝒳.presheaf.germ _ _ g).hom).codRestrict _ fun a =>
        (sec _ _).2 ⟨g, a, (e.symm_apply_apply _).symm⟩
      have bij : Function.Bijective φ := ⟨fun a b h => germ_injective_of_isIntegral 𝒳 _ g
        (e.injective (congrArg Subtype.val h)), fun b => have ⟨_, a, h⟩ := (sec _ _).1 b.2
          ⟨a, Subtype.ext ((congrArg e h).trans (e.apply_symm_apply _))⟩⟩
      refine (exists_surjective_residue_map_1 _ _ base_field δ Q h_le_2837 h_loc_17525).map (.ofBijective φ bij) (fun a => Subtype.ext ?_) ?_
      · exact (congrArg e (smul_left_injective _ (nonzero_separator_spec _) ((hδ a).symm.trans (def_100 _ _ ⟨g, a, rfl⟩)))).trans
          (e.apply_symm_apply _)
      · rintro _ ⟨a, rfl⟩
        refine ⟨(Spec (.of O)).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso (.of O)).inv a),
          (RingEquiv.eq_symm_apply _).2 (Subtype.ext ((congrArg e ?_).trans (he a)))⟩
        change ((Scheme.ΓSpecIso (.of O)).inv ≫ (Spec (.of O)).presheaf.map (homOfLE le_top).op ≫ t.appLE V _ hUV ≫
          𝒳.presheaf.germ _ _ g).hom a = _
        rw [Scheme.Hom.map_appLE_assoc, Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res']
        rfl
    · obtain ⟨x, h1, h2⟩ := exists_common_valuation_denominator W fun a => hW a
      obtain ⟨b, hb, hu⟩ := blm_100 _ x ((h2 _ (vanishing_of_homogeneous_saturation _)).1 (evr_100 _ ▸ h_mem_1894)) (formally_smooth_stalk_of_generic_fiber h_loc_24806 x fun a => by
        rcases eq_or_ne (constants_1 t a) 0 with h | h
        · simp [h]
        refine ((h1 _ ⟨_, stalk_constant_eq t x a⟩).2.1 ?_).2.2
        rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not, map_eq_zero, he, ← map_inv₀]
        exact ⟨h, hW _⟩)
      exact ⟨e b, (sec _ _).2 (by rwa [RingEquiv.symm_apply_apply]), e.apply_symm_apply (d (e b) / θ _) ▸
        (h1 _ hu.2.1).2.2 hu⟩
    · rw [evr_100, evr_100]
      exact perturbed_intersection_bound hK t e (vanishing_of_homogeneous_saturation _) (vanishing_of_homogeneous_saturation _)
    · obtain ⟨x, h1, h2⟩ := exists_common_valuation_denominator W fun a => h ((B _).algebraMap_mem a)
      have := (h1 _ (is_unit_at_div ((hch _).2.2.2 x ((h2 _ (vanishing_of_homogeneous_saturation _)).1 (evr_100 _ ▸ h)))
        ((hch _).2.2.2 x ((h2 _ (vanishing_of_homogeneous_saturation _)).1 (evr_100 _ ▸ h')))).2.1).1
      rwa [div_div_div_cancel_right₀ (left_ne_zero_of_smul (nonzero_separator_spec x)), map_div₀, ← mul_div_mul_right _ _ h_loc_19327, ← hθ,
        ← hθ] at this
    · obtain ⟨x, -, hx⟩ := exists_common_valuation_denominator W fun a => (hW a).2 a.2
      obtain ⟨w, -, s, Y, h1, h2, h3⟩ := hA x
      have hY : IsAffineOpen Y ∧ genericPoint 𝒳 ∈ Y :=
        ⟨h2, ((genericPoint_spec 𝒳).specializes trivial).mem_open Y.isOpen h1⟩
      have eA : ((⨅ z ∈ Y, localRing_1 z).map e.toRingHom : Set C.field) = e '' exists_polynomial_of_independent_ratios Y := congrArg (e '' ·)
        (Set.ext fun f => show f ∈ ⨅ z ∈ Y, localRing_1 z ↔ _ by simp only [Subring.mem_iInf, (hK.sections O 𝒳 t Y hY.2).2.1])
      have hs := matrix_specialization_of_nonzero_coord s w fun z => (h3 z).1
      refine ⟨w, e s * e (L ω) ^ w, _, fun l => ⟨?_, ?_⟩, eA ▸ (hx Y hY).2 h1, fun V l hV => ?_⟩
      · rw [hφ, sec, RingEquiv.symm_apply_apply]
        exact hs _
      · rw [eA, evr_100]
        exact perturbed_intersection_bound hK t e (vanishing_of_homogeneous_saturation _) hY
      · obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_common_valuation_denominator V fun a => hV ((B _).algebraMap_mem a)
        have hz := (determinant_product_equations_of_fintype _ (vanishing_of_homogeneous_saturation _)).1 (evr_100 _ ▸ hV)
        have hu := is_unit_at_pow ((hch _).2.2.2 z hz) w
        rw [eA, determinant_product_equations_of_fintype Y hY, hφ, (map_zeta_ratio_inv_action _ ((loc _ _).1 (hs _) z hz)).2, (h3 z).2]
        refine ⟨fun h => tr s _ z w ▸ is_unit_at_div h hu, fun h => ?_⟩
        rw [exists_transformed_matrix_data s (pt l) z w, ← div_inv_eq_mul]
        exact is_unit_at_div h ⟨inv_ne_zero hu.1, hu.2.2, by rw [inv_inv]; exact hu.2.1⟩
  obtain ⟨N, G, g, hg, H⟩ := alg_100 hK hc hC hF hO hdt st
  obtain ⟨s, hs⟩ : ∃ s : Fin N → 𝒳.functionField, ∀ j l, e.symm (g l j) = s j / c (pt l) ^ 2 :=
    ⟨fun j => e.symm (G j / e (L ω) ^ 2), fun j l => by
      rw [RingEquiv.symm_apply_eq, ← hφ, RingEquiv.apply_symm_apply, div_mul_cancel₀ _ (pow_ne_zero 2 h_loc_19327), hg]⟩
  choose κ hκ using fun j => exists_ad_nilpotent_eigenvector_of_row_pairings _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hU : ∀ j, p j (closedPoint k) ∈ U (pt (κ j)) := fun j => by rw [hκ]; exact (hch _).1
  have inj := fun x : 𝒳 => IsFractionRing.injective (𝒳.presheaf.stalk x) 𝒳.functionField
  choose ψ hψ using fun j => exists_ring_hom_lift_of_range_subset (e.symm.toRingHom.comp (B (pt (κ j))).val.toRingHom) _ (inj (p j (closedPoint k)))
    fun b => hloc _ _ (hU j) _ b.2
  replace hψ : ∀ j b, algebraMap _ 𝒳.functionField (ψ j b) = e.symm b := hψ
  have h_loc_12414 : ∀ j a, ψ j (algebraMap O _ a) = ι t _ a := fun j a => inj _ (by
    rw [hψ, stalk_constant_eq, RingEquiv.symm_apply_eq, he]; rfl)
  have un : ∀ j z, (Scheme.stalkClosedPointTo (p j)).hom z ≠ 0 → IsUnit z := fun j z h =>
    (isUnit_map_iff (Scheme.stalkClosedPointTo (p j)).hom z).1 h.isUnit
  refine ⟨ν, 𝒳, _, t, i, m, U, ω, c, hN, fun y => ⟨(hch y).1, (hch y).2.1, (hch y).2.2.1⟩, k, _, o, r, N, p, s, _, hp,
    fun j => matrix_specialization_of_nonzero_coord _ 2 fun z => ?_, fun j l => ⟨ψ j (g _ l), by rw [hψ, hs, hκ], rfl⟩,
    H k ((Scheme.ΓSpecIso (.of O)).inv ≫ o.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom r κ
      (fun j => (Scheme.stalkClosedPointTo (p j)).hom.comp (ψ j))
      (fun j => ⟨⟨fun a h => by_contra fun hu => (hp j).2 ?_⟩, fun a => ?_, fun b => by_contra fun h => (hp j).2 ?_⟩)
      fun j j' h => pi ?_, hμ⟩
  · obtain ⟨l, hl⟩ := local_orbit_comparison z
    rw [exists_transformed_matrix_data _ (pt l), ← hs]
    exact mul_mem (hloc _ _ hl _ (g l j).2) (is_unit_at_pow ((hch _).2.2.2 z hl) 2).2.1
  · rw [← (hp j).1, ← stalk_closed_point_to_apply] at h
    refine formally_smooth_stalk_of_generic_fiber h_loc_24806 _ fun b => ?_
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨q, hq⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb hπ
    have h1 : π ∣ a := Ideal.mem_span_singleton.1 (hπ.maximalIdeal_eq ▸ hu)
    obtain ⟨u, hu⟩ := (isUnit_of_dvd_unit (map_dvd (ι t (p j (closedPoint k))) (hq.dvd.trans (pow_dvd_pow_of_dvd h1 q)))
      (by rw [map_pow]; exact (un j _ h.ne_zero).pow q)).exists_left_inv
    exact ⟨u, eq_inv_of_mul_eq_one_left (by rw [← stalk_constant_eq, ← map_mul, hu, map_one])⟩
  · rw [← (hp j).1, ← stalk_closed_point_to_apply, ← h_loc_12414]
    rfl
  · refine stalk_derivation_base_change hS (hch _).2.1 (nonzero_separator_spec _) (hU j) ((sec _ b).1 b.2) ?_ (un j _ h)
    rw [def_100 _ _ ((sec _ b).1 b.2), hψ, RingEquiv.apply_symm_apply]
  · have key : ∀ b : B (pt (κ j)), has_rational_function_value (p j') (e.symm b) (Scheme.stalkClosedPointTo (p j) (ψ j b)) := fun b => by
      obtain ⟨s, a, h1, h2, h3⟩ := h b
      obtain ⟨u, hu⟩ := (un j' _ h1).exists_left_inv
      replace hu : u * ψ j' s = 1 := hu
      refine ⟨u * ψ j' a, ?_, ?_⟩
      · rw [map_mul, hψ, ← h2, map_mul, ← hψ, ← mul_assoc, ← map_mul, hu, map_one, one_mul]
      · refine mul_left_cancel₀ h1 (.trans ?_ h3.symm)
        exact (map_mul (Scheme.stalkClosedPointTo (p j')).hom _ _).symm.trans (congrArg _ (by
          rw [← mul_assoc, mul_comm _ u, hu, one_mul]))
    have mem : ∀ f ∈ exists_polynomial_of_independent_ratios (U (pt (κ j))), e f ∈ B (pt (κ j)) := fun f hf =>
      (sec _ _).2 (by rwa [RingEquiv.symm_apply_apply])
    have h' := mem_open_of_valuation_criterion hK t (vanishing_of_homogeneous_saturation _).1 (vanishing_of_homogeneous_saturation _).2 (x := p j' (closedPoint k)) fun W hW f hf =>
      have ⟨z, hz, _⟩ := key ⟨_, mem f hf⟩; hW f ⟨z, hz.trans (e.symm_apply_apply f)⟩
    have : Nonempty (U (pt (κ j))) := ⟨⟨_, hU j⟩⟩
    refine point_ext_of_affine_germs (vanishing_of_homogeneous_saturation _).1 (hU j) h' fun a => ?_
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := key ⟨_, mem _ ⟨(vanishing_of_homogeneous_saturation _).2, a, rfl⟩⟩
    refine (congrArg _ (inj _ ?_)).trans (determinant_product_equations_of_fintype.symm.trans (congrArg _ (inj _ ?_)))
    · exact (Scheme.algebraMap_germ_eq_germToFunctionField 𝒳 (hU j) a).trans
        ((hψ j _).trans (e.symm_apply_apply _)).symm
    · exact (map_zeta_ratio_inv_action.trans (e.symm_apply_apply _)).trans (Scheme.algebraMap_germ_eq_germToFunctionField 𝒳 h' a).symm

end w_arith.ValuedFieldExtensions_5.UniformTestBounds
