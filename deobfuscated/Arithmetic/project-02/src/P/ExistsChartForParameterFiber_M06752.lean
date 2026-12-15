import P.ValuationGrowthHypotheses_M42263

noncomputable section

namespace w_arith.SmoothCurve_1



namespace box_probability_space

open Polynomial IntermediateField

def tangent_finrank_eq_trdeg_of_adjoin_eq_top {F : Type} [Field F] (σ : F →+* ℂ) : Set ℂ :=
  {z | ∀ p : F[X], p.eval₂ σ z = 0 → p = 0}

theorem measurable_set_of_embedding {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ) :
    MeasurableSet (tangent_finrank_eq_trdeg_of_adjoin_eq_top σ) := by
  have : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable F[X] := Polynomial.toFinsupp_injective.countable
  have h : (tangent_finrank_eq_trdeg_of_adjoin_eq_top σ)ᶜ = ⋃ p : {p : F[X] // p ≠ 0}, {z | (p.1.map σ).IsRoot z} := by
    ext z
    simp only [tangent_finrank_eq_trdeg_of_adjoin_eq_top, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Set.mem_iUnion,
      IsRoot.def, eval_map]
    constructor
    · rintro ⟨p, hp, eva_108⟩
      exact ⟨⟨p, eva_108⟩, hp⟩
    · rintro ⟨⟨p, eva_108⟩, hp⟩
      exact ⟨p, hp, eva_108⟩
  rw [← compl_compl (tangent_finrank_eq_trdeg_of_adjoin_eq_top σ), h]
  refine MeasurableSet.compl (Set.Countable.measurableSet ?_)
  refine Set.countable_iUnion fun p => (Polynomial.finite_setOfPred_isRoot ?_).countable
  exact (Polynomial.map_ne_zero_iff σ.injective).2 p.2

theorem transcendental_image_mem_embedding_set {F K : Type} [Field F] [Field K] [Algebra F K] {σ : F →+* ℂ}
    (χ : ProjectiveCoordinateCover K σ) {t : K} (ht : Transcendental F t) : χ.1 t ∈ tangent_finrank_eq_trdeg_of_adjoin_eq_top σ := by
  intro p hp
  by_contra eva_108
  apply ht
  refine ⟨p, eva_108, ?_⟩
  have h : χ.1 (aeval t p) = p.eval₂ σ (χ.1 t) := by
    rw [aeval_def, hom_eval₂, χ.2]
  rw [hp] at h
  exact (injective_iff_map_eq_zero χ.1).1 χ.1.injective _ h

theorem coordinate_cover_ext {F K : Type} [Field F] [Field K] [Algebra F K] {σ : F →+* ℂ} {t y : K}
    (h_loc_18247 : IntermediateField.adjoin F {t, y} = ⊤) {χ χ' : ProjectiveCoordinateCover K σ}
    (ht : χ.1 t = χ'.1 t) (hy : χ.1 y = χ'.1 y) : χ = χ' := by
  let S : IntermediateField F K := (RingHom.eqLocusField χ.1 χ'.1).toIntermediateField
    fun x => by
      show χ.1 (algebraMap F K x) = χ'.1 (algebraMap F K x)
      rw [← RingHom.comp_apply, χ.2, ← RingHom.comp_apply, χ'.2]
  have hS : IntermediateField.adjoin F {t, y} ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact ht
    · exact hy
  apply Subtype.ext
  ext x
  have hx : x ∈ S := hS (h_loc_18247 ▸ IntermediateField.mem_top)
  exact hx

theorem exists_chart_for_parameter_fiber (hB : PolynomialIdentityWitness) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (hK : IsFunctionField_1 F K) (σ : F →+* ℂ) {t y u s d exists_gl_of_dyadic_inverse derivative_transformed_section : K} (ht : Transcendental F t)
    (h_loc_18247 : IntermediateField.adjoin F {t, y} = ⊤) (hd : d ≠ 0)
    (hu : KaehlerDifferential.D F K u = d • KaehlerDifferential.D F K t)
    (hy : KaehlerDifferential.D F K y = exists_gl_of_dyadic_inverse • KaehlerDifferential.D F K t)
    (hs : KaehlerDifferential.D F K s = derivative_transformed_section • KaehlerDifferential.D F K t)
    (χ₀ : ProjectiveCoordinateCover K σ) :
    ∃ (U V : Set ℂ) (exists_map_of_commuting_action transform_polynomial_pair fs : ℂ → ℂ), IsOpen U ∧ IsOpen V ∧ χ₀.1 t ∈ U ∧ χ₀.1 y ∈ V ∧
      ContinuousOn exists_map_of_commuting_action U ∧ DifferentiableOn ℂ transform_polynomial_pair U ∧ ContinuousOn fs U ∧ Set.InjOn transform_polynomial_pair U ∧
      (∀ χ : ProjectiveCoordinateCover K σ, χ.1 t ∈ U → χ.1 y ∈ V → χ.1 y = exists_map_of_commuting_action (χ.1 t) ∧
        χ.1 u = transform_polynomial_pair (χ.1 t) ∧ χ.1 d = deriv transform_polynomial_pair (χ.1 t) ∧ χ.1 s = fs (χ.1 t)) ∧
      ∀ z ∈ U, z ∈ tangent_finrank_eq_trdeg_of_adjoin_eq_top σ → ∃ χ : ProjectiveCoordinateCover K σ, χ.1 t = z ∧ χ.1 y ∈ V := by
  obtain ⟨dedekind_valuation_condition_1, half_support_integral, f1, dedekind_valuation, hV1, mem_base_of_mem_dvr_localizations, hy1, hf1, h1, e1⟩ := hB F K hK σ t y y exists_gl_of_dyadic_inverse χ₀ ht h_loc_18247 hy
  obtain ⟨matrix_inv_and_det_derivative_formulas, paired_coordinate_map_2, f2, double_le_scaled_pow, hV2, height_pair_one, hy2, hf2, h2, -⟩ := hB F K hK σ t y u d χ₀ ht h_loc_18247 hu
  obtain ⟨complex_submonoid, special_linear_polynomial_derivative_bound, map_ring_bifiltration_exp_mul_exp, h_loc_369, hV3, height_affine_pair_le, h_loc_18248, h_loc_17662, h3, -⟩ := hB F K hK σ t y s derivative_transformed_section χ₀ ht h_loc_18247 hs
  have has_matrix_derivative_at_ratio : deriv f2 (χ₀.1 t) ≠ 0 := by
    rw [← (h2 χ₀ height_pair_one hy2).2]
    exact (map_ne_zero_iff _ χ₀.1.injective).2 hd
  have hstrict := (hf2.analyticAt (double_le_scaled_pow.mem_nhds height_pair_one)).hasStrictDerivAt
  obtain ⟨W, h_loc_15165, h_loc_22970, h_loc_11380⟩ := mem_nhds_iff.1 (hstrict.eventually_left_inverse has_matrix_derivative_at_ratio)
  have hV : IsOpen (half_support_integral ∩ paired_coordinate_map_2 ∩ special_linear_polynomial_derivative_bound) := (hV1.inter hV2).inter hV3
  have hUo : IsOpen (dedekind_valuation_condition_1 ∩ f1 ⁻¹' (half_support_integral ∩ paired_coordinate_map_2 ∩ special_linear_polynomial_derivative_bound) ∩ matrix_inv_and_det_derivative_formulas ∩ complex_submonoid ∩ W) :=
    (((hf1.continuousOn.isOpen_inter_preimage dedekind_valuation hV).inter double_le_scaled_pow).inter h_loc_369).inter h_loc_22970
  have h_loc_15227 : f1 (χ₀.1 t) = χ₀.1 y := (h1 χ₀ mem_base_of_mem_dvr_localizations hy1).1.symm
  refine ⟨dedekind_valuation_condition_1 ∩ f1 ⁻¹' (half_support_integral ∩ paired_coordinate_map_2 ∩ special_linear_polynomial_derivative_bound) ∩ matrix_inv_and_det_derivative_formulas ∩ complex_submonoid ∩ W, half_support_integral ∩ paired_coordinate_map_2 ∩ special_linear_polynomial_derivative_bound, f1, f2, map_ring_bifiltration_exp_mul_exp, hUo, hV,
    ⟨⟨⟨⟨mem_base_of_mem_dvr_localizations, ?_⟩, height_pair_one⟩, height_affine_pair_le⟩, h_loc_11380⟩, ⟨⟨hy1, hy2⟩, h_loc_18248⟩,
    hf1.continuousOn.mono fun z hz => hz.1.1.1.1, hf2.mono fun z hz => hz.1.1.2,
    h_loc_17662.continuousOn.mono fun z hz => hz.1.2, ?_, ?_, ?_⟩
  · show f1 (χ₀.1 t) ∈ half_support_integral ∩ paired_coordinate_map_2 ∩ special_linear_polynomial_derivative_bound
    rw [h_loc_15227]
    exact ⟨⟨hy1, hy2⟩, h_loc_18248⟩
  · intro a ha b hb hab
    have hA : hstrict.localInverse f2 _ _ has_matrix_derivative_at_ratio (f2 a) = a := h_loc_15165 ha.2
    have hB' : hstrict.localInverse f2 _ _ has_matrix_derivative_at_ratio (f2 b) = b := h_loc_15165 hb.2
    rw [← hA, hab, hB']
  · intro χ h_ne_zero_439 h_loc_5658
    exact ⟨(h1 χ h_ne_zero_439.1.1.1.1 h_loc_5658.1.1).1, (h2 χ h_ne_zero_439.1.1.2 h_loc_5658.1.2).1,
      (h2 χ h_ne_zero_439.1.1.2 h_loc_5658.1.2).2, (h3 χ h_ne_zero_439.1.2 h_loc_5658.2).1⟩
  · intro z hz hg
    obtain ⟨χ, h_ne_zero_439, h_loc_5658⟩ := e1 z hz.1.1.1.1 hg
    refine ⟨χ, h_ne_zero_439, ?_⟩
    have : χ.1 y = f1 z := by
      rw [← h_ne_zero_439]
      exact (h1 χ (h_ne_zero_439 ▸ hz.1.1.1.1) h_loc_5658).1
    rw [this]
    exact hz.1.1.1.2

end box_probability_space

theorem box_probability_space : core_local_condition_1 := by
  intro G hB F K _ _ _ _ hK σ t u s d ht hd hu
  classical
  obtain ⟨hfin, -, hbij⟩ := G.finite_index_condition_42 F K hK.1
  have := hfin t ht
  have : Algebra.IsAlgebraic (IntermediateField.adjoin F {t}) K :=
    Algebra.IsAlgebraic.of_finite _ _
  have : CharZero (IntermediateField.adjoin F {t}) :=
    charZero_of_injective_algebraMap (algebraMap F (IntermediateField.adjoin F {t})).injective
  have : Algebra.IsSeparable (IntermediateField.adjoin F {t}) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨y, hy⟩ := Field.exists_primitive_element (IntermediateField.adjoin F {t}) K
  have h_loc_18247 : IntermediateField.adjoin F {t, y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_adjoin_simple, hy, IntermediateField.restrictScalars_top]
  have hsep := hbij t ⟨ht, inferInstance⟩
  obtain ⟨exists_gl_of_dyadic_inverse, hdy⟩ := hsep.2 (KaehlerDifferential.D F K y)
  obtain ⟨derivative_transformed_section, hds⟩ := hsep.2 (KaehlerDifferential.D F K s)
  choose U V exists_map_of_commuting_action transform_polynomial_pair fs hUo hVo htU hyV hfy hfu pairing_sub_left hinj com_102 hex using
    fun χ₀ => box_probability_space.exists_chart_for_parameter_fiber hB hK σ ht h_loc_18247 hd hu hdy.symm hds.symm χ₀
  by_cases hE : IsEmpty (ProjectiveCoordinateCover K σ)
  · refine ⟨fun _ => ∅, fun _ => id, fun _ => id, fun _ => id,
      { toFun := fun χ => hE.elim χ, invFun := fun x => (Set.notMem_empty _ x.2.2).elim,
        left_inv := fun χ => hE.elim χ, right_inv := fun x => (Set.notMem_empty _ x.2.2).elim },
      fun n => ⟨MeasurableSet.empty, Set.injOn_empty _, continuousOn_empty _,
        continuousOn_empty _, fun z hz => (Set.notMem_empty _ hz).elim⟩, fun χ => hE.elim χ⟩
  rw [not_isEmpty_iff] at hE
  obtain ⟨T, hme_102, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun χ₀ => U χ₀ ×ˢ V χ₀)
    fun χ₀ => (hUo χ₀).prod (hVo χ₀)
  have hcov : ∀ χ : ProjectiveCoordinateCover K σ, ∃ χ₀ ∈ T, χ.1 t ∈ U χ₀ ∧ χ.1 y ∈ V χ₀ := by
    intro χ
    have h : (χ.1 t, χ.1 y) ∈ ⋃ χ₀, U χ₀ ×ˢ V χ₀ := Set.mem_iUnion.2 ⟨χ, htU χ, hyV χ⟩
    rw [← hTU] at h
    obtain ⟨i, h_mem_2404, hi⟩ := Set.mem_iUnion₂.1 h
    exact ⟨i, h_mem_2404, hi.1, hi.2⟩
  have h_ne_zero_192 : T.Nonempty := by
    obtain ⟨χ⟩ := hE
    obtain ⟨χ₀, h, -⟩ := hcov χ
    exact ⟨χ₀, h⟩
  obtain ⟨g, hg⟩ := hme_102.exists_eq_range h_ne_zero_192
  have hcov' : ∀ χ : ProjectiveCoordinateCover K σ, ∃ n, χ.1 t ∈ U (g n) ∧ χ.1 y ∈ V (g n) := by
    intro χ
    obtain ⟨χ₀, hT, h⟩ := hcov χ
    rw [hg] at hT
    obtain ⟨n, rfl⟩ := hT
    exact ⟨n, h⟩
  let M : ℕ → Set ℂ := fun n => {z | z ∈ U (g n) ∧ z ∈ box_probability_space.tangent_finrank_eq_trdeg_of_adjoin_eq_top σ ∧
    ∀ k < n, ¬ (z ∈ U (g k) ∧ exists_map_of_commuting_action (g n) z ∈ V (g k))}
  have hmem : ∀ χ : ProjectiveCoordinateCover K σ, χ.1 t ∈ M (Nat.find (hcov' χ)) := by
    intro χ
    have sp := Nat.find_spec (hcov' χ)
    refine ⟨sp.1, box_probability_space.transcendental_image_mem_embedding_set χ ht,
      fun k hk h => Nat.find_min (hcov' χ) hk ⟨h.1, ?_⟩⟩
    rw [(com_102 _ χ sp.1 sp.2).1]
    exact h.2
  let e : ProjectiveCoordinateCover K σ ≃ Σ n, M n :=
    { toFun := fun χ => ⟨Nat.find (hcov' χ), χ.1 t, hmem χ⟩
      invFun := fun x => Classical.choose (hex (g x.1) x.2.1 x.2.2.1 x.2.2.2.1)
      left_inv := by
        intro χ
        have sp := Nat.find_spec (hcov' χ)
        have hc := Classical.choose_spec
          (hex (g (Nat.find (hcov' χ))) (χ.1 t) (hmem χ).1 (hmem χ).2.1)
        refine box_probability_space.coordinate_cover_ext h_loc_18247 hc.1 ?_
        have ht' : (Classical.choose
            (hex (g (Nat.find (hcov' χ))) (χ.1 t) (hmem χ).1 (hmem χ).2.1)).1 t ∈
            U (g (Nat.find (hcov' χ))) := by
          rw [hc.1]
          exact sp.1
        rw [(com_102 _ _ ht' hc.2).1, hc.1, ← (com_102 _ χ sp.1 sp.2).1]
      right_inv := by
        rintro ⟨n, z, hz⟩
        have hc := Classical.choose_spec (hex (g n) z hz.1 hz.2.1)
        set χ := Classical.choose (hex (g n) z hz.1 hz.2.1)
        have hP : χ.1 t ∈ U (g n) ∧ χ.1 y ∈ V (g n) := ⟨by rw [hc.1]; exact hz.1, hc.2⟩
        have h_loc_15793 : Nat.find (hcov' χ) = n := by
          refine le_antisymm (Nat.find_min' _ hP) ?_
          by_contra hle
          have hlt := not_le.1 hle
          have sp := Nat.find_spec (hcov' χ)
          refine hz.2.2 _ hlt ⟨by rw [← hc.1]; exact sp.1, ?_⟩
          rw [← hc.1, ← (com_102 _ χ hP.1 hP.2).1]
          exact sp.2
        exact Sigma.subtype_ext h_loc_15793 hc.1 }
  refine ⟨M, fun n => transform_polynomial_pair (g n), fun n => deriv (transform_polynomial_pair (g n)), fun n => fs (g n), e, ?_, ?_⟩
  · intro n
    have hM : M n = U (g n) ∩ box_probability_space.tangent_finrank_eq_trdeg_of_adjoin_eq_top σ ∩
        ⋂ k, ⋂ (_ : k < n), (U (g n) ∩ U (g k) ∩ exists_map_of_commuting_action (g n) ⁻¹' V (g k))ᶜ := by
      ext z
      simp only [M, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_preimage]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, fun k hk h => c k hk ⟨h.1.2, h.2⟩⟩,
        fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, fun k hk h => c k hk ⟨⟨a, h.1⟩, h.2⟩⟩⟩
    refine ⟨?_, (hinj (g n)).mono fun z hz => hz.1, (pairing_sub_left (g n)).mono fun z hz => hz.1,
      ((hfu (g n)).deriv (hUo (g n))).continuousOn.mono fun z hz => hz.1,
      fun z hz => ((hfu (g n)).differentiableAt ((hUo (g n)).mem_nhds hz.1)).hasDerivAt⟩
    rw [hM]
    refine ((hUo _).measurableSet.inter (box_probability_space.measurable_set_of_embedding σ)).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.compl ?_)
    exact (((hfy _).mono Set.inter_subset_left).isOpen_inter_preimage
      ((hUo _).inter (hUo _)) (hVo _)).measurableSet
  · intro χ
    have sp := Nat.find_spec (hcov' χ)
    exact ⟨rfl, (com_102 _ χ sp.1 sp.2).2⟩

end w_arith.SmoothCurve_1
