import P.PolynomialParameterBoundOfPowLe_M82316

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal

section
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

abbrev valuation_ring_type (w : Valuation F ℝ≥0) : Type := IsLocalRing.ResidueField w.valuationSubring

noncomputable def valuation_field_image (w : Valuation F ℝ≥0) (f : F) : valuation_ring_type w :=
  if h : w f ≤ 1 then IsLocalRing.residue w.valuationSubring ⟨f, h⟩ else 0

noncomputable def valuation_subring_extension_map (b : Valuation Ω ℝ≥0) (hb : AlgebraicallyClosedValuedExtension L b) (w : Valuation F ℝ≥0)
    (hw : ∀ c, w (algebraMap Ω F c) = b c) : L →+* w.valuationSubring :=
  ((algebraMap Ω F).comp (algebraMap L Ω)).codRestrict w.valuationSubring fun c => by
    change w _ ≤ 1
    rw [RingHom.comp_apply, hw]
    exact hb.pol_103 c

noncomputable def valuation_field_algebra (b : Valuation Ω ℝ≥0) (hb : AlgebraicallyClosedValuedExtension L b) (w : Valuation F ℝ≥0)
    (hw : ∀ c, w (algebraMap Ω F c) = b c) : Algebra L (valuation_ring_type w) :=
  ((IsLocalRing.residue w.valuationSubring).comp (valuation_subring_extension_map b hb w hw)).toAlgebra

variable (w : Valuation F ℝ≥0)

theorem valuation_field_image_eq_residue (a : w.valuationSubring) : valuation_field_image w a = IsLocalRing.residue _ a := by
  rw [valuation_field_image, dif_pos (show w (a : F) ≤ 1 from a.2)]

theorem mem_maximal_ideal_iff_valuation_lt_one_3 (a : w.valuationSubring) :
    a ∈ IsLocalRing.maximalIdeal w.valuationSubring ↔ w a < 1 := by
  rw [ValuationSubring.valuation_lt_one_iff]
  exact (w.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm

theorem valuation_image_add {f f' : F} (hf : w f ≤ 1) (hf' : w f' ≤ 1) :
    valuation_field_image w (f + f') = valuation_field_image w f + valuation_field_image w f' := by
  have h : w (f + f') ≤ 1 := (w.map_add f f').trans (max_le hf hf')
  rw [valuation_field_image, valuation_field_image, valuation_field_image, dif_pos h, dif_pos hf, dif_pos hf', ← map_add]
  rfl

theorem valuation_image_mul {f f' : F} (hf : w f ≤ 1) (hf' : w f' ≤ 1) :
    valuation_field_image w (f * f') = valuation_field_image w f * valuation_field_image w f' := by
  have h : w (f * f') ≤ 1 := by rw [map_mul]; exact mul_le_one₀ hf zero_le hf'
  rw [valuation_field_image, valuation_field_image, valuation_field_image, dif_pos h, dif_pos hf, dif_pos hf', ← map_mul]
  rfl

theorem valuation_field_image_eq_zero_iff_lt_one {f : F} (hf : w f ≤ 1) : valuation_field_image w f = 0 ↔ w f < 1 := by
  rw [valuation_field_image, dif_pos hf, IsLocalRing.residue_eq_zero_iff, mem_maximal_ideal_iff_valuation_lt_one_3]

theorem valuation_image_zero : valuation_field_image w 0 = 0 :=
  (valuation_field_image_eq_zero_iff_lt_one w (by simp)).mpr (by simp)

theorem exists_integral_residue_lift (y : valuation_ring_type w) : ∃ f, w f ≤ 1 ∧ valuation_field_image w f = y := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨a, a.2, valuation_field_image_eq_residue w a⟩

theorem valuation_image_algebra_map (b : Valuation Ω ℝ≥0) (hb : AlgebraicallyClosedValuedExtension L b) (hw : ∀ c, w (algebraMap Ω F c) = b c)
    (c : Ω) (l : L) (h : b (c - algebraMap L Ω l) < 1) :
    valuation_field_image w (algebraMap Ω F c) = IsLocalRing.residue _ (valuation_subring_extension_map b hb w hw l) := by
  have h1 : w (algebraMap Ω F c) ≤ 1 := by rw [hw]; exact hb.dir_103 h
  rw [valuation_field_image, dif_pos h1, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, mem_maximal_ideal_iff_valuation_lt_one_3]
  change w (algebraMap Ω F c - algebraMap Ω F (algebraMap L Ω l)) < 1
  rw [← map_sub, hw]
  exact h

theorem residue_aeval_eq_eval (b : Valuation Ω ℝ≥0) (hb : AlgebraicallyClosedValuedExtension L b) (hw : ∀ c, w (algebraMap Ω F c) = b c)
    (hP : GaussNormLaws L b) {z : F} (hz : w z ≤ 1) (P : Polynomial Ω) (p' : Polynomial L) (hr : LocalPolynomialReduction b P p') :
    valuation_field_image w (aeval z P) =
      eval₂ ((IsLocalRing.residue _).comp (valuation_subring_extension_map b hb w hw)) (valuation_field_image w z) p' := by
  have hc : ∀ k, w (algebraMap Ω F (P.coeff k)) ≤ 1 := fun k => by
    rw [hw]; exact (hP.coeff P k).trans (hP.size P p' hr).1
  have h1 : aeval z P = ((∑ k ∈ Finset.range (P.natDegree + 1),
      (⟨algebraMap Ω F (P.coeff k), hc k⟩ : w.valuationSubring) * (⟨z, hz⟩ : w.valuationSubring) ^ k :
        w.valuationSubring) : F) := by
    rw [aeval_eq_sum_range]
    simp [Algebra.smul_def]
  have exists_weighted_homogeneous_monic_relation : p'.natDegree < P.natDegree + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_)
    have h0 := hr N
    rw [coeff_eq_zero_of_natDegree_lt hN, zero_sub, Valuation.map_neg] at h0
    by_contra eva_108
    rw [hb.const _ eva_108] at h0
    exact lt_irrefl _ h0
  rw [h1, valuation_field_image_eq_residue, map_sum, eval₂_eq_sum_range' _ exists_weighted_homogeneous_monic_relation,
    show valuation_field_image w z = IsLocalRing.residue _ ⟨z, hz⟩ from valuation_field_image_eq_residue w ⟨z, hz⟩]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, RingHom.comp_apply, ← valuation_field_image_eq_residue w ⟨_, hc k⟩]
  exact congrArg (· * _) (valuation_image_algebra_map w b hb hw _ _ (hr k))

variable {b : Valuation Ω ℝ≥0}

theorem valuation_le_one_of_integral_presentation {z : F} (hw : IntegralValuationPresentation b w z) : w z ≤ 1 := by
  have := (hw 0).2
  rw [map_zero, sub_zero, map_zero, max_eq_left zero_le_one] at this
  exact this.le

theorem residue_function_field_and_transcendental (hC : Bou_101) (hP : GaussNormLaws L b) (h_loc_7162 : bounded_valuation_tower_condition) (hb : AlgebraicallyClosedValuedExtension L b) [IsCurveFunctionField Ω F]
    (z : F) (hw : IntegralValuationPresentation b w z) :
    letI := valuation_field_algebra b hb w (fun c => (hw c).1)
    IsCurveFunctionField L (valuation_ring_type w) ∧ Transcendental L (valuation_field_image w z) := by
  letI := valuation_field_algebra b hb w (fun c => (hw c).1)
  have ring_hom_ext_of_surjective_mod : ∀ c, w (algebraMap Ω F c) = b c := fun c => (hw c).1
  have hz := valuation_le_one_of_integral_presentation w hw
  obtain ⟨h_arg_12612, h_arg_855, h_arg_982⟩ := h_loc_7162 L Ω F b hb w z hw
  have dependent_of_height_axioms : ∀ p' : Polynomial L, aeval (valuation_field_image w z) p' =
      eval₂ ((IsLocalRing.residue _).comp (valuation_subring_extension_map b hb w ring_hom_ext_of_surjective_mod)) (valuation_field_image w z) p' := fun p' => rfl
  have trace_bound_of_entry_bounds : Transcendental L (valuation_field_image w z) := by
    intro halg
    obtain ⟨p', h_ne_zero_691, hp'⟩ := halg
    have hr := hP.lift p'
    have hs := hP.size _ _ hr
    have hg1 : adjoin_image_eq_top_of_base_change b (p'.map (algebraMap L Ω)) = 1 :=
      le_antisymm hs.1 (not_lt.mp fun h => h_ne_zero_691 (hs.2.mpr h))
    have h1 := h_arg_12612 (p'.map (algebraMap L Ω))
    rw [hg1] at h1
    have h2 := residue_aeval_eq_eval w b hb ring_hom_ext_of_surjective_mod hP hz _ _ hr
    rw [← dependent_of_height_axioms, hp'] at h2
    have h3 := (valuation_field_image_eq_zero_iff_lt_one w h1.le).mp h2
    rw [h1] at h3
    exact lt_irrefl _ h3
  have hnc : ∀ c : Ω, z ≠ algebraMap Ω F c := fun c h => h_arg_855 (h ▸ isAlgebraic_algebraMap c)
  haveI hfin : FiniteDimensional Ω⟮z⟯ F := (hC.divisor_degree_1 Ω F z hnc).1
  have hind : ∀ s : Finset (valuation_ring_type w),
      LinearIndependent L⟮valuation_field_image w z⟯ (fun i : s => (i : valuation_ring_type w)) → s.card ≤ finrank Ω⟮z⟯ F := by
    intro s hs
    choose Y h_le_6454 h_le_5311 using fun y : s => exists_integral_residue_lift w (y : valuation_ring_type w)
    suffices hli : LinearIndependent Ω⟮z⟯ Y by
      have := hli.fintype_card_le_finrank
      simpa using this
    rw [Fintype.linearIndependent_iff]
    intro g hg eventually_eq_of_equal_invariants
    by_contra hj0
    haveI : Nonempty s := ⟨eventually_eq_of_equal_invariants⟩
    obtain ⟨p, q, hq, hpq⟩ := h_arg_982 s g
    have hsum : ∑ j, aeval z (p j) * Y j = 0 := by
      have : ∑ j, aeval z (p j) * Y j = aeval z q * ∑ j, g j • Y j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← (hpq j).2, Algebra.smul_def]
        simp only [IntermediateField.algebraMap_apply]
        ring
      rw [this, hg, mul_zero]
    have hp0 : p eventually_eq_of_equal_invariants ≠ 0 := by
      intro h
      apply hj0
      have := (hpq eventually_eq_of_equal_invariants).1
      rw [h, (hP.zero 0).mpr rfl] at this
      exact_mod_cast (Valuation.zero_iff w).mp this
    obtain ⟨derivation_coordinate_eq_sum, hj1⟩ := Finite.exists_max fun j => adjoin_image_eq_top_of_base_change b (p j)
    obtain ⟨k, hk⟩ := hP.exists_strip_exp_power (p derivation_coordinate_eq_sum)
    have hc0 : (p derivation_coordinate_eq_sum).coeff k ≠ 0 := by
      intro h0
      apply hp0
      rw [← hP.zero]
      refine le_antisymm ?_ zero_le
      calc adjoin_image_eq_top_of_base_change b (p eventually_eq_of_equal_invariants) ≤ adjoin_image_eq_top_of_base_change b (p derivation_coordinate_eq_sum) := hj1 eventually_eq_of_equal_invariants
        _ = 0 := by rw [hk, h0, map_zero]
    have hbc : b ((p derivation_coordinate_eq_sum).coeff k) ≠ 0 := (Valuation.ne_zero_iff b).mpr hc0
    let P : s → Polynomial Ω := fun j => C ((p derivation_coordinate_eq_sum).coeff k)⁻¹ * p j
    have h_loc_5630 : ∀ j, adjoin_image_eq_top_of_base_change b (P j) = (b ((p derivation_coordinate_eq_sum).coeff k))⁻¹ * adjoin_image_eq_top_of_base_change b (p j) := fun j => by
      rw [hP.mul, hP.const, map_inv₀]
    have hP1 : ∀ j, adjoin_image_eq_top_of_base_change b (P j) ≤ 1 := fun j => by
      rw [h_loc_5630]
      calc (b ((p derivation_coordinate_eq_sum).coeff k))⁻¹ * adjoin_image_eq_top_of_base_change b (p j) ≤ (b ((p derivation_coordinate_eq_sum).coeff k))⁻¹ * b ((p derivation_coordinate_eq_sum).coeff k) := by
            gcongr; rw [← hk]; exact hj1 j
        _ = 1 := inv_mul_cancel₀ hbc
    have h_loc_17685 : adjoin_image_eq_top_of_base_change b (P derivation_coordinate_eq_sum) = 1 := by rw [h_loc_5630, ← hk, inv_mul_cancel₀ (by rwa [hk])]
    choose p' hp' using fun j => hP.red (P j) (hP1 j)
    have h_ne_227 : p' derivation_coordinate_eq_sum ≠ 0 := fun h => by
      have := (hP.size _ _ (hp' derivation_coordinate_eq_sum)).2.mp h
      rw [h_loc_17685] at this
      exact lt_irrefl _ this
    have hsum' : ∑ j, aeval z (P j) * Y j = 0 := by
      have : ∀ j, aeval z (P j) * Y j = algebraMap Ω F ((p derivation_coordinate_eq_sum).coeff k)⁻¹ * (aeval z (p j) * Y j) :=
        fun j => by simp only [P, map_mul, aeval_C]; ring
      simp_rw [this, ← Finset.mul_sum, hsum, mul_zero]
    have hwP : ∀ j, w (aeval z (P j)) ≤ 1 := fun j => by rw [h_arg_12612]; exact hP1 j
    have h_loc_10644 : ∑ j, eval₂ ((IsLocalRing.residue _).comp (valuation_subring_extension_map b hb w ring_hom_ext_of_surjective_mod)) (valuation_field_image w z) (p' j) *
        (j : valuation_ring_type w) = 0 := by
      have e1 : ∑ j, aeval z (P j) * Y j = ((∑ j, (⟨aeval z (P j), hwP j⟩ : w.valuationSubring) *
          (⟨Y j, h_le_6454 j⟩ : w.valuationSubring) : w.valuationSubring) : F) := by simp
      have e2 := congrArg (valuation_field_image w) hsum'
      rw [e1, valuation_field_image_eq_residue, map_sum, valuation_image_zero] at e2
      rw [← e2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ← valuation_field_image_eq_residue w ⟨aeval z (P j), hwP j⟩, ← valuation_field_image_eq_residue w ⟨Y j, h_le_6454 j⟩]
      exact congrArg₂ (· * ·) (residue_aeval_eq_eval w b hb ring_hom_ext_of_surjective_mod hP hz _ _ (hp' j)).symm (h_le_5311 j).symm
    rw [Fintype.linearIndependent_iff] at hs
    have h0 := hs (fun j => aeval (AdjoinSimple.gen L (valuation_field_image w z)) (p' j)) (by
      rw [← h_loc_10644]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
      rfl) derivation_coordinate_eq_sum
    apply trace_bound_of_entry_bounds
    refine ⟨p' derivation_coordinate_eq_sum, h_ne_227, ?_⟩
    have := congrArg (algebraMap L⟮valuation_field_image w z⟯ (valuation_ring_type w)) h0
    rwa [map_zero, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen] at this
  have hrank : Module.rank L⟮valuation_field_image w z⟯ (valuation_ring_type w) ≤ finrank Ω⟮z⟯ F := rank_le hind
  haveI : FiniteDimensional L⟮valuation_field_image w z⟯ (valuation_ring_type w) :=
    Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0)
  exact ⟨⟨hb.is_alg_closed_1, hb.char, ⟨_, trace_bound_of_entry_bounds, inferInstance⟩⟩, trace_bound_of_entry_bounds⟩

theorem exists_residue_derivation_apply_eq_one (hC : Bou_101) (hP : GaussNormLaws L b) (h_loc_7162 : bounded_valuation_tower_condition) (hb : AlgebraicallyClosedValuedExtension L b) [IsCurveFunctionField Ω F]
    (z : F) (hw : IntegralValuationPresentation b w z) :
    letI := valuation_field_algebra b hb w (fun c => (hw c).1)
    ∃ D : Derivation L (valuation_ring_type w) (valuation_ring_type w), D (valuation_field_image w z) = 1 := by
  letI := valuation_field_algebra b hb w (fun c => (hw c).1)
  obtain ⟨hme_108, trace_bound_of_entry_bounds⟩ := residue_function_field_and_transcendental w hC hP h_loc_7162 hb z hw
  exact hC.continuous_polynomial_eq L (valuation_ring_type w) (valuation_field_image w z) fun c h => trace_bound_of_entry_bounds (h ▸ isAlgebraic_algebraMap c)

noncomputable def residue_field_frame (hC : Bou_101) (hP : GaussNormLaws L b) (h_loc_7162 : bounded_valuation_tower_condition) (hb : AlgebraicallyClosedValuedExtension L b) [IsCurveFunctionField Ω F]
    (z : F) (hw : IntegralValuationPresentation b w z) : @Frame L (valuation_ring_type w) _ _ (valuation_field_algebra b hb w (fun c => (hw c).1)) :=
  letI := valuation_field_algebra b hb w (fun c => (hw c).1)
  ⟨valuation_field_image w z, Classical.choose (exists_residue_derivation_apply_eq_one w hC hP h_loc_7162 hb z hw),
    Classical.choose_spec (exists_residue_derivation_apply_eq_one w hC hP h_loc_7162 hb z hw)⟩

end

theorem modular_independence_condition_holds : modular_independence_condition_2 := by
  intro hC hP h_mem_1697 h_loc_7162 L Ω F _ _ _ _ _ b hb _ ι _ _ v z hinj hg
  have hPK := hP L Ω b hb
  have ring_hom_ext_of_surjective_mod : ∀ i c, v i (algebraMap Ω F c) = b c := fun i c => (hg i c).1
  let S : FiniteFieldFamily L :=
    { ι := ι
      K := fun i => valuation_ring_type (v i)
      alg := fun i => valuation_field_algebra b hb (v i) (fun c => (hg i c).1)
      has_100 := fun i => (residue_function_field_and_transcendental (v i) hC hPK h_loc_7162 hb (z i) (hg i)).1
      X := fun i => residue_field_frame (v i) hC hPK h_loc_7162 hb (z i) (hg i)
      adj_100 := id
      pos := inferInstance
      pointwise_refl_eq_1 := fun _ => rfl
      fin := by simp
      other := fun β h => (h rfl).elim }
  refine ⟨S, ⟨v, fun i => valuation_field_image (v i), z⟩, Equiv.refl ι, ?_, fun i => ⟨rfl, rfl⟩⟩
  exact
    { ext := ring_hom_ext_of_surjective_mod
      inj := hinj
      residue_reduction_add := fun i f f' hf hf' => valuation_image_add (v i) hf hf'
      reduce_prime_pow_mul := fun i f f' hf hf' => valuation_image_mul (v i) hf hf'
      map_algebra_map_eq_algebra_map_residue := fun i c => valuation_field_image_eq_residue (v i) (valuation_subring_extension_map b hb (v i) (ring_hom_ext_of_surjective_mod i) c)
      ad_mul_vec_eq_zero_map := fun i f hf => valuation_field_image_eq_zero_iff_lt_one (v i) hf
      exists_at_valuation := fun i y => exists_integral_residue_lift (v i) y
      frame := fun i => ⟨valuation_le_one_of_integral_presentation (v i) (hg i), rfl⟩ }

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
