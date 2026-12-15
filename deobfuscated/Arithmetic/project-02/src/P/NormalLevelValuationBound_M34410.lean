import P.TendstoOfFlatValuationTransfer_M36406

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Inter

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

section h_arg_1834

variable {L Ω F F' ι : Type} [Field L] [Field Ω] [Field F] [Field F'] [Algebra L Ω] [Algebra Ω F] [Algebra Ω F']
  [Algebra F F'] [IsScalarTower Ω F F'] [FiniteDimensional F F'] [IsCurveFunctionField Ω F] [IsCurveFunctionField Ω F'] [Fintype ι] {t : Ω}

theorem normal_level_valuation_bound (k : NormalLevelSubgroup) (Q : Place_1 Ω F') {f : F} (hf : f ≠ 0) :
    Q.valuation_pow_degree_le_of_total_degree_le (algebraMap F F' f) = Q.exists_integral_tuple_nonvanishing F * (Q.rank_preserving_evaluation_bound F).valuation_pow_degree_le_of_total_degree_le f := k.has_100.algebra_extension_condition_1 Ω F F' Q f hf

theorem place_extension_index_pos (k : NormalLevelSubgroup) (Q : Place_1 Ω F') : 0 < Q.exists_integral_tuple_nonvanishing F := by
  have hC := k.has_100
  have hp := (Q.rank_preserving_evaluation_bound F).homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
  have h1 := normal_level_valuation_bound k Q hp
  rw [(Q.rank_preserving_evaluation_bound F).rec_101 hC.algebraic_extension_condition_3, mul_one] at h1
  by_contra h0
  have he : Q.exists_integral_tuple_nonvanishing F = 0 := by omega
  rw [he, Nat.cast_zero] at h1
  have hφ : algebraMap F F' (Q.rank_preserving_evaluation_bound F).exists_bounded_homogeneous_reduction ≠ 0 := (map_ne_zero _).2 hp
  have h2 : Q.valuation_pow_degree_le_of_total_degree_le (algebraMap F F' (Q.rank_preserving_evaluation_bound F).exists_bounded_homogeneous_reduction⁻¹) = 0 := by
    rw [map_inv₀, Q.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 hφ, h1, neg_zero]
  have h3 : algebraMap F F' (Q.rank_preserving_evaluation_bound F).exists_bounded_homogeneous_reduction⁻¹ ∈ Q.R := (hC.field_algebra_condition_4 Ω F' Q _).2 (Or.inr h2.ge)
  have h4 : (Q.rank_preserving_evaluation_bound F).exists_bounded_homogeneous_reduction⁻¹ ∈ (Q.rank_preserving_evaluation_bound F).R := ValuationSubring.mem_comap.2 h3
  rcases (hC.field_algebra_condition_4 Ω F (Q.rank_preserving_evaluation_bound F) _).1 h4 with h5 | h5
  · exact inv_ne_zero hp h5
  · rw [(Q.rank_preserving_evaluation_bound F).valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 hp, (Q.rank_preserving_evaluation_bound F).rec_101 hC.algebraic_extension_condition_3] at h5
    omega

theorem valuation_bound_algebra_map (k : NormalLevelSubgroup) (Q : Place_1 Ω F') {n : ℤ} {f : F} (hf : (Q.rank_preserving_evaluation_bound F).finrank_le_sum_local_contributions n f) :
    Q.finrank_le_sum_local_contributions (Q.exists_integral_tuple_nonvanishing F * n) (algebraMap F F' f) := by
  rcases hf with h | h
  · left; rw [h, map_zero]
  · by_cases h0 : f = 0
    · left; rw [h0, map_zero]
    · right; rw [normal_level_valuation_bound k Q h0]; exact mul_le_mul_of_nonneg_left h (Int.natCast_nonneg _)

theorem val_algebra_map_eq (k : NormalLevelSubgroup) (Q : Place_1 Ω F') {f : F} (hf : (Q.rank_preserving_evaluation_bound F).finrank_le_sum_local_contributions 0 f) :
    Q.val (algebraMap F F' f) = (Q.rank_preserving_evaluation_bound F).val f := by
  have hC := k.has_100
  apply Q.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31
  have h1 := (Q.rank_preserving_evaluation_bound F).sub_residue_mem_next hC.field_extension_condition_31 hf
  rw [IsScalarTower.algebraMap_apply Ω F F', ← map_sub]
  have h2 := valuation_bound_algebra_map k Q h1
  have h3 : (1 : ℤ) ≤ (Q.exists_integral_tuple_nonvanishing F : ℤ) := by exact_mod_cast place_extension_index_pos k Q
  exact Q.place_order_antitone (by linarith) h2

theorem low_base_change (k : NormalLevelSubgroup) (pro_100 : Inv_100) (ht : TrivialPolynomialReduction L t) {s : ι → F} (hs : s ≠ 0) (Q : Place_1 Ω F') :
    low (algebraMap F F' ∘ s) Q = Q.exists_integral_tuple_nonvanishing F * low s (Q.rank_preserving_evaluation_bound F) := by
  obtain ⟨-, has_independent_restrictions, ⟨i, hi, e⟩, -⟩ := (pro_100 L Ω F t ht ι s hs).1 (Q.rank_preserving_evaluation_bound F)
  obtain ⟨-, h_loc_18139, ⟨i', hi', e'⟩, -⟩ := (pro_100 L Ω F' t ht ι _ (ring_hom_comp_ne_zero (algebraMap F F') hs)).1 Q
  have hr : (0 : ℤ) ≤ Q.exists_integral_tuple_nonvanishing F := Int.natCast_nonneg _
  have hi'0 : s i' ≠ 0 := fun h => hi' (by simp [h])
  apply le_antisymm
  · have := (h_loc_18139 i).resolve_left (by simpa using hi)
    rw [Function.comp_apply, normal_level_valuation_bound k Q hi, e] at this
    exact this
  · rw [← e', Function.comp_apply, normal_level_valuation_bound k Q hi'0]
    exact mul_le_mul_of_nonneg_left ((has_independent_restrictions i').resolve_left hi'0) hr

theorem derivation_matrix_base_change (k : NormalLevelSubgroup) (pro_100 : Inv_100) (ht : TrivialPolynomialReduction L t) {s : ι → F} (hs : s ≠ 0) (Q : Place_1 Ω F') :
    exists_linear_derivation_matrix Ω (algebraMap F F' ∘ s) Q = Q.exists_integral_tuple_nonvanishing F * exists_linear_derivation_matrix Ω s (Q.rank_preserving_evaluation_bound F) := by
  rw [((pro_100 L Ω F' t ht ι _ (ring_hom_comp_ne_zero (algebraMap F F') hs)).1 Q).1, ((pro_100 L Ω F t ht ι s hs).1 (Q.rank_preserving_evaluation_bound F)).1,
    low_base_change k pro_100 ht hs Q]
  ring

theorem pullback_vanishing_base_change (k : NormalLevelSubgroup) (pro_100 : Inv_100) (ht : TrivialPolynomialReduction L t) {s : ι → F} (hs : s ≠ 0) {σ : F} (hσ : σ ≠ 0)
    (Q : Place_1 Ω F') :
    homogeneous_pullback_vanishing Ω (algebraMap F F' ∘ s) (algebraMap F F' σ) Q = Q.exists_integral_tuple_nonvanishing F * homogeneous_pullback_vanishing Ω s σ (Q.rank_preserving_evaluation_bound F) := by
  have hh := ((pro_100 L Ω F t ht ι s hs).1 (Q.rank_preserving_evaluation_bound F)).1
  have hh' := ((pro_100 L Ω F' t ht ι _ (ring_hom_comp_ne_zero (algebraMap F F') hs)).1 Q).1
  simp only [homogeneous_pullback_vanishing, Finsupp.coe_add, Pi.add_apply, hh, hh', IntermediateFieldIndependence_2.holomorphic_order_eq_valuation_exponent k.has_100.algebraic_relation hσ,
    IntermediateFieldIndependence_2.holomorphic_order_eq_valuation_exponent k.has_100.algebraic_relation ((map_ne_zero (algebraMap F F')).2 hσ), normal_level_valuation_bound k Q hσ,
    low_base_change k pro_100 ht hs Q]
  ring

theorem column_factor_base_change (k : NormalLevelSubgroup) (pro_100 : Inv_100) (ht : TrivialPolynomialReduction L t) {s : ι → F} (hs : s ≠ 0) (Q : Place_1 Ω F') :
    ∃ c : Ω, c ≠ 0 ∧ ∀ b : Valuation Ω ℝ≥0, exists_column_choice_for_det_product (algebraMap F F' ∘ s) Q b = b c * exists_column_choice_for_det_product s (Q.rank_preserving_evaluation_bound F) b := by
  have hC := k.has_100
  obtain ⟨-, has_independent_restrictions, -⟩ := (pro_100 L Ω F t ht ι s hs).1 (Q.rank_preserving_evaluation_bound F)
  have hp := (Q.rank_preserving_evaluation_bound F).homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
  have hq := Q.homogeneous_reduction_ne_zero hC.algebraic_extension_condition_3
  have h_loc_3449 : algebraMap F F' (Q.rank_preserving_evaluation_bound F).exists_bounded_homogeneous_reduction ≠ 0 := (map_ne_zero _).2 hp
  obtain ⟨u, h_arg_6372⟩ : ∃ u, u = algebraMap F F' (Q.rank_preserving_evaluation_bound F).exists_bounded_homogeneous_reduction / Q.exists_bounded_homogeneous_reduction ^ (Q.exists_integral_tuple_nonvanishing F : ℤ) := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [h_arg_6372]; exact div_ne_zero h_loc_3449 (zpow_ne_zero _ hq)
  have hu : Q.valuation_pow_degree_le_of_total_degree_le u = 0 := by
    rw [h_arg_6372, Q.ord_div hC.intermediate_field_polynomial_condition_holds_6 h_loc_3449 (zpow_ne_zero _ hq), normal_level_valuation_bound k Q hp, (Q.rank_preserving_evaluation_bound F).rec_101 hC.algebraic_extension_condition_3,
      Q.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 hq, Q.rec_101 hC.algebraic_extension_condition_3]
    ring
  have hum : Q.valuation_pow_degree_le_of_total_degree_le (u ^ low s (Q.rank_preserving_evaluation_bound F)) = 0 := by rw [Q.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 hu0, hu, mul_zero]
  refine ⟨Q.val (u ^ low s (Q.rank_preserving_evaluation_bound F)),
    (Q.value_ne_zero_iff_order_eq_zero hC (zpow_ne_zero _ hu0) (Or.inr hum.ge)).2 hum, fun b => ?_⟩
  unfold exists_column_choice_for_det_product
  rw [low_base_change k pro_100 ht hs Q, Finset.mul_sup₀]
  refine Finset.sup_congr rfl fun i _ => ?_
  have hsi : (Q.rank_preserving_evaluation_bound F).finrank_le_sum_local_contributions 0 (s i / (Q.rank_preserving_evaluation_bound F).exists_bounded_homogeneous_reduction ^ low s (Q.rank_preserving_evaluation_bound F)) := by
    rcases has_independent_restrictions i with h | h
    · left; rw [h, zero_div]
    · by_cases h0 : s i = 0
      · left; rw [h0, zero_div]
      · right
        rw [(Q.rank_preserving_evaluation_bound F).ord_div hC.intermediate_field_polynomial_condition_holds_6 h0 (zpow_ne_zero _ hp), (Q.rank_preserving_evaluation_bound F).valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 hp,
          (Q.rank_preserving_evaluation_bound F).rec_101 hC.algebraic_extension_condition_3]
        linarith
  have key : (algebraMap F F' ∘ s) i / Q.exists_bounded_homogeneous_reduction ^ ((Q.exists_integral_tuple_nonvanishing F : ℤ) * low s (Q.rank_preserving_evaluation_bound F)) =
      algebraMap F F' (s i / (Q.rank_preserving_evaluation_bound F).exists_bounded_homogeneous_reduction ^ low s (Q.rank_preserving_evaluation_bound F)) * u ^ low s (Q.rank_preserving_evaluation_bound F) := by
    rw [h_arg_6372, Function.comp_apply, map_div₀, map_zpow₀, div_zpow, ← zpow_mul]
    field_simp
  have hg : Q.finrank_le_sum_local_contributions 0 (algebraMap F F' (s i / (Q.rank_preserving_evaluation_bound F).exists_bounded_homogeneous_reduction ^ low s (Q.rank_preserving_evaluation_bound F))) := by
    simpa using valuation_bound_algebra_map k Q hsi
  rw [key, Q.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 hg (Or.inr hum.ge), val_algebra_map_eq k Q hsi, map_mul]
  exact mul_comm _ _

theorem affine_height_restrict_place (k : NormalLevelSubgroup) (pro_100 : Inv_100) (ht : TrivialPolynomialReduction L t) {s : ι → F} (hs : s ≠ 0) (Q : Place_1 Ω F') :
    affineHeight_1 L (algebraMap F F' ∘ s) t Q = affineHeight_1 L s t (Q.rank_preserving_evaluation_bound F) := by
  obtain ⟨c, hc, hl⟩ := column_factor_base_change k pro_100 ht hs Q
  obtain ⟨-, -, -, eva_108, h_loc_20622, -⟩ := (pro_100 L Ω F t ht ι s hs).1 (Q.rank_preserving_evaluation_bound F)
  have hm := k.valuation_matrix_of_block_normal_form ht
  have hp := hm.product c hc
  unfold affineHeight_1
  have e : (fun b : AbsoluteValueExtensionPoint L t => eta_100 (exists_column_choice_for_det_product (algebraMap F F' ∘ s) Q b.1)) =
      (fun b : AbsoluteValueExtensionPoint L t => eta_100 (b.1 c)) + fun b : AbsoluteValueExtensionPoint L t => eta_100 (exists_column_choice_for_det_product s (Q.rank_preserving_evaluation_bound F) b.1) := by
    funext b
    rw [Pi.add_apply, hl b.1, val_131 ((map_ne_zero b.1).2 hc) (eva_108 b)]
  rw [e, hm.valuation_extension_condition_77.add _ _ hp.1 h_loc_20622, hp.2, zero_add]

theorem valuation_at_level_base_change (ly : valuation_subring_extension_along_embedding) {s : ι → F} (n : ℕ) (b : Valuation Ω ℝ≥0) {σ : F} (hσ : σ ≠ 0) :
    valuation_at_level (algebraMap F F' ∘ s) n b (algebraMap F F' σ) = valuation_at_level s n b σ := by
  unfold valuation_at_level
  congr 1
  ext r
  refine exists_congr fun c => and_congr_right fun hc => and_congr_right fun _ => ?_
  constructor
  · intro h V hV
    obtain ⟨V', hV'⟩ := ly F F' (algebraMap F F') V
    have h_mem_2338 : ∀ a, b a ≤ 1 → algebraMap Ω F' a ∈ V' := fun a ha => by
      rw [IsScalarTower.algebraMap_apply Ω F F', hV']; exact hV a ha
    obtain ⟨i, a', ha', e⟩ := h V' h_mem_2338
    have hsi : s i ^ n ≠ 0 := by
      intro h0
      apply hσ
      apply (algebraMap F F').injective
      rw [map_zero, e, Function.comp_apply, ← map_pow, h0, map_zero, mul_zero, smul_zero]
    have hc' : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
    have combined_constant_le : algebraMap Ω F' c ≠ 0 := (map_ne_zero _).2 hc
    have h_ne_zero_863 : algebraMap F F' (s i) ^ n ≠ 0 := by rw [← map_pow]; exact (map_ne_zero _).2 hsi
    refine ⟨i, σ / (algebraMap Ω F c * s i ^ n), ?_, ?_⟩
    · rw [← hV']
      have complex_linear_part_basis : algebraMap F F' (σ / (algebraMap Ω F c * s i ^ n)) = a' := by
        rw [map_div₀, e, map_mul, map_pow, ← IsScalarTower.algebraMap_apply, Algebra.smul_def,
          Function.comp_apply]
        field_simp
      rw [complex_linear_part_basis]; exact ha'
    · rw [Algebra.smul_def]
      field_simp
  · intro h V' hV'
    have hW : ∀ a, b a ≤ 1 → algebraMap Ω F a ∈ V'.comap (algebraMap F F') := fun a ha => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hV' a ha
    obtain ⟨i, a, ha, e⟩ := h _ hW
    refine ⟨i, algebraMap F F' a, ha, ?_⟩
    rw [e, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
    rfl

theorem sum_pullback_eq_finrank_mul (k : NormalLevelSubgroup) {R : Type} [CommRing R] (D : CartierDivisor Ω F) (D' : CartierDivisor Ω F')
    (hD : ∀ Q, D' Q = Q.exists_integral_tuple_nonvanishing F * D (Q.rank_preserving_evaluation_bound F)) (g : Place_1 Ω F → R) :
    D'.sum (fun Q n => (n : R) * g (Q.rank_preserving_evaluation_bound F)) = (finrank F F' : R) * D.sum (fun P n => (n : R) * g P) := by
  choose S hS hsum using fun P : Place_1 Ω F => k.has_100.finite_coefficient_condition Ω F F' P
  have hsub : D'.support ⊆ D.support.biUnion S := by
    intro Q hQ
    rw [Finsupp.mem_support_iff, hD] at hQ
    rw [Finset.mem_biUnion]
    exact ⟨Q.rank_preserving_evaluation_bound F, Finsupp.mem_support_iff.2 fun h => hQ (by rw [h, mul_zero]), (hS _ Q).1 rfl⟩
  rw [Finsupp.sum_of_support_subset D' hsub _ (fun _ _ => by simp), Finset.sum_biUnion]
  · rw [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    have e : ∀ Q ∈ S P, (D' Q : R) * g (Q.rank_preserving_evaluation_bound F) = (Q.exists_integral_tuple_nonvanishing F : R) * ((D P : R) * g P) := by
      intro Q hQ
      have hb := (hS P Q).2 hQ
      rw [hD, hb]
      push_cast
      ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, ← Nat.cast_sum, hsum P]
  · intro P _ P' _ eva_108
    exact Finset.disjoint_left.2 fun Q h1 h2 => eva_108 (((hS P Q).2 h1).symm.trans ((hS P' Q).2 h2))

theorem counting_parameters_base_change (k : NormalLevelSubgroup) (pro_100 : Inv_100) (ly : valuation_subring_extension_along_embedding) (ht : TrivialPolynomialReduction L t) {κ : Type} [Fintype κ] {s : ι → F}
    {s' : κ → F} (hs : s ≠ 0) (hs' : s' ≠ 0) {σ : F} (hσ : σ ≠ 0) :
    exists_exponential_counting_parameters L t (algebraMap F F' ∘ s') (algebraMap F F' ∘ s) (algebraMap F F' σ) = finrank F F' * exists_exponential_counting_parameters L t s' s σ := by
  have h1 : (homogeneous_pullback_vanishing Ω (algebraMap F F' ∘ s) (algebraMap F F' σ)).sum
      (fun Q n => (n : ℝ) * affineHeight_1 L (algebraMap F F' ∘ s') t Q) =
      (finrank F F' : ℝ) * (homogeneous_pullback_vanishing Ω s σ).sum (fun P n => (n : ℝ) * affineHeight_1 L s' t P) := by
    rw [← sum_pullback_eq_finrank_mul k (homogeneous_pullback_vanishing Ω s σ) (homogeneous_pullback_vanishing Ω (algebraMap F F' ∘ s) (algebraMap F F' σ)) (pullback_vanishing_base_change k pro_100 ht hs hσ)
      (affineHeight_1 L s' t)]
    exact Finsupp.sum_congr fun Q _ => by simp only [affine_height_restrict_place k pro_100 ht hs' Q]
  have h2 : (exists_linear_derivation_matrix Ω (algebraMap F F' ∘ s')).finrank_adjoin_le_card_of_galois_labels = finrank F F' * (exists_linear_derivation_matrix Ω s').finrank_adjoin_le_card_of_galois_labels := by
    have := sum_pullback_eq_finrank_mul k (R := ℤ) (exists_linear_derivation_matrix Ω s') (exists_linear_derivation_matrix Ω (algebraMap F F' ∘ s')) (derivation_matrix_base_change k pro_100 ht hs') fun _ => 1
    simpa [CartierDivisor.finrank_adjoin_le_card_of_galois_labels] using this
  have h3 : bivariate_polynomial_size (fun b : AbsoluteValueExtensionPoint L t => valuation_at_level (algebraMap F F' ∘ s) 1 b.1) (algebraMap F F' σ) =
      bivariate_polynomial_size (fun b : AbsoluteValueExtensionPoint L t => valuation_at_level s 1 b.1) σ := by
    unfold bivariate_polynomial_size
    congr 1
    funext b
    exact congrArg eta_100 (valuation_at_level_base_change ly 1 b.1 hσ)
  unfold exists_exponential_counting_parameters
  rw [h1, h2, h3]
  push_cast
  ring

end h_arg_1834

theorem intermediate_field_condition_holds_9 : intermediate_field_condition_12 := by
  intro k pro_100 ly L Ω F _ _ _ _ _ _ t ht F' _ _ _ j y hy
  have hC := k.has_100
  letI : Algebra F F' := j.toRingHom.toAlgebra
  haveI : IsScalarTower Ω F F' := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  have hnc : ∀ c : Ω, y ≠ algebraMap Ω F c := fun c h => hy (by rw [h]; exact isAlgebraic_algebraMap c)
  have h_loc_5992 : ∀ c : Ω, j y ≠ algebraMap Ω F' c := fun c h =>
    hnc c (j.toRingHom.injective (h.trans (j.commutes c).symm))
  haveI hfy : FiniteDimensional Ω⟮y⟯ F := (hC.divisor_degree_1 Ω F y hnc).1
  haveI hfy' : FiniteDimensional Ω⟮j y⟯ F' := (hC.divisor_degree_1 Ω F' (j y) h_loc_5992).1
  haveI : FiniteDimensional F F' := by
    have hle : Ω⟮j y⟯ ≤ j.fieldRange := IntermediateField.adjoin_simple_le_iff.2 (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
    let B := Module.finBasis Ω⟮j y⟯ F'
    refine ⟨⟨Finset.univ.image B, eq_top_iff.2 fun v _ => ?_⟩⟩
    rw [← B.sum_repr v]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨f, hf⟩ := AlgHom.mem_fieldRange.1 (hle (B.repr v i).2)
    have e : (B.repr v i) • B i = f • B i := by
      rw [Algebra.smul_def, Algebra.smul_def, IntermediateField.algebraMap_apply, ← hf]
      rfl
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  refine ⟨finrank F F', Module.finrank_pos, ?_, fun ι _ s hs => ⟨fun Q => ⟨Q.rank_preserving_evaluation_bound F, affine_height_restrict_place k pro_100 ht hs Q⟩,
    fun κ _ s' σ hs' hσ => counting_parameters_base_change k pro_100 ly ht hs hs' hσ⟩⟩
  letI : Algebra Ω⟮y⟯ F' := ((algebraMap F F').comp (algebraMap Ω⟮y⟯ F)).toAlgebra
  haveI : IsScalarTower Ω⟮y⟯ F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have is_unit_of_matrix_base_change : Ω⟮y⟯.map j = Ω⟮j y⟯ := by rw [IntermediateField.adjoin_map, Set.image_singleton]
  let i : Ω⟮y⟯ ≃+* Ω⟮j y⟯ :=
    ((IntermediateField.equivMap Ω⟮y⟯ j).trans (IntermediateField.equivOfEq is_unit_of_matrix_base_change)).toRingEquiv
  have e1 : finrank Ω⟮y⟯ F' = finrank Ω⟮j y⟯ F' :=
    Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl F') (by ext x; rfl)
  rw [← e1, ← Module.finrank_mul_finrank (F := Ω⟮y⟯) (K := F) (A := F'), mul_comm]

end w_arith.ValuedFieldExtensions_5.Inter
