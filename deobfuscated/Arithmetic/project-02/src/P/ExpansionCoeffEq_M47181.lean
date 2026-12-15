import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

section Helpers

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem valuation_exponent_zero_1 (P : Place_1 k F) : P.valuation_pow_degree_le_of_total_degree_le 0 = 0 := by
  have h_loc_4613 : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ :=
    Set.eq_univ_of_forall fun n => ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  have hnot : ¬ BddAbove (Set.univ : Set ℕ) := not_bddAbove_univ
  unfold Place_1.valuation_pow_degree_le_of_total_degree_le Place_1.valuation_index
  rw [h_loc_4613, Nat.sSup_of_not_bddAbove hnot]
  simp

private theorem expansion_coeff_eq_1 (P : Place_1 k F) (z f : F) (i : ℤ) :
    (P.exists_dual_tangent_expansion z f).coeff i = P.exists_nonzero_coeff_expansion z i f := by
  have h : (Function.support fun i => P.exists_nonzero_coeff_expansion z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.valuation_pow_degree_le_of_total_degree_le f, ?_⟩).isPWO
    intro i hi
    by_contra hlt
    exact hi (by simp [Place_1.exists_nonzero_coeff_expansion, lt_of_not_ge hlt])
  simp [Place_1.exists_dual_tangent_expansion, h]

private theorem order_expansion_eq_place_order [IsCurveFunctionField k F] (hmul : intermediate_field_polynomial_condition_52) (hconst : place_order_of_nonzero_constant_eq_zero) (P : Place_1 k F)
    (z : F) (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.exists_dual_tangent_expansion z f) {f : F} (hf : f ≠ 0) :
    (φ f).order = P.valuation_pow_degree_le_of_total_degree_le f := by
  have low : ∀ g : F, g ≠ 0 → P.valuation_pow_degree_le_of_total_degree_le g ≤ (φ g).order := by
    intro g hg
    have eva_108 : φ g ≠ 0 := (map_ne_zero φ).mpr hg
    by_contra hlt
    push Not at hlt
    have hc : (φ g).coeff (φ g).order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.mp eva_108
    have h_loc_16179 : ∀ i, (φ g).coeff i = P.exists_nonzero_coeff_expansion z i g := fun i => by rw [hφ g, expansion_coeff_eq_1]
    rw [h_loc_16179] at hc
    exact hc (by simp [Place_1.exists_nonzero_coeff_expansion, hlt])
  have hsum : P.valuation_pow_degree_le_of_total_degree_le f + P.valuation_pow_degree_le_of_total_degree_le f⁻¹ = 0 := by
    rw [← hmul k F P f f⁻¹ hf (inv_ne_zero hf), mul_inv_cancel₀ hf, ← map_one (algebraMap k F)]
    exact hconst k F P 1 one_ne_zero
  have horder : (φ f).order + (φ f⁻¹).order = 0 := by
    rw [← HahnSeries.order_mul ((map_ne_zero φ).mpr hf) ((map_ne_zero φ).mpr (inv_ne_zero hf)),
      ← map_mul, mul_inv_cancel₀ hf, map_one, HahnSeries.order_one]
  have h1 := low f hf
  have h2 := low f⁻¹ (inv_ne_zero hf)
  omega

private def derivation_over_constant_field {E : Type} [Field E] [Algebra k E] (A : Derivation ℤ E E)
    (h : ∀ c : k, A (algebraMap k E c) = 0) : Derivation k E E where
  toFun := A
  map_add' := A.map_add
  map_smul' c e := by
    simp only [RingHom.id_apply, Algebra.smul_def, A.leibniz, h, Algebra.algebraMap_self,
      mul_zero, add_zero]
  map_one_eq_zero' := A.map_one_eq_zero
  leibniz' := A.leibniz

end Helpers

section Local

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F] [IsCurveFunctionField k E]

private theorem frame_derivation_extension (hmul : intermediate_field_polynomial_condition_52) (hconst : place_order_of_nonzero_constant_eq_zero) (hmem : intermediate_field_polynomial_principle)
    (h_arg_4735 : polynomial_extension_condition_13) (h_loc_2301 : valuation_scaling_in_finite_extensions) (h_arg_3567 : interpolation_polynomial_descent_condition) (parabolic_lie_automorphism_exp_of_nilpotent_ad : field_polynomial_condition_3)
    (has_deriv_at_radial_eval : extension_polynomial_criterion) (h_loc_20156 : Frame k F) (h_loc_18168 : Frame k E)
    (hD : ∀ f : F, h_loc_18168.D (algebraMap F E f) = algebraMap F E (h_loc_20156.D f)) (Q : Place_1 k E) :
    h_loc_18168.K Q = (Q.exists_integral_tuple_nonvanishing F : ℤ) * h_loc_20156.K (Q.rank_preserving_evaluation_bound F) + Q.exists_integral_tuple_nonvanishing F - 1 := by
  have : CharZero k := IsCurveFunctionField.field_identity_eq (F := F)
  obtain ⟨t, ht⟩ := h_arg_4735 k F (Q.rank_preserving_evaluation_bound F)
  obtain ⟨w, hw⟩ := h_arg_4735 k E Q
  have exc_101 : t ≠ 0 := by
    rintro rfl
    rw [valuation_exponent_zero_1] at ht
    exact zero_ne_one ht
  have hte : Q.valuation_pow_degree_le_of_total_degree_le (algebraMap F E t) = Q.exists_integral_tuple_nonvanishing F := by rw [h_loc_2301 k F E Q t exc_101, ht, mul_one]
  have hpos : 0 < (Q.exists_integral_tuple_nonvanishing F : ℤ) := by
    have hsum : (Q.rank_preserving_evaluation_bound F).valuation_pow_degree_le_of_total_degree_le t + (Q.rank_preserving_evaluation_bound F).valuation_pow_degree_le_of_total_degree_le t⁻¹ = 0 := by
      rw [← hmul k F _ t t⁻¹ exc_101 (inv_ne_zero exc_101), mul_inv_cancel₀ exc_101,
        ← map_one (algebraMap k F)]
      exact hconst k F _ 1 one_ne_zero
    have hinv : Q.valuation_pow_degree_le_of_total_degree_le (algebraMap F E t⁻¹) = -(Q.exists_integral_tuple_nonvanishing F : ℤ) := by
      rw [h_loc_2301 k F E Q t⁻¹ (inv_ne_zero exc_101)]
      have h1 : (Q.rank_preserving_evaluation_bound F).valuation_pow_degree_le_of_total_degree_le t⁻¹ = -1 := by linarith
      rw [h1]
      ring
    have h_loc_21948 : t⁻¹ ∉ (Q.rank_preserving_evaluation_bound F).R := by
      rw [hmem k F _ t⁻¹]
      rintro (h | h)
      · exact inv_ne_zero exc_101 h
      · linarith
    have h_loc_22283 : ¬ Q.finrank_le_sum_local_contributions 0 (algebraMap F E t⁻¹) := by
      rw [← hmem k E Q]
      exact fun h => h_loc_21948 (ValuationSubring.mem_comap.mpr h)
    simp only [Place_1.finrank_le_sum_local_contributions, not_or, not_le] at h_loc_22283
    linarith [h_loc_22283.2]
  obtain ⟨φ, hφ, -⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad k E Q w hw
  have h_loc_16179 : ∀ f i, (φ f).coeff i = Q.exists_nonzero_coeff_expansion w i f := fun f i => by rw [hφ, expansion_coeff_eq_1]
  have hb : ∀ c : k, (h_loc_18168.D.restrictScalars ℤ) (algebraMap k E c) =
      algebraMap k E ((0 : Derivation ℤ k k) c) := by
    intro c
    simp
  have complex_function_pairing : ∀ (f : E) (i : ℤ), Q.exists_nonzero_coeff_expansion w i (h_loc_18168.D f) =
      ∑ j ∈ Finset.Icc (Q.valuation_pow_degree_le_of_total_degree_le (h_loc_18168.D w)) (i + 1 - Q.valuation_pow_degree_le_of_total_degree_le f),
        Q.exists_nonzero_coeff_expansion w j (h_loc_18168.D w) * ((i - j + 1 : ℤ) : k) * Q.exists_nonzero_coeff_expansion w (i - j + 1) f := by
    intro f i
    have h := (has_deriv_at_radial_eval k E Q w (h_loc_18168.D.restrictScalars ℤ) 0 hw hb).2 f i
    simpa only [Derivation.restrictScalars_apply, Derivation.zero_apply, zero_add] using h
  have h_le_1648 : h_loc_18168.D w ≠ 0 := by
    intro h0
    have szp_100 : ∀ i, (φ (h_loc_18168.D h_loc_18168.x)).coeff i = 0 := by
      intro i
      rw [h_loc_16179, complex_function_pairing, h0]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← h_loc_16179, map_zero, HahnSeries.coeff_zero, zero_mul, zero_mul]
    have h1 : φ (h_loc_18168.D h_loc_18168.x) = 0 := HahnSeries.ext (funext szp_100)
    rw [h_loc_18168.hD, map_one] at h1
    exact one_ne_zero h1
  have hlead : ∀ f : E, f ≠ 0 → Q.exists_nonzero_coeff_expansion w (Q.valuation_pow_degree_le_of_total_degree_le f) f ≠ 0 := by
    intro f hf
    rw [← h_loc_16179, ← order_expansion_eq_place_order hmul hconst Q w φ hφ hf]
    exact mt HahnSeries.coeff_order_eq_zero.mp ((map_ne_zero φ).mpr hf)
  have h_ne_zero_634 : algebraMap F E t ≠ 0 := (map_ne_zero _).mpr exc_101
  have hei_109 : ∀ i < Q.valuation_pow_degree_le_of_total_degree_le (h_loc_18168.D w) + Q.exists_integral_tuple_nonvanishing F - 1, Q.exists_nonzero_coeff_expansion w i (h_loc_18168.D (algebraMap F E t)) = 0 := by
    intro i hi
    rw [complex_function_pairing, hte, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have hat : Q.exists_nonzero_coeff_expansion w (Q.valuation_pow_degree_le_of_total_degree_le (h_loc_18168.D w) + Q.exists_integral_tuple_nonvanishing F - 1) (h_loc_18168.D (algebraMap F E t)) ≠ 0 := by
    rw [complex_function_pairing, hte, show Q.valuation_pow_degree_le_of_total_degree_le (h_loc_18168.D w) + (Q.exists_integral_tuple_nonvanishing F : ℤ) - 1 + 1 - Q.exists_integral_tuple_nonvanishing F = Q.valuation_pow_degree_le_of_total_degree_le (h_loc_18168.D w) by ring,
      Finset.Icc_self, Finset.sum_singleton,
      show Q.valuation_pow_degree_le_of_total_degree_le (h_loc_18168.D w) + (Q.exists_integral_tuple_nonvanishing F : ℤ) - 1 - Q.valuation_pow_degree_le_of_total_degree_le (h_loc_18168.D w) + 1 = Q.exists_integral_tuple_nonvanishing F by ring]
    refine mul_ne_zero (mul_ne_zero (hlead _ h_le_1648) ?_) ?_
    · have eva_108 : Q.exists_integral_tuple_nonvanishing F ≠ 0 := by omega
      exact_mod_cast eva_108
    · rw [← hte]
      exact hlead _ h_ne_zero_634
  have adj_101 : h_loc_18168.D (algebraMap F E t) ≠ 0 := by
    intro h0
    rw [h0, ← h_loc_16179, map_zero, HahnSeries.coeff_zero] at hat
    exact hat rfl
  have h_loc_15764 : Q.valuation_pow_degree_le_of_total_degree_le (h_loc_18168.D (algebraMap F E t)) = Q.valuation_pow_degree_le_of_total_degree_le (h_loc_18168.D w) + Q.exists_integral_tuple_nonvanishing F - 1 := by
    rw [← order_expansion_eq_place_order hmul hconst Q w φ hφ adj_101]
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rwa [h_loc_16179])) ?_
    by_contra hlt
    push Not at hlt
    exact mt HahnSeries.coeff_order_eq_zero.mp ((map_ne_zero φ).mpr adj_101)
      (by rw [h_loc_16179]; exact hei_109 _ hlt)
  have h_loc_7755 : h_loc_20156.D t ≠ 0 := fun h => adj_101 (by rw [hD, h, map_zero])
  have h_loc_8270 : Q.valuation_pow_degree_le_of_total_degree_le (h_loc_18168.D (algebraMap F E t)) = Q.exists_integral_tuple_nonvanishing F * (Q.rank_preserving_evaluation_bound F).valuation_pow_degree_le_of_total_degree_le (h_loc_20156.D t) := by
    rw [hD]
    exact h_loc_2301 k F E Q _ h_loc_7755
  rw [h_arg_3567 k E h_loc_18168 Q w hw, h_arg_3567 k F h_loc_20156 _ t ht]
  linear_combination h_loc_15764 - h_loc_8270

end Local

theorem valuation_restriction_criterion : valuation_comparison_condition_51 := by
  intro hsum h_loc_2301 h_loc_4770 h_arg_3567 hframe ring_hom_ext_of_surjective_mod _ h_le_5514 h_loc_21137 hmul _ hconst hmem h_arg_4735 _ k F E
    _ _ _ _ _ _ _ _ _ _
  have : CharZero k := IsCurveFunctionField.field_identity_eq (F := F)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨x, hx, -⟩ := IsCurveFunctionField.group_scheme_of_fiber_conditions (k := k) (F := F)
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hne_103⟩ := hframe k F x hxc
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  obtain ⟨A, hA, -⟩ := ring_hom_ext_of_surjective_mod F E (D.restrictScalars ℤ)
  have h_loc_2316 : ∀ c : k, A (algebraMap k E c) = 0 := by
    intro c
    rw [IsScalarTower.algebraMap_apply k F E, hA]
    simp
  let h_loc_20156 : Frame k F := ⟨x, D, hne_103⟩
  let h_loc_18168 : Frame k E := ⟨algebraMap F E x, derivation_over_constant_field A h_loc_2316, by
    change A (algebraMap F E x) = 1
    rw [hA, Derivation.restrictScalars_apply, hne_103, map_one]⟩
  have hD : ∀ f : F, h_loc_18168.D (algebraMap F E f) = algebraMap F E (h_loc_20156.D f) := fun f => hA f
  have hloc : ∀ Q : Place_1 k E, h_loc_18168.K Q = (Q.exists_integral_tuple_nonvanishing F : ℤ) * h_loc_20156.K (Q.rank_preserving_evaluation_bound F) + Q.exists_integral_tuple_nonvanishing F - 1 :=
    frame_derivation_extension hmul hconst hmem h_arg_4735 h_loc_2301 h_arg_3567 h_loc_21137 h_le_5514 h_loc_20156 h_loc_18168 hD
  choose T hT h_loc_14135 using fun P : Place_1 k F => hsum k F E P
  have hU : ∀ Q : Place_1 k E, Q ∉ h_loc_20156.K.support.biUnion T → h_loc_20156.K (Q.rank_preserving_evaluation_bound F) = 0 := by
    intro Q hQ
    by_contra h
    exact hQ (Finset.mem_biUnion.mpr ⟨_, Finsupp.mem_support_iff.mpr h, (hT _ Q).mp rfl⟩)
  refine ⟨h_loc_18168.K.support ∪ h_loc_20156.K.support.biUnion T, fun Q hQ => ?_, ?_⟩
  · rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff] at hQ
    have h := hloc Q
    rw [hQ.1, hU Q hQ.2] at h
    omega
  · have h_loc_13957 : h_loc_18168.K.finrank_adjoin_le_card_of_galois_labels = ∑ Q ∈ h_loc_18168.K.support ∪ h_loc_20156.K.support.biUnion T, h_loc_18168.K Q :=
      Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (fun _ _ => rfl)
    have h_loc_23264 : h_loc_20156.K.finrank_adjoin_le_card_of_galois_labels = ∑ P ∈ h_loc_20156.K.support, h_loc_20156.K P := rfl
    rw [Finset.sum_congr rfl (fun Q _ => hloc Q)] at h_loc_13957
    simp only [add_sub_assoc] at h_loc_13957
    rw [Finset.sum_add_distrib] at h_loc_13957
    have hdisj : Set.PairwiseDisjoint (h_loc_20156.K.support : Set (Place_1 k F)) T := by
      intro P _ P' _ eva_108
      exact Finset.disjoint_left.mpr fun Q h1 h2 =>
        eva_108 (((hT P Q).mpr h1).symm.trans ((hT P' Q).mpr h2))
    have h_loc_3471 : ∑ Q ∈ h_loc_18168.K.support ∪ h_loc_20156.K.support.biUnion T,
        (Q.exists_integral_tuple_nonvanishing F : ℤ) * h_loc_20156.K (Q.rank_preserving_evaluation_bound F) = Module.finrank F E * h_loc_20156.K.finrank_adjoin_le_card_of_galois_labels := by
      rw [← Finset.sum_subset Finset.subset_union_right
        (fun Q _ hQ => by rw [hU Q hQ, mul_zero]), Finset.sum_biUnion hdisj, h_loc_23264, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.sum_congr rfl (fun Q hQ => by rw [(hT P Q).mpr hQ] :
          ∀ Q ∈ T P, (Q.exists_integral_tuple_nonvanishing F : ℤ) * h_loc_20156.K (Q.rank_preserving_evaluation_bound F) = (Q.exists_integral_tuple_nonvanishing F : ℤ) * h_loc_20156.K P),
        ← Finset.sum_mul, ← Nat.cast_sum, h_loc_14135 P]
    linear_combination -h_loc_4770 k E h_loc_18168 + h_loc_13957 + h_loc_3471 + (Module.finrank F E : ℤ) * h_loc_4770 k F h_loc_20156

end w_arith.IntermediateFieldIndependence_2
