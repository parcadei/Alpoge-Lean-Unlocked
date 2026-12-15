import P.ResidueBasisLifts_M35447
import P.ResidueCongrMul_M50120
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.FinsuppRestriction

open w_arith.IntermediateFieldIndependence_2

section Regular

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsCurveFunctionField K L]

theorem frame_value_nonneg (hL : Bou_101) (Y : Frame K L) (P : Place_1 K L) (hx : P.finrank_le_sum_local_contributions 0 Y.x) :
    0 ≤ Y.K P := by
  have hM := hL.intermediate_field_polynomial_condition_holds_6
  have hz := P.rec_101 hL.algebraic_extension_condition_3
  have h_loc_8439 := P.homogeneous_reduction_ne_zero hL.algebraic_extension_condition_3
  have h_loc_21352 := hL.field_extension_condition_11 K L Y P P.exists_bounded_homogeneous_reduction hz
  by_contra hneg
  replace hneg := not_le.mp hneg
  have hDz : P.finrank_le_sum_local_contributions 0 (Y.D P.exists_bounded_homogeneous_reduction) := Or.inr (by omega)
  have h_le_267 : ∀ f ∈ P.R, Y.D f ∈ P.R := by
    have h := (hL.field_finset_condition K L P P.exists_bounded_homogeneous_reduction (Y.D.restrictScalars ℤ) 0 hz (fun c => by simp)).1
    exact fun f hf => h.mpr ((hL.field_algebra_condition_4 K L P _).mpr hDz) f hf
  have h_loc_2426 : ∀ f, P.finrank_le_sum_local_contributions 0 f → P.finrank_le_sum_local_contributions 0 (Y.D f) := fun f hf =>
    (hL.field_algebra_condition_4 K L P _).mp (h_le_267 f ((hL.field_algebra_condition_4 K L P f).mpr hf))
  set t := Y.x - algebraMap K L (P.val Y.x) with ht
  have mem_base_of_mem_dvr_localizations : P.finrank_le_sum_local_contributions 1 t := P.sub_residue_mem_next hL.field_extension_condition_31 hx
  have h_loc_9617 : Y.D t = 1 := by rw [ht, map_sub, Y.hD, Y.D.map_algebraMap, sub_zero]
  have exc_101 : t ≠ 0 := fun h => by rw [h, map_zero] at h_loc_9617; exact zero_ne_one h_loc_9617
  have h_loc_11950 : 1 ≤ P.valuation_pow_degree_le_of_total_degree_le t := mem_base_of_mem_dvr_localizations.resolve_left exc_101
  rcases h_loc_11950.lt_or_eq with h2 | h1
  ·
    set w := t / P.exists_bounded_homogeneous_reduction with hw
    have hw0 : w ≠ 0 := div_ne_zero exc_101 h_loc_8439
    have hw1 : P.finrank_le_sum_local_contributions 1 w := Or.inr (by rw [hw, P.ord_div hM exc_101 h_loc_8439, hz]; omega)
    have hlo_166 : t = P.exists_bounded_homogeneous_reduction * w := by rw [hw]; field_simp
    have hsum : P.finrank_le_sum_local_contributions 1 (P.exists_bounded_homogeneous_reduction • Y.D w + w • Y.D P.exists_bounded_homogeneous_reduction) := by
      refine hL.to_add_valuation_1 K L P 1 _ _ ?_ ?_
      · simpa using P.place_bound_const_mul hM (Or.inr hz.ge : P.finrank_le_sum_local_contributions 1 P.exists_bounded_homogeneous_reduction) (h_loc_2426 w (P.place_order_antitone (by norm_num) hw1))
      · simpa using P.place_bound_const_mul hM hw1 hDz
    rw [← Derivation.leibniz, ← hlo_166, h_loc_9617] at hsum
    rcases hsum with h | h
    · exact one_ne_zero h
    · rw [P.neighborhood_condition_prod hM] at h
      omega
  ·
    have h := hL.field_extension_condition_11 K L Y P t h1.symm
    rw [h_loc_9617, P.neighborhood_condition_prod hM] at h
    omega

end Regular

section Ext

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] {i : k →+* k'} {j : F →+* F'}

theorem exists_derivation_apply_eq_one_1 (hA : exists_compatible_derivation_base_change) (hE : GeneratingFieldBaseChange i j) (X : Frame k F) :
    ∃ D' : Derivation k' F' F', ∀ f, D' (j f) = j (X.D f) := by
  obtain ⟨-, -, -, -, -, -, -, h_loc_4808⟩ := hA k F k' F' i j hE
  obtain ⟨a, ha, hj⟩ := h_loc_4808 0 (X.D.restrictScalars ℤ) 0 (fun c => by simp) (fun c => by simp)
  have h0 : ∀ c, a (algebraMap k' F' c) = 0 := fun c => by rw [ha c]; simp
  refine ⟨{ toFun := a
            map_add' := map_add a
            map_smul' := fun c f => by
              simp only [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz, h0,
                Algebra.algebraMap_self, mul_zero, add_zero]
            map_one_eq_zero' := a.map_one_eq_zero
            leibniz' := a.leibniz }, fun f => ?_⟩
  exact (hj f).trans (by simp)

omit [IsAlgClosed k'] in
theorem canonical_divisor_coeff_eq (hL : Bou_101) [IsCurveFunctionField k' F'] (X : Frame k F) (X' : Frame k' F')
    (hD : ∀ f, X'.D (j f) = j (X.D f)) (P : Place_1 k F) (P' : Place_1 k' F')
    (h : ∀ f, P'.valuation_pow_degree_le_of_total_degree_le (j f) = P.valuation_pow_degree_le_of_total_degree_le f) : X'.K P' = X.K P := by
  have hz := P.rec_101 hL.algebraic_extension_condition_3
  have hz' : P'.valuation_pow_degree_le_of_total_degree_le (j P.exists_bounded_homogeneous_reduction) = 1 := by rw [h, hz]
  rw [hL.field_extension_condition_11 k' F' X' P' _ hz', hL.field_extension_condition_11 k F X P _ hz, hD, h]

theorem canonical_order_zero_of_local_map (hL : Bou_101) (hA : exists_compatible_derivation_base_change) (hE : GeneratingFieldBaseChange i j) (X : Frame k F)
    (X' : Frame k' F') (hx : X'.x = j X.x) (hD : ∀ f, X'.D (j f) = j (X.D f)) (P' : Place_1 k' F')
    (h : ∀ f, P'.finrank_le_sum_local_contributions 0 (j f)) : X'.K P' = 0 := by
  obtain ⟨hC', hg, -, -, hPl, h_loc_14659, -, -⟩ := hA k F k' F' i j hE
  have := hC'
  have hM := hL.intermediate_field_polynomial_condition_holds_6
  have h_loc_23301 : ∀ P : Place_1 k F, ∃ Q : Place_1 k' F', (∀ f, Q.valuation_pow_degree_le_of_total_degree_le (j f) = P.valuation_pow_degree_le_of_total_degree_le f) ∧
      ∀ Q' : Place_1 k' F', (∀ f, Q'.valuation_pow_degree_le_of_total_degree_le (j f) = P.valuation_pow_degree_le_of_total_degree_le f) → Q' = Q := h_loc_14659
  choose φ hφ hu using h_loc_23301
  have hinj : Function.Injective φ := by
    intro P Q hPQ
    apply Place_1.function_ext
    ext f
    have hf : P.valuation_pow_degree_le_of_total_degree_le f = Q.valuation_pow_degree_le_of_total_degree_le f := by rw [← hφ P f, ← hφ Q f, hPQ]
    rw [hL.field_algebra_condition_4 k F P f, hL.field_algebra_condition_4 k F Q f]
    simp only [Place_1.finrank_le_sum_local_contributions, hf]
  have hnon : ∀ Q : Place_1 k' F', Q ∉ Set.range φ → 0 ≤ X'.K Q := by
    intro Q hQ
    rcases hPl Q with ⟨P, hP⟩ | one_sub_commutes_ad
    · exact absurd ⟨P, (hu P Q hP).symm⟩ hQ
    · exact frame_value_nonneg hL X' Q (by rw [hx]; exact one_sub_commutes_ad X.x)
  have over_object : ∀ P, X'.K (φ P) = X.K P := fun P => canonical_divisor_coeff_eq hL X X' hD P (φ P) (hφ P)
  set N : CartierDivisor k' F' := X'.K - Finsupp.mapDomain φ X.K with hN
  have lie_103 : ∀ Q, 0 ≤ N Q := by
    intro Q
    by_cases hQ : Q ∈ Set.range φ
    · obtain ⟨P, rfl⟩ := hQ
      simp [hN, Finsupp.mapDomain_apply_of_injective hinj, over_object]
    · simp [hN, Finsupp.mapDomain_of_notMem_range _ _ hQ, hnon Q hQ]
  have exists_weighted_homogeneous_monic_relation : N.finrank_adjoin_le_card_of_galois_labels = 0 := by
    rw [hN, CartierDivisor.total_degree_aeval_le_of_affine_1, hL.algebraic_extension_condition_2 k' F' X', hg, ← hL.algebraic_extension_condition_2 k F X]
    unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact sub_self _
  have hs : ∑ Q ∈ N.support, N Q = 0 := exists_weighted_homogeneous_monic_relation
  have h_loc_25007 : ∀ Q, N Q = 0 := by
    intro Q
    by_contra hQ
    exact hQ ((Finset.sum_eq_zero_iff_of_nonneg fun Q _ => lie_103 Q).mp hs Q
      (Finsupp.mem_support_iff.mpr hQ))
  have hP' : P' ∉ Set.range φ := by
    rintro ⟨P, rfl⟩
    have hp0 := P.homogeneous_reduction_ne_zero hL.algebraic_extension_condition_3
    rcases h P.exists_bounded_homogeneous_reduction⁻¹ with h0 | h0
    · exact inv_ne_zero hp0 ((map_eq_zero j).mp h0)
    · rw [hφ, P.valuation_exponent_inv_3 hM hp0, P.rec_101 hL.algebraic_extension_condition_3] at h0
      omega
  simpa [hN, Finsupp.mapDomain_of_notMem_range _ _ hP'] using h_loc_25007 P'

end Ext

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.FinsuppRestriction

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

open w_arith.IntermediateFieldIndependence_2 FinsuppRestriction

theorem intermediate_field_polynomial_evaluation_holds : intermediate_field_polynomial_evaluation := by
  intro hL hA k F k' F' _ _ _ _ _ _ _ _ i j hE X
  obtain ⟨hC', -, -, -, -, -, h_le_2234, -⟩ := hA k F k' F' i j hE
  have := hC'
  obtain ⟨D', hD'⟩ := exists_derivation_apply_eq_one_1 hA hE X
  let X' : Frame k' F' := ⟨j X.x, D', by rw [hD', X.hD, map_one]⟩
  refine ⟨X', rfl, hD', fun n => ?_⟩
  refine h_le_2234 (n • X.K + 0) (n • X'.K + 0) (fun P P' h => ?_) (fun P' h => ?_)
  · simp [canonical_divisor_coeff_eq hL X X' hD' P P' h]
  · simp [canonical_order_zero_of_local_map hL hA hE X X' rfl hD' P' h]

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
