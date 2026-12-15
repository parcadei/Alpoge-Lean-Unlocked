module
public import P.ExistsCompatibleFieldPoint_M84531
public import P.CompatibleProjectiveCoordinates_M86186
public import P.AevalMemIntermediateField_M72409
public import P.AevalMapInt_M22722

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.V.EffectiveForm_1 normalized_valuation_condition_2 HomogeneousCoefficientSystem

theorem normalized_valuation_condition_holds_1 : normalized_valuation_condition_2 := by
  intro G G' blo_104 hT h_loc_7162 S g θ hS K₀ _ _ _ _ Z h_loc_18639 ζ T₀ int_109 h_loc_8499 L _ _ _ _ δ o b T hδ
  classical
  have hG : Num_100 G := blo_104.1
  have hba : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (Set.range fun t : T => b t)) (b l) :=
    fun l => is_algebraic_adjoin_of_alg_of_size hδ.2.2.1 (hδ.2.2.2 l)
  obtain ⟨Ω, _, _, _, _, _, i₀, i₁, definable_exists_of_reindexing, t, hxh, hxo, h_loc_3589, h_loc_21660, h_arg_14572, hcard, h_loc_18471, hva, hyi⟩ :=
    independent_projective_coordinates S Z h_loc_18639 ζ T₀ int_109.1 int_109.2.1 int_109.2.2.1 int_109.2.2.2 h_loc_8499 δ o b T hδ.1 hδ.2.1 hδ.2.2.1
  obtain ⟨C, _, _, _, _, _, _, _, κ, dot_product_ad_eq, R, hκ, h_loc_19498, hRb, h_loc_10868, hR, hka, h_loc_5722⟩ :=
    algebraic_interpolation_bound S hG hT h_loc_7162 hS Z h_loc_18639 ζ T₀ int_109 δ o b T hδ i₀ i₁ definable_exists_of_reindexing t hxh hxo h_loc_3589 h_loc_21660 h_arg_14572 h_loc_18471 hva hyi
  have hxi : AlgebraicIndependent S.E fun s : T₀ => definable_exists_of_reindexing s := h_loc_18471.comp Sum.inl Sum.inl_injective
  have h_loc_11165 : (T₀ \ t).card + T.card ≤ T₀.card := by
    rw [Finset.card_sdiff_of_subset h_arg_14572]
    have := Finset.card_le_card h_arg_14572
    omega
  have hgen : ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
      (X : S.G.FieldValuedPoint M), (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
        S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).Specialises_1 S.E X := by
    intro M _ _ _ _ X
    have h1 := (FieldValuedPoint.specialises_iff_vanishing (E := S.E) hxh int_109.2.1 hxo int_109.1.2.1).2 h_loc_21660
    exact h1.trans (witt_specialization_of_surjective S h_loc_8499 M X)
  have hle : G^[40] g ≤ G' g := (theta_locus_at.lift (i := 0) blo_104).le le_rfl (by norm_num)
  refine ⟨R, C, inferInstance, inferInstance, inferInstance, κ,
    fun l => ⟨⟨(hRb l).1.trans hle, fun k => ((hRb l).2 k).mono hle⟩, h_loc_10868 l⟩, ?_⟩
  intro M _ _ _ _ X x hX h_arg_2222
  refine ⟨fun η y hκη h_arg_12630 hη hyo l => ?_, fun hM hlead => ?_⟩
  · have commuting_matrix_polynomial_relation := base_change_coordinate_relation S δ b T hδ.2.1 hba _ h_loc_18639 definable_exists_of_reindexing hxh hxo T₀ hxi κ dot_product_ad_eq hκ h_loc_19498 t hka h_loc_11165
      h_loc_5722 M X x hX h_arg_2222 η y hκη h_arg_12630 hη hyo
    obtain ⟨Q, hQ⟩ : ∃ Q, optionEquivLeft ℤ (Fin (S.r + 1)) Q = R l := ⟨_, AlgEquiv.apply_symm_apply _ _⟩
    let f : Option (Fin (S.r + 1)) → Fin (S.r + 1) ⊕ Fin (S.r + 1) := fun o => o.elim (Sum.inr l) Sum.inl
    have exi_115 : ∀ {K : Type} [CommRing K] (v w : Fin (S.r + 1) → K),
        (R l).eval₂ (aeval v).toRingHom (w l) = aeval (Sum.elim v w) (rename f Q) := by
      intro K _ v w
      have e : (fun o : Option (Fin (S.r + 1)) => o.elim (w l) v) = Sum.elim v w ∘ f := by
        funext o
        cases o <;> rfl
      rw [← hQ, eval_two_option_equiv_left_eq_aeval_1, aeval_rename, e]
    have h0 := commuting_matrix_polynomial_relation (MvPolynomial.map (algebraMap ℤ S.E) (rename f Q))
      (by rw [aeval_map_algebraMap, ← exi_115]; exact hR l)
    rw [aeval_map_algebraMap, ← exi_115] at h0
    exact h0
  · exact integral_generation_of_empty_index_set S δ _ h_loc_18639 definable_exists_of_reindexing hxh hxo int_109.1.1 hgen κ dot_product_ad_eq hκ h_loc_19498 R hR h_loc_5722 M X x hX h_arg_2222 hlead

end Corollaries_1.LogCotangent_1
