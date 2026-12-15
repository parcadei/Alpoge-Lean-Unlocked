import P.PolynomialParameterBoundOfPowLe_M82316
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module
open scoped NNReal Classical

private theorem place_val_zero {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (cl : Bou_101)
    (P : Place_1 k F) : P.val 0 = 0 := (P.place_val_eq_zero_iff cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem ne_zero_of_place_value_ne_zero {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    {P : Place_1 k F} {a : F} (h : P.valuation_pow_degree_le_of_total_degree_le a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuation_eq_exp_neg_order

private theorem exists_theta_addition_numerator {α : Type} (r : α → α → Prop) (Z : Finset α) (a₀ : α) (h₀ : a₀ ∈ Z) (refl : ∀ a ∈ Z, r a a)
    (symm : ∀ a a', r a a' → r a' a) :
    ∃ R ⊆ Z, a₀ ∈ R ∧ (∀ a ∈ R, ∀ a' ∈ R, r a a' → a = a') ∧ ∀ a' ∈ Z, ∃ a ∈ R, r a a' := by
  obtain ⟨R, ⟨h1, h2, h3⟩, hmax⟩ := Set.exists_max_image
    {R : Finset α | R ⊆ Z ∧ a₀ ∈ R ∧ ∀ a ∈ R, ∀ a' ∈ R, r a a' → a = a'} Finset.card
    (Z.powerset.finite_toSet.subset fun R hR => by simpa using hR.1) ⟨{a₀}, by simp [h₀]⟩
  refine ⟨R, h1, h2, h3, fun a' ha' => ?_⟩
  by_contra h
  have hn : a' ∉ R := fun hh => h ⟨a', hh, refl _ ha'⟩
  have := hmax (insert a' R) ⟨Finset.insert_subset ha' h1, Finset.mem_insert_of_mem h2, fun x hx y hy hxy => by
    rcases Finset.mem_insert.1 hx with rfl | hx' <;> rcases Finset.mem_insert.1 hy with rfl | hy'
    · rfl
    · exact absurd ⟨y, hy', symm _ _ hxy⟩ h
    · exact absurd ⟨x, hx', hxy⟩ h
    · exact h3 x hx' y hy' hxy⟩
  rw [Finset.card_insert_of_notMem hn] at this
  omega

theorem finitely_supported_valuation_bound_1 : valued_extension_local_condition := by
  intro cl hC hCe hD L Ω F _ _ _ _ _ _ b S V hb hV X B f β₀ hT hβ₀
  have ScaledLaurentMonomialData := hC L Ω F b S V hb hV f hT.full
  have exists_common_valuation_denominator : ∀ y : Place_1 Ω F, ∃ β, V.EquivariantDomainMap f β ∧ (X.K y ≠ 0 → V.SubspaceDivisorData b f β y) := fun y => by
    by_cases h : X.K y = 0
    · exact ⟨β₀, hβ₀, fun h' => absurd h h'⟩
    · obtain ⟨h1, h2⟩ := hT.mab_100 y fun hy => hT.exists_integral_tuple_nonvanishing y hy h
      obtain ⟨β, hβ⟩ := (hCe L Ω F b S V hb hV f hT.full).1 y h1 h2
      exact ⟨β, hβ.1, fun _ => hβ⟩
  choose c hc hc' using exists_common_valuation_denominator
  let W : Finset S.monodromy_comparison_condition := Finset.univ.sigma fun i => (S.X i).K.support
  have hW : ∀ γ, γ ∈ W ↔ S.analytic_growth_bound_of_local_estimates γ ≠ 0 := fun γ => by simp [W, FiniteFieldFamily.analytic_growth_bound_of_local_estimates]
  have int_109 : ∀ γ ∈ insert β₀ (X.K.support.image c ∪ W.filter (V.EquivariantDomainMap f)), V.EquivariantDomainMap f γ := fun γ hγ => by
    rcases Finset.mem_insert.1 hγ with rfl | hγ
    · exact hβ₀
    rcases Finset.mem_union.1 hγ with h | h
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 h
      exact hc y
    · exact (Finset.mem_filter.1 h).2
  obtain ⟨R, hR, h₀, hap, szp_100⟩ := exists_theta_addition_numerator (V.ReciprocalAffineCharts Ω f) _ β₀ (Finset.mem_insert_self _ _)
    (fun γ hγ => reciprocal_charts_of_equivariant_map V (int_109 γ hγ)) fun _ _ => reciprocal_affine_charts_symm
  refine ⟨R, h₀, ⟨fun γ hγ => int_109 γ (hR hγ), hap⟩, ?_, ?_⟩
  · unfold ResidueValuationFamily.up
    rw [← cl.algebraic_extension_condition_2 Ω F X, Finset.sum_congr rfl fun β _ => (finsum_eq_sum_filter (V.SubspaceDivisorData b f β) X.K X.K.support
      fun y _ h => Finsupp.mem_support_iff.2 h).trans (Finset.sum_filter _ _), Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨β, hβ, hg⟩ := szp_100 (c y) (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem c hy)))
    have h1 : V.SubspaceDivisorData b f β y := (ScaledLaurentMonomialData.saturation_of_divisor_data _ _ _ (hc' y (Finsupp.mem_support_iff.1 hy))).2 (reciprocal_affine_charts_symm hg)
    rw [Finset.sum_eq_single_of_mem β hβ fun γ hγ eva_108 => if_neg fun h =>
      eva_108 (hap _ hγ _ hβ ((ScaledLaurentMonomialData.saturation_of_divisor_data _ _ _ h).1 h1)), if_pos h1]
  · have e : ∑ i, (2 * (prime_matrix_condition_of_siegel_geometry L (S.K i) : ℤ) - 2) = ∑ γ ∈ W, S.analytic_growth_bound_of_local_estimates γ := by
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun i _ => (cl.algebraic_extension_condition_2 L _ (S.X i)).symm
    unfold ResidueValuationFamily.exists_prime_le_of_derivative_det_not_mem
    rw [e, Finset.sum_congr rfl fun β _ => (finsum_eq_sum_filter (V.ReciprocalAffineCharts Ω f β) S.analytic_growth_bound_of_local_estimates W
      fun γ _ h => (hW γ).2 h).trans (Finset.sum_filter _ _), Finset.sum_comm]
    refine Finset.sum_le_sum fun γ hγ => ?_
    by_cases h : V.EquivariantDomainMap f γ
    · obtain ⟨β, hβ, hg⟩ := szp_100 γ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hγ, h⟩)))
      rw [Finset.sum_eq_single_of_mem β hβ fun δ hδ eva_108 => if_neg fun h =>
        eva_108 (hap _ hδ _ hβ (reciprocal_charts_trans h (reciprocal_affine_charts_symm hg))), if_pos hg]
    · rw [Finset.sum_eq_zero fun β _ => if_neg fun hg => h hg.2.1]
      exact (hD L _ (S.X γ.1) γ.2).2.1 (by_contra fun h' => h (hT.inf γ h'))

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
