import P.FgAdjoinAndIsTranscendenceBasis_M69477

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Inter

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] [Fintype ι]
  [Fintype κ] {t : Ω} {s : ι → F} {s' : κ → F} {Φ : Finset F}

theorem weighted_finset_estimate (hP : local_coordinates_polynomial_valuation_bound) (hG : projective_valuation_matrix_condition) (ht : TrivialPolynomialReduction L t) (hs : field_coordinate_relations Φ s) (Y : Finset (Place_1 Ω F)) :
    ∃ σ, Num_100 L t Φ s σ ∧ ∀ y ∈ Y, homogeneous_pullback_vanishing Ω s σ y = 0 := by
  have := ht.infinite_of_trivial_reduction
  obtain ⟨Z, h0, int_109⟩ := hG L Ω F t ht ι s hs.1 Φ Y hs
  obtain ⟨l, hl⟩ := hP L ι Z h0
  exact ⟨_, int_109 l hl⟩

theorem Indep.le (k : NormalLevelSubgroup) (hA : valuation_at_level_mul_law) (hN : derivation_iterate_bound) (hM : Quantitative_1) (ht : TrivialPolynomialReduction L t) (hs : field_coordinate_relations Φ s)
    (hs' : field_coordinate_relations Φ s') {σ φ : F} (hσ : Num_100 L t Φ s σ) (h0 : φ ≠ 0) (hφ : φ ∈ galois_double_theta_translate Ω (exists_linear_derivation_matrix Ω s'))
    (hd : ∀ x, homogeneous_pullback_vanishing Ω s' φ x = 0 ∨ homogeneous_pullback_vanishing Ω s σ x = 0) : exists_exponential_counting_parameters L t s s' φ ≤ exists_exponential_counting_parameters L t s' s σ := by
  choose c c1 c2 curve_point_vanishing_of_fiber_hypotheses using fun b => (((hA L Ω F t ht κ s' hs'.1 b).2 1).2 φ (by simpa using hφ)).1 h0
  have e := (hM L Ω F t ht ι s hs.1 Unit (fun _ => κ) (fun _ => s') (fun _ => 1) φ σ Φ (homogeneous_pullback_vanishing Ω s' φ) c hs
    (fun _ => hs') hσ h0 (by simp [homogeneous_pullback_vanishing]) hd (fun b => ⟨c1 b, fun V hV a ha => ?_⟩)
    (by simpa only [c2] using (polynomial_size_valuation_family k hN ht hs'.1 h0 hφ).1)).2
  · simpa [exists_exponential_counting_parameters, bivariate_polynomial_size, c2] using e
  · obtain ⟨i, u, hu, e⟩ := curve_point_vanishing_of_fiber_hypotheses b V hV
    rw [e, inv_smul_smul₀ (c1 b)]
    simpa [mul_div_assoc] using mul_mem hu ((ha ()).2 i)

theorem matrix_valuation_extension_1 : independence_of_projective_valuation_bounds := by
  intro k _ hA hN hM hP hG L Ω F _ _ _ _ _ _ t ht ι _ s _ κ _ s' Φ Φ' σ σ' h1 h2 h3 h4 hσ
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {s : ι → F} {s' : κ → F} {Φ Φ' σ σ'}, field_coordinate_relations Φ s → field_coordinate_relations Φ s' →
      field_coordinate_relations Φ' s → field_coordinate_relations Φ' s' → Num_100 L t Φ s σ → Num_100 L t Φ' s' σ' →
      (∀ y ∈ (homogeneous_pullback_vanishing Ω s σ).support, homogeneous_pullback_vanishing Ω s' σ' y = 0) → exists_exponential_counting_parameters L t s' s σ = exists_exponential_counting_parameters L t s s' σ' := by
    intro ι κ _ _ s s' Φ Φ' σ σ' h1 h2 h3 h4 hσ hσ' hd
    have hd' : ∀ x, homogeneous_pullback_vanishing Ω s' σ' x = 0 ∨ homogeneous_pullback_vanishing Ω s σ x = 0 := fun x =>
      or_iff_not_imp_right.2 fun h => hd x (Finsupp.mem_support_iff.2 h)
    exact le_antisymm (Indep.le k hA hN hM ht h4 h3 hσ' hσ.1 hσ.2.1 fun x => (hd' x).symm)
      (Indep.le k hA hN hM ht h1 h2 hσ hσ'.1 hσ'.2.1 hd')
  have two : ∀ σ', Num_100 L t Φ' s σ' → exists_exponential_counting_parameters L t s' s σ = exists_exponential_counting_parameters L t s' s σ' := fun σ' hσ' => by
    obtain ⟨τ, hτ, hz⟩ := weighted_finset_estimate hP hG ht h2 ((homogeneous_pullback_vanishing Ω s σ).support ∪ (homogeneous_pullback_vanishing Ω s σ').support)
    exact (key h1 h2 h1 h2 hσ hτ fun y hy => hz y (Finset.mem_union_left _ hy)).trans
      (key h3 h4 h1 h2 hσ' hτ fun y hy => hz y (Finset.mem_union_right _ hy)).symm
  refine ⟨fun hσ' => ?_, two σ'⟩
  obtain ⟨τ, hτ, hz⟩ := weighted_finset_estimate hP hG ht h3 (homogeneous_pullback_vanishing Ω s' σ').support
  exact (two τ hτ).trans (key h4 h3 h4 h3 hσ' hτ hz).symm

end w_arith.ValuedFieldExtensions_5.Inter
