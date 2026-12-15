import P.InterField_Integral_M82819
noncomputable section
namespace w_arith.EffectiveForm_1.PolynomialSubfield
open MvPolynomial IntermediateField IntermediateFieldIndependence_2

theorem variable_sub_constant_ne_zero_1 (c : ℂ) : (X 0 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  intro h
  have := congrArg (eval ![c + 1, 0]) h
  simp at this

theorem degree_other_variable_sub_constant (c : ℂ) : (X 0 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).degreeOf 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sub_le _ _ _).trans ?_
  simp [degreeOf_X, degreeOf_C]

theorem pair_entry_mem_adjoin {K : Type} [Field K] [Algebra ℂ K] (u v : K) (j : Fin 2) :
    ![u, v] j ∈ adjoin ℂ (Set.range ![u, v]) := subset_adjoin ℂ _ (Set.mem_range_self j)

def fg_adjoin_and_is_transcendence_basis {K : Type} [Field K] [Algebra ℂ K] (u v : K) (hL : adjoin ℂ (Set.range ![u, v]) ≠ ⊥)
    (hc : IsCurveFunctionField ℂ (adjoin ℂ (Set.range ![u, v]))) : ComplexFieldWithCoordinates where
  K := adjoin ℂ (Set.range ![u, v])
  has_100 := hc
  z j := ⟨![u, v] j, pair_entry_mem_adjoin u v j⟩
  top := by
    rw [eq_top_iff]
    rintro x -
    have hx : (x : K) ∈ (adjoin ℂ (Set.range fun j : Fin 2 =>
        (⟨![u, v] j, pair_entry_mem_adjoin u v j⟩ : adjoin ℂ (Set.range ![u, v])))).map (adjoin ℂ (Set.range ![u, v])).val := by
      rw [adjoin_map, ← Set.range_comp]
      exact x.2
    obtain ⟨s, hs, hsx⟩ := (mem_map _).1 hx
    rwa [← Subtype.ext hsx]

theorem bounded_representation_comp {K : Type} [Field K] [Algebra ℂ K] (u v : K) (hL hc) (q : MvPolynomial (Fin 2) ℂ) :
    aeval (fg_adjoin_and_is_transcendence_basis u v hL hc).z q = 0 ↔ aeval ![u, v] q = 0 := by
  have h : (adjoin ℂ (Set.range ![u, v])).val (aeval (fg_adjoin_and_is_transcendence_basis u v hL hc).z q) = aeval ![u, v] q :=
    comp_aeval_apply _ _ q
  rw [← h]
  exact (map_eq_zero_iff _ (adjoin ℂ (Set.range ![u, v])).val.injective).symm

theorem finite_extension_and_rank_eq_bound {K : Type} [Field K] [Algebra ℂ K] [IsCurveFunctionField ℂ K] (h_loc_13041 : intermediate_field_polynomial_condition_8) {u : K}
    (hu : ∀ c : ℂ, u ≠ algebraMap ℂ K c) : FiniteDimensional ℂ⟮u⟯ K ∧ frobenius_filtration_independence_bound ℂ u = Module.finrank ℂ⟮u⟯ K := by
  obtain ⟨h1, h2⟩ := (h_loc_13041 ℂ K).rank u hu
  exact ⟨Module.finite_of_finrank_pos (h1 ▸ h2), h1⟩

theorem homogeneous_system_change_of_basis {K : Type} [Field K] [Algebra ℂ K] [IsCurveFunctionField ℂ K] (h_loc_13041 : intermediate_field_polynomial_condition_8) (u v : K) :
    ∃ Q : MvPolynomial (Fin 2) ℂ, Q ≠ 0 ∧ aeval ![u, v] Q = 0 ∧ Q.degreeOf 1 ≤ frobenius_filtration_independence_bound ℂ u := by
  by_cases hu : ∀ c : ℂ, u ≠ algebraMap ℂ K c
  · obtain ⟨hf, he⟩ := finite_extension_and_rank_eq_bound h_loc_13041 hu
    obtain ⟨Q, h0, h1, h2⟩ := small u v (transcendental_of_not_complex hu)
    exact ⟨Q, h0, h1, he ▸ h2⟩
  · push Not at hu
    obtain ⟨c, hc⟩ := hu
    refine ⟨X 0 - MvPolynomial.C c, variable_sub_constant_ne_zero_1 c, by simp [hc], ?_⟩
    rw [degree_other_variable_sub_constant]; exact Nat.zero_le _

theorem exists_irreducible_relation (hC : Bou_101) (h_loc_13041 : intermediate_field_polynomial_condition_8) (hP : BivariateEncodingLaws) {K : Type} [Field K] [Algebra ℂ K]
    [IsCurveFunctionField ℂ K] (u v : K) (hnc : (∀ c : ℂ, u ≠ algebraMap ℂ K c) ∨ ∀ c : ℂ, v ≠ algebraMap ℂ K c) :
    ∃ G : MvPolynomial (Fin 2) ℂ, Irreducible G ∧ (∀ q, aeval ![u, v] q = 0 ↔ G ∣ q) ∧
      G.degreeOf 1 ≤ frobenius_filtration_independence_bound ℂ u ∧ G.degreeOf 0 ≤ frobenius_filtration_independence_bound ℂ v := by
  set L := adjoin ℂ (Set.range ![u, v])
  have hL : L ≠ ⊥ := by
    intro h
    rcases hnc with hu | wed_100
    · have : u ∈ L := subset_adjoin _ _ ⟨0, rfl⟩
      rw [h] at this
      obtain ⟨c, hc⟩ := mem_bot.1 this
      exact hu c hc.symm
    · have : v ∈ L := subset_adjoin _ _ ⟨1, rfl⟩
      rw [h] at this
      obtain ⟨c, hc⟩ := mem_bot.1 this
      exact wed_100 c hc.symm
  obtain ⟨hLc, -⟩ := hC.integer_intermediate_condition ℂ K L hL
  let C := fg_adjoin_and_is_transcendence_basis u v hL hLc
  obtain ⟨Q, h_ne_zero_368, hQ, h_loc_7783⟩ := homogeneous_system_change_of_basis h_loc_13041 u v
  obtain ⟨Q', h_loc_24509, hQ', h_mem_1016⟩ := homogeneous_system_change_of_basis h_loc_13041 v u
  obtain ⟨G, hG, h_loc_5163, hne_106⟩ := hP.minimal_relation_of_independent_eval C Q h_ne_zero_368 ((bounded_representation_comp u v hL hLc Q).2 hQ)
  have exists_det_difference_representation : ∀ q, aeval ![u, v] q = 0 ↔ G ∣ q := by
    intro q
    constructor
    · intro hq
      have hq' := (bounded_representation_comp u v hL hLc q).2 hq
      have wed_100 : ∀ a, eval a G = 0 → eval a q = 0 := fun a ha =>
        (hP.null C q).1 hq' a ((hP.on C G hG hne_106 a).2 ha)
      have hpr : (Ideal.span {G}).IsPrime := (Ideal.span_singleton_prime hG.ne_zero).2 hG.prime
      have hm : q ∈ vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {G})) := by
        rw [mem_vanishingIdeal_iff]
        intro a ha
        rw [mem_zeroLocus_iff] at ha
        exact wed_100 a (ha G (Ideal.subset_span rfl))
      rw [vanishingIdeal_zeroLocus_eq_radical, hpr.radical] at hm
      exact Ideal.mem_span_singleton.1 hm
    · rintro ⟨r, rfl⟩
      rw [map_mul, (bounded_representation_comp u v hL hLc G).1 hne_106, zero_mul]
  refine ⟨G, hG, exists_det_difference_representation, ?_, ?_⟩
  · exact (degree_of_le_of_dvd ((exists_det_difference_representation Q).1 hQ) h_ne_zero_368 1).trans h_loc_7783
  · have hr : aeval ![u, v] (rename ope_100 Q') = 0 := by rw [aeval_rename_swap]; exact hQ'
    have hr0 : rename ope_100 Q' ≠ 0 := fun h =>
      h_loc_24509 (rename_injective _ (Equiv.injective ope_100) (by rw [h, map_zero]))
    have hd := degreeOf_rename_of_injective (Equiv.injective ope_100) (p := Q') 1
    rw [show ope_100 1 = 0 from rfl] at hd
    refine (degree_of_le_of_dvd ((exists_det_difference_representation _).1 hr) hr0 0).trans        ?_
    rw [hd]; exact h_mem_1016

end w_arith.EffectiveForm_1.PolynomialSubfield
