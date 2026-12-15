module

public import P.FinitePlaceAutomorphismCondition_M58662
public import P.GaloisTowerModuleRelation_M05175
public import P.Statement_M62342
public import P.GaloisCharacterInduction_M29129
public import P.GammaComplexNeZero_M33739
public import P.LiftedCharacter_M52468
public import P.ExistsCommonGaloisExtension_M19830
public import P.ExistsBoundedStabilizerLift_M53769
public import P.HasProdPrimeFactors_M81545
public import P.ExistsHeightOneFactor_M30947
public import P.RankPreservingEvaluationBound_M62316
public import P.FrobeniusPowerValueFormula_M40517
public import P.SpecializationRingCondition_M71019
public import P.AbsNormEqPrimeAndUnramified_M44806

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open NumberField

noncomputable section

theorem galois_prime_weight_integral (hG : character_invariance_condition) (hH : ideal_character_series_continuation) (int_109 : dirichlet_series_condition) (hR : dirichlet_series_condition_1)
    (h_loc_1282 : com_125.dedekind_zeta_condition_1)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (FiniteComplexExpansion (com_125.galois_prime_weight L)) → shift_family_condition (com_125.galois_prime_weight L)) :
    dedekind_number_field_condition_16 := by
  obtain ⟨hB, h_loc_22298, torsion_points, h_loc_14536, hMI, h_le_66, -, hI⟩ := hG
  intro K L _ _ _ _ _ _ V _ _ _ ρ P hP
  obtain ⟨M, _, _, _, _, _, _, _⟩ := LocalPlaceEstimates.exists_common_galois_extension K L
  obtain ⟨W, _, _, _, ρ', h_loc_17569, hdim⟩ := LocalPlaceEstimates.exists_representation_with_character (M := M) hI ρ
  obtain ⟨ι, _, H, ψ, n, h_mem_1416⟩ := hB Gal(M/ℚ) W ρ'
  have hχ : ∀ g, lifted_character M ρ g = ∑ i, (n i : ℂ) * subgroup_character_value_1 (H i) (ψ i) g := fun g => by
    rw [← h_loc_17569 g, h_mem_1416 g]
  have hpos : finite_character_condition (lifted_character M ρ) := fun θ hθ => by
    have h := h_loc_22298 Gal(M/ℚ) W ρ' θ hθ
    simp_rw [h_loc_17569] at h
    exact h
  have hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, lifted_character M ρ g =
      (Module.finrank ℂ ρ.invariants : ℂ) := by
    rw [← hdim, ← h_le_66 Gal(M/ℚ) W ρ']
    simp_rw [h_loc_17569]
  have hE : ∀ D : FiniteComplexExpansion (com_125.galois_prime_weight M), ∑ σ, D.exists_aeval_compatible_specialization 0 σ = 0 →
      (∀ γ : ℝ, 0 ≤ (∑ σ, D.exists_aeval_compatible_specialization γ σ).re) → ∀ γ : ℝ, complex_character_condition (D.exists_aeval_compatible_specialization γ) :=
    fun D h0 _ γ => D.specialization_ring_condition (hQ M ⟨D⟩) (com_125.galois_prime_weight_condition M) h0 γ
  obtain ⟨f, hf, hfz, hfe⟩ := ideal_growth_bound.complex_expansion_criterion hH hR int_109 h_loc_1282 h_loc_14536 torsion_points hMI hE H ψ n _ hχ hpos _ hm
  refine ⟨f, hf, hfz, fun s hs => ?_⟩
  have h := FiniteModularConfigurations.has_prod_prime_factors ρ P hP hs
  rwa [galois_tower_module_relation (M := M) ρ hs, hfe s hs] at h

theorem prime_measure_implication (hG : character_invariance_condition) (hH : ideal_character_series_continuation) (int_109 : dirichlet_series_condition)
    (hR : dirichlet_series_condition_1) (h_loc_1282 : com_125.dedekind_zeta_condition_1)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (FiniteComplexExpansion (com_125.galois_prime_weight L)) → shift_family_condition (com_125.galois_prime_weight L)) :
    artin_holomorphy := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ
  refine ⟨fun v => FiniteModularConfigurations.exists_height_one_factor ρ v, fun P hP => ?_⟩
  obtain ⟨f, hf, -, hfe⟩ := galois_prime_weight_integral hG hH int_109 hR h_loc_1282 hQ K L V ρ P hP
  exact ⟨f, hf, hfe⟩

theorem galois_integral_reduction (hG : character_invariance_condition) (hH : ideal_character_series_continuation) (int_109 : dirichlet_series_condition)
    (hR : dirichlet_series_condition_1) (h_loc_1282 : com_125.dedekind_zeta_condition_1)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (FiniteComplexExpansion (com_125.galois_prime_weight L)) → shift_family_condition (com_125.galois_prime_weight L)) :
    artin_holomorphy_1 := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ _ hirr hnt
  refine ⟨fun v => FiniteModularConfigurations.exists_height_one_factor ρ v, fun P hP => ?_⟩
  obtain ⟨f, hf, -, hfe⟩ := galois_prime_weight_integral hG hH int_109 hR h_loc_1282 hQ K L V ρ P hP
  have hinv : ∀ g, ∀ x ∈ ρ.invariants, ρ g x ∈ ρ.invariants := by
    intro g x hx h
    rw [hx g]
    exact hx h
  have h0 : Module.finrank ℂ ρ.invariants = 0 := by
    rcases hirr ρ.invariants hinv with h | h
    · rw [h]
      simp
    · exfalso
      obtain ⟨g, hg⟩ := hnt
      apply hg
      ext x
      have hx : x ∈ ρ.invariants := h ▸ Submodule.mem_top
      exact hx g
  refine ⟨f, hf, fun s hs => ?_⟩
  simpa [h0] using hfe s hs

end

end ExtendedRiemannHypothesis_1
