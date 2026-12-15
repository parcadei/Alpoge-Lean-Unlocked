module

public import P.FinitePlaceAutomorphismCondition_M58662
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

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open NumberField

noncomputable section

theorem galois_tower_module_relation {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] [IsGalois ℚ M] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) {s : ℂ} (hs : 1 < s.re) :
    galois_series (cyclotomic_galois_character ρ) s = galois_series (K := ℚ) (lifted_character M ρ) s := by
  unfold lifted_character
  rw [FiniteModularConfigurations.galois_series_of_one_lt_re _ hs]
  unfold galois_series prime_power_term
  congr 1
  funext vj
  rw [FiniteModularConfigurations.frobenius_power_value_formula (cyclotomic_galois_character ρ) vj.1 (vj.2 + 1) (by omega)]

theorem prime_ideal_condition_of_dedekind_zeta (hG : character_invariance_condition) (hH : ideal_character_series_continuation) (int_109 : dirichlet_series_condition)
    (hR : dirichlet_series_condition_1) (h_loc_1282 : com_125.dedekind_zeta_condition_1) : prime_ideal_condition_11 := by
  obtain ⟨hB, -, -, h_loc_14536, hMI, h_le_66, hInv, hI⟩ := hG
  intro K L _ _ _ _ _ _ V _ _ _ ρ P hP
  obtain ⟨M, _, _, _, _, _, _, _⟩ := LocalPlaceEstimates.exists_common_galois_extension K L
  obtain ⟨W, _, _, _, ρ', h_loc_17569, hdim⟩ := LocalPlaceEstimates.exists_representation_with_character (M := M) hI ρ
  have hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, lifted_character M ρ g =
      (Module.finrank ℂ ρ.invariants : ℂ) := by
    rw [← hdim, ← h_le_66 Gal(M/ℚ) W ρ']
    simp_rw [h_loc_17569]
  have hN : ∀ τ : Gal(M/ℚ), τ * τ = 1 → ∃ coordinate_images_linear_independent NormalizedWeightCoordinates : ℕ,
      (lifted_character M ρ 1 + lifted_character M ρ τ) / 2 = coordinate_images_linear_independent ∧
      (lifted_character M ρ 1 - lifted_character M ρ τ) / 2 = NormalizedWeightCoordinates ∧ Module.finrank ℂ ρ.invariants ≤ coordinate_images_linear_independent := by
    intro τ hτ
    obtain ⟨a, b, h1, h2, h3⟩ := hInv Gal(M/ℚ) W ρ' τ hτ
    refine ⟨a, b, ?_, ?_, hdim ▸ h3⟩
    · rw [← h_loc_17569, ← h_loc_17569, h1, h2]
      ring
    · rw [← h_loc_17569, ← h_loc_17569, h1, h2]
      ring
  by_cases h1 : Module.finrank ℂ V = 1
  · obtain ⟨ψ, hψ⟩ := LocalPlaceEstimates.exists_subgroup_character (M := M) ρ h1
    obtain ⟨f, g, hf, hg, hg0, h_ne_zero_105, hfz, hfe, hg1⟩ :=
      ideal_growth_bound.galois_character_induction hH hR int_109 h_loc_1282 h_loc_14536 hMI (ι := Unit) (fun _ => distinguished_galois_subgroup K M) (fun _ => ψ)
        (fun _ => 1) (lifted_character M ρ) (fun x => by simp [hψ x]) _ hm hN
    refine ⟨f, g, hf, hg, hg0, h_ne_zero_105, hfz, fun s hs => ?_, fun _ => hg1 fun _ => zero_le_one⟩
    have h := FiniteModularConfigurations.has_prod_prime_factors ρ P hP hs
    rwa [galois_tower_module_relation (M := M) ρ hs, hfe s hs] at h
  · obtain ⟨ι, _, H, ψ, n, h_mem_1416⟩ := hB Gal(M/ℚ) W ρ'
    have hχ : ∀ g, lifted_character M ρ g = ∑ i, (n i : ℂ) * subgroup_character_value_1 (H i) (ψ i) g := fun g => by
      rw [← h_loc_17569 g, h_mem_1416 g]
    obtain ⟨f, g, hf, hg, hg0, h_ne_zero_105, hfz, hfe, -⟩ :=
      ideal_growth_bound.galois_character_induction hH hR int_109 h_loc_1282 h_loc_14536 hMI H ψ n _ hχ _ hm hN
    refine ⟨f, g, hf, hg, hg0, h_ne_zero_105, hfz, fun s hs => ?_, fun h => absurd h h1⟩
    have h := FiniteModularConfigurations.has_prod_prime_factors ρ P hP hs
    rwa [galois_tower_module_relation (M := M) ρ hs, hfe s hs] at h

theorem statement_of_dedekind_zeta_condition (int_109 : dirichlet_series_condition) (h_loc_1282 : com_125.dedekind_zeta_condition_1) : Statement_3 :=
  ideal_growth_bound.proved_ExtendedRiemannHypothesis_Statement int_109 h_loc_1282

end

end ExtendedRiemannHypothesis_1
