module

public import P.DedekindPrimeCondition_M66740
public import P.DifferentiableLocalFactorProduct_M53651
public import P.ExistsDifferentiableCharacterFunction_M20033
public import P.AnalyticOrderNeTop_M59052
public import P.ComplexDifferentialConditionMul_M00764
public import P.InjectiveIntertwinerBound_M71743
public import P.RepresentationInvariantCondition_M09766
public import P.ExistsCountableCompatibleExtension_M61199
public import P.CharacterEqConjugateSum_M47490

@[expose] public section

namespace ExtendedRiemannHypothesis_1.DedekindArithmetic_9

noncomputable section

open NumberField IsDedekindDomain

theorem height_one_condition_of_artin_holomorphy (h : artin_holomorphy) : dedekind_prime_condition_16 := by
  intro K L _ _ _ _ _ _ s₀ _
  classical
  let N : galois_group_data (L ≃ₐ[K] L) := fun V _ _ _ ρ =>
    (analyticOrderAt (Classical.choose (exists_differentiable_character_function h ρ)) s₀).toNat
  have hN : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (L ≃ₐ[K] L) V) (f : ℂ → ℂ),
      galois_sum_condition (cyclotomic_galois_character ρ) (Module.finrank ℂ ρ.invariants) f →
        analyticOrderAt f s₀ = (N V ρ : ℕ∞) := by
    intro V _ _ _ ρ f hf
    have h1 := Classical.choose_spec (exists_differentiable_character_function h ρ)
    rw [complex_solution_unique hf h1]
    exact (ENat.coe_toNat (analytic_order_ne_top h1 s₀)).symm
  have log_height_add_le_of_finrank_le : group_module_condition_1 N := by
    refine ⟨?_, ?_⟩
    · intro V V' _ _ _ _ _ _ ρ ρ' ⟨e⟩
      obtain ⟨hc, hm⟩ := cyclotomic_character_equiv ρ ρ' e
      have key : ∀ f, galois_sum_condition (cyclotomic_galois_character ρ) (Module.finrank ℂ ρ.invariants) f →
          galois_sum_condition (cyclotomic_galois_character ρ') (Module.finrank ℂ ρ'.invariants) f := fun f hf => by
        rw [hc, hm] at hf
        exact hf
      have h2 := hN V' ρ' _ (key _ (Classical.choose_spec (exists_differentiable_character_function h ρ)))
      change (analyticOrderAt (Classical.choose (exists_differentiable_character_function h ρ)) s₀).toNat = N V' ρ'
      rw [h2, ENat.toNat_coe]
    · intro V W _ _ _ _ _ _ ρ σ
      have h1 := Classical.choose_spec (exists_differentiable_character_function h ρ)
      have h2 := Classical.choose_spec (exists_differentiable_character_function h σ)
      obtain ⟨hc, hm⟩ := cyclotomic_character_prod ρ σ
      have h3 : galois_sum_condition (cyclotomic_galois_character (ρ.prod σ)) (Module.finrank ℂ (ρ.prod σ).invariants)
          (Classical.choose (exists_differentiable_character_function h ρ) * Classical.choose (exists_differentiable_character_function h σ)) := by
        rw [hc, hm]
        exact complex_differential_condition_mul h1 h2
      have h4 := hN (V × W) (ρ.prod σ) _ h3
      rw [analyticOrderAt_mul (h1.1.analyticAt s₀) (h2.1.analyticAt s₀), hN V ρ _ h1,
        hN W σ _ h2] at h4
      exact_mod_cast h4.symm
  obtain ⟨W, _, _, _, τ, hτ⟩ := representation_invariant_reduction log_height_add_le_of_finrank_le
  refine ⟨W, inferInstance, inferInstance, inferInstance, τ, ?_, ?_⟩
  · intro V _ _ _ ρ P hP f hf height_bound_prod
    rw [hN V ρ f (differentiable_local_factor_product ρ P hP f hf height_bound_prod), hτ]
  · intro M Z int_109 h_loc_3697
    rw [hN _ _ Z (dedekind_zeta_permutation_character_condition M Z int_109 h_loc_3697), hτ, invariant_hom_finrank_eq]

end

end ExtendedRiemannHypothesis_1.DedekindArithmetic_9
