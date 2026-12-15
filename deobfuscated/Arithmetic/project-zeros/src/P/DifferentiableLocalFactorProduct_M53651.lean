module

public import P.PiRepresentation_M64843
public import P.HasProdPrimeFactors_M81545

@[expose] public section

namespace ExtendedRiemannHypothesis_1.DedekindArithmetic_9

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem differentiable_local_factor_product [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (hP : ∀ v, local_representation_factor_condition ρ v (P v)) (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (height_bound_prod : ∀ s : ℂ, 1 < s.re →
      HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
        (f s / (s - 1) ^ Module.finrank ℂ ρ.invariants)) :
    galois_sum_condition (cyclotomic_galois_character ρ) (Module.finrank ℂ ρ.invariants) f := by
  refine ⟨hf, fun s hs => ?_⟩
  have h2 := (height_bound_prod s hs).unique (FiniteModularConfigurations.has_prod_prime_factors ρ P hP hs)
  have eva_108 : (s - 1) ^ Module.finrank ℂ ρ.invariants ≠ 0 := by
    refine pow_ne_zero _ (sub_ne_zero.mpr fun h => ?_)
    rw [h] at hs
    simp at hs
  rwa [div_eq_iff eva_108] at h2

end

end ExtendedRiemannHypothesis_1.DedekindArithmetic_9
