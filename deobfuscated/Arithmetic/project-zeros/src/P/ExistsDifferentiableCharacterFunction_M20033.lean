module

public import P.PiRepresentation_M64843
public import P.DifferentiableLocalFactorProduct_M53651

@[expose] public section

namespace ExtendedRiemannHypothesis_1.DedekindArithmetic_9

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem exists_differentiable_character_function (h : artin_holomorphy) [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) :
    ∃ f : ℂ → ℂ, galois_sum_condition (cyclotomic_galois_character ρ) (Module.finrank ℂ ρ.invariants) f := by
  obtain ⟨hex, szp_100⟩ := h K L V ρ
  choose P hP using hex
  obtain ⟨f, hfd, height_bound_prod⟩ := szp_100 P hP
  exact ⟨f, differentiable_local_factor_product ρ P hP f hfd height_bound_prod⟩

end

end ExtendedRiemannHypothesis_1.DedekindArithmetic_9
