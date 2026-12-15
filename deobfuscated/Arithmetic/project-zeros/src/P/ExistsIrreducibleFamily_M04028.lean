module

public import P.FinitePadicDifferentialData_M94837
public import P.ExistsNonzeroRegularIntertwiner_M23038
public import P.IntertwinerFamilyDecomposition_M11892

@[expose] public section

namespace ExtendedRiemannHypothesis_1.DedekindArithmetic_9

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem exists_irreducible_family :
    ∃ (k : ℕ) (E : Fin k → Type) (_ : ∀ j, AddCommGroup (E j)) (_ : ∀ j, Module ℂ (E j))
      (_ : ∀ j, FiniteDimensional ℂ (E j)) (σ : ∀ j, Representation ℂ G (E j)),
      (∀ j, (σ j).IsIrreducible) ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), ρ.IsIrreducible → ∃ j, Nonempty (ρ.Equiv (σ j)) := by
  obtain ⟨k, E, ist_101, ite_101, ite_102, σ, hσ, ⟨e⟩⟩ :=
    exists_irreducible_decomposition_1 (G := G) (Representation.ofMulAction ℂ G G)
  refine ⟨k, E, ist_101, ite_101, ite_102, σ, hσ, ?_⟩
  intro V _ _ _ ρ hρ
  obtain ⟨f, hf⟩ := exists_nonzero_regular_intertwiner ρ hρ
  refine intertwiner_family_decomposition ρ σ hρ hσ (e.toIntertwiningMap.comp f) ?_
  intro h
  apply hf
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have h1 := congrArg
    (fun φ : Representation.IntertwiningMap ρ (pi_representation σ) => e.symm (φ v)) h
  simpa [Representation.IntertwiningMap.comp_apply,
    Representation.Equiv.symm_apply_apply] using h1

end

end ExtendedRiemannHypothesis_1.DedekindArithmetic_9
