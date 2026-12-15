module

public import P.PiRepresentation_M64843

@[expose] public section

namespace ExtendedRiemannHypothesis_1.DedekindArithmetic_9

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

def prod_invariants_equiv {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    (ρ.prod σ).invariants ≃ₗ[ℂ] ρ.invariants × σ.invariants where
  toFun x :=
    (⟨x.1.1, (ρ.mem_invariants _).2 fun g => by
        simpa using congrArg Prod.fst (((ρ.prod σ).mem_invariants _).1 x.2 g)⟩,
      ⟨x.1.2, (σ.mem_invariants _).2 fun g => by
        simpa using congrArg Prod.snd (((ρ.prod σ).mem_invariants _).1 x.2 g)⟩)
  invFun y := ⟨(y.1.1, y.2.1), ((ρ.prod σ).mem_invariants _).2 fun g =>
    Prod.ext (by simpa using (ρ.mem_invariants _).1 y.1.2 g)
      (by simpa using (σ.mem_invariants _).1 y.2.2 g)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem injective_intertwiner_bound {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W} (f : Representation.IntertwiningMap ρ σ)
    (hf : Function.Injective f) :
    Module.finrank ℂ ρ.invariants ≤ Module.finrank ℂ σ.invariants := by
  have is_unit_of_matrix_base_change : ∀ x ∈ ρ.invariants, f.toLinearMap x ∈ σ.invariants := fun x hx =>
    (σ.mem_invariants _).2 fun g => by
      rw [Representation.IntertwiningMap.toLinearMap_apply, ← f.isIntertwining,
        (ρ.mem_invariants x).1 hx g]
  refine LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap.restrict is_unit_of_matrix_base_change) ?_
  intro a b hab
  apply Subtype.ext
  apply hf
  simpa [LinearMap.restrict_apply] using congrArg Subtype.val hab

theorem cyclotomic_character_prod {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (σ : Representation ℂ (L ≃ₐ[K] L) W) :
    cyclotomic_galois_character (ρ.prod σ) = cyclotomic_galois_character ρ + cyclotomic_galois_character σ ∧
      Module.finrank ℂ (ρ.prod σ).invariants =
        Module.finrank ℂ ρ.invariants + Module.finrank ℂ σ.invariants := by
  refine ⟨funext fun g => ?_, ?_⟩
  · show LinearMap.trace ℂ (V × W) ((ρ g).prodMap (σ g)) = cyclotomic_galois_character ρ g + cyclotomic_galois_character σ g
    exact LinearMap.trace_prodMap' _ _
  · rw [(prod_invariants_equiv ρ σ).finrank_eq, Module.finrank_prod]

theorem cyclotomic_character_equiv {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (σ : Representation ℂ (L ≃ₐ[K] L) W) (e : ρ.Equiv σ) :
    cyclotomic_galois_character ρ = cyclotomic_galois_character σ ∧ Module.finrank ℂ ρ.invariants = Module.finrank ℂ σ.invariants := by
  refine ⟨funext fun g => ?_, le_antisymm ?_ ?_⟩
  · simp only [cyclotomic_galois_character]
    rw [← Representation.Equiv.conj_apply_self g e, LinearMap.trace_conj']
  · exact injective_intertwiner_bound e.toIntertwiningMap e.toLinearEquiv.injective
  · exact injective_intertwiner_bound e.symm.toIntertwiningMap e.symm.toLinearEquiv.injective

end

end ExtendedRiemannHypothesis_1.DedekindArithmetic_9
