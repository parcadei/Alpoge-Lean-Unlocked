module

public import P.LiftedCharacter_M52468

@[expose] public section

namespace ExtendedRiemannHypothesis_1.LocalPlaceEstimates

open NumberField

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]
  {V : Type} [AddCommGroup V] [Module ℂ V]

namespace GaloisExtension_4

variable (L M) in
noncomputable def exists_bounded_stabilizer_lift : distinguished_galois_subgroup K M →* Gal(L/K) :=
  (AlgEquiv.restrictNormalHom L).comp distinguished_subgroup_inclusion

theorem quotient_projection_surjective : Function.Surjective (distinguished_subgroup_inclusion (K := K) (L := M)) := by
  intro σ
  refine ⟨⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun q => ?_), fun x => σ.commutes x⟩, ?_⟩
  · rw [eq_ratCast (algebraMap ℚ M) q]
    exact map_ratCast σ.toRingEquiv q
  · ext x
    rfl

theorem stabilizer_lift_surjective : Function.Surjective (exists_bounded_stabilizer_lift (K := K) L M) := by
  intro g
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M g
  obtain ⟨h, rfl⟩ := quotient_projection_surjective (K := K) (M := M) σ
  exact ⟨h, rfl⟩

theorem trace_eq_det_of_rank_one (h1 : Module.finrank ℂ V = 1) (φ : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ V φ = LinearMap.det φ := by
  haveI : Module.Finite ℂ V := Module.finite_of_finrank_eq_succ h1
  let b := Module.finBasisOfFinrankEq ℂ V h1
  rw [LinearMap.trace_eq_matrix_trace ℂ b, ← LinearMap.det_toMatrix b, Matrix.trace_fin_one,
    Matrix.det_fin_one]

end GaloisExtension_4

open GaloisExtension_4

theorem exists_representation_with_character (hI : exists_rep_with_induced_character_and_invariants) [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ' : Representation ℂ Gal(M/ℚ) W),
      (∀ g, ρ'.character g = lifted_character M ρ g) ∧
        Module.finrank ℂ ρ'.invariants = Module.finrank ℂ ρ.invariants := by
  let τ : Representation ℂ (distinguished_galois_subgroup K M) V := MonoidHom.comp ρ (exists_bounded_stabilizer_lift L M)
  have hinv : τ.invariants = ρ.invariants := by
    ext v
    simp only [Representation.mem_invariants]
    constructor
    · intro h g
      obtain ⟨x, rfl⟩ := stabilizer_lift_surjective (K := K) (L := L) (M := M) g
      exact h x
    · intro h x
      exact h (exists_bounded_stabilizer_lift L M x)
  obtain ⟨W, ist_101, ite_101, ite_102, ρ', hch, hdim⟩ := hI Gal(M/ℚ) (distinguished_galois_subgroup K M) V τ
  refine ⟨W, ist_101, ite_101, ite_102, ρ', fun g => ?_, ?_⟩
  · rw [hch]
    rfl
  · rw [hdim, hinv]

theorem exists_subgroup_character [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (h1 : Module.finrank ℂ V = 1) :
    ∃ ψ : distinguished_galois_subgroup K M →* ℂˣ, ∀ g, lifted_character M ρ g = subgroup_character_value_1 (distinguished_galois_subgroup K M) ψ g := by
  refine ⟨(Units.map (LinearMap.det : (V →ₗ[ℂ] V) →* ℂ)).comp
    ((Representation.asGroupHom ρ).comp (exists_bounded_stabilizer_lift L M)), fun g => ?_⟩
  refine congrArg (fun F => induced_function_condition (distinguished_galois_subgroup K M) F g) (funext fun h => ?_)
  simp only [subgroup_character_sum, cyclotomic_galois_character, MonoidHom.comp_apply, Units.coe_map,
    Representation.asGroupHom_apply]
  exact trace_eq_det_of_rank_one h1 _

end ExtendedRiemannHypothesis_1.LocalPlaceEstimates
