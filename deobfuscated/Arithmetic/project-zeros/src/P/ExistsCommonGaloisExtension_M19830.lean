module

public import P.LiftedCharacter_M52468

@[expose] public section

namespace ExtendedRiemannHypothesis_1.LocalPlaceEstimates

open NumberField IntermediateField

theorem exists_common_galois_extension (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : Algebra L M)
      (_ : IsScalarTower K L M) (_ : IsGalois ℚ M), IsGalois K M := by
  let A := AlgebraicClosure L
  haveI : Algebra.IsAlgebraic ℚ A := Algebra.IsAlgebraic.trans ℚ L A
  haveI : IsAlgClosure ℚ A := ⟨inferInstance, inferInstance⟩
  haveI : Normal ℚ A := IsAlgClosure.normal ℚ A
  let M := normalClosure ℚ L A
  haveI hfin : FiniteDimensional ℚ M := inferInstance
  haveI hnorm : Normal ℚ M := inferInstance
  haveI h_loc_19729 : IsGalois ℚ M := ⟨⟩
  letI is_algebraic_of_integral_generators : Algebra K M := ((algebraMap L M).comp (algebraMap K L)).toAlgebra
  haveI tow : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower ℚ K M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  haveI exists_bounded_lattice_generators_1 : NumberField M := ⟨⟩
  refine ⟨M, inferInstance, exists_bounded_lattice_generators_1, is_algebraic_of_integral_generators, inferInstance, tow, ?_, ?_⟩
  · convert h_loc_19729
  · exact IsGalois.tower_top_of_isGalois ℚ K M

end ExtendedRiemannHypothesis_1.LocalPlaceEstimates
