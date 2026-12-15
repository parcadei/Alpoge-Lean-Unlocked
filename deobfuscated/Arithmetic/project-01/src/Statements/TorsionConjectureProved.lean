import Statements.TorsionConjecture
import P.ComapTrivialOrDiscrete_M29306

namespace TorsionConjectureProof

open Module

theorem definitions_eq_2 :
    @TorsionConjecture.AbelianSetting.Algebraic = @_root_.AbelianSetting_1.Algebraic_1 ∧
    @TorsionConjecture.AbelianSetting.Ground = @_root_.AbelianSetting_1.Ground_1 ∧
    @TorsionConjecture.AbelianSetting.specMap = @_root_.AbelianSetting_1.specMap_1 ∧
    @TorsionConjecture.TorsionPoints.bound = @_root_.TorsionPoints_1.bound ∧
    @TorsionConjecture.TorsionPoints.IsCM = @_root_.TorsionPoints_1.IsCM_1 ∧
    @TorsionConjecture.TorsionPoints.CMFieldProperties = @_root_.TorsionPoints_1.CMFieldProperties_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

noncomputable def projective_criterion_of_model {F : Type} [Field F] (A : TorsionConjecture.AbelianSetting.AbelianVariety F) : _root_.AbelianSetting_1.AbelianVariety_1 F where
  toGrp := A.toGrp
  proper := A.proper
  integral := A.integral

noncomputable def model_of_projective_criterion {F : Type} [Field F] (A : _root_.AbelianSetting_1.AbelianVariety_1 F) : TorsionConjecture.AbelianSetting.AbelianVariety F where
  toGrp := A.toGrp
  proper := A.proper
  integral := A.integral

theorem inverse {F : Type} [Field F] :
    (∀ A : TorsionConjecture.AbelianSetting.AbelianVariety F, model_of_projective_criterion (projective_criterion_of_model A) = A) ∧
      ∀ A : _root_.AbelianSetting_1.AbelianVariety_1 F, projective_criterion_of_model (model_of_projective_criterion A) = A :=
  ⟨fun _ => rfl, fun _ => rfl⟩

def Clause : Prop := ∀ g d (K : _root_.AbelianSetting_1.Ground_1) [NumberField K] (A : _root_.AbelianSetting_1.AbelianVariety_1 K),
  finrank ℚ K ≤ d → A.relative_dimension_eq_one ≤ g → _root_.TorsionPoints_1.torsion_conjecture_1 (_root_.TorsionPoints_1.bound g d) A

theorem torsion_iff_clause : TorsionConjecture.Torsion ↔ Clause :=
  ⟨fun h g d K _ A => h g d K (model_of_projective_criterion A), fun h g d K _ A => h g d K (projective_criterion_of_model A)⟩

theorem clause_of_torsion_conjecture (h : _root_.TorsionPoints_1.torsion_conjecture) : Clause :=
  fun g d K _ A hd hg => (h g d K A A hd hg hg).2.2.2.2.1

theorem iff : TorsionConjecture.Statement ↔ (Clause ∧ (type_of% @TorsionPoints_1.differential_membership_iff)) :=
  and_congr torsion_iff_clause Iff.rfl

theorem statement_proved_2 : TorsionConjecture.Statement :=
  iff.2 ⟨clause_of_torsion_conjecture TorsionPoints_1.exists_galois_extension_of_solution, TorsionPoints_1.differential_membership_iff⟩

end TorsionConjectureProof
