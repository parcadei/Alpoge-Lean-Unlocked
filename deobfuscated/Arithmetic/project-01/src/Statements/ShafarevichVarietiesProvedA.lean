import Statements.ShafarevichVarieties
import P.Count_M27131

theorem ShafarevichVarietiesProofA.definitions_eq_2 :
    @ShafarevichVarieties.SmoothHypersurfaces.IsSmoothForm = @_root_.SmoothHypersurfaces_1.IsSmoothForm_1 ∧
    @ShafarevichVarieties.SmoothHypersurfaces.subst = @_root_.SmoothHypersurfaces_1.subst ∧
    @ShafarevichVarieties.SmoothHypersurfaces.Quantitative.GoodReduction = @_root_.SmoothHypersurfaces_1.Quantitative_1.GoodReduction_1 ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.cond = @_root_.SmoothHypersurfaces_1.EffectiveCase_1.cond_1 ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.Szpiro = @_root_.SmoothHypersurfaces_1.EffectiveCase_1.Szpiro_1 ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.Count = @_root_.SmoothHypersurfaces_1.EffectiveCase_1.Count_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ShafarevichVarietiesProofA.sta_101 : ShafarevichVarieties.Hypersurfaces = ((type_of% @CountingProperties.count_1) ∧ (type_of% @CountingProperties.OverField_1)) :=
  rfl

theorem ShafarevichVarietiesProofA.statement_proved_2 : ShafarevichVarieties.Hypersurfaces :=
  ShafarevichVarietiesProofA.sta_101.mpr ⟨CountingProperties.count_1, CountingProperties.OverField_1⟩
