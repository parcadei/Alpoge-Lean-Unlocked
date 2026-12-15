import Statements.BombieriLangHypersurface
import P.ExistsContinuousLinearEquivUniformizat_M53116
import P.EffectiveFormBoundedMono_M79390

namespace BombieriLangHypersurfaceProof

theorem definitions_eq_2 :
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.w_arith.V.EffectiveForm_1.Bounded_1 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.w_arith.V.EffectiveForm_1.Exceptional_1 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.w_arith.V.EffectiveForm_1.Alg_102 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @_root_.w_arith.V.EffectiveForm_1.Quo_100 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.w_arith.V.SchemeSetting_1.wedgeD_1 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.w_arith.V.SchemeSetting_1.PluriForm_1 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @_root_.w_arith.V.SchemeSetting_1.IsRegularOn_1 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.w_arith.V.SchemeSetting_1.HasTrdeg_1 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.w_arith.V.SchemeSetting_1.IsDivisorial_1 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.w_arith.V.SchemeSetting_1.IndependentRatios_1 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @_root_.w_arith.V.SchemeSetting_1.IsGeneralType_1 ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial = @_root_.w_arith.V.SchemeSetting_1.BigDivisorial_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def projective_criterion_of_model {k : Type} [Field k] (V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) : _root_.w_arith.V.SchemeSetting_1.HomogeneousPrimeIdeal k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

def model_of_projective_criterion {k : Type} [Field k] (V : _root_.w_arith.V.SchemeSetting_1.HomogeneousPrimeIdeal k) : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

theorem inverse {k : Type} [Field k] :
    (∀ V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k, model_of_projective_criterion (projective_criterion_of_model V) = V) ∧
      ∀ V : _root_.w_arith.V.SchemeSetting_1.HomogeneousPrimeIdeal k, projective_criterion_of_model (model_of_projective_criterion V) = V :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem one_hypersurface_iff (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.DivisorialModels.OneHypersurface G ↔ _root_.w_arith.polynomial_submodule_integrality_condition.bombieri_lang_hypersurface_bound G :=
  ⟨fun h g k _ _ θ V => h g k θ (model_of_projective_criterion V), fun h g k _ _ θ V => h g k θ (projective_criterion_of_model V)⟩

theorem general_over_iff_field_condition (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver G ↔ _root_.w_arith.ProjectiveHeights_1.hypersurface_orbit_bound G :=
  ⟨fun h g k _ _ θ V => h g k θ (model_of_projective_criterion V), fun h g k _ _ θ V => h g k θ (projective_criterion_of_model V)⟩

theorem one_hypersurface_over_iff (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.OneHypersurfaceOver G ↔ _root_.w_arith.ProjectiveHeights_1.hypersurface_uniform_bound G :=
  ⟨fun h g k _ _ θ V => h g k θ (model_of_projective_criterion V), fun h g k _ _ θ V => h g k θ (projective_criterion_of_model V)⟩

theorem sized_data_exist_iff : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist ↔ _root_.w_arith.V.SchemeSetting_1.hypersurface_field_bound :=
  ⟨fun h k _ _ V => h k (model_of_projective_criterion V), fun h k _ _ V => h k (projective_criterion_of_model V)⟩

theorem iff : BombieriLangHypersurface.Statement ↔ ((type_of% @w_arith.polynomial_submodule_integrality_condition.ackermann_hypersurface_bound) ∧
    ((type_of% @w_arith.ProjectiveHeights_1.hypersurface_ackermann_bound) ∧ (type_of% @w_arith.ProjectiveHeights_1.hypersurface_uniform_bound_ackermann)) ∧
      (type_of% @w_arith.V.SchemeSetting_1.hypersurface_field_bound_holds)) :=
  and_congr (one_hypersurface_iff _) (and_congr (and_congr (general_over_iff_field_condition _) (one_hypersurface_over_iff _)) sized_data_exist_iff)

theorem statement_proved_2 : BombieriLangHypersurface.Statement :=
  iff.2 ⟨w_arith.polynomial_submodule_integrality_condition.ackermann_hypersurface_bound, ⟨w_arith.ProjectiveHeights_1.hypersurface_ackermann_bound,
    w_arith.ProjectiveHeights_1.hypersurface_uniform_bound_ackermann⟩, w_arith.V.SchemeSetting_1.hypersurface_field_bound_holds⟩

end BombieriLangHypersurfaceProof
