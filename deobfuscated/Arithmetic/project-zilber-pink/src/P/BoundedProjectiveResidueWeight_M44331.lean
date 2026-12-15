module
public import P.ProjectiveLineMapCondition_M33943
public import P.SumFiltrationIncrementsCongr_M91076
public import P.InterpolantZero_M29110
public import P.MatrixBoundsOfEntrywiseApprox_M14974
public import P.FinitePolynomialSystemEstimate_M25480

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeMoments
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

theorem residue_projection_comp_eq_self (E : characteristic_locus → ZMod (p ^ n)) : dist_le_of_rare_residue_error p n ∘ E = E := by
  funext ω
  simp [dist_le_of_rare_residue_error]

theorem bou_100.bounded_parameter_filtration_increments {E : characteristic_locus → ZMod (p ^ n)} (ha : nonnegative_function_family_bound n a) (hE : siegel_uniformization_1 E) : bou_100 E (sum_filtration_increments S n a E) := by
  have h := (filtration_sum_descends S ha le_rfl hE).1
  rwa [residue_projection_comp_eq_self] at h

theorem projective_combination_observable (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    observable_relation (projective_linear_combination E₁ E₂ v) (exi_114 E₁ E₂) := by
  intro ω ω' h
  simp only [exi_114, Prod.mk.injEq] at h
  cases v with
  | infty => simp [projective_linear_combination, h.2]
  | coe s => simp [projective_linear_combination, h.1, h.2]

theorem projective_cases_observable (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    observable_relation (projective_cases (p := p) E₁ E₂ v) (exi_114 E₁ E₂) := by
  intro ω ω' h
  simp only [exi_114, Prod.mk.injEq] at h
  cases v with
  | infty => simp [projective_cases, h.1]
  | coe s => simp [projective_cases, h.2]

theorem bou_100.bounded_projective_residue_weight (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (v : OnePoint (ZMod p)) : bou_100 (exi_114 E₁ E₂) (projective_residue_weight S n a c E₁ E₂ v) := by
  have hl := (uniformization_projective_transform (p := p) hE v).1
  exact ModularMeasures.exists_uniform_witt_bound_1 ((bou_100.bounded_parameter_filtration_increments S ha hl.exists_level_three_translate).mono (projective_combination_observable E₁ E₂ v))
    ((bou_100.bounded_parameter_filtration_increments S hc hl.snd).mono (projective_cases_observable E₁ E₂ v))

end com_125.Cone.PrimeMoments
