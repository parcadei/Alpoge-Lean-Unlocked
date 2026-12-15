module
public import P.DisjointFamilyEstimate_M10878
public import P.ExistsRescaledParameterBounds_M77223
public import P.BoundedAndZeroSmul_M44795
public import P.LieRepresentationOfAdjointGeneration_M09290
public import P.FinsetSumCharacterCongr_M81169
public import P.FinitePolynomialSystemEstimate_M25480

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeSampling
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

theorem bilinear_form_le_sum_form {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ : Type} (t : Finset σ) (f : σ → X)
    (z : X) : ∑ q ∈ t, matrix_family_bilinear_form (f q) z ≤ matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum t f) z := by
  have key : ∀ l : List σ, (l.map fun q => matrix_family_bilinear_form (f q) z).sum ≤ matrix_family_bilinear_form ((l.map f).foldr (· ⊞₂ ·) 0) z := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      have h := pairing_box_add_of_opposite z (f q) ((l.map f).foldr (· ⊞₂ ·) 0)
      rw [matrix_family_pairing_comm z (f q), matrix_family_pairing_comm z, matrix_family_pairing_comm z] at h
      linarith
  have e : ∑ q ∈ t, matrix_family_bilinear_form (f q) z = (t.toList.map fun q => matrix_family_bilinear_form (f q) z).sum := by
    first
      | exact (Finset.sum_map_toList t _).symm
      | exact (Finset.h_arg_4595 t _).symm
      | simp
  rw [e]
  exact key t.toList

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}

theorem projective_cases_observable_relation (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    observable_relation (projective_linear_combination E₁ E₂ v) (exi_114 E₁ E₂) ∧ observable_relation (projective_cases E₁ E₂ v) (exi_114 E₁ E₂) := by
  constructor <;> intro ω ω' h <;> simp only [exi_114, Prod.mk.injEq] at h <;> cases v <;>
    simp [projective_linear_combination, projective_cases, h.1, h.2]

private theorem bounded_sum_filtration_increments_1 {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    bou_100 E (sum_filtration_increments S n a E) := by
  have h := (filtration_sum_descends S ha le_rfl hE).1
  refine bou_100.mono h ?_
  intro ω ω' hω
  simp only [Function.comp_apply, hω]

theorem projective_residue_weight_mem_polar_cone {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (v : OnePoint (ZMod p)) : mem_polar_cone_1 (projective_residue_weight S n a c E₁ E₂ v) :=
  PrimeWeights.sum_mem_polar_cone_1 (equivariant_sum_filtration_increments S ha) (equivariant_sum_filtration_increments S hc) (uniformization_projective_transform hE v).1

omit [W.IsDense] in
theorem indep_norm_sq_bound [W.IsDense] {Γ Δ : Type} {Z₁ : characteristic_locus → Γ} {Z₂ : characteristic_locus → Δ} (hi : Indep Z₁ Z₂) {x y : W.M.F}
    (hx : mem_polar_cone_1 x) (hx₁ : bou_100 Z₁ x) (hy : bou_100 Z₂ y) : isi_100 (x ⊞₂ y) ^ 2 = isi_100 x ^ 2 + isi_100 y ^ 2 := by
  have h := (polar_cone_of_indep hi hx PrimeAverages.zero_mem_polar_cone (by rw [box_zero_eq_top]; exact hx) hx₁ (ProjectiveKobayashiChain.bounded_parameter_set_at_zero Z₁) hy
    (ProjectiveKobayashiChain.bounded_parameter_set_at_zero Z₂)).1
  rw [box_zero_eq_top] at h
  simpa [isi_100] using h

end com_125.Cone.PrimeSampling
