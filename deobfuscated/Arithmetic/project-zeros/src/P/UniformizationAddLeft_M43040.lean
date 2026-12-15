module
public import P.SiegelScaleEstimate_M48164
public import P.ExistsLipschitzRemainder_M12605
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.FiniteFieldMeasure
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone

theorem uniformization_add_left {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 (exi_114 E E')) :
    siegel_uniformization_1 fun ω => E ω + E' ω := by
  let e : Γ × Γ ≃ Γ × Γ :=
    { toFun := fun p => (p.1 + p.2, p.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h2 : siegel_uniformization_1 (exi_114 (fun ω => E ω + E' ω) E') := siegel_uniformization_comp_equiv h e
  exact siegel_uniformization_fst_of_prod_1 h2

theorem uniformization_distance_transfer {K : Type} [Field K] {W : NormalizedMeasureAction K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
    {x y : (characteristic_locus → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E₀ h_loc_9778 : characteristic_locus → Γ} (h₀ : siegel_uniformization_1 (exi_114 E₀ h_loc_9778))
    {δ : ℝ} (hd : dist (x (fun ω => E₀ ω + h_loc_9778 ω) ⊞₂ y h_loc_9778) (x E₀ ⊞₂ y h_loc_9778) ≤ δ) : observable_family_close δ x y := by
  intro E E' hE
  obtain ⟨g, hg, hg'⟩ := weight_three_modular_form_comparison h₀.1 hE.1 (uniformizations_equivalent h₀ hE)
  subst hg hg'
  have e1 : x (fun ω => prime_power_lift_condition_reindex g E₀ ω + prime_power_lift_condition_reindex g h_loc_9778 ω) = g • x (fun ω => E₀ ω + h_loc_9778 ω) := by
    rw [hx g _ (uniformization_add_left h₀)]
    rfl
  rw [e1, ← hx g E₀ (siegel_uniformization_fst_of_prod_1 h₀), ← hy g h_loc_9778 (uniformization_right h₀)]
  simp only [NormalizedMeasureAction.smul_eq_left_mul_matrix, ← NormalizedMeasureAction.action_map_add, (W.isometry_configuration_permutation g).dist_eq]
  exact hd

end ExtendedRiemannHypothesis_1.Full_1.FiniteFieldMeasure
