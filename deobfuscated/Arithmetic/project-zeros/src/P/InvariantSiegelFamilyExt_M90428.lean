module

public import P.SquareCornerBounds_M08298
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.IndependentFactorEstimate_M13521
public import P.MatrixFamilyPairingComm_M10674
public import P.ExistsHermitianQuadraticPotential_M77540
public import P.BoundedAndZeroSmul_M44795

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FiniteResidueMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

namespace FiniteMeasureSpace

theorem dist_configuration_smul (g : residue_coordinate_space) (x y : w.A.M.F) : dist (g • x) (g • y) = dist x y := by
  have hn : ∀ z : w.A.M.F, isi_100 (g • z) ^ 2 = isi_100 z ^ 2 := fun z => by
    rw [← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, bilinear_form_smul_invariant_1]
  have hsq : dist (g • x) (g • y) ^ 2 = dist x y ^ 2 := by
    rw [MetricCone.dist_sq_eq_symm_integral, MetricCone.dist_sq_eq_symm_integral, hn, hn, bilinear_form_smul_invariant_1]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at h

theorem dist_eq_of_uniform {Γ : Type} [Fintype Γ] (y y' : Inv_100 w Γ) (X X' : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) (hX' : siegel_uniformization_1 X') :
    dist (y.Y X) (y'.Y X) = dist (y.Y X') (y'.Y X') := by
  obtain ⟨g, hg⟩ := WeightFiltrationSplitting.eventually_uniform_local_bound hX hX'
  rw [← hg, ← y.eqv g X hX, ← y'.eqv g X hX, dist_configuration_smul]

theorem invariant_siegel_family_ext_1 {Γ : Type} [Fintype Γ] {y y' : Inv_100 w Γ} (h : y.Y = y'.Y) : y = y' := by
  cases y
  cases y'
  cases h
  rfl

theorem two_smul_half_smul (x : w.A.M.F) : (2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • x) = x := by
  rw [smul_smul]
  norm_num

end FiniteMeasureSpace

open FiniteMeasureSpace in
theorem square_corner_comparison_1 {Θ Φ : Type} [Fintype Θ] [Fintype Φ] {y₁ y₂ h_loc_5272 y₂' : Inv_100 w (Θ × Φ)} {ε s : ℝ}
    (hε : 0 ≤ ε) (hs : 0 ≤ s) (h₁ : SquareCornerBounds (exists_annihilator_mod_principal 1 Prod.fst Prod.snd y₁) h_loc_5272 ε)
    (h₂ : SquareCornerBounds (exists_annihilator_mod_principal 1 Prod.fst Prod.snd y₂) y₂' ε) {Y : characteristic_locus → Θ × Φ} (hY : siegel_uniformization_1 Y)
    (hd : dist (y₁.Y Y) (y₂.Y Y) ^ 2 ≤ dist (h_loc_5272.Y Y) (y₂'.Y Y) ^ 2 + s) :
    dist ((exists_annihilator_mod_principal 2 Prod.fst Prod.snd (add y₁ y₂)).Y Y) ((add h_loc_5272 y₂').Y Y) ^ 2 ≤
      s + 4 * ε * √(dist (h_loc_5272.Y Y) (y₂'.Y Y) ^ 2 + s) + 4 * ε ^ 2 := by
  set D := dist (y₁.Y Y) (y₂.Y Y) with hD
  set D' := dist (h_loc_5272.Y Y) (y₂'.Y Y) with hD'
  set m : Inv_100 w (Θ × Φ) := (add y₁ y₂).smul (1 / 2) with hm
  have hmid : ∀ X : characteristic_locus → Θ × Φ, m.Y X = Ari_102.Had_100.mid (y₁.Y X) (y₂.Y X) := fun X => by
    rw [MetricCone.midpoint_eq_half_smul_sum]
    rfl
  have h_loc_1492 : SquareCornerBounds m y₁ (D / 2) := fun X hX => by
    rw [hmid, dist_comm]
    unfold Ari_102.Had_100.mid
    rw [Ari_102.Had_100.NormLimits.dist_interpolate_1 _ _ Ari_102.Had_100.NormLimits.half_characteristic_mem_level, dist_eq_of_uniform y₁ y₂ X Y hX hY]
    first | (rw [← hD]; linarith) | linarith
  have h_loc_15707 : SquareCornerBounds m y₂ (D / 2) := fun X hX => by
    rw [hmid]
    unfold Ari_102.Had_100.mid
    rw [Ari_102.Had_100.NormLimits.dist_segment_right_1 _ _ Ari_102.Had_100.NormLimits.half_characteristic_mem_level, dist_eq_of_uniform y₁ y₂ X Y hX hY]
    first | (rw [← hD]; linarith) | linarith
  set p := (exists_annihilator_mod_principal 1 Prod.fst Prod.snd m).Y Y with hp
  have ha : dist p (h_loc_5272.Y Y) ≤ D / 2 + ε :=
    (dist_triangle _ _ _).trans (add_le_add (SquareCornerBounds.exists_annihilator_mod_principal 1 Prod.fst Prod.snd h_loc_1492 Y hY) (h₁ Y hY))
  have hb : dist p (y₂'.Y Y) ≤ D / 2 + ε :=
    (dist_triangle _ _ _).trans (add_le_add (SquareCornerBounds.exists_annihilator_mod_principal 1 Prod.fst Prod.snd h_loc_15707 Y hY) (h₂ Y hY))
  have uniform_point_valuation_bound := Ari_102.Had_100.NormLimits.dist_midpoint_sq_le (h_loc_5272.Y Y) (y₂'.Y Y) p
  have hD0 : 0 ≤ D := dist_nonneg
  have hDs : D ≤ √(D' ^ 2 + s) := Real.le_sqrt_of_sq_le hd
  have extended_function_family : m.smul 2 = add y₁ y₂ := invariant_siegel_family_ext_1 (funext fun X => two_smul_half_smul _)
  have hleft : (exists_annihilator_mod_principal 2 Prod.fst Prod.snd (add y₁ y₂)).Y Y = (2 : ℝ≥0) • p := by
    rw [← extended_function_family, hp, ← annihilator_smul_apply 1 2 (by norm_num) Prod.fst Prod.snd m Y hY, mul_one]
  have hright : (add h_loc_5272 y₂').Y Y = (2 : ℝ≥0) • Ari_102.Had_100.mid (h_loc_5272.Y Y) (y₂'.Y Y) := by
    rw [MetricCone.midpoint_eq_half_smul_sum, two_smul_half_smul]
    rfl
  rw [hleft, hright, MetricCone.dist_smul_smul]
  have ha0 : 0 ≤ dist p (h_loc_5272.Y Y) := dist_nonneg
  have analytic_polynomial_condition_of_special_linear : 0 ≤ dist p (y₂'.Y Y) := dist_nonneg
  have hsa : dist p (h_loc_5272.Y Y) ^ 2 ≤ (D / 2 + ε) ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have qua_113 : dist p (y₂'.Y Y) ^ 2 ≤ (D / 2 + ε) ^ 2 := pow_le_pow_left₀ analytic_polynomial_condition_of_special_linear hb 2
  have h_le_2467 : ε * D ≤ ε * √(D' ^ 2 + s) := mul_le_mul_of_nonneg_left hDs hε
  push_cast
  nlinarith [uniform_point_valuation_bound, hsa, qua_113, hd, h_le_2467]

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.FiniteResidueMeasure_2
