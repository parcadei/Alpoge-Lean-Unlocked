module
public import P.ConeOfNonnegativeFamily_M90789

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

theorem nonnegative_family_bound_mono {n n' : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (h : n ≤ n') : nonnegative_function_family_bound n' a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (h.trans hm)⟩

theorem sq_sub_min_midpoint (x y : ℝ≥0) :
    ((x : ℝ) - ((min x ((x + y) / 2) : ℝ≥0) : ℝ)) ^ 2 = ((x - y : ℝ≥0) : ℝ) ^ 2 / 4 := by
  rw [NNReal.coe_min, NNReal.coe_sub_def]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
  rcases le_total (x : ℝ) y with h | h
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem sq_sub_max_midpoint (x y : ℝ≥0) :
    ((y : ℝ) - ((max y ((x + y) / 2) : ℝ≥0) : ℝ)) ^ 2 = ((x - y : ℝ≥0) : ℝ) ^ 2 / 4 := by
  rw [NNReal.coe_max, NNReal.coe_sub_def]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
  rcases le_total (x : ℝ) y with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem mid_eq_of_dist_sq {X : Type*} [MetricSpace X] [Had_100 X] {x x' z : X} {g : ℝ} (h₁ : dist x z ^ 2 = g / 2)
    (h₂ : dist x' z ^ 2 = g / 2) (h₃ : 2 * g ≤ dist x x' ^ 2) : mid x x' = z := by
  have uniform_point_valuation_bound := dist_sq_geodesic_le x x' z (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm z x, dist_comm z x', h₁, h₂] at uniform_point_valuation_bound
  have hsq : dist z (exists_iterate_stable_prime_subset x x' (1 / 2)) ^ 2 ≤ 0 := by nlinarith
  have h0 : dist z (exists_iterate_stable_prime_subset x x' (1 / 2)) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hsq (sq_nonneg _))
  exact (dist_eq_zero.1 h0).symm

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}

theorem dist_box_sum_filtration_increments_sq_eq_add {a a' c c' : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (ha' : nonnegative_function_family_bound n a') (hc : nonnegative_function_family_bound n c)
    (hc' : nonnegative_function_family_bound n c') {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) :
    dist (sum_filtration_increments S n a E₁ ⊞₂ sum_filtration_increments S n c E₂) (sum_filtration_increments S n a' E₁ ⊞₂ sum_filtration_increments S n c' E₂) ^ 2 =
      subspace_comparison p n a a' + subspace_comparison p n c c' := by
  have h₁ : siegel_uniformization_1 E₁ := hE.exists_level_three_translate
  have h₂ : siegel_uniformization_1 E₂ := hE.snd
  have f₁ := S.cone_additive_and_bounded (n := n) h₁
  have f₂ := S.cone_additive_and_bounded (n := n) h₂
  have m₁ := cone_of_nonnegative_family S (E := E₁) ha
  have m₁' := cone_of_nonnegative_family S (E := E₁) ha'
  have m₂ := cone_of_nonnegative_family S (E := E₂) hc
  have m₂' := cone_of_nonnegative_family S (E := E₂) hc'
  obtain ⟨d, -, -⟩ := polar_cone_of_indep (siegel_uniformization_1.alg_100 hE) (f₁.2 _ m₁).1 (f₁.2 _ m₁').1 (f₁.2 _ (f₁.1.box _ m₁ _ m₁')).1
    (f₁.2 _ m₁).2 (f₁.2 _ m₁').2 (f₂.2 _ m₂).2 (f₂.2 _ m₂').2
  rw [d, dist_sq_filtration_sums S ha ha' h₁, dist_sq_filtration_sums S hc hc' h₂]

end com_125.Cone.PrimeMeasures
