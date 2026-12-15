module

public import P.FamilyBoundSmul_M43210
public import P.SumFiltrationIncrementsCongr_M91076
public import P.NonnegativeFamilyBoundZero_M16394

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

theorem scaled_interlaced_family_bound (hW : pri_102) {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (hac : ∀ i, ∀ μ ∈ ima_100 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (t : ℝ≥0) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ ima_100 p, t * a m μ = t * c m μ ∨
      (2 * μ / N.card ≤ ((t * a m μ : ℝ≥0) : ℝ) - (t * c m μ : ℝ≥0) ∧
        ((t * a m μ : ℝ≥0) : ℝ) - (t * c m μ : ℝ≥0) ≤ μ))
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Indep (exi_114 E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, bou_100 Z (y v)) (s : OnePoint (ZMod p)) :
    real_place_factor p N (fun v => projective_residue_weight S n (t • a) (t • c) E₁ E₂ v ⊞₂ y v) s =
      (N.card : ℝ≥0) • projective_residue_weight S n (t • a - combined_scale_bound N.card (t • a) (t • c))
          (t • c + combined_scale_bound N.card (t • a) (t • c)) E₁ E₂ s ⊞₂ real_place_factor p N y s := by
  have h_le_8098 : ∀ i, ∀ μ ∈ ima_100 p, (t • c) i μ ≤ (t • a) i μ ∧ (t • a) (i + 1) μ ≤ (t • c) i μ := by
    intro i μ hμ
    obtain ⟨h1, h2⟩ := hac i μ hμ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left h1 t.2, mul_le_mul_of_nonneg_left h2 t.2⟩
  exact weight_comparison_of_disjunction S hW (ha.smul t) (hc.smul t) h_le_8098 hk hd hE int_109 hy s

theorem projective_residue_weight_unit {b e : ℕ → ℝ → ℝ≥0} (hb : nonnegative_function_family_bound n b) (he : nonnegative_function_family_bound n e)
    (hint : ∀ m, ∀ μ ∈ ima_100 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (wi : ℤ)
    (a : ℕ) (ha : (a : ZMod p) ≠ 0) :
    projective_residue_weight S n b e E₁ E₂ (((wi : ZMod p) + (a : ZMod p)⁻¹ : ZMod p) : OnePoint (ZMod p)) =
      sum_filtration_increments S n b (fun ω => (a : ZMod (p ^ n)) * (E₁ ω + (wi : ZMod (p ^ n)) * E₂ ω) + E₂ ω) ⊞₂
        sum_filtration_increments S n e E₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ (c : ℕ → ℝ → ℝ≥0) (F : characteristic_locus → ZMod (p ^ 0)), sum_filtration_increments S 0 c F = 0 := by
      intro c F
      simp [sum_filtration_increments, prime_power_fiber_scaling_finset_sum]
    simp only [projective_residue_weight, scaled_pair_sum, h0]
  have hdvd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  have hc : ∀ x : ZMod (p ^ n), admissible_ray_of_local_bounds p 0 x = ZMod.castHom hdvd (ZMod p) x := by
    intro x
    rw [com_125.Cone.ray_zero_eq_cast, ZMod.castHom_apply, ZMod.cast_eq_val]
  apply uniformized_line_comparison S hb he hint hE
  refine ⟨!![(a : ZMod (p ^ n)), (a : ZMod (p ^ n)) * (wi : ZMod (p ^ n)) + 1; 0, 1], ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    simp only [mul_one, mul_zero, sub_zero]
    apply com_125.Cone.is_unit_of_residue_ne_zero
    rw [hc, map_natCast]
    exact ha
  · funext ω
    simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two]
    ring
  · funext ω
    simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two]
  · refine ⟨Units.mk0 (a : ZMod p) ha, fun ω => ?_⟩
    have hai : (a : ZMod p) * (a : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ ha
    simp only [projective_linear_combination, hc, map_add, map_mul, map_natCast, map_intCast, Units.val_mk0, ZMod.natCast_zmod_val]
    linear_combination (-(ZMod.castHom hdvd (ZMod p) (E₂ ω))) * hai

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
