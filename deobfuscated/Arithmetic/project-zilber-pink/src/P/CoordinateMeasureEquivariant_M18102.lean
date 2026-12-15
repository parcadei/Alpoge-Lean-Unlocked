module
public import P.FiniteUnionLeSum_M19182
public import P.ExistsUniformWeightPowerBound_M89921
public import P.NormFinsetSumLe_M33164
public import P.ExistsIterateCloseToConstant_M47972
public import P.BinEntropyLeThreeSqrt_M59847
public import P.FinitePolynomialSystemEstimate_M25480

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125.Field.Quantitative_1.GaloisExtensions_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem equivariant_foldr (w : FlatUltrafilterModel L) {q : ℕ} [NeZero q] {σ : Type} (x : σ → (characteristic_locus → mem_of_coordinate_extension w.D q) → w.W.M.F)
    (hx : ∀ i, Eqv (x i)) (l : List σ) : Eqv fun E => ((l.map fun i => x i E).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => intro g E _; simp [pri_109]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact Eqv.box (hx a) ih

theorem coordinate_measure_equivariant (w : FlatUltrafilterModel L) {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.scaled_measure_family sc q a) : Eqv fun E => w.coordinate_measure J E := by
  unfold FlatUltrafilterModel.coordinate_measure prime_power_fiber_scaling_finset_sum
  exact equivariant_foldr w (fun τ' => (J τ').Y) (fun τ' => (J τ').eqv) _

theorem galois_pairing_estimate (w : FlatUltrafilterModel L) {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.scaled_measure_family sc q a) {X X' : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) (hX' : siegel_uniformization_1 X') {Γ : Type} (f : mem_of_coordinate_extension w.D q → Γ) :
    matrix_family_bilinear_form (w.coordinate_measure J X) (witt_lift_matrix_condition w.W (f ∘ X)) = matrix_family_bilinear_form (w.coordinate_measure J X') (witt_lift_matrix_condition w.W (f ∘ X')) :=
  Eqv.independent_sum_matrix_estimate (x := fun E => w.coordinate_measure J E) (y := fun E : characteristic_locus → mem_of_coordinate_extension w.D q => witt_lift_matrix_condition w.W (f ∘ E)) (coordinate_measure_equivariant w J)
    (fun g E hE => smul_local_observable g (hE.1.comp f)) hX' hX

theorem coordinate_measure_test_bound (w : FlatUltrafilterModel L) {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.scaled_measure_family sc q a) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) :
    isi_100 (w.coordinate_measure J X) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (2 * √sc.T) := by
  unfold FlatUltrafilterModel.coordinate_measure
  refine (GaloisSubgroups_1.norm_finset_sum_le_1 w _ _).trans ?_
  refine (Finset.sum_le_sum fun τ' _ => FlatUltrafilterModel.InvariantPairApproximation.exists_uniform_weight_power_bound w (J τ') hX).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem galois_scale_comparison (w : FlatUltrafilterModel L) {sc sc' : RationalUltrascale} {q q' : ℕ} [NeZero q] [NeZero q']
    {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : w.scaled_measure_family sc q a) (J' : w.scaled_measure_family sc' q' a) {X : characteristic_locus → mem_of_coordinate_extension w.D q}
    {X' : characteristic_locus → mem_of_coordinate_extension w.D q'} (hX : siegel_uniformization_1 X) (hX' : siegel_uniformization_1 X') (hn : sc'.n = sc.n) (he : 100 * sc.e * sc.T ≤ 1)
    (lie_bracket_eq_zero_of_ne : 100 * sc'.e * sc'.T ≤ 1) :
    isi_100 (w.coordinate_measure J' X') ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (3 * √sc.T) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have outside_exceptional_primes : ∀ τ', isi_100 ((J' τ').Y X') ≤ 3 * √sc.T := by
    intro τ'
    have h1 := FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w (J τ') hX
    have h2 := FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w (J' τ') hX'
    have h3 := FlatUltrafilterModel.InvariantPairApproximation.exists_uniform_weight_power_bound w (J τ') hX
    have h4 : isi_100 ((J τ').Y X) ^ 2 ≤ 4 * sc.T := by
      have := mul_le_mul h3 h3 (matrix_norm_nonneg _) (by positivity)
      nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ sc.T)]
    have h5 : isi_100 ((J' τ').Y X') ^ 2 ≤ (3 * √sc.T) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hg : profile_comparison sc'.n (a τ') (a τ') = profile_comparison sc.n (a τ') (a τ') := by rw [hn]
      have abv_100 := (abs_le.mp h1).1
      have h7 := (abs_le.mp h2).2
      linarith
    exact abs_le_of_sq_le_sq' h5 (by positivity) |>.2
  unfold FlatUltrafilterModel.coordinate_measure
  refine (GaloisSubgroups_1.norm_finset_sum_le_1 w _ _).trans ?_
  refine (Finset.sum_le_sum fun τ' _ => outside_exceptional_primes τ').trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem approximation_error_le_inv_pow_1 {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ (T ^ 40)⁻¹) :
    com_125.exists_uniform_approximation_exponent x (T ^ 20) ≤ 2 * (T ^ 10)⁻¹ := by
  have adj_101 : 0 < T := by linarith
  have h_loc_11711 : (T ^ 40)⁻¹ = ((T ^ 20)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul]
  have hx2 : x ≤ 1 / 2 := by
    refine hx.trans ?_
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ T ^ 40 := by
      calc (2 : ℝ) ≤ T := by linarith
        _ ≤ T ^ 40 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hsx : √x ≤ (T ^ 20)⁻¹ := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (T ^ 20)⁻¹)]
    exact Real.sqrt_le_sqrt (h_loc_11711 ▸ hx)
  have hb := com_125.bin_entropy_le_three_sqrt hx0 hx2
  have h_loc_6446 : x * T ^ 20 ≤ (T ^ 20)⁻¹ := by
    calc x * T ^ 20 ≤ (T ^ 40)⁻¹ * T ^ 20 := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (T ^ 20)⁻¹ := by field_simp
  unfold com_125.exists_uniform_approximation_exponent
  have key : Real.binEntropy x + x * T ^ 20 ≤ (2 * (T ^ 10)⁻¹) ^ 2 := by
    have : (2 * (T ^ 10)⁻¹) ^ 2 = 4 * (T ^ 20)⁻¹ := by
      rw [mul_pow, inv_pow, ← pow_mul] <;> norm_num
    rw [this]; linarith
  calc √(Real.binEntropy x + x * T ^ 20) ≤ √((2 * (T ^ 10)⁻¹) ^ 2) := Real.sqrt_le_sqrt key
    _ = 2 * (T ^ 10)⁻¹ := Real.sqrt_sq (by positivity)

end com_125.Field.Quantitative_1.GaloisExtensions_1
