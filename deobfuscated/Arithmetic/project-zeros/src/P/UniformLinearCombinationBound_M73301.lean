module

public import P.ExistsResidueSpecialization_M80458
public import P.PolarFamilyComparison_M02951

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.WittRootMetric
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

theorem sum_pairings_eq_norm_sq {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (a b : X) :
    matrix_family_bilinear_form a (a ⊞₂ b) + matrix_family_bilinear_form b (a ⊞₂ b) = isi_100 (a ⊞₂ b) ^ 2 := by
  have h1 : dist a (a ⊞₂ b) = isi_100 b := MetricCone.dist_add_right_1 a b
  have h2 : dist b (a ⊞₂ b) = isi_100 a := by
    rw [MetricCone.binary_sum_comm a b]
    exact MetricCone.dist_add_right_1 b a
  unfold MetricCone.matrix_family_bilinear_form
  rw [h1, h2]
  ring

theorem cone_sum_quadratic_error {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (a b c : X) (K ε : ℝ)
    (ha : isi_100 a ≤ K) (hb : isi_100 b ≤ K) (hc : isi_100 c ≤ K) (hd : dist (a ⊞₂ b) c ≤ ε) :
    matrix_family_bilinear_form a a + matrix_family_bilinear_form b b + 2 * matrix_family_bilinear_form a b + matrix_family_bilinear_form c c - 2 * matrix_family_bilinear_form c a - 2 * matrix_family_bilinear_form c b ≤ 8 * K * ε := by
  have local_valuation_transfer_of_variable_family := sum_pairings_eq_norm_sq a b
  have hsq := MetricCone.norm_add_sq_1 a b
  have e1 := abs_le.mp (MetricCone.pairing_sub_profile_bound a (a ⊞₂ b) c)
  have e2 := abs_le.mp (MetricCone.pairing_sub_profile_bound b (a ⊞₂ b) c)
  have hca := MetricCone.matrix_family_pairing_comm c a
  have hcb := MetricCone.matrix_family_pairing_comm c b
  have hsa := MetricCone.pairing_self_eq_norm_sq a
  have qua_113 := MetricCone.pairing_self_eq_norm_sq b
  have aev_102 := MetricCone.pairing_self_eq_norm_sq c
  have nonarchimedean_sum_le_one_mul := MetricCone.matrix_norm_nonneg a
  have nb := MetricCone.matrix_norm_nonneg b
  have not_countable_image_ball := MetricCone.matrix_norm_nonneg c
  have exists_bezout_on_zero_locus := MetricCone.matrix_norm_nonneg (a ⊞₂ b)
  have hε : 0 ≤ ε := le_trans dist_nonneg hd
  have hK : 0 ≤ K := le_trans nonarchimedean_sum_le_one_mul ha
  have hs : isi_100 (a ⊞₂ b) ≤ isi_100 a + isi_100 b := by
    show dist (a ⊞₂ b) 0 ≤ dist a 0 + dist b 0
    have h := MetricCone.dist_translate_scaled_sum a b 0 0
    rw [MetricCone.box_zero_eq_top] at h
    exact h
  have hcs : isi_100 c ≤ isi_100 (a ⊞₂ b) + ε := by
    show dist c 0 ≤ dist (a ⊞₂ b) 0 + ε
    have h := dist_triangle c (a ⊞₂ b) 0
    rw [dist_comm c (a ⊞₂ b)] at h
    linarith
  have m1 : isi_100 a * dist (a ⊞₂ b) c ≤ K * ε := mul_le_mul ha hd dist_nonneg hK
  have dot_product_singleton_words : isi_100 b * dist (a ⊞₂ b) c ≤ K * ε := mul_le_mul hb hd dist_nonneg hK
  have p1 : 0 ≤ (ε - (isi_100 c - isi_100 (a ⊞₂ b))) * (isi_100 c + isi_100 (a ⊞₂ b)) :=
    mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ ε * (3 * K - (isi_100 c + isi_100 (a ⊞₂ b))) := mul_nonneg hε (by linarith)
  have projection_eq_of_bracket_eq_zero : 0 ≤ K * ε := mul_nonneg hK hε
  nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem uniform_linear_combination_bound (w : Quantitative_1.FlatUltrafilterModel L) {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type}
    [∀ i, Fintype (Γ i)] [∀ i, DecidableEq (Γ i)] (X : ∀ i, characteristic_locus → Γ i) (hX : siegel_uniformization_1 (fun o i => X i o))
    (a b c : ν → w.W.M.F) (K ε : ℝ) (ha : ∀ i, mem_polar_cone_1 (a i)) (hb : ∀ i, mem_polar_cone_1 (b i)) (hc : ∀ i, mem_polar_cone_1 (c i))
    (period_pairing_add_left_1 : ∀ i, bou_100 (X i) (a i)) (hfb : ∀ i, bou_100 (X i) (b i)) (hfc : ∀ i, bou_100 (X i) (c i))
    (hna : ∀ i, isi_100 (a i) ≤ K) (hnb : ∀ i, isi_100 (b i) ≤ K) (hnc : ∀ i, isi_100 (c i) ≤ K)
    (hd : ∀ i, dist (a i ⊞₂ b i) (c i) ≤ ε) :
    dist (prime_power_fiber_scaling_finset_sum Finset.univ a ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ b) (prime_power_fiber_scaling_finset_sum Finset.univ c) ^ 2 ≤
      8 * Fintype.card ν * K * ε := by
  have h_loc_18478 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.polar_family_comparison_1 hX a a ha ha period_pairing_add_left_1 period_pairing_add_left_1
  have h_loc_20404 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.polar_family_comparison_1 hX b b hb hb hfb hfb
  have h_loc_12429 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.polar_family_comparison_1 hX c c hc hc hfc hfc
  have hAB := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.polar_family_comparison_1 hX a b ha hb period_pairing_add_left_1 hfb
  have hCA := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.polar_family_comparison_1 hX c a hc ha hfc period_pairing_add_left_1
  have hCB := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.polar_family_comparison_1 hX c b hc hb hfc hfb
  have height_bound_scaled_monomial := MetricCone.pairing_box_add_of_opposite (prime_power_fiber_scaling_finset_sum Finset.univ c) (prime_power_fiber_scaling_finset_sum Finset.univ a) (prime_power_fiber_scaling_finset_sum Finset.univ b)
  have hsplit := MetricCone.dist_sq_eq_symm_integral (prime_power_fiber_scaling_finset_sum Finset.univ a ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ b) (prime_power_fiber_scaling_finset_sum Finset.univ c)
  have hn := MetricCone.norm_add_sq_1 (prime_power_fiber_scaling_finset_sum Finset.univ a) (prime_power_fiber_scaling_finset_sum Finset.univ b)
  have hsA := MetricCone.pairing_self_eq_norm_sq (prime_power_fiber_scaling_finset_sum Finset.univ a)
  have hsB := MetricCone.pairing_self_eq_norm_sq (prime_power_fiber_scaling_finset_sum Finset.univ b)
  have hsC := MetricCone.pairing_self_eq_norm_sq (prime_power_fiber_scaling_finset_sum Finset.univ c)
  have commute_adjoin_of_commute_pow := MetricCone.matrix_family_pairing_comm (prime_power_fiber_scaling_finset_sum Finset.univ a ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ b) (prime_power_fiber_scaling_finset_sum Finset.univ c)
  have h_loc_5629 : ∑ i, (matrix_family_bilinear_form (a i) (a i) + matrix_family_bilinear_form (b i) (b i) + 2 * matrix_family_bilinear_form (a i) (b i) + matrix_family_bilinear_form (c i) (c i) -
      2 * matrix_family_bilinear_form (c i) (a i) - 2 * matrix_family_bilinear_form (c i) (b i)) ≤ ∑ _i : ν, 8 * K * ε :=
    Finset.sum_le_sum fun i _ => cone_sum_quadratic_error (a i) (b i) (c i) K ε (hna i) (hnb i) (hnc i) (hd i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at h_loc_5629
  rw [← h_loc_18478, ← h_loc_20404, ← h_loc_12429, ← hAB, ← hCA, ← hCB] at h_loc_5629
  nlinarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.WittRootMetric

end
