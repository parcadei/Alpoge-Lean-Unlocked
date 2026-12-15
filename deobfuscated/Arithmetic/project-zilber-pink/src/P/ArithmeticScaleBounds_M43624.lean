module

public import P.PeriodUniformization_M53389
import P.PeriodicFamilyOfInjectiveResidues_M38030
public import P.GaloisRowUpdate_M42384
public import P.DetOneFamilyEstimate_M26220
import P.ExistsWeightApproximation_M67128
public import P.MapFinsetSum_M10057
public import P.DistResidueMapLe_M30227
import P.EventuallyAndOfFieldExtensions_M51302
import P.DistNormalizedEqAbsShift_M03228
import P.WeightedValueEqProjection_M05780
import P.DistNormalizeLeOfZero_M88122

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

private theorem height_ratio_le_tenth {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 20000 * X ^ 4) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have h_loc_24386 : 0 < X := by linarith
  have h5 : (300 : ℝ) ^ 5 ≤ X ^ 5 := pow_le_pow_left₀ (by norm_num) hX 5
  have h_le_7900 : 0 ≤ X ^ 5 := by positivity
  have key : 1280000 * X ^ 5 ≤ Λ := by
    have e : X ^ 10 = X ^ 5 * X ^ 5 := by ring
    nlinarith
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) key
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 8 * (1 / (8 * X) * Λ) = Λ / (64 * X) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : N * (64 * X) ≤ 20000 * X ^ 4 * (64 * X) := mul_le_mul_of_nonneg_right hN (by positivity)
  have e2 : 20000 * X ^ 4 * (64 * X) = 1280000 * X ^ 5 := by ring
  linarith

private theorem weighted_sum_le_quartic {X k r b L : ℝ} (hX : 1 ≤ X) (hk : 0 ≤ k) (hr : 0 ≤ r) (h_le_3296 : k * r ≤ X) (hb : b ≤ X)
    (hL : L ≤ X) : 2 * k * r * (b + 2000 * (k * r) ^ 2 * L) ≤ 20000 * X ^ 4 := by
  have ha0 : 0 ≤ k * r := mul_nonneg hk hr
  have hsq : (k * r) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ ha0 h_le_3296 2
  have h1 : (k * r) ^ 2 * L ≤ X ^ 2 * X := by
    calc (k * r) ^ 2 * L ≤ (k * r) ^ 2 * X := mul_le_mul_of_nonneg_left hL (sq_nonneg _)
      _ ≤ X ^ 2 * X := mul_le_mul_of_nonneg_right hsq (by linarith)
  have h2 : b + 2000 * (k * r) ^ 2 * L ≤ X + 2000 * X ^ 3 := by nlinarith
  have hY : 0 ≤ X + 2000 * X ^ 3 := by positivity
  have h3 : 2 * (k * r) * (b + 2000 * (k * r) ^ 2 * L) ≤ 2 * X * (X + 2000 * X ^ 3) := by
    calc 2 * (k * r) * (b + 2000 * (k * r) ^ 2 * L) ≤ 2 * (k * r) * (X + 2000 * X ^ 3) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 2 * X * (X + 2000 * X ^ 3) := mul_le_mul_of_nonneg_right (by linarith) hY
  have h4 : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ hX (by norm_num)
  have e : 2 * k * r * (b + 2000 * (k * r) ^ 2 * L) = 2 * (k * r) * (b + 2000 * (k * r) ^ 2 * L) := by ring
  rw [e]
  nlinarith

private theorem ari_101 {k R B T r : ℝ} (hk : 3 ≤ k) (hR : 0 ≤ R) (hB : 0 ≤ B) (hT : 1 ≤ T) (hrR : r ≤ R) :
    300 ≤ (k + 2) * (R + B + T + 100) ∧ k + T + R + B + 1 ≤ (k + 2) * (R + B + T + 100) ∧
      k * B ≤ (k + 2) * (R + B + T + 100) ∧ k * r ≤ (k + 2) * (R + B + T + 100) ∧
      2 * R + 1 ≤ (k + 2) * (R + B + T + 100) := by
  have h1 : 0 ≤ (k + 2) * (R + B + T + 100) - (k + 2) * 100 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have : k * r ≤ k * R := mul_le_mul_of_nonneg_left hrR (by linarith)
  nlinarith

private theorem le_one_of_sq_le_half {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

set_option maxHeartbeats 800000 in
theorem matrix_coordinate_bound_1 (w : FlatUltrafilterModel) {ω : indexed_polynomial_family_parameter_condition} {n : ℕ} {T pair_indexed_matrix h_le_7469 τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
    (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
    [DecidableEq σ₁] (j : σ₁) (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (hb : ∀ α, nonnegative_function_family_bound n (b α)) (h_loc_391 : 1 ≤ pair_indexed_matrix) (weight_le : ∀ α m μ, (b α m μ : ℝ) ≤ pair_indexed_matrix)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_le_7469) (prime_lower_bound : ∀ P ∈ ω.S, h_le_7469 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    {k : ℕ} (hk : 3 ≤ k) (weight_difference_bound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      μ ≤ pair_indexed_matrix ∧ 2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (V : Option (σ₀ ⊕ σ₁) → characteristic_locus → ℤ) (hV : ∀ α, Loc (V α))
    (exists_residue_coordinates : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 τ E V)
    (c : Fin k → ℤ) (hc : Function.Injective c) (u : ℤ) (hu : ∀ v, c v ≠ u)
    (exh_100 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T) (h_loc_5751 : Real.log (1 + |(u : ℝ)|) ≤ T)
    (residue_injective_outside_exception : ω.hol_101 ε fun P => Function.Injective (fun v => (c v : ZMod P)) ∧ ∀ v, (c v : ZMod P) ≠ u)
    (D : weighted_atlas_transform.Data_1 w.A.M k) (hg : ∀ v, D.g v = gal_200 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.A.type_a_weight_parity_condition (D.z v)) (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (outside_exceptional_primes : ∀ v, ω.hol_101 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 τ E V →
      dist (w.A.map_105 P (D.z v)) (w.homogeneous_mem_span_of_degree_gt P n b (row_transvection E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {V₀ : characteristic_locus → ℤ} {τ₀ τ' h_arg_7965 : ℝ} (h_ne_zero_1096 : Loc V₀)
    (h_arg_528 : thi_100 (fun ω => V₀ ω ≠ V none ω + u * V (some (.inr j)) ω) ≤ τ₀) (hτ' : 2 * τ + τ₀ ≤ τ')
    {x : w.A.M.F} (hx₀ : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (hxA : w.WeightedFiberEstimate x R B e)
    (hx : ω.hol_101 h_arg_7965 fun P => ∀ E' : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ n),
      prime_power_residue_condition_1 τ' E' (fun α => Option.elim α V₀ fun β => V (some β)) → dist (w.A.map_105 P x) (w.homogeneous_mem_span_of_degree_gt P n b E') ≤ e)
    (hε : h_arg_7965 + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ) (h_loc_6168 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.exi_107.exi_113 ((u : ℚ), 1)).exists_maximal_ideal_of_valuation) x ≤ 3 * (e₁ + e) + 2 * pair_indexed_matrix * T / k + 10 := by
  classical
  have matrix_comparison_of_local_data : 0 < k := by omega
  have h_loc_23798 : (0 : ℝ) < k := by exact_mod_cast matrix_comparison_of_local_data
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB0 : 0 ≤ B := (w.d.degree_nonneg_of_rank_zero (hfin ⟨0, matrix_comparison_of_local_data⟩)).trans (hD _)
  have he0 : 0 ≤ e := by
    obtain ⟨y, -, hy⟩ := hxA
    exact dist_nonneg.trans hy
  have hlo_118 : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, matrix_comparison_of_local_data⟩)
  have adj_101 : 0 ≤ T := by linarith only [hT]
  set exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![1, -(c v); 0, 1] with h_ne_zero_105
  set GradedDomain : ℕ := Finset.univ.sup D.R with h_loc_5131
  have h_le_6836 : ∀ v, D.R v ≤ GradedDomain := fun v => Finset.le_sup (f := D.R) (Finset.mem_univ v)
  set nd : Fin k → OnePoint ℚ := fun v => ((c v : ℚ) : OnePoint ℚ) with hnd
  have h_inj_82 : Function.Injective nd := by
    intro a a' h
    apply hc
    exact_mod_cast OnePoint.coe_injective h
  set pairing_condition_of_abs_det_le : OnePoint ℚ → w.A.M.F := fun s => if h : ∃ v, nd v = s then D.z h.choose else 0 with h_arg_12727
  have h_loc_22856 : ∀ v, pairing_condition_of_abs_det_le (nd v) = D.z v := by
    intro v
    have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [h_arg_12727, dif_pos hex]
    rw [h_inj_82 hex.choose_spec]
  have h_loc_15704 : D.exi_107.exi_113 ((u : ℚ), 1) = projective_interpolant nd pairing_condition_of_abs_det_le GradedDomain ((u : ℚ) : OnePoint ℚ) := by
    unfold projective_interpolant
    rw [interpolation_data_estimate D (Finset.univ.image nd) pairing_condition_of_abs_det_le GradedDomain nd (by simp) (fun v => by simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hg, gal_200, hnd, weighted_atlas_transform.field_range_le_of_ratios_generate])
      (fun v => (h_loc_22856 v).symm) h_le_6836]
    rfl
  have dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1 := by
    intro v
    simp [h_ne_zero_105, Matrix.det_fin_two]
  have hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0 := by
    intro v v' h_loc_23247
    simp only [h_ne_zero_105, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    intro h
    exact h_loc_23247 (hc (by linarith))
  set Hn : ℕ := Finset.univ.sup (fun v => (c v).natAbs) + 1 with h_le_6175
  have hH : ∀ v, valued_linear_size (exists_factorial_unit_threshold_of_std v) ≤ Hn := by
    intro v
    unfold valued_linear_size
    apply Finset.sup_le
    rintro ⟨i, i'⟩ -
    have hle : (c v).natAbs ≤ Finset.univ.sup (fun v => (c v).natAbs) :=
      Finset.le_sup (f := fun v => (c v).natAbs) (Finset.mem_univ v)
    fin_cases i <;> fin_cases i' <;> simp [h_ne_zero_105, h_le_6175] <;> omega
  have hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * u + exists_factorial_unit_threshold_of_std v 0 1 * 1 ≠ 0 := by
    intro v
    simp only [h_ne_zero_105, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    intro h
    exact hu v (by linarith)
  have h_loc_8874 : ∀ v, homogeneous_polynomial_of_coeffs (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0 := by
    intro v
    simp [homogeneous_polynomial_of_coeffs, h_ne_zero_105, hnd, weighted_atlas_transform.field_range_le_of_ratios_generate]
  have h_loc_11918 : ∀ v, w.A.type_a_weight_parity_condition (pairing_condition_of_abs_det_le (nd v)) := fun v => by rw [h_loc_22856]; exact hfin v
  have h_loc_6706 : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (pairing_condition_of_abs_det_le (nd v)) GradedDomain := fun v => by rw [h_loc_22856]; exact (D.int v).mono (h_le_6836 v)
  obtain ⟨hFf, h_le_5518, h_monic_9, eventually_common_zero_condition, h_arg_2681, h_arg_5012, h_arg_8948⟩ := uniform_box_estimate w.exists_bihomogeneous_coordinates exists_factorial_unit_threshold_of_std dif_105 hap hH (p := (u, 1))
    isCoprime_one_right (by simpa using hoff) nd h_loc_8874 pairing_condition_of_abs_det_le h_loc_11918 h_loc_6706 ((u : ℚ) : OnePoint ℚ) (by simp [weighted_atlas_transform.field_range_le_of_ratios_generate])
  have h_finite_24 := uniform_box_matrix_estimate w.exists_bihomogeneous_coordinates exists_factorial_unit_threshold_of_std dif_105 hap hH (p := (u, 1))
    isCoprime_one_right (by simpa using hoff) nd h_loc_8874 pairing_condition_of_abs_det_le h_loc_11918 h_loc_6706 ((u : ℚ) : OnePoint ℚ) (by simp [weighted_atlas_transform.field_range_le_of_ratios_generate])
  set F := projective_interpolant nd pairing_condition_of_abs_det_le GradedDomain ((u : ℚ) : OnePoint ℚ) with h_loc_13165
  rw [h_loc_15704]
  have h_loc_5714 : (GradedDomain : ℝ) ≤ R := by
    obtain ⟨v, -, wed_100⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, matrix_comparison_of_local_data⟩, Finset.mem_univ _⟩ D.R
    have e : (GradedDomain : ℝ) = D.R v := by rw [h_loc_5131, wed_100]
    rw [e]
    exact hR v
  have h_le_7429 : Real.log Hn ≤ T := by
    obtain ⟨v, -, wed_100⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, matrix_comparison_of_local_data⟩, Finset.mem_univ _⟩ (fun v => (c v).natAbs)
    have e : (Hn : ℝ) = 1 + |(c v : ℝ)| := by
      rw [h_le_6175, wed_100]
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [e]
    exact exh_100 v
  have h_loc_5617 : (1 : ℝ) ≤ Hn := by
    rw [h_le_6175]
    push_cast
    linarith only [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((Finset.univ.sup fun v => (c v).natAbs : ℕ) : ℝ))]
  set Adj_101 : ℝ := ((k : ℝ) + 2) * (R + B + T + 100) with h_mem_2392
  have h_loc_20888 : Adj_101 ^ 10 ≤ ω.Λ := hΛ
  have h_loc_9034 : (0 : ℝ) ≤ GradedDomain := Nat.cast_nonneg _
  obtain ⟨h_le_1862, coefficient_linear_map_3, hBS, h_le_706, h_loc_3341⟩ : 300 ≤ Adj_101 ∧ (k : ℝ) + T + R + B + 1 ≤ Adj_101 ∧ (k : ℝ) * B ≤ Adj_101 ∧
      (k : ℝ) * GradedDomain ≤ Adj_101 ∧ 2 * R + 1 ≤ Adj_101 := ari_101 (by exact_mod_cast hk) hlo_118 hB0 hT h_loc_5714
  have h_lt_1189 : 0 < Adj_101 := lt_of_lt_of_le (by norm_num) h_le_1862
  have h_loc_22266 : ∑ v, w.d.D (pairing_condition_of_abs_det_le (nd v)) ≤ k * B := by
    calc ∑ v, w.d.D (pairing_condition_of_abs_det_le (nd v)) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => by rw [h_loc_22856]; exact hD v
      _ = k * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL : Real.log (2 * Hn * k * GradedDomain) ≤ Adj_101 := by
    rcases Nat.eq_zero_or_pos GradedDomain with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, mul_zero, Real.log_zero]
      exact h_lt_1189.le
    · have h_loc_15998 : (1 : ℝ) ≤ GradedDomain := by exact_mod_cast hpos
      have h_lt_1015 : (0 : ℝ) < Hn := lt_of_lt_of_le one_pos h_loc_5617
      rw [Real.log_mul (mul_pos (mul_pos      two_pos h_lt_1015) h_loc_23798).ne' (lt_of_lt_of_le one_pos h_loc_15998).ne',
        Real.log_mul (mul_pos two_pos         h_lt_1015).ne' h_loc_23798.ne', Real.log_mul two_ne_zero h_lt_1015.ne']
      have exists_square_decomposition_of_quartic : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos    (show (0 : ℝ) < 2 by norm_num)
        linarith only [this]
      have transcendence_basis_specialization_step := Real.log_le_sub_one_of_pos h_loc_23798
      have mul_mem_both := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos h_loc_15998)
      linarith only [exists_square_decomposition_of_quartic, transcendence_basis_specialization_step, mul_mem_both, h_le_7429, h_loc_5714, coefficient_linear_map_3, hB0]
  have h_loc_19600 : ht ((u, 1) : ℤ × ℤ) ≤ T := by
    unfold ht
    show Real.log ((max u.natAbs (1 : ℤ).natAbs : ℕ) : ℝ) ≤ T
    rw [Int.natAbs_one]
    have hm1 : (1 : ℝ) ≤ ((max u.natAbs 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have h_le_4818 : ((max u.natAbs 1 : ℕ) : ℝ) ≤ 1 + |(u : ℝ)| := by
      rw [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs, Nat.cast_one]
      exact max_le (by linarith only [abs_nonneg (u : ℝ)]) (by linarith only [abs_nonneg (u : ℝ)])
    exact (Real.log_le_log (lt_of_lt_of_le one_pos hm1) h_le_4818).trans h_loc_5751
  have hsq : ((k : ℝ) * GradedDomain) ^ 2 ≤ Adj_101 ^ 2 := pow_le_pow_left₀ (mul_nonneg h_loc_23798.le h_loc_9034) h_le_706 2
  have hDF : w.d.D F ≤ 2002 * Adj_101 ^ 3 := by
    have h1 : ((k : ℝ) * GradedDomain) ^ 2 * ht ((u, 1) : ℤ × ℤ) ≤ Adj_101 ^ 2 * Adj_101 :=
      (mul_le_mul_of_nonneg_left h_loc_19600 (sq_nonneg _)).trans (mul_le_mul hsq (by linarith only [coefficient_linear_map_3, val_151, hlo_118, hB0]) adj_101 (sq_nonneg _))
    have h2 : ((k : ℝ) * GradedDomain) ^ 2 * Real.log (2 * Hn * k * GradedDomain) ≤ Adj_101 ^ 2 * Adj_101 :=
      (mul_le_mul_of_nonneg_left hL (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right hsq h_lt_1189.le)
    have h3 : Adj_101 ≤ Adj_101 ^ 3 := le_self_pow₀ (by linarith only [h_le_1862]) (by norm_num)
    have e : Adj_101 ^ 2 * Adj_101 = Adj_101 ^ 3 := by ring
    linarith only [h_finite_24, h_loc_22266, hBS, h1, h2, h3, e]
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have h_loc_4914 : |F.mul_volume_ball_le_lintegral_of_circle_average| ≤ k * GradedDomain := (h_le_5518.exists_uniform_weight_power_bound hm).2
  have hIR := IsRat.exists_maximal_ideal_of_valuation w.exists_bihomogeneous_coordinates hFf h_le_5518
  set κ : ℝ≥0 := (k : ℝ≥0)⁻¹ with hκ
  have h_loc_12557 : (κ : ℝ) = (k : ℝ)⁻¹ := by rw [hκ, NNReal.coe_inv, NNReal.coe_natCast]
  have h_loc_5162 : IsRat w.d (κ • F.exists_maximal_ideal_of_valuation) (2 * GradedDomain) (2002 * Adj_101 ^ 3) := by
    have h : IsRat w.d (κ • F.exists_maximal_ideal_of_valuation) (κ * (k * GradedDomain + |F.mul_volume_ball_le_lintegral_of_circle_average|)) (κ * w.d.D F) := by
      refine ⟨hIR.fin.smul κ, by rw [Mri_100.residue_weight_eq_succ, hIR.mean, mul_zero], hIR.range.smul κ, ?_⟩
      have h := w.d.density_shift_smul κ 0 F.exists_maximal_ideal_of_valuation
      rw [Mri_100.scalar_action_zero] at h
      rw [h]
      exact mul_le_mul_of_nonneg_left hIR.ht κ.2
    refine h.mono ?_ ?_
    · rw [h_loc_12557, inv_mul_le_iff₀ h_loc_23798]
      linarith only [h_loc_4914]
    · rw [h_loc_12557]
      have h_loc_20869 : 0 ≤ w.d.D F := w.d.degree_nonneg_of_rank_zero hFf
      have := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ val_151) h_loc_20869
      linarith only [this, hDF]
  have h_loc_16798 : w.WeightedFiberEstimate (κ • F.exists_maximal_ideal_of_valuation) (2 * GradedDomain) (2002 * Adj_101 ^ 3) 0 := ⟨_, h_loc_5162, (dist_self _).le⟩
  set K : ℝ := 1 / (8 * Adj_101) with hK
  have h_loc_13761 : 0 < K := by positivity
  have uniform_intermediate_valuation_condition_1 : ω.hol_101 (1 / 8) fun P => eventually_common_zero_condition P < K := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono (ω := ω) (indexed_polynomial_family_parameter_condition.weighted_markov_bound (ω := ω) eventually_common_zero_condition h_arg_2681 h_loc_13761 (h_arg_5012 ω.S)) ?_
      (fun P _ h => h)
    exact height_ratio_le_tenth h_le_1862 h_loc_20888 (weighted_sum_le_quartic (by linarith only [h_le_1862]) h_loc_23798.le h_loc_9034 h_le_706 (h_loc_22266.trans hBS) hL)
  have h_loc_9061 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset (ω := ω) Finset.univ (fun _ => ε)
    (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod ((P : ℕ) ^ n), prime_power_residue_condition_1 τ E V →
      dist (w.A.map_105 P (D.z v)) (w.homogeneous_mem_span_of_degree_gt P n b (row_transvection E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))))
        ≤ e₁) (fun v _ => outside_exceptional_primes v)
  have szp_100 := indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := ω) (indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := ω) (indexed_polynomial_family_parameter_condition.hol_101.eve_100 (ω := ω) hx h_loc_9061) residue_injective_outside_exception) uniform_intermediate_valuation_condition_1
  have h_loc_10644 : ω.hol_101 (h_arg_7965 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8) fun P =>
      dist (w.A.map_105 P x) (w.A.map_105 P (κ • F.exists_maximal_ideal_of_valuation)) ≤ e₁ + e + 2 * pair_indexed_matrix * T / k + 1 := by
    refine indexed_polynomial_family_parameter_condition.hol_101.mono (ω := ω) szp_100 le_rfl ?_
    rintro P hP ⟨⟨⟨hxP, h_arg_8653⟩, h_loc_21733⟩, h_loc_19757⟩
    have h7 := ω.seven_le_mem P hP
    obtain ⟨E, hE⟩ := exists_residue_coordinates P hP
    have h_mem_2178 := coordinate_change_exception_bound hE (i := none) (j := some (.inr j)) (by simp) u
      (V' := fun α => Option.elim α V₀ fun β => V (some β)) h_arg_528
      (fun α hα => by cases α with
        | none => exact absurd rfl hα
        | some β => rfl) hτ' hτ
    have hpr := prime_coordinate_card_bound w P h7 hT (hn P hP) j hcard b hb h_loc_391 weight_le
      (fun α m μ h => ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (prime_lower_bound P hP)⟩) hint hk weight_difference_bound
      E hE.1 c h_loc_21733.1 (fun v => D.z v) (fun v => h_arg_8653 v (Finset.mem_univ v) E hE) u x (hxP _ h_mem_2178)
    have h_inj_110 : Function.Injective fun v => (c v : prime_field_alg_closure P) := by
      intro a a' h
      apply h_loc_21733.1
      apply (algebraMap (ZMod P) (prime_field_alg_closure P)).injective
      simpa [map_intCast] using h
    set eq_zero_of_pairing_vanishes_1 : Fin k → OnePoint (prime_field_alg_closure P) := fun v => ((c v : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) with h_loc_135
    have h_inj_159 : Function.Injective eq_zero_of_pairing_vanishes_1 := fun a a' h => h_inj_110 (OnePoint.coe_injective h)
    set z' : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F :=
      fun s => if h : ∃ v, eq_zero_of_pairing_vanishes_1 v = s then w.A.map_105 P (D.z h.choose) else 0 with h_loc_15669
    have hz' : ∀ v, z' (eq_zero_of_pairing_vanishes_1 v) = w.A.map_105 P (pairing_condition_of_abs_det_le (nd v)) := by
      intro v
      have hex : ∃ v', eq_zero_of_pairing_vanishes_1 v' = eq_zero_of_pairing_vanishes_1 v := ⟨v, rfl⟩
      simp only [h_loc_15669, dif_pos hex]
      rw [h_inj_159 hex.choose_spec, h_loc_22856]
    have h_loc_23028 : Pairwise fun v v' => ¬ ((P : ℕ) : ℤ) ∣ exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 := by
      intro v v' h_loc_23247 hdvd
      have e : exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 = c v - c v' := by
        simp only [h_ne_zero_105, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        ring
      rw [e] at hdvd
      apply h_loc_23247
      apply h_loc_21733.1
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (c v - c v') P).2 hdvd
      push_cast at h0
      exact sub_eq_zero.1 h0
    have h_loc_9894 : ∀ v, ¬ ((P : ℕ) : ℤ) ∣ exists_factorial_unit_threshold_of_std v 0 0 * ((u, 1) : ℤ × ℤ).1 + exists_factorial_unit_threshold_of_std v 0 1 * ((u, 1) : ℤ × ℤ).2 := by
      intro v hdvd
      have e : exists_factorial_unit_threshold_of_std v 0 0 * ((u, 1) : ℤ × ℤ).1 + exists_factorial_unit_threshold_of_std v 0 1 * ((u, 1) : ℤ × ℤ).2 = u - c v := by
        simp only [h_ne_zero_105, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        ring
      rw [e] at hdvd
      apply h_loc_21733.2 v
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (u - c v) P).2 hdvd
      push_cast at h0
      exact (sub_eq_zero.1 h0).symm
    have h_loc_11334 : ∀ v, homogeneous_polynomial_of_coeffs (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (eq_zero_of_pairing_vanishes_1 v)) = 0 := by
      intro v
      simp [homogeneous_polynomial_of_coeffs, h_ne_zero_105, h_loc_135, weighted_atlas_transform.field_range_le_of_ratios_generate]
    have h_loc_7282 := h_arg_8948 P h_loc_23028 h_loc_9894 eq_zero_of_pairing_vanishes_1 h_loc_11334 z' hz' ((u : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) (by simp [weighted_atlas_transform.field_range_le_of_ratios_generate])
    have hint' : ∀ s ∈ Finset.univ.image eq_zero_of_pairing_vanishes_1, weighted_atlas_transform.is_bounded_integral_filtration (z' s) GradedDomain := by
      intro s hs
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      rw [hz']
      exact DenseRationalPlaceSystem.bounded_filtration_map_residue P (h_loc_6706 v)
    have hfz : projective_interpolant eq_zero_of_pairing_vanishes_1 z' GradedDomain ((u : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) =
        int_109 (P : ℕ) c (fun v => w.A.map_105 P (D.z v)) u := by
      unfold projective_interpolant
      rw [← modification_eq_interpolant (P : ℕ) _ z' _ hint']
      unfold int_109
      rfl
    rw [hfz] at h_loc_7282
    have exists_normalized_moment_derivative : dist (w.A.map_105 P F) (int_109 (P : ℕ) c (fun v => w.A.map_105 P (D.z v)) u) ≤ 1 := by
      have h4 : 4 * (k : ℝ) * GradedDomain * eventually_common_zero_condition P ≤ 1 / 2 := by
        have h1 := mul_le_mul h_le_706 h_loc_19757.le (h_arg_2681 P) h_lt_1189.le
        have e : Adj_101 * K = 1 / 8 := by rw [hK]; field_simp
        have e2 : 4 * (k : ℝ) * GradedDomain * eventually_common_zero_condition P = 4 * ((k : ℝ) * GradedDomain * eventually_common_zero_condition P) := by ring
        linarith only [h1, e, e2]
      exact le_one_of_sq_le_half h_loc_7282 h4 dist_nonneg
    have h_loc_16236 : dist (w.A.map_105 P F) (w.A.map_105 P ((k : ℝ≥0) • x)) ≤ 1 + (k * e₁ + 2 * pair_indexed_matrix * T + k * e) :=
      (dist_triangle _ _ _).trans (add_le_add exists_normalized_moment_derivative hpr)
    have h_le_5222 : paired_integrals_eq_diagonal ((w.A.res P).M.Sub Unit) = 1 := by simpa using paired_diagonal_sub_eq (ρ := Unit) (w.A.res P).mass
    have h_loc_1387 : ((k : ℝ≥0) • x).exists_maximal_ideal_of_valuation = (k : ℝ≥0) • x := by
      unfold Mri_100.exists_maximal_ideal_of_valuation
      rw [Mri_100.residue_weight_eq_succ, hx₀, mul_zero, neg_zero, Mri_100.scalar_action_zero]
    have hc1 : dist (w.A.map_105 P ((k : ℝ≥0) • x)) (w.A.map_105 P F).exists_maximal_ideal_of_valuation ≤ 1 + (k * e₁ + 2 * pair_indexed_matrix * T + k * e) := by
      rw [← h_loc_1387, Lift.map_residue_centered]
      exact (Mri_100.dist_normalize_le_of_zero h_le_5222 _ _).trans (by rw [dist_comm]; exact h_loc_16236)
    have hxk : w.A.map_105 P x = κ • w.A.map_105 P ((k : ℝ≥0) • x) := by
      rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, smul_smul, hκ, inv_mul_cancel₀ (by exact_mod_cast matrix_comparison_of_local_data.ne'), one_smul]
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, Lift.map_residue_centered, hxk, MetricCone.dist_smul_smul, h_loc_12557]
    have h_loc_15953 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ val_151
    calc (k : ℝ)⁻¹ * dist (w.A.map_105 P ((k : ℝ≥0) • x)) (w.A.map_105 P F).exists_maximal_ideal_of_valuation
        ≤ (k : ℝ)⁻¹ * (1 + (k * e₁ + 2 * pair_indexed_matrix * T + k * e)) := mul_le_mul_of_nonneg_left hc1 (by positivity)
      _ = (k : ℝ)⁻¹ + e₁ + 2 * pair_indexed_matrix * T / k + e := by
          field_simp
          ring
      _ ≤ e₁ + e + 2 * pair_indexed_matrix * T / k + 1 := by linarith only [h_loc_15953]
  have h_le_2955 : 0 ≤ h_arg_7965 := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hx
  have hε0 : 0 ≤ ε := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) residue_injective_outside_exception
  have h_le_8451 : (k : ℝ) * ε + ε ≤ 1 / 2 := by
    have e : ((k : ℝ) + 1) * ε = (k : ℝ) * ε + ε := by ring
    linarith only [hε, h_le_2955, e]
  have he₁ : 0 ≤ e₁ := by
    have hlt : ε < 1 := by nlinarith only [h_le_8451, hε0, h_loc_23798]
    obtain ⟨P, hP, hQ⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists (ω := ω) (outside_exceptional_primes ⟨0, matrix_comparison_of_local_data⟩) hlt
    obtain ⟨E, hE⟩ := exists_residue_coordinates P hP
    exact dist_nonneg.trans (hQ E hE)
  have h_le_3520 : (B + 2002 * Adj_101 ^ 3 + 2000 * Adj_101 * (2 * Adj_101 / (1 / 4))) / (K * ω.Λ) ≤ 1 / 8 := by
    refine height_ratio_le_tenth h_le_1862 h_loc_20888 ?_
    have h_le_4526 : B ≤ Adj_101 := by linarith only [coefficient_linear_map_3, val_151, hT, hlo_118]
    have h1 : Adj_101 ≤ Adj_101 ^ 4 := le_self_pow₀ (by linarith only [h_le_1862]) (by norm_num)
    have h2 : Adj_101 ^ 2 ≤ Adj_101 ^ 4 := pow_le_pow_right₀ (by linarith only [h_le_1862]) (by norm_num)
    have h3 : Adj_101 ^ 3 ≤ Adj_101 ^ 4 := pow_le_pow_right₀ (by linarith only [h_le_1862]) (by norm_num)
    have e : 2000 * Adj_101 * (2 * Adj_101 / (1 / 4)) = 16000 * Adj_101 ^ 2 := by field_simp; ring
    have h4 : 0 ≤ Adj_101 ^ 4 := by positivity
    rw [e]
    linarith only [h_le_4526, h1, h2, h3, h4]
  have hsum : ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε = k * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε' : h_arg_7965 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8 +
      (B + 2002 * Adj_101 ^ 3 + 2000 * Adj_101 * (2 * Adj_101 / (1 / 4))) / (K * ω.Λ) < 1 := by
    rw [hsum]
    linarith only [h_le_3520, h_le_8451, hε]
  have hfin := w.weighted_fiber_comparison (S := Adj_101) (K := K) (δ := 1 / 4) hxA h_loc_16798 (by norm_num)
    (by linarith only [coefficient_linear_map_3, val_151, hT, hB0]) (by linarith only [h_loc_3341, h_loc_5714]) h_loc_13761 ω h_loc_10644 hε'
  have h_le_7972 : Real.sqrt (8 * Adj_101 * K) = 1 := by
    have e : 8 * Adj_101 * K = 1 := by rw [hK]; field_simp
    rw [e, Real.sqrt_one]
  rw [h_le_7972] at hfin
  rw [dist_comm]
  linarith only [hfin, he₁, he0]

end com_125
