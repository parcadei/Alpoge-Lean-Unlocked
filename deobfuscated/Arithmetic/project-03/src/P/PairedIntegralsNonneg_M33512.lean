import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm

theorem paired_integrals_le_card_mul_sum {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    number_field_zeta_condition.paired_integrals_eq_diagonal n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold number_field_zeta_condition.paired_integrals_eq_diagonal
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

theorem paired_integrals_nonneg {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) : 0 ≤ number_field_zeta_condition.paired_integrals_eq_diagonal n κ a :=
  Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (a j).2 (by positivity)) hκ

theorem BlockMatrixModel.affine_height_bounds_of_coordinate_bounds {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (K : BlockMatrixModel d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) {B : ℝ} (hz : ∀ α, 0 ≤ z α ∧ z α ≤ B) :
    0 ≤ K.affineHeight_1 z a ∧ K.affineHeight_1 z a ≤ B * (n * K.S.κ) * ∑ x, (a x : ℝ) := by
  have hκ := K.S.parameter_nonneg_4
  unfold BlockMatrixModel.affineHeight_1
  refine ⟨Finset.sum_nonneg fun α _ => mul_nonneg (paired_integrals_nonneg hκ _) (hz α).1, ?_⟩
  calc ∑ α, number_field_zeta_condition.paired_integrals_eq_diagonal n K.S.κ (fun j => a (α, j)) * z α
      ≤ ∑ α, (n * K.S.κ * ∑ j, (a (α, j) : ℝ)) * B :=
        Finset.sum_le_sum fun α _ => mul_le_mul (paired_integrals_le_card_mul_sum hκ _) (hz α).2 (hz α).1
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hκ) (Finset.sum_nonneg fun j _ => (a (α, j)).2))
    _ = B * (n * K.S.κ) * ∑ α, ∑ j, (a (α, j) : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
    _ = B * (n * K.S.κ) * ∑ x, (a x : ℝ) := by rw [Fintype.sum_prod_type]

theorem nonnegative_log_estimate_2 : finite_prime_criterion_of_limits_and_finiteness := by
  intro logarithmic_bound_data h_loc_24806 h_loc_86 A d n S b C J t Q hpre
  have hN : (block_model_of_quotient S b J t Q).ScaleSeparationBounds_1 := h_loc_86 S b C J t Q hpre
  obtain ⟨h_arg_11150, -, hlt, denominator_mul_height_le_prod, -⟩ := h_loc_24806 S b C J t Q hpre
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h_loc_13884, _⟩ := logarithmic_bound_data.rep
  obtain ⟨_, h_loc_24907⟩ := logarithmic_bound_data.prime_residue_condition_holds_13
  intro σ _ _ Z z a hz hcard hsum
  have hQ : (1 : ℝ) ≤ Q := hN.one_le_scale_q
  have h_lt_421 : (0 : ℝ) < Q := hN.re_quadratic_form_pos
  have h_loc_23771 : ∀ i : ℕ, (0 : ℝ) < (Q : ℝ) ^ i := hN.prime_pow_pos
  have bounded_field_representation_one : ∀ i : ℕ, (1 : ℝ) ≤ (Q : ℝ) ^ i := hN.one_le_relation_prime_pow
  have h_loc_22142 : ∀ {i j : ℕ}, i ≤ j → (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hN.base_pow_mono
  have h_loc_2508 : ∀ {i j : ℕ}, i < j → 100 * (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hN.mul_pow_le_of_mul_le
  have h_loc_24007 : ∀ {x : ℝ}, 0 ≤ x → ∀ {i j : ℕ}, i < j → 100 * (x / (Q : ℝ) ^ j) ≤ x / (Q : ℝ) ^ i :=
    fun hx _ _ hij => hN.scaled_div_pow_le hx hij
  have h_loc_14613 : ∀ (x : ℝ) {a i j : ℕ}, j = i + a → (Q : ℝ) ^ a * (x / (Q : ℝ) ^ j) = x / (Q : ℝ) ^ i :=
    fun x _ _ _ e => hN.pow_mul_div_pow x e
  have ht : (Q : ℝ) ^ 200 ≤ t := hpre.two_le_order
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := by linarith
  have h_lt_269 : (0 : ℝ) < t := by linarith
  have hJ1 : (1 : ℝ) ≤ J := hN.eventually_one_le_scale
  have h_loc_7132 : (0 : ℝ) < J := by linarith
  have h_lt_325 : (0 : ℝ) ≤ (S.lam : ℝ) := S.lam.2
  set L : ℝ := (S.lam : ℝ) with h_loc_21268
  set s : ℝ := ∑ x, (a x : ℝ) with h_arg_579
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun x _ => (a x).2
  have h_le_313 : s ≤ (Q : ℝ) ^ 28 := hsum
  have h_loc_18107 : ∀ i ≤ 200, (Q : ℝ) ^ i ≤ t := fun i hi => (h_loc_22142 hi).trans ht
  have h_loc_14222 : (Fintype.card σ : ℝ) ≤ (Q : ℝ) ^ 15 := by exact_mod_cast hcard
  have uniform_point_valuation_bound : (Fintype.card σ : ℝ) * n ≤ t ^ 7 := by
    calc (Fintype.card σ : ℝ) * n ≤ (Q : ℝ) ^ 15 * Q :=
          mul_le_mul h_loc_14222 hN.nat_cast_le_q (Nat.cast_nonneg n) (h_loc_23771 15).le
      _ = (Q : ℝ) ^ 16 := by ring
      _ ≤ t := h_loc_18107 16 (by norm_num)
      _ ≤ t ^ 7 := le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)
  have hst : s ≤ t ^ 3 := h_le_313.trans ((h_loc_18107 28 (by norm_num)).trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)))
  obtain ⟨y, filtered_interpolant, h_le_3634, -, hD, h_loc_4793⟩ :=
    h_loc_24907 S b C J t Z z 0 a hpre.num hpre.exi_138 hz (Real.rpow_nonneg h_loc_7132.le _) uniform_point_valuation_bound hst
  have hlo_101 : L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L / (Q : ℝ) ^ 60 := by
    have h1 : 4 * s / t ^ 3 ≤ 4 * (Q : ℝ) ^ 28 / t :=
      div_le_div₀ (by positivity) (by linarith) h_lt_269 (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))
    have h2 : (1 + s) / t ^ 4 ≤ 2 * (Q : ℝ) ^ 28 / t :=
      div_le_div₀ (by positivity) (by linarith [bounded_field_representation_one 28]) h_lt_269 (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))
    have h3 : 6 * (Q : ℝ) ^ 28 / t ≤ 6 * (Q : ℝ) ^ 28 / (Q : ℝ) ^ 200 :=
      div_le_div_of_nonneg_left (by positivity) (h_loc_23771 200) ht
    have h4 : 6 * (Q : ℝ) ^ 28 / (Q : ℝ) ^ 200 ≤ 1 / (Q : ℝ) ^ 60 := by
      rw [div_le_div_iff₀ (h_loc_23771 200) (h_loc_23771 60)]
      calc 6 * (Q : ℝ) ^ 28 * (Q : ℝ) ^ 60 = 6 * (Q : ℝ) ^ 88 := by ring
        _ ≤ 100 * (Q : ℝ) ^ 88 := by linarith [h_loc_23771 88]
        _ ≤ (Q : ℝ) ^ 200 := h_loc_2508 (by norm_num)
        _ = 1 * (Q : ℝ) ^ 200 := (one_mul _).symm
    calc L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L * (1 / (Q : ℝ) ^ 60) := by
          refine mul_le_mul_of_nonneg_left ?_ h_lt_325
          have : 4 * (Q : ℝ) ^ 28 / t + 2 * (Q : ℝ) ^ 28 / t = 6 * (Q : ℝ) ^ 28 / t := by ring
          linarith
      _ = L / (Q : ℝ) ^ 60 := by ring
  have h_loc_11335 : (100 : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) := by
    have h1 : (4000 : ℝ) ≤ J ^ (1 / 10 : ℝ) :=
      h_arg_11150.trans ((le_self_pow₀ mem_base_of_mem_dvr_localizations (by omega : b + 30 ≠ 0)).trans denominator_mul_height_le_prod)
    have h2 : J ^ (1 / 10 : ℝ) ≤ J ^ (1 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h3 : J ^ (-1 / 3 : ℝ) = J ^ (1 / 6 : ℝ) * J ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add h_loc_7132]; norm_num
    rw [h3]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h_loc_7132.le _)
  have h_loc_14058 : ∀ α, 0 ≤ z α ∧ z α ≤ 2 * J := fun α =>
    ⟨S.nonneg_of_sq_le _ (hz α).1, (hpre.num.sizes _ (hz α).1).2⟩
  obtain ⟨hg0, hg⟩ := (block_model_of_quotient S b J t Q).affine_height_bounds_of_coordinate_bounds z a h_loc_14058
  set X : ℝ := L ^ 2 * J with h_loc_21112
  have h_loc_24386 : 0 ≤ X := by positivity
  have h_le_6348 : (block_model_of_quotient S b J t Q).affineHeight_1 z a ≤ (Q : ℝ) ^ 29 * X := by
    have hnk : n * S.κ ≤ 2 / 5 * Q * L ^ 2 := hN.mul_kappa_le
    calc (block_model_of_quotient S b J t Q).affineHeight_1 z a ≤ 2 * J * (n * S.κ) * s := hg
      _ ≤ 2 * J * (2 / 5 * Q * L ^ 2) * (Q : ℝ) ^ 28 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnk (by positivity)) h_le_313 hs0 (by positivity)
      _ = 4 / 5 * ((Q : ℝ) ^ 29 * X) := by rw [h_loc_21112]; ring
      _ ≤ (Q : ℝ) ^ 29 * X := by linarith [mul_nonneg (h_loc_23771 29).le h_loc_24386]
  have h_loc_24654 : (Q : ℝ) ^ 100 ≤ √t := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact ht)
  have h_le_2836 : d.D y ≤ (block_model_of_quotient S b J t Q).affineHeight_1 z a + X / (Q : ℝ) ^ 60 := by
    have e1 : 3 / √t * (block_model_of_quotient S b J t Q).affineHeight_1 z a ≤ 3 * (X / (Q : ℝ) ^ 71) := by
      calc 3 / √t * (block_model_of_quotient S b J t Q).affineHeight_1 z a ≤ 3 / (Q : ℝ) ^ 100 * ((Q : ℝ) ^ 29 * X) :=
            mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (h_loc_23771 100) h_loc_24654) h_le_6348 hg0 (by positivity)
        _ = 3 * ((Q : ℝ) ^ 29 * (X / (Q : ℝ) ^ 100)) := by ring
        _ = 3 * (X / (Q : ℝ) ^ 71) := by rw [h_loc_14613 X (by norm_num : 100 = 71 + 29)]
    have e2 : L ^ 2 * J / t ^ 13 ≤ X / (Q : ℝ) ^ 71 :=
      div_le_div_of_nonneg_left h_loc_24386 (h_loc_23771 71) ((h_loc_18107 71 (by norm_num)).trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)))
    have spe_100 : 100 * (X / (Q : ℝ) ^ 71) ≤ X / (Q : ℝ) ^ 60 := h_loc_24007 h_loc_24386 (by norm_num)
    have finite_prime_condition_of_max_valuation_diff : 0 ≤ X / (Q : ℝ) ^ 71 := div_nonneg h_loc_24386 (h_loc_23771 71).le
    have hD' : d.D y ≤ (1 + 3 / √t) * (block_model_of_quotient S b J t Q).affineHeight_1 z a + L ^ 2 * J / t ^ 13 := hD
    nlinarith
  have hD1 : d.D y ≤ J ^ (5 / 4 : ℝ) := by
    have h_le_7039 : L * t ^ 29 ≤ J ^ (1 / 10 : ℝ) := hlt
    have h_le_7889 : 1 ≤ t ^ 29 := one_le_pow₀ mem_base_of_mem_dvr_localizations
    have h_loc_1625 : L ≤ J ^ (1 / 10 : ℝ) := le_trans (le_mul_of_one_le_right h_lt_325 h_le_7889) h_le_7039
    have h_le_2327 : 2 * (Q : ℝ) ^ 29 ≤ t ^ 29 := by
      calc 2 * (Q : ℝ) ^ 29 ≤ 100 * (Q : ℝ) ^ 29 := by linarith [h_loc_23771 29]
        _ ≤ (Q : ℝ) ^ 30 := h_loc_2508 (by norm_num)
        _ ≤ t := h_loc_18107 30 (by norm_num)
        _ ≤ t ^ 29 := le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)
    have h_loc_18716 : X / (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 29 * X := by
      calc X / (Q : ℝ) ^ 60 ≤ X := div_le_self h_loc_24386 (bounded_field_representation_one 60)
        _ ≤ (Q : ℝ) ^ 29 * X := le_mul_of_one_le_left h_loc_24386 (bounded_field_representation_one 29)
    calc d.D y ≤ (block_model_of_quotient S b J t Q).affineHeight_1 z a + X / (Q : ℝ) ^ 60 := h_le_2836
      _ ≤ 2 * (Q : ℝ) ^ 29 * X := by linarith
      _ = (2 * (Q : ℝ) ^ 29 * L) * L * J := by rw [h_loc_21112]; ring
      _ ≤ (L * t ^ 29) * L * J := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ h_lt_325) h_loc_7132.le
          nlinarith
      _ ≤ J ^ (1 / 10 : ℝ) * J ^ (1 / 10 : ℝ) * J :=
          mul_le_mul_of_nonneg_right (mul_le_mul h_le_7039 h_loc_1625 h_lt_325 (Real.rpow_nonneg h_loc_7132.le _)) h_loc_7132.le
      _ = J ^ (6 / 5 : ℝ) := by
          rw [← Real.rpow_add h_loc_7132, ← Real.rpow_add_one h_loc_7132.ne']
          norm_num
      _ ≤ J ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have analytic_norm_bound_eq : d.D y ≤ J ^ 2 := by
    calc d.D y ≤ J ^ (5 / 4 : ℝ) := hD1
      _ ≤ J ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      _ = J ^ 2 := Real.rpow_two J
  have hρ : ⌊t ^ (b + 16)⌋₊ ≤ 1 * ⌊J ^ (1 / 10 : ℝ)⌋₊ := by
    rw [one_mul]
    exact Nat.floor_le_floor ((pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by omega)).trans denominator_mul_height_le_prod)
  refine ⟨y, ⟨h_le_3634, hD1⟩, ⟨⟨filtered_interpolant, h_le_3634.mono hρ, ?_⟩, ?_⟩, ?_⟩
  · show d.D y ≤ ((1 : ℕ) : ℝ) * J ^ 2
    rw [Nat.cast_one, one_mul]
    exact analytic_norm_bound_eq
  · have h_loc_12056 : L * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + s) / t ^ 4) ≤ L / (Q : ℝ) ^ 60 := by
      rw [← Finset.sum_div, ← mul_div_assoc]
      exact hlo_101
    refine h_loc_13884 S Z (fun P E => S.ζ P E a) y _ _ _ _ _ _ h_loc_4793 h_loc_12056 ?_ ?_
    · show ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ)
      exact_mod_cast h_loc_11335
    · show J ^ 5 ≤ ((1 : ℕ) : ℝ) * J ^ 6
      rw [Nat.cast_one, one_mul]
      exact pow_le_pow_right₀ hJ1 (by norm_num)
  · show d.D y ≤ (block_model_of_quotient S b J t Q).affineHeight_1 z a + L / (Q : ℝ) ^ 60 * L * J
    have : L / (Q : ℝ) ^ 60 * L * J = X / (Q : ℝ) ^ 60 := by rw [h_loc_21112]; ring
    rw [this]
    exact h_le_2836

end w_arith.E.RationalUltrascale
