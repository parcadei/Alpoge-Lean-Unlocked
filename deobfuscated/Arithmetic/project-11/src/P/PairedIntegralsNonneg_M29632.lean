import P.AbsoluteValueExtensionEstimate_M20073
import P.ValuationNormConditionHolds_M81101

open scoped NNReal
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

private theorem paired_integrals_nonneg {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    0 ≤ number_field_zeta_condition.paired_integrals_eq_diagonal n κ a :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) hκ

private theorem paired_integrals_le_card_mul_sum {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    number_field_zeta_condition.paired_integrals_eq_diagonal n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  rw [number_field_zeta_condition.paired_integrals_eq_diagonal, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

namespace LevelParameters
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (K : LevelParameters d n)

private theorem weighted_coordinate_sum_bounds {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0)
    {B : ℝ} (hz : ∀ α, 0 ≤ z α ∧ z α ≤ B) :
    0 ≤ K.weighted_coordinate_sum z a ∧ K.weighted_coordinate_sum z a ≤ B * (n * K.level.κ) * ∑ x, (a x : ℝ) := by
  have hκ := K.level.parameter_nonneg_4
  refine ⟨Finset.sum_nonneg fun α _ => mul_nonneg (paired_integrals_nonneg hκ _) (hz α).1, ?_⟩
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hs : 0 ≤ ∑ j, (a (α, j) : ℝ) := Finset.sum_nonneg fun j _ => (a (α, j)).2
  calc number_field_zeta_condition.paired_integrals_eq_diagonal n K.level.κ (fun j => a (α, j)) * z α
      ≤ (n * K.level.κ * ∑ j, (a (α, j) : ℝ)) * B :=
        mul_le_mul (paired_integrals_le_card_mul_sum hκ _) (hz α).2 (hz α).1 (by positivity)
    _ = B * (n * K.level.κ) * ∑ j, (a (α, j) : ℝ) := by ring

end LevelParameters

namespace PrimeCutoffBounds_1
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {S : PrimeCutoffData d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem finite_prime_family_spec (h : PrimeCutoffBounds_1 S b C J t Q) :
    (level_parameters_of_cutoff S b J t Q).prime_valuation_comparison_condition := by
  intro σ _ _ Z z a hz hcard hsum
  have hU := h.large_parameter_bounds
  obtain ⟨h_arg_11150, -, hlt, denominator_mul_height_le_prod, -⟩ := h.absolute_value_extension_estimate
  obtain ⟨-, h_arg_38⟩ := meromorphic_valuation_condition_2.nonnegative_real_estimate_3
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h_loc_13884, _⟩ := meromorphic_valuation_condition_2.valuation_norm_condition_holds
  have h_lt_1225 : ∀ i : ℕ, (0 : ℝ) < (Q : ℝ) ^ i := hU.q_pow_pos
  have h_loc_11505 : ∀ i : ℕ, (1 : ℝ) ≤ (Q : ℝ) ^ i := hU.one_le_scale_pow_1
  have h_le_8450 : ∀ {i j : ℕ}, i < j → 100 * (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hU.hundred_mul_pow_le_pow
  have h_loc_11414 : ∀ {x : ℝ}, 0 ≤ x → ∀ {i j : ℕ}, i < j → 100 * (x / (Q : ℝ) ^ j) ≤ x / (Q : ℝ) ^ i :=
    fun hx _ _ hij => hU.geometric_scale_separation hx hij
  have h_loc_11930 : ∀ (x : ℝ) {a i j : ℕ}, j = i + a →
      (Q : ℝ) ^ a * (x / (Q : ℝ) ^ j) = x / (Q : ℝ) ^ i :=
    fun x _ _ _ e => hU.cancel_scale_powers x e
  have h_loc_18107 : ∀ i ≤ 200, (Q : ℝ) ^ i ≤ t := fun i hi => (hU.scale_pow_mono hi).trans h.two_le_order
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := (h_loc_11505 0).trans (h_loc_18107 0 (by norm_num))
  have h_lt_269 : 0 < t := by linarith
  have hJ1 : 1 ≤ J := hU.eventually_one_le_scale
  have h_loc_7132 : 0 < J := by linarith
  set L : ℝ := (S.lam : ℝ)
  have h_lt_325 : 0 ≤ L := S.lam.2
  set s : ℝ := ∑ x, (a x : ℝ)
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun x _ => (a x).2
  have h_le_313 : s ≤ (Q : ℝ) ^ 28 := hsum
  have uniform_point_valuation_bound : (Fintype.card σ : ℝ) * n ≤ t ^ 7 := calc
    (Fintype.card σ : ℝ) * n ≤ (Q : ℝ) ^ 15 * Q :=
        mul_le_mul (by exact_mod_cast hcard) hU.nat_cast_le_parameter (Nat.cast_nonneg n) (h_lt_1225 15).le
    _ = (Q : ℝ) ^ 16 := by ring
    _ ≤ t ^ 7 := (h_loc_18107 16 (by norm_num)).trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))
  have hst : s ≤ t ^ 3 :=
    h_le_313.trans ((h_loc_18107 28 (by norm_num)).trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)))
  obtain ⟨y, filtered_interpolant, h_le_3634, -, hD, h_loc_4793⟩ :=
    h_arg_38 S b C J t Z z 0 a h.num h.exi_138 hz (Real.rpow_nonneg h_loc_7132.le _) uniform_point_valuation_bound hst
  have hlo_101 : 4 * s / t ^ 3 + (1 + s) / t ^ 4 ≤ 1 / (Q : ℝ) ^ 60 := by
    have h1 : 4 * s / t ^ 3 ≤ 4 * s / t :=
      div_le_div_of_nonneg_left (by positivity) h_lt_269 (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))
    have h2 : (1 + s) / t ^ 4 ≤ (1 + s) / t :=
      div_le_div_of_nonneg_left (by positivity) h_lt_269 (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))
    have h3 : (4 * s + (1 + s)) / t ≤ 1 / (Q : ℝ) ^ 60 := by
      rw [div_le_div_iff₀ h_lt_269 (h_lt_1225 60)]
      calc (4 * s + (1 + s)) * (Q : ℝ) ^ 60 ≤ 6 * (Q : ℝ) ^ 28 * (Q : ℝ) ^ 60 := by
            gcongr; linarith [h_loc_11505 28]
        _ = 6 * (Q : ℝ) ^ 88 := by ring
        _ ≤ (Q : ℝ) ^ 89 := by linarith [h_le_8450 (by norm_num : 88 < 89), h_lt_1225 88]
        _ ≤ 1 * t := by rw [one_mul]; exact h_loc_18107 89 (by norm_num)
    rw [add_div] at h3
    linarith
  have h_loc_11335 : 100 * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) := by
    have h1 : 100 ≤ J ^ (1 / 6 : ℝ) := calc
      (100 : ℝ) ≤ t := by linarith
      _ ≤ t ^ (b + 30) := le_self_pow₀ mem_base_of_mem_dvr_localizations (by omega)
      _ ≤ J ^ (1 / 10 : ℝ) := denominator_mul_height_le_prod
      _ ≤ J ^ (1 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h2 : J ^ (-1 / 3 : ℝ) = J ^ (1 / 6 : ℝ) * J ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add h_loc_7132]; norm_num
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h_loc_7132.le _)
  set K := level_parameters_of_cutoff S b J t Q
  have h_loc_14058 : ∀ α, 0 ≤ z α ∧ z α ≤ 2 * J := fun α =>
    ⟨S.nonneg_of_sq_le _ (hz α).1, (h.num.sizes _ (hz α).1).2⟩
  obtain ⟨hg0, hg⟩ := K.weighted_coordinate_sum_bounds z a h_loc_14058
  set X : ℝ := L ^ 2 * J with hX
  have h_loc_24386 : 0 ≤ X := by positivity
  have h_le_6348 : K.weighted_coordinate_sum z a ≤ (Q : ℝ) ^ 29 * X := by
    have hnk : n * S.κ ≤ 2 / 5 * Q * L ^ 2 := hU.level_parameter_bound_1
    calc K.weighted_coordinate_sum z a ≤ 2 * J * (n * S.κ) * s := hg
      _ ≤ 2 * J * (2 / 5 * Q * L ^ 2) * (Q : ℝ) ^ 28 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnk (by positivity)) h_le_313 hs0 (by positivity)
      _ = 4 / 5 * ((Q : ℝ) ^ 29 * X) := by ring
      _ ≤ (Q : ℝ) ^ 29 * X := by nlinarith [h_lt_1225 29]
  have h_le_2836 : d.D y ≤ K.weighted_coordinate_sum z a + X / (Q : ℝ) ^ 60 := by
    have h_loc_24654 : (Q : ℝ) ^ 100 ≤ √t := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact h.two_le_order)
    have e1 : 3 / √t * K.weighted_coordinate_sum z a ≤ 3 * (X / (Q : ℝ) ^ 71) := calc
      3 / √t * K.weighted_coordinate_sum z a ≤ 3 / (Q : ℝ) ^ 100 * ((Q : ℝ) ^ 29 * X) :=
          mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (h_lt_1225 100) h_loc_24654) h_le_6348 hg0
            (by positivity)
      _ = 3 * ((Q : ℝ) ^ 29 * (X / (Q : ℝ) ^ 100)) := by ring
      _ = 3 * (X / (Q : ℝ) ^ 71) := by rw [h_loc_11930 X (by norm_num : 100 = 71 + 29)]
    have e2 : X / t ^ 13 ≤ X / (Q : ℝ) ^ 71 :=
      div_le_div_of_nonneg_left h_loc_24386 (h_lt_1225 71)
        ((h_loc_18107 71 (by norm_num)).trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)))
    have spe_100 : 100 * (X / (Q : ℝ) ^ 71) ≤ X / (Q : ℝ) ^ 60 :=
      h_loc_11414 h_loc_24386 (by norm_num)
    have finite_prime_condition_of_max_valuation_diff : 0 ≤ X / (Q : ℝ) ^ 71 := div_nonneg h_loc_24386 (h_lt_1225 71).le
    have hD' : d.D y ≤ (1 + 3 / √t) * K.weighted_coordinate_sum z a + X / t ^ 13 := hD
    nlinarith
  have hD1 : d.D y ≤ J ^ (5 / 4 : ℝ) := by
    have h_loc_1625 : L ≤ J ^ (1 / 10 : ℝ) :=
      (le_mul_of_one_le_right h_lt_325 (one_le_pow₀ mem_base_of_mem_dvr_localizations)).trans hlt
    have h_le_2327 : 2 * (Q : ℝ) ^ 29 ≤ t ^ 29 := calc
      2 * (Q : ℝ) ^ 29 ≤ (Q : ℝ) ^ 30 := by
          linarith [h_le_8450 (by norm_num : 29 < 30), h_lt_1225 29]
      _ ≤ t ^ 29 := (h_loc_18107 30 (by norm_num)).trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))
    have h_loc_18716 : X / (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 29 * X :=
      (div_le_self h_loc_24386 (h_loc_11505 60)).trans (le_mul_of_one_le_left h_loc_24386 (h_loc_11505 29))
    calc d.D y ≤ 2 * (Q : ℝ) ^ 29 * L * L * J := by rw [hX] at h_le_6348 h_loc_18716 h_le_2836; nlinarith
      _ ≤ t ^ 29 * L * L * J := by gcongr
      _ = (L * t ^ 29) * L * J := by ring
      _ ≤ J ^ (1 / 10 : ℝ) * J ^ (1 / 10 : ℝ) * J := by gcongr
      _ = J ^ (6 / 5 : ℝ) := by
          rw [← Real.rpow_add h_loc_7132, ← Real.rpow_add_one h_loc_7132.ne']
          norm_num
      _ ≤ J ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  refine ⟨y, ⟨h_le_3634, hD1⟩, ⟨⟨filtered_interpolant, h_le_3634.mono ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [one_mul]
    exact Nat.floor_le_floor ((pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by omega)).trans denominator_mul_height_le_prod)
  · change d.D y ≤ ((1 : ℕ) : ℝ) * J ^ 2
    rw [Nat.cast_one, one_mul, ← Real.rpow_two]
    exact hD1.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
  · refine h_loc_13884 S Z _ y _ _ _ _ _ _ h_loc_4793 ?_ ?_ ?_
    · rw [← Finset.sum_div, ← mul_div_assoc]
      calc L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L * (1 / (Q : ℝ) ^ 60) :=
            mul_le_mul_of_nonneg_left hlo_101 h_lt_325
        _ = L / (Q : ℝ) ^ 60 := mul_one_div L _
    · change ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ)
      exact_mod_cast h_loc_11335
    · change J ^ 5 ≤ ((1 : ℕ) : ℝ) * J ^ 6
      rw [Nat.cast_one, one_mul]
      exact pow_le_pow_right₀ hJ1 (by norm_num)
  · change d.D y ≤ K.weighted_coordinate_sum z a + L / (Q : ℝ) ^ 60 * L * J
    calc d.D y ≤ K.weighted_coordinate_sum z a + X / (Q : ℝ) ^ 60 := h_le_2836
      _ = K.weighted_coordinate_sum z a + L / (Q : ℝ) ^ 60 * L * J := by rw [hX]; ring

end PrimeCutoffBounds_1

end ExplicitBounds_1.RationalUltrascale
