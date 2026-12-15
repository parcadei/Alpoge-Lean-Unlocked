import P.ExistsFiniteFiberOffExceptionalSet_M82468
import P.TrdegOfIndependentCoordinatePolynomial_M46731

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.ResidueIndices.InseparableResidueComparison.FiniteEnumeration_19
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E w_arith.E.SubmoduleLimitModel w_arith.E.ResidueIndices

theorem rpow_div_eq_rpow_pow {J : ℝ} (blo_104 : 0 ≤ J) (m : ℕ) : J ^ ((m : ℝ) / 20) =
    (J ^ (1 / 20 : ℝ)) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul blo_104]; congr 1; ring

theorem periodic_submodule_mono {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (S : ThresholdIndexedPath d n)
    {Z : σ → augmented_index_sum} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p m m' : ℝ}
    (h : PeriodicSubmodule S Z a y e p m) (he : e ≤ e') (hm : m ≤ m') : PeriodicSubmodule S Z a y e' p m' := by
  obtain ⟨B, hB, hq⟩ := h
  exact ⟨B, hB.trans hm, fun P hP h_loc_24806 E hE => (hq P hP h_loc_24806 E hE).trans he⟩

theorem exists_quartic_duplication_matrix {A : DenseRationalPlaceSystem} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → augmented_index_sum} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : ApproximateRootTranslations Z α γ y ρ k N H π') {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n)
    (b C : ℕ)
    (J t X : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ)
    (hN : FiniteScaleParameters S b J t) (hB : ContainsSpecialLinear_1 n b C S.c₀ J t) (h_loc_24386 : 0 ≤ X) (h_loc_4551 : X ≤ t)
    (ha : ∑ x, (a x : ℝ) ≤ X ^ 3) (matrix_comparison_of_local_data : 0 < k) (h_loc_312 : (k : ℝ) ≤ X ^ 9) (hH : (H : ℝ) ≤ X ^ 10)
    (hρ : (ρ : ℝ) ≤ X ^ (b + 16)) (hD : d.D y ≤ J ^ (5 / 4 : ℝ)) (polynomial_criterion_of_level_bounds : ht s ≤ J ^ (3 / 2 : ℝ))
    (h_loc_18941 : paired_integrals_eq_diagonal n S.κ (fun j => a (α, j)) - paired_integrals_eq_diagonal n S.κ (fun j => a (γ, j)) ≤ n * S.κ)
    (hfin : d.D (F.exi_113 s) ≤ F.norm_sum_le_homogeneous_card S + (k * ρ : ℝ) ^ 2 * ht s)
    (hrep : ∀ T : ℝ, ht s + Real.log (H + 1) ≤ T → 2 * k + 8 ≤ S.pmin ∧ 2 * H < S.pmin →
      PeriodicSubmodule S (update_index_pair Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.exi_113 s)
        ((k * e + √(4 * (k * ρ) * S.η)) / k +
            √(2 * (paired_integrals_eq_diagonal n S.κ (fun j => a (α, j)) - paired_integrals_eq_diagonal n S.κ (fun j => a (γ, j))
          + S.residue_map k (∑ x, (a x : ℝ))) / k)) (p - π')
              (m + 4 * (k * ρ) * F.norm_sum_le_homogeneous_card S / S.η + 2 * (k + 1) * T)) :
    F.norm_sum_le_homogeneous_card S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.exi_113 s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      PeriodicSubmodule S (update_index_pair Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.exi_113 s) (e + 1 + S.lam * √(n / k)) (p - π')
          (m + J ^ 5) := by
  have h_loc_22886 : (20 : ℝ) ≤ J := hB.scale_power_mul_succ_le
  have h_loc_16021 : (0 : ℝ) ≤ J := by linarith
  have h_loc_14708 : (20 : ℝ) ≤ t := by
    have h1 := hB.two_le_order.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := by linarith
  have exc_101 : (0 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 20 : ℝ) with h_arg_6372
  have hu0 : 0 ≤ u := Real.rpow_nonneg h_loc_16021 _
  have ten_101 : ∀ j : ℕ, J ^ ((j : ℝ) / 20) = u ^ j := fun j => rpow_div_eq_rpow_pow h_loc_16021 j
  have h_loc_3793 : J = u ^ 20 := by rw [← ten_101 20]; norm_num
  have h_loc_16838 : J ^ (5 / 4 : ℝ) = u ^ 25 := by rw [← ten_101 25]; norm_num
  have h32 : J ^ (3 / 2 : ℝ) = u ^ 30 := by rw [← ten_101 30]; norm_num
  have h_loc_22533 : J ^ (1 / 10 : ℝ) = u ^ 2 := by rw [← ten_101 2]; norm_num
  have hJ2 : J ^ 2 = u ^ 40 := by rw [h_loc_3793]; ring
  have h_le_6234 : J ^ 5 = u ^ 100 := by rw [h_loc_3793]; ring
  have h_loc_9291 : J ^ 10 = u ^ 200 := by rw [h_loc_3793]; ring
  have h_loc_15676 : t ^ (10 * (b + 30)) ≤ u ^ 20 := by rw [← h_loc_3793]; exact hB.parameter_pow_le
  have denominator_mul_height_le_prod : t ^ (b + 30) ≤ u ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (u ^ 2) ^ 10 := by
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ u ^ 20 := h_loc_15676
        _ = (u ^ 2) ^ 10 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  have htu : t ^ 25 ≤ u := by
    have hb20 : 20 ≤ b := hB.twenty_le_exponent
    have h1 : (t ^ 25) ^ 20 ≤ u ^ 20 := by
      calc (t ^ 25) ^ 20 = t ^ 500 := by ring
        _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by omega)
        _ ≤ u ^ 20 := h_loc_15676
    exact (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num)).mp h1
  have h_loc_16547 : ∀ j : ℕ, j ≤ 25 → t ^ j ≤ u := fun j hj => (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations hj).trans htu
  have h_loc_20539 : (20 : ℝ) ≤ u := by
    have := h_loc_16547 1 (by norm_num); rw [pow_one] at this; linarith
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have h_ne_zero_489 : ∀ i j : ℕ, i ≤ j → u ^ i ≤ u ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  have h_le_8709 : ∀ j : ℕ, X ^ j ≤ t ^ j := fun j => pow_le_pow_left₀ h_loc_24386 h_loc_4551 j
  have h_le_331 : (0 : ℝ) ≤ k := k.cast_nonneg
  have h_lt_505 : (0 : ℝ) ≤ ρ := ρ.cast_nonneg
  have h_ne_zero_173 : (0 : ℝ) ≤ H := H.cast_nonneg
  have hku : (k : ℝ) ≤ u := h_loc_312.trans ((h_le_8709 9).trans (h_loc_16547 9 (by norm_num)))
  have h_loc_19585 : (H : ℝ) ≤ u := hH.trans ((h_le_8709 10).trans (h_loc_16547 10 (by norm_num)))
  have hau : ∑ x, (a x : ℝ) ≤ u := ha.trans ((h_le_8709 3).trans (h_loc_16547 3 (by norm_num)))
  have h_loc_15566 : (k : ℝ) * ρ ≤ u ^ 2 := by
    calc (k : ℝ) * ρ ≤ t ^ 9 * t ^ (b + 16) :=
          mul_le_mul (h_loc_312.trans (h_le_8709 9)) (hρ.trans (h_le_8709 (b + 16))) h_lt_505 (by positivity)
      _ = t ^ (b + 25) := by ring
      _ ≤ t ^ (b + 30) := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by omega)
      _ ≤ u ^ 2 := denominator_mul_height_le_prod
  have hP0 : (0 : ℝ) ≤ (k : ℝ) * ρ := by positivity
  have h_loc_8549 : 0 ≤ Real.log (2 * H * (k * ρ)) := by
    have := Real.log_natCast_nonneg (2 * H * (k * ρ)); push_cast at this; exact this
  have hlg : Real.log (2 * H * (k * ρ)) ≤ 2 * u * u ^ 2 := by
    calc Real.log (2 * H * (k * ρ)) ≤ 2 * H * (k * ρ) := Real.log_le_self (by positivity)
      _ ≤ 2 * u * u ^ 2 := by gcongr
  have hc₀ : S.c₀ * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ)) ≤ 2 * u ^ 8 := by
    have h1 := mul_le_mul_of_nonneg_right hN.c₀ (mul_nonneg (sq_nonneg ((k : ℝ) * ρ)) h_loc_8549)
    have h2 : t ^ 2 * (((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ))) ≤
        u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) := by
      gcongr
      exact h_loc_16547 2 (by norm_num)
    have h3 : u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) = 2 * u ^ 8 := by ring
    linarith
  have h_ne_93 : (k : ℝ) * d.D y ≤ u ^ 26 := by
    calc (k : ℝ) * d.D y ≤ k * u ^ 25 := mul_le_mul_of_nonneg_left (hD.trans h_loc_16838.le) h_le_331
      _ ≤ u * u ^ 25 := mul_le_mul_of_nonneg_right hku (by positivity)
      _ = u ^ 26 := by ring
  have h_le_4256 : F.norm_sum_le_homogeneous_card S ≤ u ^ 30 := by
    unfold ApproximateRootTranslations.norm_sum_le_homogeneous_card
    have a1 := h_ne_zero_489 26 29 (by norm_num)
    have a2 := h_ne_zero_489 8 29 (by norm_num)
    have a3 : 3 * u ^ 29 ≤ u ^ 30 := by
      have : u ^ 30 = u * u ^ 29 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have h_le_3987 : F.norm_sum_le_homogeneous_card S ≤ J ^ (3 / 2 : ℝ) := h32 ▸ h_le_4256
  have hts' : ht s ≤ u ^ 30 := h32 ▸ polynomial_criterion_of_level_bounds
  have hlo_133 : d.D (F.exi_113 s) ≤ J ^ 2 := by
    rw [hJ2]
    have h1 : ((k : ℝ) * ρ) ^ 2 * ht s ≤ (u ^ 2) ^ 2 * u ^ 30 := by
      calc ((k : ℝ) * ρ) ^ 2 * ht s ≤ ((k : ℝ) * ρ) ^ 2 * u ^ 30 :=
            mul_le_mul_of_nonneg_left hts' (sq_nonneg _)
        _ ≤ (u ^ 2) ^ 2 * u ^ 30 := by gcongr
    have h2 : (u ^ 2) ^ 2 * u ^ 30 = u ^ 34 := by ring
    have a1 := h_ne_zero_489 30 39 (by norm_num)
    have a2 := h_ne_zero_489 34 39 (by norm_num)
    have a3 : 2 * u ^ 39 ≤ u ^ 40 := by
      have : u ^ 40 = u * u ^ 39 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have h_loc_10990 : ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) := by rw [h_loc_22533]; push_cast; exact h_loc_15566
  have hu2 : 20 * u ≤ u ^ 200 := by
    have : 20 * u ≤ u * u := mul_le_mul_of_nonneg_right h_loc_20539 hu0
    have h2 := h_ne_zero_489 2 200 (by norm_num)
    calc 20 * u ≤ u * u := this
      _ = u ^ 2 := by ring
      _ ≤ u ^ 200 := h2
  have projection_intertwines_matrix : (u ^ 200 : ℝ) ≤ S.pmin := by rw [← h_loc_9291]; exact hN.pmin
  have hp1 : 2 * k + 8 ≤ S.pmin := by
    have : ((2 * k + 8 : ℕ) : ℝ) ≤ S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hp2 : 2 * H < S.pmin := by
    have : ((2 * H : ℕ) : ℝ) < S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hR := hrep _ le_rfl ⟨hp1, hp2⟩
  refine ⟨h_le_3987, hlo_133, h_loc_10990, periodic_submodule_mono S hR ?_ ?_⟩
  ·
    have h_lt_380 : (0 : ℝ) < k := Nat.cast_pos.mpr matrix_comparison_of_local_data
    have val_151 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr matrix_comparison_of_local_data
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, h_loc_3793, inv_pow, ← pow_mul]
    have hr : √(4 * (k * ρ) * S.η) ≤ 1 := by
      rw [Real.sqrt_le_one, hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have := h_ne_zero_489 3 40 (by norm_num)
      have : 4 * u ^ 2 ≤ u ^ 3 := by
        have : u ^ 3 = u * u ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hδ : ((k : ℝ) * e + √(4 * (k * ρ) * S.η)) / k ≤ e + 1 := by
      rw [div_le_iff₀ h_lt_380]
      have h1 : (e + 1) * (k : ℝ) = k * e + k := by ring
      rw [h1]
      linarith only [hr, val_151]
    obtain ⟨-, hκκ', -, hκ'⟩ := hN.exists_integral_lift_of_integer
    obtain ⟨-, hcb⟩ := hN.residue_map k (∑ x, (a x : ℝ))
        (hku.trans (by rw [h_loc_3793]; simpa using h_ne_zero_489 1 20 (by norm_num)))
      (Finset.sum_nonneg fun x _ => (a x).coe_nonneg)
          (hau.trans (by rw [h_loc_3793]; simpa using h_ne_zero_489 1 20 (by norm_num)))
    have hL2 : (0 : ℝ) ≤ (S.lam : ℝ) ^ 2 := sq_nonneg _
    have form_nonneg_of_mem : (0 : ℝ) ≤ n := n.cast_nonneg
    have four_mul_sq_le_size : 0 ≤ (n : ℝ) * (S.lam : ℝ) ^ 2 := mul_nonneg form_nonneg_of_mem hL2
    have hc1 : (n : ℝ) * (S.lam : ℝ) ^ 2 / (2 * t ^ 2) ≤ n * (S.lam : ℝ) ^ 2 / 800 := by
      gcongr; nlinarith only [h_loc_14708]
    have nor_101 : (n : ℝ) * S.κ ≤ n * (2 / 5 * (S.lam : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hκκ'.trans hκ') form_nonneg_of_mem
    have hμ : 2 * (paired_integrals_eq_diagonal n S.κ (fun j => a (α, j)) - paired_integrals_eq_diagonal n S.κ (fun j => a (γ, j)) + S.residue_map k
        (∑ x, (a x : ℝ)))
        ≤ (S.lam : ℝ) ^ 2 * n := by
      linarith only [h_loc_18941, hcb, hc1, nor_101, four_mul_sq_le_size]
    have hsq : √(2 * (paired_integrals_eq_diagonal n S.κ (fun j => a (α, j)) - paired_integrals_eq_diagonal n S.κ (fun j => a (γ, j))
          + S.residue_map k (∑ x, (a x : ℝ))) / k) ≤ S.lam * √(n / k) := by
      calc _ ≤ √((S.lam : ℝ) ^ 2 * n / k) := Real.sqrt_le_sqrt (by gcongr)
        _ = √((S.lam : ℝ) ^ 2 * (n / k)) := by rw [mul_div_assoc]
        _ = S.lam * √(n / k) := by rw [Real.sqrt_mul (by positivity),
                                     Real.sqrt_sq (S.lam.coe_nonneg)]
    linarith only [hδ, hsq]
  ·
    rw [h_le_6234]
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, h_loc_3793, inv_pow, ← pow_mul]
    have h1 : 4 * ((k : ℝ) * ρ) * F.norm_sum_le_homogeneous_card S / S.η ≤ 4 * u ^ 72 := by
      rw [hη, div_inv_eq_mul]
      calc 4 * ((k : ℝ) * ρ) * F.norm_sum_le_homogeneous_card S * u ^ 40 ≤ 4 * ((k : ℝ) * ρ) * u ^ 30 * u ^ 40 := by gcongr
        _ ≤ 4 * u ^ 2 * u ^ 30 * u ^ 40 := by gcongr
        _ = 4 * u ^ 72 := by ring
    have exh_100 : Real.log ((H : ℝ) + 1) ≤ H := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity); linarith only [this]
    have hT : ht s + Real.log ((H : ℝ) + 1) ≤ 2 * u ^ 30 := by
      have := h_ne_zero_489 1 30 (by norm_num); rw [pow_one] at this; linarith only [this, hts', exh_100, h_loc_19585]
    have h2 : 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤ 8 * u ^ 31 := by
      calc 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤
            2 * ((k : ℝ) + 1) * (2 * u ^ 30) := by gcongr
        _ ≤ 2 * (u + u) * (2 * u ^ 30) := by gcongr
        _ = 8 * u ^ 31 := by ring
    have a1 := h_ne_zero_489 72 99 (by norm_num)
    have a2 := h_ne_zero_489 31 99 (by norm_num)
    have a3 : 12 * u ^ 99 ≤ u ^ 100 := by
      have : u ^ 100 = u * u ^ 99 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith only [h_loc_20539]) (by positivity)
    linarith only [h1, h2, a1, a2, a3]

end w_arith.E.ResidueIndices.InseparableResidueComparison.FiniteEnumeration_19
