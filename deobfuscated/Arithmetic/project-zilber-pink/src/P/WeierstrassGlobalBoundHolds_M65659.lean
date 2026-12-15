import Mathlib
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.CurvePointBound_M13907
import P.ExistsUniformTraceBound_M54329
import P.LieRepresentationOfAdjointGeneration_M30804

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace residue_matrix_condition_6.C.AnalyticWeierstrass_1

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem norm_nat_cast_sq (j : ℕ) : ‖((j : ℂ)) ^ 2‖ = (j : ℝ) ^ 2 := by
  rw [norm_pow, Complex.norm_natCast]

theorem norm_valuation_error_le (e w r : ℂ) (t R : ℝ) (hR : 2 ≤ R) (ht : 0 ≤ t) (hr : ‖r‖ ≤ R)
    (he : ‖e‖ ≤ t ^ 2) (hw : ‖w‖ ≤ 2 * t) (h_le_6537 : 15 * (t * R) ≤ 2) :
    ‖valuation_bound_of_log_gap e w r - 2 * (1 + r)‖ ≤ 15 * R * t := by
  have hlo_118 : 0 ≤ R := by linarith
  have h_le_4149 : 0 ≤ t * R := mul_nonneg ht hlo_118
  have hq : ‖e * r‖ ≤ t ^ 2 * R := by
    rw [norm_mul]; exact mul_le_mul he hr (norm_nonneg _) (by positivity)
  have mem_base_of_mem_dvr_localizations : t ≤ 1 / 15 := by nlinarith
  have rat_norm_inv_two_le_one : t ^ 2 * R ≤ 2 / 225 := by nlinarith
  have hq' : ‖e * r‖ ≤ 2 / 225 := hq.trans rat_norm_inv_two_le_one
  have h_loc_20534 : (9 / 10 : ℝ) ≤ ‖1 - e * r‖ := by
    have := norm_sub_norm_le (1 : ℂ) (e * r)
    rw [norm_one] at this; linarith
  have eva_108 : 1 - e * r ≠ 0 := by
    intro h; rw [h, norm_zero] at h_loc_20534; norm_num at h_loc_20534
  have eq : valuation_bound_of_log_gap e w r - 2 * (1 + r) =
      (2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r) / (1 - e * r) ^ 2 := by
    unfold valuation_bound_of_log_gap; field_simp; ring
  have hlo_172 : ‖3 * (e * r) - (e * r) ^ 2‖ ≤ 4 * (t ^ 2 * R) := by
    calc ‖3 * (e * r) - (e * r) ^ 2‖ ≤ ‖3 * (e * r)‖ + ‖(e * r) ^ 2‖ := norm_sub_le _ _
      _ = 3 * ‖e * r‖ + ‖e * r‖ ^ 2 := by rw [norm_mul, norm_pow]; norm_num
      _ ≤ 4 * (t ^ 2 * R) := by nlinarith [norm_nonneg (e * r)]
  have h1r : ‖1 + r‖ ≤ 1 + R := by
    calc ‖1 + r‖ ≤ ‖(1 : ℂ)‖ + ‖r‖ := norm_add_le _ _
      _ ≤ 1 + R := by rw [norm_one]; linarith
  have hN1 : ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2)‖ ≤ 2 * (1 + R) * (4 * (t ^ 2 * R)) := by
    rw [norm_mul, norm_mul]
    have : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [this]
    apply mul_le_mul (mul_le_mul_of_nonneg_left h1r (by norm_num)) hlo_172 (norm_nonneg _)
      (by positivity)
  have hN2 : ‖4 * w * r‖ ≤ 4 * (2 * t) * R := by
    rw [norm_mul, norm_mul]
    have : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [this]
    apply mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) hr (norm_nonneg _)
      (by positivity)
  have h_loc_18716 : 2 * (1 + R) * (4 * (t ^ 2 * R)) ≤ 8 / 5 * (t * R) := by
    have h1 : t * (1 + R) ≤ 1 / 5 := by nlinarith
    nlinarith
  have hN : ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r‖ ≤ 48 / 5 * (t * R) := by
    calc _ ≤ ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2)‖ + ‖4 * w * r‖ := norm_add_le _ _
      _ ≤ 48 / 5 * (t * R) := by linarith
  rw [eq, norm_div, norm_pow]
  have hd : (81 / 100 : ℝ) ≤ ‖1 - e * r‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem legendre_point_approximation_bound (l : ℂ) (hl : l ≠ 0) (level_ne_one : l ≠ 1) (T : (MarkedLabel l).toAffine.Point) (hT : T ≠ 0)
    (h_loc_6446 : definable_exists_of_reindexing T ≠ 0) (n : ℕ) (η : ℝ) (hlt_103 : 0 ≤ η) (hK : 30 * (n : ℝ) ^ 2 * η ≤ 2)
    (he : ‖l * (definable_exists_of_reindexing T)⁻¹ ^ 2‖ ≤ η ^ 2) (hw : ‖exists_adjoin_generator_smul_sq l * (definable_exists_of_reindexing T)⁻¹‖ ≤ 2 * η) (i : ℕ)
    (hi : i + 1 ≤ n) :
    (2 * ‖lie_representation_of_adjoint_generation T i - (i : ℂ) ^ 2‖ ≤ (i : ℝ) * ((i : ℝ) - 1) * (30 * (n : ℝ) ^ 2 * η) ∧
        (i • T ≠ 0 → definable_exists_of_reindexing (i • T) ≠ 0)) ∧
      (2 * ‖lie_representation_of_adjoint_generation T (i + 1) - ((i + 1 : ℕ) : ℂ) ^ 2‖ ≤
          ((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) - 1) * (30 * (n : ℝ) ^ 2 * η) ∧
        ((i + 1) • T ≠ 0 → definable_exists_of_reindexing ((i + 1) • T) ≠ 0)) ∧
      ‖(lie_representation_of_adjoint_generation T (i + 1) - ((i + 1 : ℕ) : ℂ) ^ 2) - (lie_representation_of_adjoint_generation T i - (i : ℂ) ^ 2)‖ ≤
        (i : ℝ) * (30 * (n : ℝ) ^ 2 * η) := by
  induction i with
  | zero =>
    refine ⟨⟨?_, fun h => absurd (zero_nsmul T) h⟩, ⟨?_, fun _ => by simpa using h_loc_6446⟩, ?_⟩
    · rw [ternary_polynomial_expansion]; simp
    · rw [zero_add, point_representation_one T h_loc_6446]; simp
    · rw [zero_add, point_representation_one T h_loc_6446, ternary_polynomial_expansion]; simp
  | succ k ih =>
    obtain ⟨⟨hk, -⟩, ⟨val_151, h_arg_10087⟩, hd⟩ := ih (by omega)
    have hn1 : ((k + 1 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
    have c1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have c2 : ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [c2] at hn1
    rw [c1] at val_151
    have hK0 : 0 ≤ 30 * (n : ℝ) ^ 2 * η := by positivity
    have hR : (2 : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    have hrn : ‖lie_representation_of_adjoint_generation T (k + 1)‖ ≤ 2 * (n : ℝ) ^ 2 := by
      have h1 : ‖lie_representation_of_adjoint_generation T (k + 1)‖ ≤
          ‖lie_representation_of_adjoint_generation T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2‖ + ‖((k + 1 : ℕ) : ℂ) ^ 2‖ := by
        calc ‖lie_representation_of_adjoint_generation T (k + 1)‖ = ‖(lie_representation_of_adjoint_generation T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) + ((k + 1 : ℕ) : ℂ) ^ 2‖ := by
              rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      rw [norm_nat_cast_sq, c1] at h1
      nlinarith [norm_nonneg (lie_representation_of_adjoint_generation T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)]
    have eva_108 : definable_exists_of_reindexing ((k + 1) • T) * definable_exists_of_reindexing T ≠ l := by
      intro h
      by_cases hx : definable_exists_of_reindexing ((k + 1) • T) = 0
      · rw [hx, zero_mul] at h; exact hl h.symm
      · have h1 : l * (definable_exists_of_reindexing T)⁻¹ ^ 2 * lie_representation_of_adjoint_generation T (k + 1) = 1 := by
          unfold lie_representation_of_adjoint_generation
          have e : l * (definable_exists_of_reindexing T)⁻¹ ^ 2 * (definable_exists_of_reindexing T * (definable_exists_of_reindexing ((k + 1) • T))⁻¹) =
              l / (definable_exists_of_reindexing ((k + 1) • T) * definable_exists_of_reindexing T) := by
            field_simp
            try ring
          rw [e, div_eq_one_iff_eq (mul_ne_zero hx h_loc_6446)]
          exact h.symm
        have hlt : ‖l * (definable_exists_of_reindexing T)⁻¹ ^ 2 * lie_representation_of_adjoint_generation T (k + 1)‖ < 1 := by
          rw [norm_mul]
          calc _ ≤ η ^ 2 * (2 * (n : ℝ) ^ 2) := mul_le_mul he hrn (norm_nonneg _) (by positivity)
            _ < 1 := by nlinarith
        rw [h1, norm_one] at hlt
        exact lt_irrefl _ hlt
    obtain ⟨nz, hrec⟩ := weierstrass_addition_of_ne l hl level_ne_one ((k + 1) • T) T hT h_loc_6446 h_arg_10087 eva_108
    have e2 : (k + 1 + 1) • T = (k + 1) • T + T := succ_nsmul T (k + 1)
    have h_loc_5979 : k • T = (k + 1) • T - T := by rw [succ_nsmul, add_sub_cancel_right]
    have h_loc_1965 : lie_representation_of_adjoint_generation T (k + 1 + 1) + lie_representation_of_adjoint_generation T k =
        valuation_bound_of_log_gap (l * (definable_exists_of_reindexing T)⁻¹ ^ 2) (exists_adjoin_generator_smul_sq l * (definable_exists_of_reindexing T)⁻¹) (lie_representation_of_adjoint_generation T (k + 1)) := by
      unfold lie_representation_of_adjoint_generation; rw [e2, h_loc_5979]; exact hrec
    have hE := norm_valuation_error_le (l * (definable_exists_of_reindexing T)⁻¹ ^ 2) (exists_adjoin_generator_smul_sq l * (definable_exists_of_reindexing T)⁻¹) (lie_representation_of_adjoint_generation T (k + 1)) η (2 * (n : ℝ) ^ 2)
      hR hlt_103 hrn he hw (by nlinarith)
    have key : (lie_representation_of_adjoint_generation T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) - (lie_representation_of_adjoint_generation T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) =
        ((lie_representation_of_adjoint_generation T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) - (lie_representation_of_adjoint_generation T k - (k : ℂ) ^ 2)) +
          (valuation_bound_of_log_gap (l * (definable_exists_of_reindexing T)⁻¹ ^ 2) (exists_adjoin_generator_smul_sq l * (definable_exists_of_reindexing T)⁻¹) (lie_representation_of_adjoint_generation T (k + 1)) - 2 * (1 + lie_representation_of_adjoint_generation T (k + 1))) := by
      rw [← h_loc_1965]; push_cast; ring
    have hdiff : ‖(lie_representation_of_adjoint_generation T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) -
        (lie_representation_of_adjoint_generation T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ ≤ ((k : ℝ) + 1) * (30 * (n : ℝ) ^ 2 * η) := by
      rw [key]
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ (k : ℝ) * (30 * (n : ℝ) ^ 2 * η) + 15 * (2 * (n : ℝ) ^ 2) * η := add_le_add hd hE
        _ = ((k : ℝ) + 1) * (30 * (n : ℝ) ^ 2 * η) := by ring
    have h_loc_16003 : ‖lie_representation_of_adjoint_generation T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2‖ ≤
        ‖(lie_representation_of_adjoint_generation T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) - (lie_representation_of_adjoint_generation T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ +
          ‖lie_representation_of_adjoint_generation T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2‖ := by
      calc _ = ‖((lie_representation_of_adjoint_generation T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) -
            (lie_representation_of_adjoint_generation T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)) + (lie_representation_of_adjoint_generation T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ := by
              rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    refine ⟨⟨?_, h_arg_10087⟩, ⟨?_, by rw [e2]; exact nz⟩, ?_⟩
    · rw [c1]; exact val_151
    · rw [c2]; nlinarith
    · rw [c1]; exact hdiff

end

end residue_matrix_condition_6.C.AnalyticWeierstrass_1

namespace residue_matrix_condition_6.C

open WeierstrassCurve.Affine

theorem weierstrass_global_bound_holds : weierstrass_global_bound_3 := by
  intro l hl level_ne_one T n hn h_le_4595 hT
  by_cases h_loc_6446 : definable_exists_of_reindexing T = 0
  · rw [h_loc_6446, norm_zero]; positivity
  by_contra hcon
  have h_le_4739 : 15 * (n : ℝ) ^ 2 * max 1 ‖l‖ < ‖definable_exists_of_reindexing T‖ := lt_of_not_ge hcon
  have hm1 : (1 : ℝ) ≤ max 1 ‖l‖ := le_max_left _ _
  have hml : ‖l‖ ≤ max 1 ‖l‖ := le_max_right _ _
  have hx0 : 0 < ‖definable_exists_of_reindexing T‖ := norm_pos_iff.mpr h_loc_6446
  have hu : ‖(definable_exists_of_reindexing T)⁻¹‖ = ‖definable_exists_of_reindexing T‖⁻¹ := norm_inv _
  have hu0 : 0 ≤ ‖(definable_exists_of_reindexing T)⁻¹‖ := norm_nonneg _
  have hlt_103 : 0 ≤ max 1 ‖l‖ * ‖(definable_exists_of_reindexing T)⁻¹‖ := by positivity
  have hnpos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK : 30 * (n : ℝ) ^ 2 * (max 1 ‖l‖ * ‖(definable_exists_of_reindexing T)⁻¹‖) ≤ 2 := by
    have e : 30 * (n : ℝ) ^ 2 * (max 1 ‖l‖ * ‖(definable_exists_of_reindexing T)⁻¹‖) = (30 * (n : ℝ) ^ 2 * max 1 ‖l‖) / ‖definable_exists_of_reindexing T‖ := by
      rw [hu]; field_simp
    rw [e, div_le_iff₀ hx0]
    nlinarith
  have he : ‖l * (definable_exists_of_reindexing T)⁻¹ ^ 2‖ ≤ (max 1 ‖l‖ * ‖(definable_exists_of_reindexing T)⁻¹‖) ^ 2 := by
    rw [norm_mul, norm_pow, mul_pow]
    have h1 : ‖l‖ ≤ max 1 ‖l‖ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hw : ‖exists_adjoin_generator_smul_sq l * (definable_exists_of_reindexing T)⁻¹‖ ≤ 2 * (max 1 ‖l‖ * ‖(definable_exists_of_reindexing T)⁻¹‖) := by
    rw [norm_mul, exists_adjoin_generator_smul_sq, norm_neg]
    have h1 : ‖1 + l‖ ≤ 2 * max 1 ‖l‖ := by
      calc ‖1 + l‖ ≤ ‖(1 : ℂ)‖ + ‖l‖ := norm_add_le _ _
        _ ≤ 2 * max 1 ‖l‖ := by rw [norm_one]; linarith
    calc ‖1 + l‖ * ‖(definable_exists_of_reindexing T)⁻¹‖ ≤ 2 * max 1 ‖l‖ * ‖(definable_exists_of_reindexing T)⁻¹‖ := mul_le_mul_of_nonneg_right h1 hu0
      _ = _ := by ring
  obtain ⟨-, ⟨h, -⟩, -⟩ := AnalyticWeierstrass_1.legendre_point_approximation_bound l hl level_ne_one T hT h_loc_6446 n _ hlt_103 hK he hw (n - 1) (by omega)
  rw [Nat.sub_add_cancel hn, AnalyticWeierstrass_1.torsion_representation_eq_zero T n h_le_4595, zero_sub, norm_neg,
    AnalyticWeierstrass_1.norm_nat_cast_sq] at h
  have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left hK hnn
  nlinarith

end residue_matrix_condition_6.C
