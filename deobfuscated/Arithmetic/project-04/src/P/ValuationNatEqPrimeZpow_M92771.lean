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

variable {characteristic_locus : Type} [Field characteristic_locus] [DecidableEq characteristic_locus]
variable {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]

theorem valuation_nat_eq_prime_zpow (v : Valuation characteristic_locus Γ₀) (n : ℕ) : v (n : characteristic_locus) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ]; exact v.map_add_le ih (le_of_eq v.map_one)

theorem uniformizer_power_comparison (v : Valuation characteristic_locus Γ₀) (e w r : characteristic_locus) (η : Γ₀) (hη : η < 1) (he : v e ≤ η)
    (hw : v w ≤ η) (hr : v r ≤ 1) : v (valuation_bound_of_log_gap e w r - 2 * (1 + r)) ≤ η := by
  have h_loc_18945 : v (e * r) ≤ η := by
    rw [v.map_mul]
    calc v e * v r ≤ η * 1 := mul_le_mul' he hr
      _ = η := mul_one η
  have torsion_points_modular_matrix_property : v (e * r) < 1 := lt_of_le_of_lt h_loc_18945 hη
  have h1 : v (1 - e * r) = 1 := v.map_one_sub_of_lt torsion_points_modular_matrix_property
  have eva_108 : 1 - e * r ≠ 0 := by
    intro h; rw [h, v.map_zero] at h1; exact zero_ne_one h1
  have eq : valuation_bound_of_log_gap e w r - 2 * (1 + r) =
      (2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r) / (1 - e * r) ^ 2 := by
    unfold valuation_bound_of_log_gap; field_simp; ring
  rw [eq, map_div₀, map_pow, h1, one_pow, div_one]
  have h1r : v (1 + r) ≤ 1 := v.map_add_le (le_of_eq v.map_one) hr
  have h2 : v (2 : characteristic_locus) ≤ 1 := by exact_mod_cast valuation_nat_eq_prime_zpow v 2
  have h3 : v (3 : characteristic_locus) ≤ 1 := by exact_mod_cast valuation_nat_eq_prime_zpow v 3
  have h4 : v (4 : characteristic_locus) ≤ 1 := by exact_mod_cast valuation_nat_eq_prime_zpow v 4
  have hq : v (3 * (e * r) - (e * r) ^ 2) ≤ η := by
    apply v.map_sub_le
    · rw [v.map_mul]
      calc v 3 * v (e * r) ≤ 1 * η := mul_le_mul' h3 h_loc_18945
        _ = η := one_mul η
    · rw [map_pow, sq]
      calc v (e * r) * v (e * r) ≤ 1 * η := mul_le_mul' torsion_points_modular_matrix_property.le h_loc_18945
        _ = η := one_mul η
  apply v.map_add_le
  · rw [v.map_mul, v.map_mul]
    calc v 2 * v (1 + r) * v (3 * (e * r) - (e * r) ^ 2) ≤ 1 * 1 * η :=
          mul_le_mul' (mul_le_mul' h2 h1r) hq
      _ = η := by rw [one_mul, one_mul]
  · rw [v.map_mul, v.map_mul]
    calc v 4 * v w * v r ≤ 1 * η * 1 := mul_le_mul' (mul_le_mul' h4 hw) hr
      _ = η := by rw [one_mul, mul_one]

theorem valuation_inverse_square_bound [CharZero characteristic_locus] (v : Valuation characteristic_locus Γ₀) (l : characteristic_locus) (hl : l ≠ 0) (level_ne_one : l ≠ 1)
    (T : (MarkedLabel l).toAffine.Point) (hT : T ≠ 0) (h_loc_6446 : definable_exists_of_reindexing T ≠ 0) (η : Γ₀) (hη : η < 1)
    (he : v (l * (definable_exists_of_reindexing T)⁻¹ ^ 2) ≤ η) (hw : v (exists_adjoin_generator_smul_sq l * (definable_exists_of_reindexing T)⁻¹) ≤ η) (i : ℕ) :
    (v (lie_representation_of_adjoint_generation T i - (i : characteristic_locus) ^ 2) ≤ η ∧ (i • T ≠ 0 → definable_exists_of_reindexing (i • T) ≠ 0)) ∧
      (v (lie_representation_of_adjoint_generation T (i + 1) - ((i + 1 : ℕ) : characteristic_locus) ^ 2) ≤ η ∧
        ((i + 1) • T ≠ 0 → definable_exists_of_reindexing ((i + 1) • T) ≠ 0)) := by
  have h2 : v (2 : characteristic_locus) ≤ 1 := by exact_mod_cast valuation_nat_eq_prime_zpow v 2
  induction i with
  | zero =>
    refine ⟨⟨?_, fun h => absurd (zero_nsmul T) h⟩, ⟨?_, fun _ => by simpa using h_loc_6446⟩⟩
    · rw [ternary_polynomial_expansion]; simp
    · rw [zero_add, point_representation_one T h_loc_6446]; simp
  | succ k ih =>
    obtain ⟨⟨hk, -⟩, ⟨val_151, h_arg_10087⟩⟩ := ih
    refine ⟨⟨val_151, h_arg_10087⟩, ?_⟩
    have hr1 : v (lie_representation_of_adjoint_generation T (k + 1)) ≤ 1 := by
      have : lie_representation_of_adjoint_generation T (k + 1) = (lie_representation_of_adjoint_generation T (k + 1) - ((k + 1 : ℕ) : characteristic_locus) ^ 2) + ((k + 1 : ℕ) : characteristic_locus) ^ 2 := by
        ring
      rw [this]
      exact v.map_add_le (val_151.trans hη.le) (by rw [map_pow]; exact pow_le_one' (valuation_nat_eq_prime_zpow v _) 2)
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
        have hlt : v (l * (definable_exists_of_reindexing T)⁻¹ ^ 2 * lie_representation_of_adjoint_generation T (k + 1)) < 1 := by
          rw [v.map_mul]
          calc _ ≤ η * 1 := mul_le_mul' he hr1
            _ < 1 := by rwa [mul_one]
        rw [h1, v.map_one] at hlt
        exact lt_irrefl _ hlt
    obtain ⟨nz, hrec⟩ := weierstrass_addition_of_ne l hl level_ne_one ((k + 1) • T) T hT h_loc_6446 h_arg_10087 eva_108
    have e2 : (k + 1 + 1) • T = (k + 1) • T + T := succ_nsmul T (k + 1)
    have h_loc_5979 : k • T = (k + 1) • T - T := by rw [succ_nsmul, add_sub_cancel_right]
    have h_loc_1965 : lie_representation_of_adjoint_generation T (k + 1 + 1) + lie_representation_of_adjoint_generation T k =
        valuation_bound_of_log_gap (l * (definable_exists_of_reindexing T)⁻¹ ^ 2) (exists_adjoin_generator_smul_sq l * (definable_exists_of_reindexing T)⁻¹) (lie_representation_of_adjoint_generation T (k + 1)) := by
      unfold lie_representation_of_adjoint_generation; rw [e2, h_loc_5979]; exact hrec
    refine ⟨?_, by rw [e2]; exact nz⟩
    have hE := uniformizer_power_comparison v _ _ _ η hη he hw hr1
    have key : lie_representation_of_adjoint_generation T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : characteristic_locus) ^ 2 =
        (valuation_bound_of_log_gap (l * (definable_exists_of_reindexing T)⁻¹ ^ 2) (exists_adjoin_generator_smul_sq l * (definable_exists_of_reindexing T)⁻¹) (lie_representation_of_adjoint_generation T (k + 1)) - 2 * (1 + lie_representation_of_adjoint_generation T (k + 1))) +
          (2 * (lie_representation_of_adjoint_generation T (k + 1) - ((k + 1 : ℕ) : characteristic_locus) ^ 2) - (lie_representation_of_adjoint_generation T k - (k : characteristic_locus) ^ 2)) := by
      rw [← h_loc_1965]; push_cast; ring
    rw [key]
    apply v.map_add_le hE
    apply v.map_sub_le _ hk
    rw [v.map_mul]
    calc v 2 * _ ≤ 1 * η := mul_le_mul' h2 val_151
      _ = η := one_mul η

end

end residue_matrix_condition_6.C.AnalyticWeierstrass_1

namespace residue_matrix_condition_6.C

open WeierstrassCurve.Affine

theorem valuation_group_criterion : weierstrass_torsion_valuation_bound_1 := by
  intro characteristic_locus _ _ _ Γ₀ _ v l hl level_ne_one T n hn h_le_4595 hT
  by_cases h_loc_6446 : definable_exists_of_reindexing T = 0
  · rw [h_loc_6446, v.map_zero, zero_mul]; exact zero_le'
  have hvx : v (definable_exists_of_reindexing T) ≠ 0 := (Valuation.ne_zero_iff v).mpr h_loc_6446
  have hinv : v (definable_exists_of_reindexing T)⁻¹ = (v (definable_exists_of_reindexing T))⁻¹ := map_inv₀ v _
  have hm1 : (1 : Γ₀) ≤ max 1 (v l) := le_max_left _ _
  by_cases hη : max 1 (v l) * v (definable_exists_of_reindexing T)⁻¹ < 1
  · have hu : v (definable_exists_of_reindexing T)⁻¹ ≤ max 1 (v l) * v (definable_exists_of_reindexing T)⁻¹ := le_mul_of_one_le_left' hm1
    have hu1 : v (definable_exists_of_reindexing T)⁻¹ ≤ 1 := hu.trans hη.le
    have he : v (l * (definable_exists_of_reindexing T)⁻¹ ^ 2) ≤ max 1 (v l) * v (definable_exists_of_reindexing T)⁻¹ := by
      rw [v.map_mul, map_pow, sq, ← mul_assoc]
      calc v l * v (definable_exists_of_reindexing T)⁻¹ * v (definable_exists_of_reindexing T)⁻¹ ≤ max 1 (v l) * v (definable_exists_of_reindexing T)⁻¹ * 1 :=
            mul_le_mul' (mul_le_mul' (le_max_right _ _) le_rfl) hu1
        _ = _ := mul_one _
    have hw : v (exists_adjoin_generator_smul_sq l * (definable_exists_of_reindexing T)⁻¹) ≤ max 1 (v l) * v (definable_exists_of_reindexing T)⁻¹ := by
      rw [v.map_mul]
      apply mul_le_mul' _ le_rfl
      rw [exists_adjoin_generator_smul_sq, v.map_neg]
      exact v.map_add _ _ |>.trans (by rw [v.map_one])
    obtain ⟨⟨h, -⟩, -⟩ := AnalyticWeierstrass_1.valuation_inverse_square_bound v l hl level_ne_one T hT h_loc_6446 _ hη he hw n
    rw [AnalyticWeierstrass_1.torsion_representation_eq_zero T n h_le_4595, zero_sub, v.map_neg, map_pow] at h
    calc v (definable_exists_of_reindexing T) * v (n : characteristic_locus) ^ 2 ≤ v (definable_exists_of_reindexing T) * (max 1 (v l) * v (definable_exists_of_reindexing T)⁻¹) := mul_le_mul' le_rfl h
      _ = max 1 (v l) := by rw [hinv, mul_comm (max 1 (v l)), ← mul_assoc, mul_inv_cancel₀ hvx, one_mul]
  · push Not at hη
    have hx : v (definable_exists_of_reindexing T) ≤ max 1 (v l) := by
      calc v (definable_exists_of_reindexing T) = v (definable_exists_of_reindexing T) * 1 := (mul_one _).symm
        _ ≤ v (definable_exists_of_reindexing T) * (max 1 (v l) * v (definable_exists_of_reindexing T)⁻¹) := mul_le_mul' le_rfl hη
        _ = max 1 (v l) := by rw [hinv, mul_comm (max 1 (v l)), ← mul_assoc, mul_inv_cancel₀ hvx, one_mul]
    calc v (definable_exists_of_reindexing T) * v (n : characteristic_locus) ^ 2 ≤ max 1 (v l) * 1 :=
          mul_le_mul' hx (pow_le_one' (AnalyticWeierstrass_1.valuation_nat_eq_prime_zpow v n) 2)
      _ = max 1 (v l) := mul_one _

end residue_matrix_condition_6.C
