module
public import P.GaloisApproximationFamily_M32276
public import P.BoundOfGaloisAction_M48304

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {scaled_pair_sum : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → ValuativeRankOneBounds g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.InvariantPairApproximation sc scaled_pair_sum (q α) (S α).concatenate_intervals}
  {p : PadicComplexValuation L} {s : σ → ℝ} {cS : ℕ}

theorem ultrascale_inverse_power_bounds (ST : GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS)
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) {π : 𝓞 L} (h_loc_16457 : NumberField.house (π : L) ≤ sc.T) (hW : w.extension_set_of_finset ^ 10 ≤ sc.T) :
    4 * (sc.T ^ 40)⁻¹ ≤ 1 / 4 ∧ (Fintype.card w.D : ℝ) / ST.h ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      2 * (Fintype.card w.D : ℝ) / ST.h ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      (∀ α, Real.log (Fintype.card (mem_of_coordinate_extension w.D (ST.h * ST.D α))) ≤ ST.ultrascale.T) ∧
      ∀ α (x : mem_of_coordinate_extension w.D (ST.h * ST.D α)),
        (Fintype.card w.D : ℝ) * basis_coordinate_size (w.is_transcendence_basis_sum_elim scaled_pair_sum) (-(π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) x)) ≤ 4 * (sc.T ^ 40)⁻¹ * q α := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : 1 ≤ sc.T := by linarith
  have h_loc_11711 : 0 < sc.T ^ 40 := pow_pos adj_101 40
  have h_loc_2861 : 0 ≤ (sc.T ^ 40)⁻¹ := inv_nonneg.mpr h_loc_11711.le
  have h_loc_6554 : (sc.T ^ 40)⁻¹ * sc.T ^ 41 = sc.T := by
    rw [show sc.T ^ 41 = sc.T ^ 40 * sc.T by ring, ← mul_assoc, inv_mul_cancel₀ h_loc_11711.ne', one_mul]
  have hh : sc.T ^ 41 ≤ (ST.h : ℝ) := ST.scale_pow_le_2
  have log_height_linear_family : (0 : ℝ) < ST.h := lt_of_lt_of_le (pow_pos adj_101 41) hh
  have hb : ResidueRepresentativeBound (w.is_transcendence_basis_sum_elim scaled_pair_sum) w.extension_set_of_finset := w.radial_contraction.bound_of_galois_action scaled_pair_sum
  have hc1 : 1 ≤ w.extension_set_of_finset := hb.one_le
  have hc0 : 0 ≤ w.extension_set_of_finset := by linarith
  have hdc : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := hb.card_le
  have hlo_110 : w.extension_set_of_finset ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ hc1 (by norm_num)) hW
  have h_loc_6340 : w.extension_set_of_finset ≤ sc.T := le_trans (le_self_pow₀ hc1 (by norm_num)) hlo_110
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans hdc h_loc_6340
  have h_diff_78 : (Fintype.card w.D : ℝ) / ST.h ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ log_height_linear_family]
    calc (Fintype.card w.D : ℝ) ≤ sc.T := hd
      _ = (sc.T ^ 40)⁻¹ * sc.T ^ 41 := h_loc_6554.symm
      _ ≤ (sc.T ^ 40)⁻¹ * ST.h := mul_le_mul_of_nonneg_left hh h_loc_2861
  have h3 : (1 : ℝ) ≤ sc.T ^ 3 := one_le_pow₀ pol_110
  have h_loc_10309 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ pol_110
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h_lt_382 : (16 : ℝ) ≤ sc.T ^ 40 :=
      calc (16 : ℝ) ≤ sc.T := by linarith
        _ ≤ sc.T ^ 40 := le_self_pow₀ pol_110 (by norm_num)
    have : (sc.T ^ 40)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_lt_382
    linarith
  · linarith
  · rw [mul_div_assoc]; linarith
  · intro α
    have hcard : Fintype.card (mem_of_coordinate_extension w.D (ST.h * ST.D α)) = (ST.h * ST.D α) ^ Fintype.card w.D := by
      simp [mem_of_coordinate_extension, ZMod.card]
    rw [hcard, Nat.cast_pow, Real.log_pow, ST.doubled_scale_spec.2.2.2.2]
    have hpos : (0 : ℝ) < ((ST.h * ST.D α : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ST.h * ST.D α))
    have hle : ((ST.h * ST.D α : ℕ) : ℝ) ≤ (q α : ℝ) := by
      have hX : (0 : ℝ) ≤ (ST.h : ℝ) * ST.D α := by positivity
      calc ((ST.h * ST.D α : ℕ) : ℝ) = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by push_cast; ring
        _ ≤ sc.T ^ 3 * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h3 hX) h_loc_10309 zero_le_one (by positivity)
        _ = sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by ring
        _ ≤ q α := ST.scale_mul_degree_le α
    have exh_100 : Real.log ((ST.h * ST.D α : ℕ) : ℝ) ≤ Real.log (q α) := Real.log_le_log hpos hle
    have hmul : (Fintype.card w.D : ℝ) * Real.log ((ST.h * ST.D α : ℕ) : ℝ) ≤
        (Fintype.card w.D : ℝ) * Real.log (q α) := mul_le_mul_of_nonneg_left exh_100 (Nat.cast_nonneg _)
    linarith [hq α]
  · intro α x
    have hneg : basis_coordinate_size (w.is_transcendence_basis_sum_elim scaled_pair_sum) (-(π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) x)) = basis_coordinate_size (w.is_transcendence_basis_sum_elim scaled_pair_sum) (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) x) := by
      simp only [basis_coordinate_size, map_neg, Finsupp.neg_apply, Int.natAbs_neg]
    rw [hneg]
    have hm := hb.basis_coordinate_size_mul_le π (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) x)
    have hiv : (basis_coordinate_size (w.is_transcendence_basis_sum_elim scaled_pair_sum) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) x) : ℝ) ≤ (ST.h : ℝ) * ST.D α := by
      have := (residual_coordinate_size_lt (w.is_transcendence_basis_sum_elim scaled_pair_sum) x).le
      exact_mod_cast this
    have hX : (0 : ℝ) ≤ (ST.h : ℝ) * ST.D α := by positivity
    have hc3 : 0 ≤ w.extension_set_of_finset ^ 3 := pow_nonneg hc0 3
    have h_le_4906 : 0 ≤ w.extension_set_of_finset ^ 3 * sc.T := mul_nonneg hc3 adj_101.le
    have hA : w.extension_set_of_finset ^ 3 * NumberField.house (π : L) * (basis_coordinate_size (w.is_transcendence_basis_sum_elim scaled_pair_sum) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) x) : ℝ) ≤
        w.extension_set_of_finset ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_loc_16457 hc3) hiv (Nat.cast_nonneg _) h_le_4906
    have combined_bound_eq : sc.T ≤ sc.T ^ 3 := le_self_pow₀ pol_110 (by norm_num)
    have h2 : sc.T * sc.T ≤ 4 * sc.T ^ 3 * sc.T := by nlinarith
    calc (Fintype.card w.D : ℝ) * (basis_coordinate_size (w.is_transcendence_basis_sum_elim scaled_pair_sum) (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) x) : ℝ)
        ≤ (Fintype.card w.D : ℝ) * (w.extension_set_of_finset ^ 3 * NumberField.house (π : L) *
            (basis_coordinate_size (w.is_transcendence_basis_sum_elim scaled_pair_sum) (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) x) : ℝ)) :=
          mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
      _ ≤ (Fintype.card w.D : ℝ) * (w.extension_set_of_finset ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α)) :=
          mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
      _ ≤ w.extension_set_of_finset * (w.extension_set_of_finset ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α)) :=
          mul_le_mul_of_nonneg_right hdc (mul_nonneg h_le_4906 hX)
      _ = w.extension_set_of_finset ^ 4 * sc.T * ((ST.h : ℝ) * ST.D α) := by ring
      _ ≤ sc.T * sc.T * ((ST.h : ℝ) * ST.D α) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlo_110 adj_101.le) hX
      _ ≤ 4 * sc.T ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α) := mul_le_mul_of_nonneg_right h2 hX
      _ = 4 * (sc.T ^ 40)⁻¹ * (sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41) := by
          rw [show 4 * (sc.T ^ 40)⁻¹ * (sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41) =
            4 * sc.T ^ 3 * ((ST.h : ℝ) * ST.D α) * ((sc.T ^ 40)⁻¹ * sc.T ^ 41) by ring, h_loc_6554]
          ring
      _ ≤ 4 * (sc.T ^ 40)⁻¹ * q α := mul_le_mul_of_nonneg_left (ST.scale_mul_degree_le α) (by positivity)

end com_125.Field.Quantitative_1
