module

public import P.ResidueFamilyCompatibility_M83297
public import P.CardCoordinateExtension_M32419

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.NumberFieldGalois_7
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {scaled_pair_sum : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → ValuativeRankOneBounds g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.InvariantPairApproximation sc scaled_pair_sum (q α) (S α).concatenate_intervals}
  {p : PadicComplexValuation L} {s : σ → ℝ} {cS : ℕ}

theorem galois_basis_coordinate_bound (ST : GaloisApproximationFamily w sc g scaled_pair_sum S hi q J p s cS) {π : 𝓞 L}
    (h_loc_16457 : NumberField.house (π : L) ≤ sc.T) (hW : w.extension_set_of_finset ^ 10 ≤ sc.T) (α : σ) :
    ∃ B : ℕ, (∀ x : mem_of_coordinate_extension w.D (ST.D α * ST.h ^ 2), basis_coordinate_size (w.is_transcendence_basis_sum_elim scaled_pair_sum) (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) x) ≤ B) ∧
      (Fintype.card w.D : ℝ) * (2 * (B : ℝ) / ST.exponents α + (ST.exponents α : ℝ) / q α) ≤ 4 * (sc.T ^ 40)⁻¹ := by
  set Q : ℝ := ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) with hQ
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  set T : ℝ := sc.T with hT
  set U : ℝ := (ST.exponents α : ℝ) with h_arg_1752
  set qq : ℝ := (q α : ℝ) with hlo_172
  set c : ℝ := w.extension_set_of_finset with hc
  set X : ℝ := c * T * c * d * Q with hX
  have h_le_7788 : 100 ≤ c := w.radial_contraction.hundred
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hdc : d ≤ c := w.radial_contraction.finite_conjugates_of_integral_tuple
  have has_matrix_derivative_at_ratio : 0 ≤ d := Nat.cast_nonneg _
  have h_le_4032 : c ≤ c ^ 10 := le_self_pow₀ hc1 (by norm_num)
  have hlo_110 : c ^ 4 ≤ c ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)
  have h_loc_6340 : c ≤ T := h_le_4032.trans hW
  have pol_110 : 1 ≤ T := hc1.trans h_loc_6340
  have adj_101 : 0 < T := by linarith
  have h_loc_3705 : 1 ≤ Q := by
    rw [hQ]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have h_loc_10578 : 0 ≤ U := Nat.cast_nonneg _
  have h_lt_772 : 0 < qq := by rw [hlo_172]; exact_mod_cast NeZero.pos (q α)
  have h_loc_11711 : 0 < T ^ 40 := pow_pos adj_101 40
  have h_le_8003 : 4 * T ^ 43 * Q ≤ U := by
    have h1 : 4 * T ^ 3 * Q ≤ (T ^ 40)⁻¹ * U :=
      (ST.scaled_degree_le_tau_mul α).trans (mul_le_mul_of_nonneg_right ST.τ''.2.2.2 h_loc_10578)
    have h2 := mul_le_mul_of_nonneg_right h1 h_loc_11711.le
    have h3 : (T ^ 40)⁻¹ * U * T ^ 40 = U := by field_simp
    calc 4 * T ^ 43 * Q = 4 * T ^ 3 * Q * T ^ 40 := by ring
      _ ≤ U := by rw [← h3]; exact h2
  have h_le_6520 : U * T ^ 41 ≤ qq := ST.mul_scale_pow_le α
  have h_loc_24386 : 0 ≤ X := by positivity
  refine ⟨⌈X⌉₊, fun x => ?_, ?_⟩
  ·
    have h_loc_22235 := w.house_basis_sum_le scaled_pair_sum x
    have h_loc_2879 : NumberField.house (((π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) x : 𝓞 L)) : L) ≤ T * (c * d * Q) := by
      have hm : (((π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) x : 𝓞 L)) : L) = (π : L) * ((exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) x : 𝓞 L) : L) := rfl
      rw [hm]
      refine (NumberField.house_mul_le _ _).trans ?_
      exact mul_le_mul h_loc_16457 h_loc_22235 (NumberField.house_nonneg _) adj_101.le
    unfold basis_coordinate_size
    refine Finset.sup_le fun j _ => ?_
    have hj := (w.radial_contraction.house scaled_pair_sum (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) x)).1 j
    have hle : ((((w.is_transcendence_basis_sum_elim scaled_pair_sum).repr (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) x) j).natAbs : ℕ) : ℝ) ≤ X := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      calc (|(((w.is_transcendence_basis_sum_elim scaled_pair_sum).repr (π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) x) j : ℤ) : ℝ)|)
          ≤ c * NumberField.house (((π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) x : 𝓞 L)) : L) := by exact_mod_cast hj
        _ ≤ c * (T * (c * d * Q)) := mul_le_mul_of_nonneg_left h_loc_2879 hc0
        _ = X := by rw [hX]; ring
    exact_mod_cast (hle.trans (Nat.le_ceil X))
  · have hB : ((⌈X⌉₊ : ℕ) : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one h_loc_24386).le
    have h_loc_7893 : 0 < U := by nlinarith [pow_pos adj_101 43]
    have hA : d * (2 * ((⌈X⌉₊ : ℕ) : ℝ)) * T ^ 40 ≤ U := by
      have h_le_8419 : X ≤ c ^ 3 * T * Q := by
        rw [hX]
        have : c * T * c * d * Q = (c * c * d) * (T * Q) := by ring
        rw [this]
        have : c ^ 3 * T * Q = (c * c * c) * (T * Q) := by ring
        rw [this]
        have h_mem_229 : 0 ≤ T * Q := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdc (by positivity)) h_mem_229
      have h_le_7179 : c ^ 4 ≤ T := hlo_110.trans hW
      have e1 : d * (2 * ((⌈X⌉₊ : ℕ) : ℝ)) * T ^ 40 ≤ c * (2 * (X + 1)) * T ^ 40 := by
        have := mul_le_mul hdc (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 2)) (by positivity) hc0
        exact mul_le_mul_of_nonneg_right this h_loc_11711.le
      have e2 : c * (2 * (X + 1)) * T ^ 40 ≤ 2 * c ^ 4 * T ^ 41 * Q + 2 * c * T ^ 40 := by
        have : c * (2 * (X + 1)) * T ^ 40 = 2 * c * X * T ^ 40 + 2 * c * T ^ 40 := by ring
        rw [this]
        have h' : 2 * c * X * T ^ 40 ≤ 2 * c * (c ^ 3 * T * Q) * T ^ 40 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_8419 (by positivity)) h_loc_11711.le
        have : 2 * c * (c ^ 3 * T * Q) * T ^ 40 = 2 * c ^ 4 * T ^ 41 * Q := by ring
        linarith
      have spe_100 : 2 * c ^ 4 * T ^ 41 * Q ≤ 2 * T ^ 43 * Q := by
        have h_le_4550 : T ^ 42 ≤ T ^ 43 := pow_le_pow_right₀ pol_110 (by norm_num)
        have h1 : 2 * c ^ 4 * T ^ 41 * Q ≤ 2 * T * T ^ 41 * Q := by
          have := mul_le_mul_of_nonneg_right h_le_7179 (by positivity : (0:ℝ) ≤ T ^ 41 * Q)
          nlinarith
        have h2 : 2 * T * T ^ 41 * Q = 2 * T ^ 42 * Q := by ring
        nlinarith [mul_le_mul_of_nonneg_right h_le_4550 (by positivity : (0:ℝ) ≤ Q)]
      have finite_prime_condition_of_max_valuation_diff : 2 * c * T ^ 40 ≤ 2 * T ^ 43 * Q := by
        have h_le_6702 : T ^ 41 ≤ T ^ 43 := pow_le_pow_right₀ pol_110 (by norm_num)
        have h1 : 2 * c * T ^ 40 ≤ 2 * T * T ^ 40 := by nlinarith
        have h2 : 2 * T * T ^ 40 = 2 * T ^ 41 := by ring
        have h3 : T ^ 43 ≤ T ^ 43 * Q := le_mul_of_one_le_right (by positivity) h_loc_3705
        linarith
      linarith
    have hC : d * U * T ^ 40 ≤ qq := by
      have h1 : d * U * T ^ 40 ≤ T * U * T ^ 40 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hdc.trans h_loc_6340) h_loc_10578) h_loc_11711.le
      have h2 : T * U * T ^ 40 = U * T ^ 41 := by ring
      linarith
    have hA' : d * (2 * ((⌈X⌉₊ : ℕ) : ℝ) / U) ≤ (T ^ 40)⁻¹ := by
      rw [mul_div_assoc', div_le_iff₀ h_loc_7893, ← div_eq_inv_mul, le_div_iff₀ h_loc_11711]
      exact hA
    have hC' : d * (U / qq) ≤ (T ^ 40)⁻¹ := by
      rw [mul_div_assoc', div_le_iff₀ h_lt_772, ← div_eq_inv_mul, le_div_iff₀ h_loc_11711]
      exact hC
    have hinv : 0 ≤ (T ^ 40)⁻¹ := inv_nonneg.mpr h_loc_11711.le
    rw [mul_add]
    linarith

end com_125.Field.Quantitative_1.NumberFieldGalois_7
