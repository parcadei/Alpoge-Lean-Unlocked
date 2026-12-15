module

public import P.ScaledFiltrationErrorLeOne_M28257

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

theorem integral_size_le_of_bounded {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} (hM : M.paired_integrals_eq_diagonal = 1) {z : M.F} {R : ℕ}
    (h : is_bounded_integral_filtration z R) : isi_100 z ≤ R := by
  have hsq := h.norm_sq_eq_step_sum
  set g : ℝ → ℝ := fun a => Fin_101.eta_100 (z.step a) with hg
  have hanti : ∀ a b : ℝ, a ≤ b → g b ≤ g a := fun a b hab =>
    Fin_101.subspace_measure_strict_mono.monotone (z.anti hab)
  have hS : ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * Fin_101.eta_100 (z.step (R - i)) ≤ 0 := by
    have hrefl := Finset.sum_range_reflect
      (fun i : ℕ => (2 * (R - i : ℝ) - 1) * Fin_101.eta_100 (z.step (R - i))) (2 * R)
    have h2 : 2 * ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * Fin_101.eta_100 (z.step (R - i)) =
        ∑ i ∈ Finset.range (2 * R), ((2 * (R - i : ℝ) - 1) * Fin_101.eta_100 (z.step (R - i)) +
          (2 * (R - ((2 * R - 1 - i : ℕ) : ℝ)) - 1) * Fin_101.eta_100 (z.step (R - ((2 * R - 1 - i : ℕ) : ℝ)))) := by
      rw [Finset.sum_add_distrib, hrefl]; ring
    have h_loc_5629 : ∀ i ∈ Finset.range (2 * R), ((2 * (R - i : ℝ) - 1) * Fin_101.eta_100 (z.step (R - i)) +
          (2 * (R - ((2 * R - 1 - i : ℕ) : ℝ)) - 1) * Fin_101.eta_100 (z.step (R - ((2 * R - 1 - i : ℕ) : ℝ)))) ≤ 0 := by
      intro i hi
      have hi' : i < 2 * R := Finset.mem_range.1 hi
      have hc : (((2 * R - 1 - i : ℕ)) : ℝ) = 2 * R - 1 - i := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc]
      have key : ∀ a b : ℝ, (a - b) * (g a - g b) ≤ 0 := by
        intro a b
        rcases le_total a b with hab | hab
        · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hanti a b hab])
        · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hanti b a hab])
      have := key (R - i) (R - (2 * R - 1 - i))
      simp only [hg] at this
      nlinarith [this]
    linarith [Finset.sum_nonpos h_loc_5629]
  rw [hM, mul_one] at hsq
  have h0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  nlinarith [matrix_norm_nonneg z, sq_nonneg (isi_100 z - R), sq_nonneg (isi_100 z + R)]

theorem norm_le_of_bounded_filtration {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} (hM : M.paired_integrals_eq_diagonal = 1) {z : M.F} {R : ℕ}
    (h : is_bounded_integral_filtration z R) : isi_100 z.exists_maximal_ideal_of_valuation ≤ R :=
  (Mri_100.size_le_of_bounded_filtration (by rw [Fin_101.weight_integral_eq_double_sum]; exact hM) z).trans (integral_size_le_of_bounded hM h)

end com_125.Field
