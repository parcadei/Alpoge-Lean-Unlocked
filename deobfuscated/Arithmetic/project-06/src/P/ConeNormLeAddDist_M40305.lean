import P.AdmissibleScale_M54950

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open Ari_102.PrimeLocalAnalysis.polynomial_point_condition (prime_ideal_extension_step)

namespace residue_estimate_transfer

variable {X : Type*} [MetricSpace X] [MetricCone X]

theorem cone_norm_le_add_dist (x y : X) : isi_100 x ≤ isi_100 y + dist x y := by
  unfold isi_100
  linarith [dist_triangle x y 0]

theorem pairing_le_product_norms (x y : X) : matrix_family_bilinear_form x y ≤ isi_100 x * isi_100 y := by
  have h₁ := cone_norm_le_add_dist x y
  have h₂ := cone_norm_le_add_dist y x
  rw [dist_comm] at h₂
  have h₃ : 0 ≤ (dist x y - (isi_100 x - isi_100 y)) * (dist x y + (isi_100 x - isi_100 y)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold matrix_family_bilinear_form
  nlinarith

end residue_estimate_transfer

open residue_estimate_transfer in
theorem transfer_residue_estimate : residue_estimate_transfer := by
  intro hT hH p _ _ V n t η l ν r e r₀ q y a σ hR hν hq he wed_100
  obtain ⟨γ, μ, hγ⟩ := hT hR (by linarith) hq
  have h_lt_269 : (0 : ℝ) < t := by linarith [hR.exi_138]
  have h_loc_12196 : 3 / t ≤ 1 := by rw [div_le_one h_lt_269]; linarith [hR.exi_138]
  have h_le_5074 : 0 ≤ 3 / t := by positivity
  have hμ : ν - 3 / t ≤ μ := by
    have h := cone_norm_le_add_dist (q σ) (γ σ)
    rw [(hq σ).1, (hγ σ).1, dist_comm] at h
    linarith [(hγ σ).2.1]
  have h_lt_965 : 0 < μ := by linarith
  have hS : ∑ v, (μ - dist (a v) (γ (prime_ideal_extension_step _ v))) - residue_scale_1 η l / (ν - 1) ≤
      isi_100 (int_109 p (prime_ideal_extension_step _) a σ) := by
    have h := ((hγ σ).2.2 a fun v => (wed_100 v).2.2.1).trans (pairing_le_product_norms _ _)
    rw [(hγ σ).1, mul_comm (isi_100 _)] at h
    exact le_of_mul_le_mul_left h h_lt_965
  have ind_103 : ∀ v, isi_100 (a v) - μ + dist (a v) (γ (prime_ideal_extension_step _ v)) ≤
      if (v : ℕ) < 2 then 2 * e + 2 * r₀ else e ^ 2 / ν + 2 * r₀ := by
    intro v
    obtain ⟨hy, polynomial_descent_of_dehomogenization, -, ha⟩ := wed_100 v
    obtain ⟨h_lt_128, h_arg_1526, -⟩ := hγ (prime_ideal_extension_step _ v)
    have module_condition_of_extension := (hq (prime_ideal_extension_step _ v)).1
    have h_le_1642 : dist (y v) (γ (prime_ideal_extension_step _ v)) ≤ e - 1 + 3 / t := by
      linarith [dist_triangle (y v) (q (prime_ideal_extension_step _ v)) (γ (prime_ideal_extension_step _ v)), dist_comm (q (prime_ideal_extension_step _ v)) (γ (prime_ideal_extension_step _ v))]
    have hay := cone_norm_le_add_dist (a v) (equivariant_prime_family_bound v • y v)
    have h_loc_15856 := dist_triangle (a v) (equivariant_prime_family_bound v • y v) (γ (prime_ideal_extension_step _ v))
    unfold equivariant_prime_family_bound at hay h_loc_15856 ha
    split_ifs at hay h_loc_15856 ha ⊢ with polynomial_span_condition_holds
    · rw [one_smul] at hay h_loc_15856 ha
      have hr := cone_norm_le_add_dist (y v) (q (prime_ideal_extension_step _ v))
      rw [hy, module_condition_of_extension] at hr
      rw [hy] at hay
      linarith
    · have h_loc_2946 := hH (γ (prime_ideal_extension_step _ v)) (y v) e ν (by linarith) (by linarith) (by rw [h_lt_128]; linarith)
      rw [MetricCone.gauss_valuation_smul, hy] at hay
      rw [hy] at h_loc_2946
      push_cast at hay h_loc_2946
      linarith
  have hsum : ∑ v : Fin (exists_balanced_sum_decomposition t + 2), (isi_100 (a v) - μ + dist (a v) (γ (prime_ideal_extension_step _ v))) ≤
      2 * (2 * e + 2 * r₀) + exists_balanced_sum_decomposition t * (e ^ 2 / ν + 2 * r₀) := by
    refine (Finset.sum_le_sum fun v _ => ind_103 v).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsplit : ∑ v, isi_100 (a v) - ∑ v, (μ - dist (a v) (γ (prime_ideal_extension_step _ v))) =
      ∑ v, (isi_100 (a v) - μ + dist (a v) (γ (prime_ideal_extension_step _ v))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h_le_3117 : prime_weight_parameter t η l ν e (2 * r₀) =
      residue_scale_1 η l / (ν - 1) + (2 * (2 * e + 2 * r₀) + exists_balanced_sum_decomposition t * (e ^ 2 / ν + 2 * r₀)) := by
    unfold prime_weight_parameter
    ring
  rw [h_le_3117]
  linarith

end w_arith.E.PrimeResidueEstimates
