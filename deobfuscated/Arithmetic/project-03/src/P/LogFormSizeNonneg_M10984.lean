module
public import P.MemBinaryPadicWeightFiltrationOfLe_M26281
public import P.WeightSingle_M22441

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem log_form_size_nonneg (F : MvPolynomial (Fin 2) ℤ) : 0 ≤ Real.log (CompatibleTorsionAction F) := by
  rcases F.support.eq_empty_or_nonempty with h | ⟨m, hm⟩
  · simp [CompatibleTorsionAction, h]
  · refine Real.log_nonneg ?_
    have hc : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
      have := mem_support_iff.1 hm
      exact_mod_cast Int.one_le_abs this
    exact hc.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

theorem polynomial_system_estimate_4 : form_specialization_condition := by
  unfold form_specialization_condition
  intro h_loc_24408 h_arg_1033 abv_100 h_loc_4808 h_arg_9786 h_arg_7891 h_loc_667 h_loc_19944 n d k K h e t₀ ν κ hd hκ hA h_loc_10044
  obtain ⟨hn, ht₀, h_loc_6184, hh, h_le_7234, prime_measure_eq_4⟩ := hA
  intro F hF ha
  obtain ⟨D, hD0, h_arg_14484, h_loc_6066⟩ := h_loc_24408 d F (by omega) hF ha
  refine ⟨D, hD0, ?_, ?_⟩
  · refine h_arg_14484.trans (mul_le_mul_of_nonneg_right ?_ (by linarith [log_form_size_nonneg F]))
    exact_mod_cast prime_measure_eq_4
  intro x y hx hy hxy hF0 p hp hkp h_loc_2611 lam s τ homogeneous_pred hs h_le_4907 h_le_4732 hτ1 h_le_6275 hτ2 h_arg_5603
  have h_loc_11718 : ¬ (p : ℤ) ∣ D := fun h' => h_loc_2611 (dvd_mul_of_dvd_right h' _)
  have hpxy : ¬ (p : ℤ) ∣ x * y := fun h' => h_loc_2611 (dvd_mul_of_dvd_left h' _)
  obtain ⟨ha0, hsq⟩ := h_loc_6066 p h_loc_11718
  obtain ⟨α, β, h_finite_128, hprim, hind⟩ := h_arg_1033 p n d F (by omega) hF.1 ha0 hsq
  obtain ⟨Q, h_ne_zero_368, hQ, h_loc_3257⟩ := h_loc_10044 p α β hprim
  have hS : ∑ l : Fin 2, (constant_pair n l - 1) ≤ 2 * (n - 1) := by simp [constant_pair, Fin.sum_univ_two]
  obtain ⟨f, δ, eq_zero_of_rat_mul_integral, hfh, hδ, h_arg_13686⟩ := h_arg_9786 (2 * (n - 1)) e p (by omega) (PrimeLocalAnalysis.padic_matrix_set_transform p) (Fin 2) (constant_pair n) Q e
    (fun _ => hn) hS h_ne_zero_368 hQ le_rfl
  refine ⟨disjoint_average_norm_dist_bounds p _ _ (X 0 * X 1) ^ (2 * h), ?_, h_loc_19944 p n h F x y hn hpxy⟩
  refine padic_polynomial_estimate h_arg_7891 hn eq_zero_of_rat_mul_integral hfh (by omega) h_le_7234 hQ h_arg_13686 (fun I hI => ?_) h_le_4732 h_le_6275
  refine padic_atlas_estimate h_loc_667 abv_100 h_loc_4808 hn (by omega) hF.1 h_finite_128 hprim hind hQ h_loc_3257 h_loc_6184 (by omega) hκ homogeneous_pred hs
    h_le_4907 h_le_4732 hτ1 h_le_6275 hτ2 h_arg_5603 I ?_
  have h4 : ((t₀ + 2 * (2 * (n - 1)) : ℕ) : ℝ) ≤ ν := by exact_mod_cast (by omega : t₀ + 2 * (2 * (n - 1)) ≤ ν)
  push_cast at h4 hI ⊢
  linarith

end w_arith.Roth_1
