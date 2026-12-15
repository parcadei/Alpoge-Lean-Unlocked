module
public import P.MulMono_M45959
public import P.MulMono_M69462
public import P.LogFormSizeNonneg_M10984

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem multivariate_polynomial_reduction_1 : polynomial_degree_condition_13 := by
  unfold polynomial_degree_condition_13
  intro h_loc_24408 h_arg_1033 abv_100 h_loc_4808 h_arg_9786 h_arg_7891 _ h_loc_667 hY hE h_loc_19944 n d k r K h e t₀ ν hd ht₀ _ hA h_loc_23653 h_loc_10044
  obtain ⟨hn, hν, h_loc_6184, hh, h_le_7234, prime_measure_eq_4⟩ := hA
  intro F hF ha
  obtain ⟨D, hD0, h_arg_14484, h_loc_6066⟩ := h_loc_24408 d F (by omega) hF ha
  refine ⟨D, hD0, ?_, ?_⟩
  · refine h_arg_14484.trans (mul_le_mul_of_nonneg_right ?_ (by linarith [log_form_size_nonneg F]))
    exact_mod_cast prime_measure_eq_4
  intro x y hx hy hxy hF0 p hp hkp h_loc_2611 lam s M τ homogeneous_pred hs hM h_loc_14898 hτ h_le_4907 hτ1 hτ2
  have h_loc_11718 : ¬ (p : ℤ) ∣ D := fun h' => h_loc_2611 (dvd_mul_of_dvd_right h' _)
  have hpxy : ¬ (p : ℤ) ∣ x * y := fun h' => h_loc_2611 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h' _) _)
  obtain ⟨ha0, hsq⟩ := h_loc_6066 p h_loc_11718
  obtain ⟨α, β, h_finite_128, hprim, hind⟩ := h_arg_1033 p n d F (by omega) hF.1 ha0 hsq
  obtain ⟨Q, h_ne_zero_368, hQ, h_loc_3257⟩ := h_loc_10044 p α β hprim
  have hS : ∑ l : Fin 2, (constant_pair n l - 1) ≤ 2 * (n - 1) := by simp [constant_pair, Fin.sum_univ_two]
  obtain ⟨f, δ, eq_zero_of_rat_mul_integral, hfh, hδ, h_arg_13686⟩ := h_arg_9786 (2 * (n - 1)) e p (by omega) (PrimeLocalAnalysis.padic_matrix_set_transform p) (Fin 2) (constant_pair n) Q e
    (fun _ => hn) hS h_ne_zero_368 hQ le_rfl
  refine ⟨disjoint_average_norm_dist_bounds p _ _ (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * h), ?_, h_loc_19944 p n r h F x y hn hpxy⟩
  refine level_polynomial_estimate h_arg_7891 hn eq_zero_of_rat_mul_integral hfh (by omega) h_le_7234 hQ h_arg_13686 (fun I hI => ?_) h_le_4907 hτ1
  refine witt_vector_polynomial_lift h_loc_667 hY hE abv_100 h_loc_4808 hn (by omega) hF.1 h_finite_128 hprim hind hQ h_loc_3257 h_loc_6184 (by omega) h_loc_23653
    ht₀ homogeneous_pred hs hM h_loc_14898 hτ h_le_4907 hτ1 hτ2 I ?_
  have h4 : ((t₀ + 2 * (2 * (n - 1)) : ℕ) : ℝ) ≤ ν := by exact_mod_cast (by omega : t₀ + 2 * (2 * (n - 1)) ≤ ν)
  push_cast at h4 hI ⊢
  linarith

end w_arith.Roth_1
