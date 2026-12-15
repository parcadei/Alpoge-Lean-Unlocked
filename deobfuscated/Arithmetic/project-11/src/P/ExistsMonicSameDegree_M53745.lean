import P.ExistsSubsetShiftOfNormLe_M35372

noncomputable section

namespace ExplicitBounds_1.Curves_1

open NumberField Polynomial Module Ari_102 w_arith w_arith.D Ari_102.Pri_101.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section
variable {F : Type} [Field F] [NumberField F]

def integer_height_bound (a N d : ℕ) : ℕ := d + N * (a * (N - 1))

def integral_ring_bound (a N d : ℕ) : ℕ := (a * N + 2) * (integer_height_bound a N d + d + 2)

def derived_degree_bound (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cr a N d * (1 + N + integral_ring_bound a N d) + 1 + integer_height_bound a N d + integral_ring_bound a N d

private theorem integral_ring_linear_bound {a N d n c j : ℕ} (hn : n ≤ a * N) (hc : 1 + n + c ≤ a * N + 2)
    (hj : j ≤ integer_height_bound a N d) {X : ℝ} (hX : 1 ≤ X) :
    (n : ℝ) + (1 + n + c) * (d * X) + n * j ≤ integral_ring_bound a N d * X := by
  have key : n + (1 + n + c) * d + n * integer_height_bound a N d ≤ integral_ring_bound a N d := by
    have h1 := Nat.mul_le_mul_right d hc
    have h2 := Nat.mul_le_mul_right (integer_height_bound a N d) hn
    unfold integral_ring_bound
    nlinarith
  have commutator_of_weight_vector : (n : ℝ) + (1 + n + c) * d + n * integer_height_bound a N d ≤ integral_ring_bound a N d := by
    exact_mod_cast key
  have hj' : (j : ℝ) ≤ integer_height_bound a N d := by exact_mod_cast hj
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : (n : ℝ) ≤ n * X := le_mul_of_one_le_right form_nonneg_of_mem hX
  have e2 : (n : ℝ) * j ≤ n * integer_height_bound a N d * X :=
    (mul_le_mul_of_nonneg_left hj' form_nonneg_of_mem).trans (le_mul_of_one_le_right (by positivity) hX)
  calc (n : ℝ) + (1 + n + c) * (d * X) + n * j
      ≤ (n + (1 + n + c) * d + n * integer_height_bound a N d) * X := by nlinarith
    _ ≤ integral_ring_bound a N d * X := mul_le_mul_of_nonneg_right commutator_of_weight_vector (by linarith)

private theorem log_house_coeff_bound {a N : ℕ}
    {rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : WeightedHomogeneousMonic a N rational_matrix_algebra_extension_condition) {L : ℝ} (hL : 0 ≤ L)
    (h_loc_23519 : ∀ i e, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff e : 𝓞 F) : F))) ≤ L) (i e) :
    Real.log (max 1 (house ((((derivative rational_matrix_algebra_extension_condition).coeff i).coeff e : 𝓞 F) : F))) ≤ N + L := by
  rw [coeff_derivative_cast, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · refine log_max_house_le (by positivity) ?_
    have e1 : ((((i : 𝓞 F) + 1) * (rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff e : 𝓞 F) : F) =
        ((i + 1 : ℕ) : F) * (((rational_matrix_algebra_extension_condition.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
      push_cast
      ring
    rw [e1, Real.exp_add]
    refine (house_mul_le _ _).trans (mul_le_mul ?_ (le_exp_of_log_max_le (h_loc_23519 (i + 1) e))
      (house_nonneg _) (Real.exp_pos _).le)
    rw [house_nat_cast_1]
    calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
      _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.natDegree_eq]; omega)]
    refine (log_max_house_eq_zero ?_).trans_le (by positivity)
    simp [house_zero]

private theorem exists_common_height_denominator (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F) :
    ∃ m : ℕ, 1 ≤ m ∧
      Real.log m ≤ finrank ℚ F * (bivariate_coefficient_height G + hP_1 lam + AbcStatement_1.ht α + AbcStatement_1.ht β) ∧
      (∀ i e, (m : F) * (G.coeff i).coeff e ∈ (algebraMap (𝓞 F) F).range) ∧
      (∀ e, (m : F) * lam.coeff e ∈ (algebraMap (𝓞 F) F).range) ∧
      (m : F) * α ∈ (algebraMap (𝓞 F) F).range ∧ (m : F) * β ∈ (algebraMap (𝓞 F) F).range := by
  classical
  obtain ⟨m₁, hm₁, hy₁, hl₁⟩ := exists_common_denominator_height_le
    (G.support.sigma fun i => (G.coeff i).support) fun p => (G.coeff p.1).coeff p.2
  obtain ⟨m₂, hm₂, hy₂, hl₂⟩ := exists_common_denominator_height_le lam.support lam.coeff
  obtain ⟨m₃, h_loc_22255, h_ne_zero_942, h_arg_239⟩ := exists_common_denominator_height_le Finset.univ ![α, β]
  set R := (algebraMap (𝓞 F) F).range
  have hR (k n : ℕ) (x : F) (h : ∃ y : 𝓞 F, (y : F) = n * x) : ((k * n : ℕ) : F) * x ∈ R := by
    rw [Nat.cast_mul, mul_assoc]
    exact R.mul_mem (natCast_mem R k) (RingHom.mem_range.2 h)
  refine ⟨m₂ * m₃ * m₁, Nat.mul_pos (Nat.mul_pos hm₂ h_loc_22255) hm₁, ?_, fun i e => ?_, fun e => ?_,
    ?_, ?_⟩
  · have e₁ : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support),
        (finrank ℚ F : ℝ) * AbcStatement_1.ht ((G.coeff p.1).coeff p.2) = finrank ℚ F * bivariate_coefficient_height G := by
      rw [Finset.sum_sigma, bivariate_coefficient_height, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hP_1, Finset.mul_sum]
    have e₂ : ∑ e ∈ lam.support, (finrank ℚ F : ℝ) * AbcStatement_1.ht (lam.coeff e) =
        finrank ℚ F * hP_1 lam := by
      rw [hP_1, Finset.mul_sum]
    have e₃ : ∑ i : Fin 2, (finrank ℚ F : ℝ) * AbcStatement_1.ht (![α, β] i) =
        finrank ℚ F * (AbcStatement_1.ht α + AbcStatement_1.ht β) := by
      simp [Fin.sum_univ_two, mul_add]
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    linarith only [e₁ ▸ hl₁, e₂ ▸ hl₂, e₃ ▸ h_arg_239]
  · by_cases he : (G.coeff i).coeff e = 0
    · rw [he, mul_zero]
      exact R.zero_mem
    refine hR _ _ _ (hy₁ ⟨i, e⟩ (Finset.mem_sigma.2 ⟨Polynomial.mem_support_iff.2 fun h =>
      he (by rw [h]; rfl), MvPolynomial.mem_support_iff.2 he⟩))
  · by_cases he : e ∈ lam.support
    · rw [show m₂ * m₃ * m₁ = m₃ * m₁ * m₂ by ring]
      exact hR _ _ _ (hy₂ e he)
    · rw [MvPolynomial.notMem_support_iff.1 he, mul_zero]
      exact R.zero_mem
  · rw [show m₂ * m₃ * m₁ = m₂ * m₁ * m₃ by ring]
    simpa using hR (m₂ * m₁) m₃ (![α, β] 0) (h_ne_zero_942 0 (Finset.mem_univ _))
  · rw [show m₂ * m₃ * m₁ = m₂ * m₁ * m₃ by ring]
    simpa using hR (m₂ * m₁) m₃ (![α, β] 1) (h_ne_zero_942 1 (Finset.mem_univ _))

end

theorem exists_monic_same_degree :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (OrthogonalTripotentDecomposition F)[X]) (α β : F) (lam : OrthogonalTripotentDecomposition F), Data_1 a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
      AbcStatement_1.ht t ≤ (derived_degree_bound auxiliary_degree_bound_2) a N d * local_polynomial_height G α β lam ∨
      ∃ (rational_matrix_algebra_extension_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_arg_5326 : MvPolynomial (Fin 2) (𝓞 F))
        (s' t' : F),
        WeightedHomogeneousMonic a N rational_matrix_algebra_extension_condition ∧
        Data_1 a N (map_integral_polynomial rational_matrix_algebra_extension_condition) (α₁ : F) (β₁ : F) (h_arg_5326.map (algebraMap (𝓞 F) F)) ∧
        (∀ i m, Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff m : 𝓞 F) : F))) ≤
          (derived_degree_bound auxiliary_degree_bound_2) a N d * local_polynomial_height G α β lam) ∧
        Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ (derived_degree_bound auxiliary_degree_bound_2) a N d *
          local_polynomial_height G α β lam ∧
        Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ (derived_degree_bound auxiliary_degree_bound_2) a N d *
          local_polynomial_height G α β lam ∧
        (∀ m, Real.log (max 1 (house ((h_arg_5326.coeff m : 𝓞 F) : F))) ≤
          (derived_degree_bound auxiliary_degree_bound_2) a N d * local_polynomial_height G α β lam) ∧
        MvPolynomial.eval ![0, 1] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 ∧
        MvPolynomial.eval ![1, t'] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 ∧
        (map_integral_polynomial rational_matrix_algebra_extension_condition).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧
        AbcStatement_1.ht t ≤ AbcStatement_1.ht t' + (derived_degree_bound auxiliary_degree_bound_2) a N d * local_polynomial_height G α β lam ∧
        AbcStatement_1.ht t' ≤ AbcStatement_1.ht t + (derived_degree_bound auxiliary_degree_bound_2) a N d * local_polynomial_height G α β lam ∧
        ∀ w : InfinitePlace F, w t' ≤ 2 := by
  intro a N d F _ _ hd G α β lam hD s t hst
  set X := local_polynomial_height G α β lam with h_loc_21112
  set J := integer_height_bound a N d with h_loc_2352
  set K0 := integral_ring_bound a N d with h_arg_14166
  set cm := (derived_degree_bound auxiliary_degree_bound_2 a N d : ℝ) with h_arg_10842
  set cr := (auxiliary_degree_bound_2 a N d : ℝ) with h_arg_4885
  have hN := hD.N2
  have ha := hD.a1
  have hsum : bivariate_coefficient_height G + hP_1 lam + AbcStatement_1.ht α + AbcStatement_1.ht β ≤ X := by
    simp only [h_loc_21112, local_polynomial_height]
    linarith [log_abs_number_field_discr_nonneg_1 F]
  have hX1 : 1 ≤ X := by
    simp only [h_loc_21112, local_polynomial_height]
    linarith [bivariate_coefficient_height_nonneg G, polynomial_height_nonneg_3 lam, ht_nonneg_of_number_field α, ht_nonneg_of_number_field β, log_abs_number_field_discr_nonneg_1 F]
  have h_loc_24386 : 0 ≤ X := by linarith
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have commute_adjoin_of_commute_pow : cm = cr * (1 + N + K0) + 1 + J + K0 := by
    simp only [h_arg_10842, h_arg_4885, derived_degree_bound, h_loc_2352, h_arg_14166]
    push_cast
    ring
  have h_loc_9209 : 0 ≤ cr := Nat.cast_nonneg _
  have h_le_5150 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have h_loc_16021 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h_loc_15628 : 0 ≤ cr * (1 + N + K0) := by positivity
  have h_loc_4339 : (K0 : ℝ) * X ≤ cm * X := by
    refine mul_le_mul_of_nonneg_right ?_ h_loc_24386
    linarith
  have h_loc_5767 : (J : ℝ) * X ≤ cm * X := by
    refine mul_le_mul_of_nonneg_right ?_ h_loc_24386
    linarith
  have h_loc_5194 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h_lt_780 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases exc_101 : t = 0
  · left
    rw [exc_101, height_zero]
    exact mul_nonneg (by positivity) h_loc_24386
  have h_loc_15054 := resultant_derivative_homogeneous hD.form
  obtain ⟨j, h_le_535, h_ne_zero_254, h_loc_4901⟩ := exists_subset_shift_of_norm_le t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (exists_residue_specialization G (derivative G)))
    (dehomogenize_ne_zero_of_homogeneous_1 h_loc_15054 (derivative_resultant_ne_zero_of_irreducible hD))
  have h_mem_362 : j ≤ J := h_le_535.trans (by
    rw [hd, h_loc_2352, integer_height_bound]
    exact Nat.add_le_add_left (nat_degree_dehomogenize_le_of_homogeneous h_loc_15054) _)
  have h_loc_20886 : MvPolynomial.eval ![-(j : F), 1] (exists_residue_specialization G (derivative G)) ≠ 0 := by
    rwa [eval_dehomogenize_1] at h_ne_zero_254
  have h_lt_840 : (j : ℝ) ≤ J := by exact_mod_cast h_mem_362
  have h_loc_6383 : (j : ℝ) * Real.log 2 ≤ J * X :=
    mul_le_mul h_lt_840 (h_loc_5194.trans hX1) h_lt_780 h_loc_16021
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := h_loc_4901 (InfinitePlace.mk φ)
    rw [h0, map_zero] at h
    norm_num at h
  have h_loc_6798 : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ exc_101]; ring
    rw [e]
    exact mul_ne_zero exc_101 hu0
  have h_loc_7005 : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    field_simp
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    rw [h_loc_7005, map_inv₀]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) (h_loc_4901 w)
      _ = 2 := by norm_num
  have h_loc_2629 := (NumberFieldIdeals_2.height_square_and_product F (t⁻¹ + (j : F))).2.2.1
  have h_loc_12409 := (NumberFieldIdeals_2.height_square_and_product F t).2.2.1
  have h_loc_11172 : AbcStatement_1.ht (t / (1 + (j : F) * t)) ≤ AbcStatement_1.ht t + j * Real.log 2 := by
    rw [h_loc_7005, h_loc_2629, ← h_loc_12409]
    exact height_add_natural_le t⁻¹ j
  have h_le_6142 : AbcStatement_1.ht t ≤ AbcStatement_1.ht (t / (1 + (j : F) * t)) + j * Real.log 2 := by
    rw [h_loc_7005, h_loc_2629, ← h_loc_12409]
    simpa using height_sub_nat_le_1 (t⁻¹ + (j : F)) j
  obtain ⟨m, hm1, h_le_4430, h_mem_879, h_loc_3376, h_loc_9477, h_loc_20524⟩ := exists_common_height_denominator G α β lam
  set R := (algebraMap (𝓞 F) F).range
  have h_loc_7750 (n : ℕ) : (n : F) ∈ R := natCast_mem R n
  replace h_le_4430 : Real.log m ≤ d * X :=
    hdR ▸ h_le_4430.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have h_loc_18716 (x : F) (hx : AbcStatement_1.ht x ≤ X) : Real.log (max 1 (house x)) ≤ d * X := by
    obtain ⟨-, -, -, -, h⟩ := log_house_le_finrank_mul_height x
    rw [hdR] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx has_matrix_derivative_at_ratio)
  have hco_100 (i e) : Real.log (max 1 (house ((G.coeff i).coeff e))) ≤ d * X := by
    refine h_loc_18716 _ ?_
    by_cases he : (G.coeff i).coeff e = 0
    · rw [he, height_zero]
      exact h_loc_24386
    have hi : i ∈ G.support := Polynomial.mem_support_iff.2 fun h => he (by rw [h]; rfl)
    calc AbcStatement_1.ht ((G.coeff i).coeff e) ≤ hP_1 (G.coeff i) :=
          Finset.single_le_sum (f := fun e => AbcStatement_1.ht ((G.coeff i).coeff e))
            (fun _ _ => ht_nonneg_of_number_field _) (MvPolynomial.mem_support_iff.2 he)
      _ ≤ bivariate_coefficient_height G := Finset.single_le_sum (f := fun i => hP_1 (G.coeff i)) (fun _ _ => polynomial_height_nonneg_3 _) hi
      _ ≤ X := by linarith [polynomial_height_nonneg_3 lam, ht_nonneg_of_number_field α, ht_nonneg_of_number_field β]
  have h_le_7177 (e) : Real.log (max 1 (house (lam.coeff e))) ≤ d * X := by
    refine h_loc_18716 _ ?_
    by_cases he : e ∈ lam.support
    · calc AbcStatement_1.ht (lam.coeff e) ≤ hP_1 lam :=
            Finset.single_le_sum (f := fun e => AbcStatement_1.ht (lam.coeff e)) (fun _ _ => ht_nonneg_of_number_field _) he
        _ ≤ X := by linarith [bivariate_coefficient_height_nonneg G, ht_nonneg_of_number_field α, ht_nonneg_of_number_field β]
    · rw [MvPolynomial.notMem_support_iff.1 he, height_zero]
      exact h_loc_24386
  have h_cont_131 : Real.log (max 1 (house α)) ≤ d * X :=
    h_loc_18716 α (by linarith [bivariate_coefficient_height_nonneg G, polynomial_height_nonneg_3 lam, ht_nonneg_of_number_field β])
  have h_le_8613 : Real.log (max 1 (house β)) ≤ d * X :=
    h_loc_18716 β (by linarith [bivariate_coefficient_height_nonneg G, polynomial_height_nonneg_3 lam, ht_nonneg_of_number_field α])
  have definable_is_homogeneous : (m : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h_loc_14016 : (m : ℝ) ≤ Real.exp (d * X) := (Real.log_le_iff_le_exp (by positivity)).1 h_le_4430
  have h_loc_24413 : WeightedHomogeneousMonic a N G := ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩
  have continuous_matrix_eq : G.coeff N = 1 := by
    simpa [hD.form.deg] using hD.form.monic.coeff_natDegree
  have h_le_6322 (i) : (G.map (affine_substitution_1 (m : F) (j : F) : OrthogonalTripotentDecomposition F →+* OrthogonalTripotentDecomposition F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | rfl | hi
    · have h := scaled_affine_substitution_integral (G.coeff i) m j 0 fun e he => by
        have hk : 1 ≤ e 0 + e 1 :=
          (support_degree_of_weighted_monic h_loc_24413 he).2 ▸ Nat.mul_pos (by omega) (by omega)
        obtain ⟨y, hy⟩ := RingHom.mem_range.1
          (R.mul_mem (R.pow_mem (h_loc_7750 m) (e 0 + e 1 - 1)) (h_mem_879 i e))
        refine ⟨y, ?_⟩
        rw [show ((y : 𝓞 F) : F) = algebraMap (𝓞 F) F y from rfl, hy,
          show e 0 + e 1 + 0 = (e 0 + e 1 - 1) + 1 by omega, pow_succ]
        ring
      rwa [pow_zero, map_one, one_mul] at h
    · rw [continuous_matrix_eq, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [hD.form.deg]), map_zero]
      exact Subring.zero_mem _
  obtain ⟨rational_matrix_algebra_extension_condition, h_ne_zero_631⟩ :=
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (h_le_6322 i))
  have h_loc_9834 : map_integral_polynomial rational_matrix_algebra_extension_condition = G.map (affine_substitution_1 (m : F) (j : F) : OrthogonalTripotentDecomposition F →+* OrthogonalTripotentDecomposition F) := h_ne_zero_631
  obtain ⟨h_arg_5326, h_le_621⟩ := RingHom.mem_range.1 (scaled_affine_substitution_integral lam m j 2 fun e _ => by
    obtain ⟨y, hy⟩ := RingHom.mem_range.1
      (R.mul_mem (R.pow_mem (h_loc_7750 m) (e 0 + e 1 + 1)) (h_loc_3376 e))
    refine ⟨y, ?_⟩
    rw [show ((y : 𝓞 F) : F) = algebraMap (𝓞 F) F y from rfl, hy, pow_succ _ (e 0 + e 1 + 1)]
    ring)
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem h_loc_9477 (R.mul_mem (h_loc_7750 j) h_loc_20524))
  obtain ⟨β₁, hβ₁⟩ := RingHom.mem_range.1 h_loc_20524
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have h_loc_20028 : ((β₁ : 𝓞 F) : F) = (m : F) * β := hβ₁
  have h_loc_5004 : Data_1 a N (map_integral_polynomial rational_matrix_algebra_extension_condition) (α₁ : F) (β₁ : F) (h_arg_5326.map (algebraMap (𝓞 F) F)) := by
    rw [h_loc_9834, h_le_621, hα₁', h_loc_20028]
    exact tripotent_polynomial_substitution hD definable_is_homogeneous (j : F)
  have hne_107 : WeightedHomogeneousMonic a N rational_matrix_algebra_extension_condition := weighted_monic_of_map RingOfIntegers.coe_injective
    ⟨h_loc_5004.form.monic, h_loc_5004.form.deg, h_loc_5004.form.hom⟩
  have h_loc_21985 : exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition)) =
      affine_substitution_1 (m : F) (j : F) (exists_residue_specialization G (derivative G)) := by
    rw [h_loc_9834]
    exact specialization_affine_substitution hD.form.monic _ _
  have hei_103 :
      MvPolynomial.eval ![0, 1] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) ≠ 0 := by
    rw [h_loc_21985, eval_affine_substitution, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      eval_binary_form_smul h_loc_15054]
    exact mul_ne_zero (pow_ne_zero _ definable_is_homogeneous) h_loc_20886
  set t' := t / (1 + (j : F) * t) with ht'
  have h_loc_2830 : MvPolynomial.eval ![1, t'] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) *
        MvPolynomial.eval ![1, t] (exists_residue_specialization G (derivative G)) := by
    rw [h_loc_21985, eval_affine_substitution, ← eval_binary_form_smul h_loc_15054]
    congr 2
    ext i
    fin_cases i <;> simp [ht'] <;> field_simp; ring
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (map_integral_polynomial rational_matrix_algebra_extension_condition).eval₂ (MvPolynomial.eval ![1, t'])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [h_loc_9834, eval_affine_fractional_substitution hD.form (m : F) (j : F) s t h_loc_6798, hst, mul_zero]
  have h_loc_1919 (i e) : Real.log (max 1 (house (((rational_matrix_algebra_extension_condition.coeff i).coeff e : 𝓞 F) : F))) ≤ K0 * X := by
    have hc : (((rational_matrix_algebra_extension_condition.coeff i).coeff e : 𝓞 F) : F) =
        ((G.map (affine_substitution_1 (m : F) (j : F) : OrthogonalTripotentDecomposition F →+* OrthogonalTripotentDecomposition F)).coeff i).coeff e := by
      rw [← h_loc_9834, Polynomial.coeff_map, MvPolynomial.coeff_map]
    rw [hc, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have h := log_house_affine_coeff_le (hD.form.hom i hi.le) m j 0 hm1 (by positivity)
        (hco_100 i) h_le_4430 e
      rw [pow_zero, map_one, one_mul] at h
      have hn : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact h.trans (integral_ring_linear_bound hn (by omega) h_mem_362 hX1)
    · refine (log_max_house_eq_zero ?_).trans_le (by positivity)
      rcases hi.lt_or_eq with hi | rfl
      · rw [coeff_eq_zero_of_natDegree_lt (by rwa [hD.form.deg]), map_zero]
        exact house_zero.trans_le zero_le_one
      · rw [continuous_matrix_eq, map_one, MvPolynomial.coeff_one]
        split_ifs
        · exact house_one.le
        · exact house_zero.trans_le zero_le_one
  have h_loc_13077 (e) : Real.log (max 1 (house ((h_arg_5326.coeff e : 𝓞 F) : F))) ≤ K0 * X := by
    have hce : ((h_arg_5326.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * affine_substitution_1 (m : F) (j : F) lam).coeff e := by
      rw [← h_le_621, MvPolynomial.coeff_map]
    rw [hce]
    have haN : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
    exact (log_house_affine_coeff_le hD.homogeneous_pred m j 2 hm1 (by positivity) h_le_7177 h_le_4430
      e).trans (integral_ring_linear_bound (by omega) (by omega) h_mem_362 hX1)
  have h_loc_3861 (x : F) (hx : Real.log (max 1 (house x)) ≤ d * X) :
      house ((m : F) * x) ≤ Real.exp (2 * (d * X)) :=
    calc house ((m : F) * x) ≤ house (m : F) * house x := house_mul_le _ _
      _ ≤ Real.exp (d * X) * Real.exp (d * X) := by
          rw [house_nat_cast_1]
          exact mul_le_mul h_loc_14016 (le_exp_of_log_max_le hx) (house_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * (d * X)) := by rw [← Real.exp_add, two_mul]
  have h_loc_11426 := integral_ring_linear_bound (a := a) (N := N) (d := d) (n := 1) (c := 0) (j := j)
    (Nat.mul_pos (by omega) (by omega)) (by omega) h_mem_362 hX1
  push_cast at h_loc_11426
  have h_loc_5756 : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ K0 * X := by
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (j + 2 * (d * X)) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring,
        Real.exp_add]
      calc house ((m : F) * α + (j : F) * ((m : F) * β))
          ≤ house ((m : F) * α) + house (j : F) * house ((m : F) * β) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ (1 + j) * Real.exp (2 * (d * X)) := by
            rw [house_nat_cast_1, add_mul, one_mul]
            gcongr
            exacts [h_loc_3861 α h_cont_131, h_loc_3861 β h_le_8613]
        _ ≤ Real.exp j * Real.exp (2 * (d * X)) := by
            gcongr
            linarith [Real.add_one_le_exp (j : ℝ)]
    refine (log_max_house_le (by positivity) h).trans ?_
    linarith only [h_loc_11426]
  have h_loc_12144 : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ K0 * X := by
    rw [h_loc_20028]
    refine (log_max_house_le (by positivity) (h_loc_3861 β h_le_8613)).trans ?_
    linarith only [h_loc_11426, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  by_cases hz : MvPolynomial.eval ![1, t] (exists_residue_specialization G (derivative G)) = 0
  · left
    have hz' :
        MvPolynomial.eval ![1, t'] (exists_residue_specialization (map_integral_polynomial rational_matrix_algebra_extension_condition) (derivative (map_integral_polynomial rational_matrix_algebra_extension_condition))) = 0 := by
      rw [h_loc_2830, hz, mul_zero]
    have h_loc_22437 : (0 : ℝ) ≤ K0 * X := by positivity
    have scaled_root_bound := log_house_bound_of_integral_extension hd hne_107 (L := N + K0 * X) (by positivity)
      (fun i e => (h_loc_1919 i e).trans (by linarith only [lie_103])) (log_house_coeff_bound hne_107
        h_loc_22437 h_loc_1919) hei_103 hz' hw'
    have h_le_4060 : cr ≤ cr * X := le_mul_of_one_le_right h_loc_9209 hX1
    have e1 : cr * (1 + (N + K0 * X)) = cr + cr * N + cr * K0 * X := by ring
    have e2 : cm * X = cr * X + cr * N * X + cr * K0 * X + X + J * X + K0 * X := by
      rw [commute_adjoin_of_commute_pow]
      ring
    have h_le_8801 : cr * N ≤ cr * N * X := le_mul_of_one_le_right (by positivity) hX1
    linarith only [h_le_6142, scaled_root_bound, h_loc_6383, h_le_4060, h_loc_5194, hX1, e1, e2, h_loc_22437, h_le_8801]
  · right
    refine ⟨rational_matrix_algebra_extension_condition, α₁, β₁, h_arg_5326, ((m : F) / (1 + (j : F) * t)) ^ a * s, t', hne_107, h_loc_5004,
      fun i e => (h_loc_1919 i e).trans h_loc_4339, h_loc_5756.trans h_loc_4339, h_loc_12144.trans h_loc_4339,
      fun e => (h_loc_13077 e).trans h_loc_4339, hei_103, ?_, exists_ad_nilpotent_eigenvector_of_row_pairings, by linarith only [h_le_6142, h_loc_6383, h_loc_5767],
      by linarith only [h_loc_11172, h_loc_6383, h_loc_5767], hw'⟩
    rw [h_loc_2830]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero definable_is_homogeneous h_loc_6798)) hz

end ExplicitBounds_1.Curves_1
