import P.CoeffFinSuccEqZeroOfDegreeLt_M30137

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open w_arith w_arith.Roth_1
namespace ridout_form_condition
open Polynomial

theorem fin_succ_equiv_map_1 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.finSuccEquiv S 1 (MvPolynomial.map φ f) =
      (MvPolynomial.finSuccEquiv R 1 f).map (MvPolynomial.map φ) := by
  ext i d
  simp only [MvPolynomial.finSuccEquiv_coeff_coeff, Polynomial.coeff_map, MvPolynomial.coeff_map]

theorem squarefree_equiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) {x : A}
    (hx : Squarefree x) : Squarefree (e x) := by
  intro y hy
  have h1 : e.symm y * e.symm y ∣ x := by
    have := map_dvd e.symm hy
    simpa only [map_mul, RingEquiv.symm_apply_apply] using this
  have h2 := (hx _ h1).map e
  simpa using h2

theorem specialized_resultant_ne_zero {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) (ha : exists_partial_specialization_lift F 1 0 ≠ 0) :
    resultant (MvPolynomial.finSuccEquiv ℤ 1 F) (derivative (MvPolynomial.finSuccEquiv ℤ 1 F)) d
        (d - 1) ≠ 0 := by
  have hQ : MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.map (Int.castRingHom ℚ) F) =
      (MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ)) :=
          fin_succ_equiv_map_1 _ F
  have h_loc_13201 : Squarefree
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))) := by
    rw [← hQ]; exact squarefree_equiv (MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv hsq
  have hlead :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff d =
      MvPolynomial.C ((exists_partial_specialization_lift F 1 0 : ℤ) : ℚ) := by
    rw [coeff_map, fin_succ_top_coeff hF, specialization_one_zero_eq_coeff hF, MvPolynomial.map_C]
    rfl
  have exists_weighted_homogeneous_monic_relation :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ))).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk
        => by rw [coeff_map, coeff_fin_succ_eq_zero_of_degree_lt hF hk, map_zero]
  have hlo_154 : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff
      d ≠ 0 := by
    rw [hlead, Ne, map_eq_zero_iff _ (MvPolynomial.C_injective _ _)]
    exact_mod_cast ha
  have h_loc_1230 :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ))).natDegree = d :=
    le_antisymm exists_weighted_homogeneous_monic_relation (le_natDegree_of_ne_zero hlo_154)
  have h_loc_1879 : (derivative ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ)))).natDegree = d - 1 := by
    rw [nat_degree_derivative, h_loc_1230]
  intro h0
  apply resultant_ne_zero_of_coprime_2 (fun h => hlo_154 (by rw [h, coeff_zero]))
    (no_common_prime_derivative _ h_loc_13201)
  have := congrArg (MvPolynomial.map (Int.castRingHom ℚ)) h0
  rw [map_zero, ← resultant_map_map, ← derivative_map, ← h_loc_1879, ← h_loc_1230] at this
  exact this

theorem padic_int_cast_ne_zero (p : ℕ) [Fact p.Prime] {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    Int.castRingHom (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) c ≠ 0 := by
  have : CharP (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)).injective p
  rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) p]
  exact hc

theorem degree_of_leading_coeff {K : Type*} [Field K] (ψ : ℤ →+* K) {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (exists_weighted_homogeneous_monic_relation : ∀ k, d < k → P.coeff k = 0) (hlead : P.coeff d = MvPolynomial.C (exists_partial_specialization_lift F 1 0))
    (ha : ψ (exists_partial_specialization_lift F 1 0) ≠ 0) (hr : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) ≠ 0) :
    Squarefree (MvPolynomial.map ψ F) := by
  have h_le_784 : MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map ψ F) = P.map (MvPolynomial.map ψ) := by
    rw [fin_succ_equiv_map_1, hP]
  have hres : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) =
      resultant (P.map (MvPolynomial.map ψ)) (derivative (P.map (MvPolynomial.map ψ))) d
          (d - 1) := by
    rw [derivative_map, resultant_map_map]
  have h_loc_7783 : (P.map (MvPolynomial.map ψ)).coeff d = MvPolynomial.C (ψ (exists_partial_specialization_lift F 1 0)) := by
    rw [coeff_map, hlead, MvPolynomial.map_C]
  have h_le_3407 : (P.map (MvPolynomial.map ψ)).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [coeff_map, exists_weighted_homogeneous_monic_relation k hk, map_zero]
  generalize P.map (MvPolynomial.map ψ) = Q at h_le_784 hres h_loc_7783 h_le_3407
  have h_le_3299 : (derivative Q).natDegree ≤ d - 1 :=
    (natDegree_derivative_le Q).trans (Nat.sub_le_sub_right h_le_3407 1)
  obtain ⟨A, B, -, -, hAB⟩ := exists_mul_add_mul_eq_C_resultant Q (derivative Q) h_le_3407 h_le_3299
    (Or.inl (by omega))
  have hr' : resultant Q (derivative Q) d (d - 1) ≠ 0 := hres ▸ hr
  intro x hx
  have h_loc_24253 : MvPolynomial.finSuccEquiv K 1 x * MvPolynomial.finSuccEquiv K 1 x ∣ Q := by
    have hx' := map_dvd (MvPolynomial.finSuccEquiv K 1) hx
    rw [map_mul] at hx'
    rw [← h_le_784]
    exact hx'
  obtain ⟨h, hh⟩ := h_loc_24253
  have h1 : MvPolynomial.finSuccEquiv K 1 x ∣ Q :=
      ⟨MvPolynomial.finSuccEquiv K 1 x * h, by rw [hh]; ring⟩
  have h2 : MvPolynomial.finSuccEquiv K 1 x ∣ derivative Q :=
    ⟨2 * derivative (MvPolynomial.finSuccEquiv K 1 x) * h + MvPolynomial.finSuccEquiv K 1 x
        * derivative h,
      by rw [hh, derivative_mul, derivative_mul]; ring⟩
  have h3 : MvPolynomial.finSuccEquiv K 1 x ∣ Polynomial.C
      (resultant Q (derivative Q) d (d - 1)) := by
    rw [← hAB]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  have h4 : (MvPolynomial.finSuccEquiv K 1 x).natDegree = 0 := by
    have := natDegree_le_of_dvd h3 (Polynomial.C_ne_zero.mpr hr')
    rwa [natDegree_C, Nat.le_zero] at this
  have h5 := eq_C_of_natDegree_eq_zero h4
  have abv_100 : (MvPolynomial.finSuccEquiv K 1 x).coeff 0 ∣ MvPolynomial.C (ψ (exists_partial_specialization_lift F 1 0)) := by
    rw [← h_loc_7783]
    have h_loc_21736 : Polynomial.C ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) ∣ Q :=
        by rw [← h5]; exact h1
    exact (Polynomial.C_dvd_iff_dvd_coeff _ _).mp h_loc_21736 d
  have h7 : IsUnit ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) :=
    isUnit_of_dvd_unit abv_100 ((Ne.isUnit ha).map MvPolynomial.C)
  have h_loc_9582 : IsUnit (MvPolynomial.finSuccEquiv K 1 x) := by rw [h5]; exact h7.map Polynomial.C
  have h_loc_102 := h_loc_9582.map (MvPolynomial.finSuccEquiv K 1).symm
  simpa using h_loc_102

theorem resultant_eq_sylvester_det {R : Type*} [CommRing R] (f g : R[X]) (m n : ℕ) :
    resultant f g m n = (sylvester f g m n).det := rfl

theorem exists_resultant_monomial {R : Type*} [CommRing R] {D : ℤ} {P : (MvPolynomial (Fin 1) R)[X]}
    (hP : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D - k)) (m n : ℕ) :
    ∃ m0, MvPolynomial.eval (fun _ => (1 : R)) (resultant P (derivative P) m n) =
        (resultant P (derivative P) m n).coeff m0 ∧
      ∀ m', (resultant P (derivative P) m n).coeff m' ≠ 0 → m' = m0 := by
  have hW := weighted_homogeneous_det (sylvester P (derivative P) m n) (fun _ => (1 : ℤ)) _
    (sylvester_weighted_homogeneity m n hP (derivative_coeff_weighted_homogeneous hP))
  rw [← resultant_eq_sylvester_det] at hW
  exact exists_unique_support_exponent _ _ hW

theorem abs_coeff_le_norm (F : MvPolynomial (Fin 2) ℤ)
    (μ : Fin 2 →₀ ℕ) : |(F.coeff μ : ℝ)| ≤ CompatibleTorsionAction F := by
  by_cases h : μ ∈ F.support
  · exact Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun m _ => abs_nonneg _) h
  · rw [MvPolynomial.mem_support_iff, not_not] at h
    rw [h, Int.cast_zero, abs_zero]
    unfold CompatibleTorsionAction
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_sylvester_entry_le_1 (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B)
    (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) (i j : Fin (m + n)) : |((sylvester f g m n i j : ℤ) : ℝ)| ≤
        B := by
  induction j using Fin.addCases <;>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;> split_ifs <;>
    first | exact hf _ | exact hg _ | simpa using hB

theorem abs_resultant_le_1 (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B)
    (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) :
    |((resultant f g m n : ℤ) : ℝ)| ≤ ((m + n).factorial : ℝ) * B ^ (m + n) := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs)
    (A := (Int.castRingHom ℝ).mapMatrix (sylvester f g m n)) (x := B)
    (fun i j => by simpa using abs_sylvester_entry_le_1 f g m n hB hf hg i j)
  rw [← RingHom.map_det] at h
  simpa [resultant] using h

theorem log_mul_le_of_factorial_bound {d N : ℕ} {A has_scaled_derivative_denominators L : ℝ} (hd : 1 ≤ d) (hN : N ≤ 2 * d) (hA1 : 1 ≤ A) (h_loc_18930 : A ≤ L)
    (integral_finset : 1 ≤ has_scaled_derivative_denominators) (hC : has_scaled_derivative_denominators ≤ (N.factorial : ℝ) * ((d : ℝ) * L) ^ N) :
    Real.log (A * has_scaled_derivative_denominators) ≤ (2 * (d : ℝ)) ^ 3 * (1 + Real.log L) := by
  have coefficient_norm_4 : 1 ≤ L := hA1.trans h_loc_18930
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have log_size_le : (N : ℝ) ≤ 2 * d := by exact_mod_cast hN
  have h_loc_8655 : 0 ≤ Real.log L := Real.log_nonneg coefficient_norm_4
  have h_le_6383 : Real.log d ≤ d := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_le_7442 : 0 ≤ Real.log d := Real.log_nonneg exists_normalized_moment_derivative
  have hfac : Real.log (N.factorial : ℝ) ≤ N * (2 * d) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · simp [h0]
    · have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast hpos
      have h1 : (N.factorial : ℝ) ≤ (N  : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      have h2 : Real.log (N.factorial   : ℝ) ≤ N * Real.log N := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
      have h3 : Real.log N ≤ 2 * d :=   (Real.log_le_sub_one_of_pos h_le_1119).trans (by linarith)
      exact h2.trans (mul_le_mul_of_nonneg_left h3 h_le_1119.le)
  have h_lt_1342 : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have h_lt_325 : (0 : ℝ) < L := by linarith
  have has_matrix_derivative_at_ratio : (0 : ℝ) < d := by linarith
  have h_loc_4856 : Real.log has_scaled_derivative_denominators ≤ Real.log (N.factorial : ℝ) + N * (Real.log d + Real.log L) := by
    have := Real.log_le_log (by linarith) hC
    rw [Real.log_mul h_lt_1342.ne' (by positivity), Real.log_pow, Real.log_mul has_matrix_derivative_at_ratio.ne' h_lt_325.ne'] at this
    exact this
  have h_loc_3500 : Real.log A ≤ Real.log L := Real.log_le_log (by linarith) h_loc_18930
  rw [Real.log_mul (by linarith : (0 : ℝ) < A).ne' (by linarith : (0 : ℝ) < has_scaled_derivative_denominators).ne']
  have e1 : (N : ℝ) * (Real.log d + Real.log L) ≤ 2 * d * (d + Real.log L) :=
    mul_le_mul log_size_le (by linarith) (by positivity) (by positivity)
  have e2 : (N : ℝ) * (2 * d) ≤ 2 * d * (2 * d) := mul_le_mul_of_nonneg_right log_size_le (by positivity)
  have has_deriv_at_linear_mul_difference : (d : ℝ) ≤ d ^ 2 := by nlinarith
  have hlo_173 : (d : ℝ) ^ 2 ≤ d ^ 3 := by nlinarith
  have h_loc_19758 : 2 * (d : ℝ) + 1 ≤ 8 * d ^ 3 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h_loc_19758 h_loc_8655]

theorem bivariate_specialization_bound {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} {P : (MvPolynomial (Fin 1) ℤ)[X]}
    (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d) (hhom : F.IsHomogeneous d)
        (ha : exists_partial_specialization_lift F 1 0 ≠ 0)
    (m0 : Fin 1 →₀ ℕ)
    (exi_115 : MvPolynomial.eval (fun _ => (1 : ℤ)) (resultant P (derivative P) d (d - 1)) =
      (resultant P (derivative P) d (d - 1)).coeff m0)
    (hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0) :
    w_arith.derivation_finset_prod (exists_partial_specialization_lift F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0) ≤
      (2 * (d : ℝ)) ^ 3 * (1 + Real.log (CompatibleTorsionAction F)) := by
  have h_loc_2631 : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact weighted_homogeneous_fin_succ_coeff hhom k
  generalize hf : P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ)) = f
  have hcf : (resultant P (derivative P) d (d - 1)).coeff m0 = resultant f (derivative f) d
      (d - 1) := by
    rw [← exi_115, ← hf, derivative_map, resultant_map_map]
  generalize (resultant P (derivative P) d (d - 1)).coeff m0 = c at hcf hc
  have h_lt_325 : 0 ≤ CompatibleTorsionAction F := by unfold CompatibleTorsionAction; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hfB : ∀ k, |((f.coeff k : ℤ) : ℝ)| ≤ CompatibleTorsionAction F := by
    intro k
    obtain ⟨m, hm, -⟩ := exists_unique_support_exponent (P.coeff k) _ (h_loc_2631 k)
    rw [← hf, coeff_map, hm, ← hP, MvPolynomial.finSuccEquiv_coeff_coeff]
    exact abs_coeff_le_norm F _
  have eq_zero_of_rat_mul_integral : ∀ k, d < k → f.coeff k = 0 := by
    intro k hk
    rw [← hf, coeff_map, ← hP, coeff_fin_succ_eq_zero_of_degree_lt hhom hk, map_zero]
  have h_loc_23344 : ∀ k, |(((derivative f).coeff k : ℤ) : ℝ)| ≤ d * CompatibleTorsionAction F := by
    intro k
    rw [coeff_derivative, Int.cast_mul, abs_mul]
    by_cases hk : k + 1 ≤ d
    · have hk' : |(((k : ℤ) + 1 : ℤ) : ℝ)| ≤ d := by
        push_cast
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk
      calc _ ≤ CompatibleTorsionAction F * d := mul_le_mul (hfB _) hk' (abs_nonneg _) h_lt_325
        _ = d * CompatibleTorsionAction F := mul_comm _ _
    · rw [eq_zero_of_rat_mul_integral (k + 1) (by omega), Int.cast_zero, abs_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) h_lt_325
  have hres := abs_resultant_le_1 f (derivative f) d (d - 1) (mul_nonneg (Nat.cast_nonneg _) h_lt_325)
    (fun k => (hfB k).trans (le_mul_of_one_le_left h_lt_325 exists_normalized_moment_derivative)) h_loc_23344
  rw [← hcf] at hres
  have hA1 : (1 : ℝ) ≤ |((exists_partial_specialization_lift F 1 0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have h_loc_18930 : |((exists_partial_specialization_lift F 1 0 : ℤ) : ℝ)| ≤ CompatibleTorsionAction F := by rw [specialization_one_zero_eq_coeff hhom]; exact abs_coeff_le_norm F _
  have integral_finset : (1 : ℝ) ≤ |((c : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  unfold w_arith.derivation_finset_prod
  rw [Int.cast_mul, abs_mul, max_eq_right (one_le_mul_of_one_le_of_one_le hA1 integral_finset)]
  exact log_mul_le_of_factorial_bound hd (by omega) hA1 h_loc_18930 integral_finset hres

theorem homogeneous_resultant_mod_prime (p : ℕ) [Fact p.Prime] {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (hhom : F.IsHomogeneous d) (m0 : Fin 1 →₀ ℕ) (hpa : ¬ (p : ℤ) ∣ exists_partial_specialization_lift F 1 0)
    (hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0) :
    Squarefree (MvPolynomial.map (Int.castRingHom (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) F) := by
  refine degree_of_leading_coeff (K := Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (Int.castRingHom _) hP hd
    (fun k hk => by rw [← hP]; exact coeff_fin_succ_eq_zero_of_degree_lt hhom hk)
    (by rw [← hP, fin_succ_top_coeff hhom, specialization_one_zero_eq_coeff hhom]) (padic_int_cast_ne_zero p hpa) ?_
  intro h
  apply padic_int_cast_ne_zero p hpc
  rw [← MvPolynomial.coeff_map, h]
  simp

end ridout_form_condition

open Polynomial ridout_form_condition in
theorem polynomial_absolute_value_condition_9 : polynomial_degree_principle := by
  intro d F hd hF ha
  obtain ⟨hhom, hsq⟩ := hF
  obtain ⟨P, hP⟩ : ∃ P, MvPolynomial.finSuccEquiv ℤ 1 F = P := ⟨_, rfl⟩
  have h_loc_2631 : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact weighted_homogeneous_fin_succ_coeff hhom k
  have hr0 := ridout_form_condition.specialized_resultant_ne_zero hhom hsq ha
  rw [hP] at hr0
  obtain ⟨m0, exi_115, huniq⟩ := exists_resultant_monomial h_loc_2631 d (d - 1)
  have hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hr0
    rw [← huniq m hm]
    exact hm
  refine ⟨exists_partial_specialization_lift F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0, mul_ne_zero ha hc,
    bivariate_specialization_bound hP hd hhom ha m0 exi_115 hc, ?_⟩
  intro p _ h_loc_2611
  have hpa : ¬ (p : ℤ) ∣ exists_partial_specialization_lift F 1 0 := fun h => h_loc_2611 (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0 :=
    fun h => h_loc_2611 (dvd_mul_of_dvd_right h _)
  exact ⟨hpa, homogeneous_resultant_mod_prime p hP hd hhom m0 hpa hpc⟩

end ExplicitBounds_1.PolynomialGrowthBounds

end
