module
public import P.CoordinateRatioMemField_M02736
public import P.SpanAbsNormEqMap_M43152
public import P.EvalSectionEqFraction_M51393

@[expose] public section

namespace w_arith.V.PolynomialFieldExtensions

open MvPolynomial AbcStatement_1 NumberField Height

variable {k : ℕ}

theorem aeval_smul_of_is_homogeneous {n e : ℕ} {G : MvPolynomial (Fin n) ℤ} (hG : G.IsHomogeneous e) (r : ℚ)
    (y : Fin n → ℚ) : aeval (r • y) G = r ^ e * aeval y G := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    rw [← Finsupp.degree_eq_sum]
    by_contra h
    exact (mem_support_iff.mp hd) (hG.coeff_eq_zero h)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

theorem aeval_int_cast_rat_1 {n : ℕ} (G : MvPolynomial (Fin n) ℤ) (a : Fin n → ℤ) :
    aeval (fun i => (a i : ℚ)) G = ((eval a G : ℤ) : ℚ) := by
  rw [aeval_def, show algebraMap ℤ ℚ = (Int.castRingHom ℚ).comp (RingHom.id ℤ) from RingHom.ext_int _ _]
  exact (eval₂_comp_left (Int.castRingHom ℚ) (RingHom.id ℤ) a G).symm

theorem period_algebra_specialization (p : MvPolynomial (Fin (k + 2)) ℚ) (hp : aeval (indexed_coordinate_polynomial_2 k) p = 0)
    (c : Fin k → ℚ) : aeval (fun i => aeval c (extended_polynomial_variables k i)) p = 0 := by
  have h2 : algebraMap (MvPolynomial (Fin k) ℚ) (rational_function_field_over_rat k) (aeval (extended_polynomial_variables k) p) = 0 := by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    exact hp
  have hp' : aeval (extended_polynomial_variables k) p = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (rational_function_field_over_rat k))).1 h2
  rw [← comp_aeval_apply, hp', map_zero]

theorem affine_ratio_condition_of_sum_zero (a : Fin (k + 2) → ℤ) (ha0 : a 0 ≠ 0) (hsum : ∑ i, a i = 0) :
    w_arith.V.AffineRatioCover.pair_coordinate_condition (coefficient_field_pair k) (fun i : Fin (k + 2) => (a i : ℚ) / a 0) := by
  intro e p _ hp
  have h_loc_12293 : (a 0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  have hy : ∀ i, aeval (fun j : Fin k => (a j.castSucc.succ : ℚ) / a 0) (extended_polynomial_variables k i) =
      (a i : ℚ) / a 0 := by
    intro i
    induction i using Fin.cases with
    | zero => rw [polynomial_at_zero_eq_one, map_one, div_self h_loc_12293]
    | succ j =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, last_variable_eq_neg_sum]
        simp only [map_neg, map_add, map_one, map_sum, aeval_X]
        have hs : ((a 0 : ℤ) : ℚ) + ∑ j : Fin k, (a j.castSucc.succ : ℚ) + a (Fin.last (k + 1)) = 0 := by
          have h := hsum
          rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last] at h
          have h' := congrArg (fun z : ℤ => (z : ℚ)) h
          push_cast at h'
          linarith
        rw [← Finset.sum_div]
        field_simp
        linear_combination -hs
      | cast j => rw [substitution_cast_succ_eq_var, aeval_X]
  have h := period_algebra_specialization p hp (fun j : Fin k => (a j.castSucc.succ : ℚ) / a 0)
  rw [funext hy] at h
  exact h

theorem coordinate_ratio_mul_prod (i : Fin (k + 2)) :
    parameter_variable_2 i * ∏ j, indexed_coordinate_polynomial_2 k j = indexed_coordinate_polynomial_2 k i :=
  div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun j _ => indexed_coordinate_polynomial_ne_zero k j)

theorem map_coordinate_ratio_mul_prod {A : Subalgebra ℚ (coefficient_field_pair k).K}
    (hx : ∀ b, (coefficient_field_pair k).x b ∈ A) (hf : ∀ i, parameter_variable_2 i ∈ A) (φ : A →ₐ[ℚ] ℚ) (i : Fin (k + 2)) :
    φ ⟨parameter_variable_2 i, hf i⟩ * ∏ j : Fin (k + 2), φ ⟨(coefficient_field_pair k).x j, hx j⟩ =
      φ ⟨(coefficient_field_pair k).x i, hx i⟩ := by
  rw [← map_prod, ← map_mul]
  congr 1
  apply Subtype.ext
  rw [Subalgebra.coe_mul, SubmonoidClass.coe_finset_prod]
  exact coordinate_ratio_mul_prod i

theorem aeval_normalize_ne_zero_of_homogeneous {e : ℕ} {G : MvPolynomial (Fin (k + 2)) ℤ} (hG : G.IsHomogeneous e) (a : Fin (k + 2) → ℤ)
    (ha0 : a 0 ≠ 0) (h_le_2568 : eval a G ≠ 0) : aeval (fun i => (a i : ℚ) / a 0) G ≠ 0 := by
  have h_loc_12293 : ((a 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha0
  have hy : (fun i => (a i : ℚ) / a 0) = (a 0 : ℚ)⁻¹ • fun i => (a i : ℚ) :=
    funext fun i => by simp [div_eq_inv_mul]
  rw [hy, aeval_smul_of_is_homogeneous hG, aeval_int_cast_rat_1]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h_loc_12293)) (Int.cast_ne_zero.2 h_le_2568)

theorem aeval_sum_coordinates_eq_zero :
    aeval (indexed_coordinate_polynomial_2 k) (∑ i, X i : MvPolynomial (Fin (k + 2)) ℤ) = 0 := by
  simp only [map_sum, aeval_X]
  exact sum_indexed_coordinate_eq_zero k

theorem one_le_natural_radical (m : ℕ) : 1 ≤ naturalRadical_1 m :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem polynomial_bound_of_bombieri_lang (h_mem_1423 : w_arith.V.AffineRatioCover.coordinate_height_condition_2)
    (hV : parameter_fiber_height_condition) : primitive_zero_sum_radical_bound := by
  intro n hn ε hε
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h_loc_6180 : 0 < 1 + ε := by linarith
  have hε' : 0 < ε / (1 + ε) := div_pos hε h_loc_6180
  obtain ⟨U, C, hU⟩ := hV (coefficient_field_pair k) 1 0 (k + 2) (fun i => parameter_variable_2 i)
    (fun i => coordinate_regular i) 1 (ε / (1 + ε)) hε'
  obtain ⟨e, G, h_loc_23757, h_ne_zero_1114, h_arg_6533⟩ := h_mem_1423 (coefficient_field_pair k) U.A U.coordinate_mem_linear_filtration U.fg
  refine ⟨G, e, Real.exp ((1 + ε) * C), h_loc_23757, ?_, ?_⟩
  · rintro ⟨H, hH⟩
    apply h_ne_zero_1114
    have h0 : aeval (indexed_coordinate_polynomial_2 k) G = 0 := by
      rw [hH, map_mul, aeval_sum_coordinates_eq_zero, zero_mul]
    exact h0
  intro a hsum hgcd ha h_le_2568 i
  have ha0 : ((a 0 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (ha 0)
  set y : Fin (k + 2) → ℚ := fun i => (a i : ℚ) / a 0 with hy
  have hy' : y = (a 0 : ℚ)⁻¹ • fun i => (a i : ℚ) := funext fun i => by simp [hy, div_eq_inv_mul]
  have hy0 : y 0 = 1 := div_self ha0
  have h_loc_21860 : ∀ i, y i ≠ 0 := fun i => div_ne_zero (Int.cast_ne_zero.2 (ha i)) ha0
  have h_loc_7876 := aeval_normalize_ne_zero_of_homogeneous h_loc_23757 a (ha 0) h_le_2568
  obtain ⟨φ, hφ⟩ := h_arg_6533 ℚ y hy0 (affine_ratio_condition_of_sum_zero a (ha 0) hsum) h_loc_7876
  have h := hU ℚ (Module.finrank_self ℚ) φ
  have hxφ : (fun i => φ ⟨(coefficient_field_pair k).x i, U.coordinate_mem_linear_filtration i⟩) = y := funext fun i => hφ i
  have hfφ : (fun i => φ ⟨parameter_variable_2 i, U.coeff_mem_ring i⟩) = (∏ j, y j)⁻¹ • y := by
    funext i
    have hm := map_coordinate_ratio_mul_prod U.coordinate_mem_linear_filtration U.coeff_mem_ring φ i
    have h_loc_3884 : ∏ j : Fin (k + 2), φ ⟨(coefficient_field_pair k).x j, U.coordinate_mem_linear_filtration j⟩ = ∏ j, y j :=
      Finset.prod_congr rfl fun j _ => hφ j
    have hm' : φ ⟨parameter_variable_2 i, U.coeff_mem_ring i⟩ * ∏ j, y j = y i := by
      rw [← h_loc_3884, ← hφ i]
      exact hm
    have height_bound_prod : ∏ j, y j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => h_loc_21860 j
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, eq_div_iff height_bound_prod]
    exact hm'
  rw [hxφ] at h
  change logHeight (fun i => φ ⟨parameter_variable_2 i, U.coeff_mem_ring i⟩) / ((1 : ℕ) : ℝ) ≤ _ at h
  rw [hfφ] at h
  have height_bound_prod : ∏ j, y j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => h_loc_21860 j
  have hhf : logHeight ((∏ j, y j)⁻¹ • y) = logHeight y := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_smul_eq_mulHeight _ (inv_ne_zero height_bound_prod)]
  have hhy : logHeight y = Real.log ((⨆ j, |a j| : ℤ) : ℝ) := by
    rw [hy', logHeight_eq_log_mulHeight, mulHeight_smul_eq_mulHeight _ (inv_ne_zero ha0)]
    exact Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd
  have hdisc : Real.log |((discr ℚ : ℤ) : ℝ)| = 0 := by rw [discr_rat]; simp
  rw [hhf, hdisc] at h
  simp only [Nat.cast_one, div_one, one_mul, Nat.cast_zero, zero_add, add_zero, mul_one] at h
  set M : ℝ := ((⨆ j, |a j| : ℤ) : ℝ) with hM
  set R : ℝ := (naturalRadical_1 (∏ j, a j).natAbs : ℝ) with hR
  have hT : (coefficient_field_pair k).projective_height_1 (F := ℚ) y ≤ Real.log R := projective_height_integer_tuple a ha
  have hlo_118 : 0 < R := by rw [hR]; exact_mod_cast one_le_natural_radical _
  have hai : |(a i : ℝ)| ≤ M := by
    rw [hM, ← Int.cast_abs]
    exact_mod_cast le_ciSup (Set.finite_range fun j => |a j|).bddAbove i
  have hM1 : 1 ≤ M := by
    have h0 : |(a 0 : ℝ)| ≤ M := by
      rw [hM, ← Int.cast_abs]
      exact_mod_cast le_ciSup (Set.finite_range fun j => |a j|).bddAbove 0
    have : (1 : ℝ) ≤ |(a 0 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (ha 0)
    linarith
  have hL : Real.log M ≤ Real.log R + ε / (1 + ε) * Real.log M + C := by
    rw [hhy, show logHeight (ι := Fin ((coefficient_field_pair k).M + 1)) y = Real.log M from hhy] at h
    calc Real.log M ≤ (coefficient_field_pair k).projective_height_1 (F := ℚ) y + ε / (1 + ε) * Real.log M + C := h
      _ ≤ Real.log R + ε / (1 + ε) * Real.log M + C := by linarith
  have hL' : Real.log M ≤ (1 + ε) * Real.log R + (1 + ε) * C := by
    have hmul := mul_le_mul_of_nonneg_left hL h_loc_6180.le
    have hee : (1 + ε) * (ε / (1 + ε)) = ε := by field_simp
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : (1 + ε) * (Real.log R + ε / (1 + ε) * Real.log M + C) =
        (1 + ε) * Real.log R + ε * Real.log M + (1 + ε) * C := by
      rw [mul_add, mul_add, ← mul_assoc, hee]
    linarith
  calc |(a i : ℝ)| ≤ M := hai
    _ = Real.exp (Real.log M) := (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp ((1 + ε) * C + Real.log R * (1 + ε)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp ((1 + ε) * C) * R ^ (1 + ε) := by rw [Real.exp_add, Real.rpow_def_of_pos hlo_118]

end w_arith.V.PolynomialFieldExtensions

namespace AbcStatement_1

theorem polynomial_condition_of_height_condition : parameter_fiber_height_condition → primitive_zero_sum_radical_bound :=
  w_arith.V.PolynomialFieldExtensions.polynomial_bound_of_bombieri_lang w_arith.V.AffineRatioCover.polynomial_adjoin_condition_1

end AbcStatement_1
