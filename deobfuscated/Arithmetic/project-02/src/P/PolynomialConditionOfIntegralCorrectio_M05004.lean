import P.ExistsFieldExtensionOfIntegral_M16617

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

open NumberField Height Module Polynomial


namespace polynomial_condition_of_integral_corrections

variable {R : Type*} [CommRing R]

def shifted_polynomial_1 (p : R[X]) (d : ℕ) (t : R) : R[X] :=
  ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * X ^ i * (1 + C t * X) ^ (d - i)

def bivariate_polynomial_transform_2 (p : R[X]) (d : ℕ) (t : R) : MvPolynomial (Fin 2) R :=
  ∑ i ∈ Finset.range (d + 1), MvPolynomial.C (p.coeff i) * MvPolynomial.X 0 ^ i *
    (MvPolynomial.X 1 + MvPolynomial.C t * MvPolynomial.X 0) ^ (d - i)

lemma nat_degree_one_add_mul_le (t : R) : (1 + C t * X).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans ?_
  simp only [natDegree_one, zero_le, max_le_iff, true_and]
  exact natDegree_C_mul_le _ _ |>.trans natDegree_X_le

lemma homogenize_one_add_linear (t : R) : (1 + C t * X).homogenize 1 =
    MvPolynomial.X 1 + MvPolynomial.C t * MvPolynomial.X 0 := by
  rw [homogenize_add, homogenize_one, homogenize_C_mul, homogenize_X one_ne_zero]
  simp

lemma homogenize_linear_pow {q : R[X]} (hq : q.natDegree ≤ 1) (k : ℕ) :
    (q ^ k).homogenize k = q.homogenize 1 ^ k := by
  induction k with
  | zero => simp [homogenize_one]
  | succ k ih =>
    have hk : (q ^ k).natDegree ≤ k :=
      natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k hq)
    rw [pow_succ, homogenize_mul _ _ hk hq, ih, pow_succ]

lemma homogenize_shifted_polynomial (p : R[X]) (d : ℕ) (t : R) :
    (shifted_polynomial_1 p d t).homogenize d = bivariate_polynomial_transform_2 p d t := by
  unfold shifted_polynomial_1 bivariate_polynomial_transform_2
  rw [homogenize_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hm := homogenize_mul (X ^ i) ((1 + C t * X) ^ (d - i)) (m := i) (n := d - i)
    (natDegree_X_pow_le i)
    (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d - i) (nat_degree_one_add_mul_le t)))
  rw [show i + (d - i) = d by omega] at hm
  rw [mul_assoc, homogenize_C_mul, hm, homogenize_X_pow le_rfl,
    homogenize_linear_pow (nat_degree_one_add_mul_le t), homogenize_one_add_linear]
  simp [mul_assoc]

lemma nat_degree_shifted_polynomial_le (p : R[X]) (d : ℕ) (t : R) : (shifted_polynomial_1 p d t).natDegree ≤ d := by
  unfold shifted_polynomial_1
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc _ ≤ (C (p.coeff i) * X ^ i).natDegree + ((1 + C t * X) ^ (d - i)).natDegree :=
        natDegree_mul_le
    _ ≤ i + (d - i) * 1 := add_le_add ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le i))
        (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (nat_degree_one_add_mul_le t)))
    _ = d := by omega

lemma eval_homogenize_at_infinity_1 (p : R[X]) (n : ℕ) :
    MvPolynomial.eval ![1, 0] (p.homogenize n) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [homogenize_add, hp, hq]
  | monomial k r =>
    rcases lt_or_ge n k with h | h
    · rw [homogenize_monomial_of_lt h, coeff_monomial]
      simp [h.ne']
    · rw [homogenize_monomial h, MvPolynomial.eval_monomial, coeff_monomial]
      rcases eq_or_lt_of_le h with rfl | hlt
      · simp [Finsupp.prod_fintype]
      · simp [Finsupp.prod_fintype, hlt.ne, Nat.sub_ne_zero_of_lt hlt]

lemma coeff_shifted_polynomial_eq_sum (p : R[X]) (d : ℕ) (t : R) :
    (shifted_polynomial_1 p d t).coeff d = ∑ i ∈ Finset.range (d + 1), p.coeff i * t ^ (d - i) := by
  rw [← eval_homogenize_at_infinity_1, homogenize_shifted_polynomial]
  simp [bivariate_polynomial_transform_2]

lemma homogenize_eq_sum {p : R[X]} {d : ℕ} (hp : p.natDegree ≤ d) :
    p.homogenize d = ∑ i ∈ Finset.range (d + 1),
      MvPolynomial.C (p.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (d - i) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
  rw [homogenize_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [homogenize_C_mul, homogenize_X_pow hi, mul_assoc]

lemma shear_inverse_homogenization {p : R[X]} {d : ℕ} (hp : p.natDegree ≤ d) (t : R) :
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.C t * MvPolynomial.X 0]
      (bivariate_polynomial_transform_2 p d t) = p.homogenize d := by
  rw [homogenize_eq_sum hp]
  simp [bivariate_polynomial_transform_2, MvPolynomial.algebraMap_eq]

lemma eval_shifted_homogenize {p : R[X]} {d : ℕ} (hp : p.natDegree ≤ d) (t x y : R) :
    MvPolynomial.eval ![x, y - t * x] (bivariate_polynomial_transform_2 p d t) =
      MvPolynomial.eval ![x, y] (p.homogenize d) := by
  rw [homogenize_eq_sum hp]
  simp [bivariate_polynomial_transform_2]

end polynomial_condition_of_integral_corrections


namespace polynomial_condition_of_integral_corrections

lemma aeval_homogeneous_shift {K : Type*} [Field K] (t : K) :
    (MvPolynomial.aeval ![X, 1 + C t * X]).comp (MvPolynomial.aeval
      ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.C t * MvPolynomial.X 0]) =
      (MvPolynomial.aeval ![X, (1 : K[X])] : MvPolynomial (Fin 2) K →ₐ[K] K[X]) := by
  rw [MvPolynomial.comp_aeval]
  congr 1
  funext i
  fin_cases i <;> simp [Polynomial.algebraMap_eq]

lemma squarefree_shifted_polynomial {K : Type*} [Field K] {p : K[X]} {d : ℕ} {t : K} (hp : p.natDegree ≤ d)
    (hd : (shifted_polynomial_1 p d t).natDegree = d) (hG : Squarefree (p.homogenize d)) :
    Squarefree (shifted_polynomial_1 p d t) := by
  set S : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := MvPolynomial.aeval
    ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.C t * MvPolynomial.X 0] with hS
  have hlo_120 : S ((shifted_polynomial_1 p d t).homogenize d) = p.homogenize d := by
    rw [homogenize_shifted_polynomial, hS, shear_inverse_homogenization hp]
  have eq_zero_of_rat_mul_integral : shifted_polynomial_1 p d t ≠ 0 := by
    intro h
    rw [h, homogenize_zero, map_zero] at hlo_120
    rw [← hlo_120] at hG
    exact not_squarefree_zero hG
  intro a ⟨b, hb⟩
  have ha : a ≠ 0 := by rintro rfl; simp at hb; exact eq_zero_of_rat_mul_integral hb
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by rintro rfl; simp at hb; exact eq_zero_of_rat_mul_integral hb
  have exists_weighted_homogeneous_monic_relation : a.natDegree + a.natDegree + b.natDegree = d := by
    rw [← hd, hb, natDegree_mul (mul_ne_zero ha ha) analytic_polynomial_condition_of_special_linear, natDegree_mul ha ha]
  have key : (shifted_polynomial_1 p d t).homogenize d = a.homogenize a.natDegree *
      a.homogenize a.natDegree * b.homogenize b.natDegree := by
    rw [hb, ← exists_weighted_homogeneous_monic_relation, homogenize_mul _ _ natDegree_mul_le le_rfl, homogenize_mul _ _ le_rfl le_rfl]
  rw [key, map_mul, map_mul] at hlo_120
  have hu : IsUnit (S (a.homogenize a.natDegree)) :=
    hG _ ⟨S (b.homogenize b.natDegree), hlo_120.symm⟩
  have hψ : MvPolynomial.aeval ![X, 1 + C t * X] (S (a.homogenize a.natDegree)) = a := by
    rw [← AlgHom.comp_apply, hS, aeval_homogeneous_shift, aeval_homogenize_X_one _ le_rfl]
  rw [← hψ]
  exact hu.map _

lemma discr_ne_zero_of_squarefree_map_rat {f : ℤ[X]} (hf : Squarefree (f.map (Int.castRingHom ℚ))) :
    f.discr ≠ 0 := by
  rcases Nat.eq_zero_or_pos f.natDegree with h | h
  · rw [eq_C_of_natDegree_eq_zero h, discr_C]
    exact one_ne_zero
  · have hsep : (f.map (Int.castRingHom ℚ)).Separable :=
      PerfectField.separable_iff_squarefree.mpr hf
    have hres := resultant_ne_zero _ _ ((separable_def _).mp hsep)
    have exists_weighted_homogeneous_monic_relation : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
      natDegree_map_eq_of_injective (RingHom.injective_int _) _
    have h_le_2070 : (derivative (f.map (Int.castRingHom ℚ))).natDegree = f.natDegree - 1 := by
      rw [natDegree_derivative, exists_weighted_homogeneous_monic_relation]
    rw [h_le_2070, exists_weighted_homogeneous_monic_relation, derivative_map, resultant_map_map,
      resultant_deriv (natDegree_pos_iff_degree_pos.mp h)] at hres
    intro hd
    apply hres
    simp [hd]

lemma exists_bounded_shift_coeff_ne_zero {p : ℤ[X]} {d : ℕ} (hp : p ≠ 0) (hpd : p.natDegree ≤ d) :
    ∃ t : ℕ, t ≤ d ∧ ∑ i ∈ Finset.range (d + 1), p.coeff i * (t : ℤ) ^ (d - i) ≠ 0 := by
  set h : ℤ[X] := ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * X ^ (d - i) with hh
  have heval : ∀ t : ℤ, h.eval t = ∑ i ∈ Finset.range (d + 1), p.coeff i * t ^ (d - i) := by
    intro t
    simp [hh, eval_finsetSum]
  have exists_weighted_homogeneous_monic_relation : h.natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  have mul_vec_mem_kernel : p.natDegree ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hpd)
  have hcoeff : h.coeff (d - p.natDegree) = p.leadingCoeff := by
    rw [hh, finsetSum_coeff, Finset.sum_eq_single p.natDegree]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
      rfl
    · intro i hi eva_108
      have hi := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [coeff_C_mul_X_pow, if_neg (by omega)]
    · intro hn
      exact absurd mul_vec_mem_kernel hn
  have h0 : h ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hcoeff
    exact leadingCoeff_ne_zero.mpr hp hcoeff.symm
  by_contra H
  push_neg at H
  have hcard := Finset.card_le_card_of_injOn (fun t : ℕ => (t : ℤ)) (s := Finset.range (d + 1))
    (t := h.roots.toFinset) (fun t ht => by
      have ht := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots h0, IsRoot.def, heval]
      exact H t ht) (fun a _ b _ hab => by simpa using hab)
  have := (Multiset.toFinset_card_le h.roots).trans ((card_roots' h).trans exists_weighted_homogeneous_monic_relation)
  simp at hcard
  omega

def has_nonnegative_coeffs (q : ℤ[X]) : Prop := ∀ k, 0 ≤ q.coeff k

lemma integer_polynomial_condition_mul {p q : ℤ[X]} (hp : has_nonnegative_coeffs p) (hq : has_nonnegative_coeffs q) : has_nonnegative_coeffs (p * q) :=
  fun k => by
    rw [coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

lemma nonnegative_coefficients_pow {q : ℤ[X]} (hq : has_nonnegative_coeffs q) (n : ℕ) : has_nonnegative_coeffs (q ^ n) := by
  induction n with
  | zero => intro k; rw [pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ n ih => rw [pow_succ]; exact integer_polynomial_condition_mul ih hq

lemma coeff_le_eval_one {q : ℤ[X]} (hq : has_nonnegative_coeffs q) (k : ℕ) : q.coeff k ≤ q.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases hk : k ≤ q.natDegree
  · exact Finset.single_le_sum (fun i _ => hq i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
    exact Finset.sum_nonneg fun i _ => hq i

lemma shifted_binomial_coeff_bounds (d t i k : ℕ) (ht : t ≤ d) :
    0 ≤ (X ^ i * (1 + C (t : ℤ) * X) ^ (d - i)).coeff k ∧
      (X ^ i * (1 + C (t : ℤ) * X) ^ (d - i)).coeff k ≤ ((d : ℤ) + 1) ^ d := by
  have coefficient_linear_map_3 : has_nonnegative_coeffs (1 + C (t : ℤ) * X) := fun k => by
    rw [coeff_add, coeff_one, coeff_C_mul_X]
    split_ifs <;> positivity
  have hX : has_nonnegative_coeffs (X ^ i : ℤ[X]) := fun k => by
    rw [coeff_X_pow]
    split_ifs <;> norm_num
  have hN := integer_polynomial_condition_mul hX (nonnegative_coefficients_pow coefficient_linear_map_3 (d - i))
  refine ⟨hN k, (coeff_le_eval_one hN k).trans ?_⟩
  simp only [eval_mul, eval_pow, eval_X, one_pow, one_mul, eval_add, eval_one, eval_C, mul_one]
  calc (1 + (t : ℤ)) ^ (d - i) ≤ ((d : ℤ) + 1) ^ (d - i) :=
        pow_le_pow_left₀ (by positivity) (by omega) _
    _ ≤ ((d : ℤ) + 1) ^ d := pow_le_pow_right₀ (by omega) (Nat.sub_le _ _)

lemma transformed_coeff_mem (p : ℤ[X]) (d t : ℕ) (ht : t ≤ d) (L : ℝ)
    (hL : ∀ i ≤ d, |(p.coeff i : ℝ)| ≤ L) (k : ℕ) :
    |((shifted_polynomial_1 p d (t : ℤ)).coeff k : ℝ)| ≤ ((d : ℝ) + 1) ^ (d + 1) * L := by
  have h_lt_325 : 0 ≤ L := (abs_nonneg _).trans (hL 0 (Nat.zero_le _))
  have hc : (shifted_polynomial_1 p d (t : ℤ)).coeff k = ∑ i ∈ Finset.range (d + 1),
      p.coeff i * (X ^ i * (1 + C (t : ℤ) * X) ^ (d - i)).coeff k := by
    simp [shifted_polynomial_1, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [hc]
  push_cast
  calc _ ≤ ∑ i ∈ Finset.range (d + 1), |(p.coeff i : ℝ) *
        ((X ^ i * (1 + C (t : ℤ) * X) ^ (d - i)).coeff k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (d + 1), L * ((d : ℝ) + 1) ^ d := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        obtain ⟨h0, h1⟩ := shifted_binomial_coeff_bounds d t i k ht
        rw [abs_mul]
        refine mul_le_mul (hL i hi) ?_ (abs_nonneg _) h_lt_325
        rw [abs_of_nonneg (by exact_mod_cast h0)]
        exact_mod_cast h1
    _ = ((d : ℝ) + 1) ^ (d + 1) * L := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

lemma nat_degree_aeval_homogenize_le (q : ℤ[X]) (d : ℕ) :
    (MvPolynomial.aeval ![X, (1 : ℤ[X])] (q.homogenize d)).natDegree ≤ d := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have hm' : m 0 + m 1 = d := by
    rw [MvPolynomial.mem_support_iff, coeff_homogenize] at hm
    by_contra eva_108
    exact hm (if_neg eva_108)
  rw [Polynomial.algebraMap_eq, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma map_shifted_polynomial_rat (p : ℤ[X]) (d : ℕ) (t : ℤ) :
    (shifted_polynomial_1 p d t).map (Int.castRingHom ℚ) =
      shifted_polynomial_1 (p.map (Int.castRingHom ℚ)) d (t : ℚ) := by
  simp [shifted_polynomial_1, Polynomial.map_sum, coeff_map]

end polynomial_condition_of_integral_corrections

theorem polynomial_condition_of_integral_corrections : row_add_invariance_criterion := by
  intro _ d
  refine ⟨((d : ℝ) + 1) ^ (d + 1),
    one_le_pow₀ (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)]), ?_⟩
  intro G L hG hsq hL
  set p : ℤ[X] := MvPolynomial.aeval ![X, (1 : ℤ[X])] G with h_loc_5588
  have h_loc_3522 : p.homogenize d = G := homogenize_eq_of_isHomogeneous hG h_loc_5588.symm
  have hpd : p.natDegree ≤ d := by
    have := polynomial_condition_of_integral_corrections.nat_degree_aeval_homogenize_le p d
    rwa [h_loc_3522, ← h_loc_5588] at this
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, homogenize_zero] at h_loc_3522
    rw [← h_loc_3522, map_zero] at hsq
    exact not_squarefree_zero hsq
  obtain ⟨t, htd, ht⟩ := polynomial_condition_of_integral_corrections.exists_bounded_shift_coeff_ne_zero hp0 hpd
  have hfc : (polynomial_condition_of_integral_corrections.shifted_polynomial_1 p d (t : ℤ)).coeff d ≠ 0 := by
    rw [polynomial_condition_of_integral_corrections.coeff_shifted_polynomial_eq_sum]
    exact ht
  have hfd := natDegree_eq_of_le_of_coeff_ne_zero (polynomial_condition_of_integral_corrections.nat_degree_shifted_polynomial_le p d t) hfc
  have eq_zero_of_rat_mul_integral : polynomial_condition_of_integral_corrections.shifted_polynomial_1 p d (t : ℤ) ≠ 0 := fun h => hfc (by rw [h, coeff_zero])
  have h_loc_13016 : Squarefree ((polynomial_condition_of_integral_corrections.shifted_polynomial_1 p d (t : ℤ)).map (Int.castRingHom ℚ)) := by
    rw [polynomial_condition_of_integral_corrections.map_shifted_polynomial_rat]
    refine polynomial_condition_of_integral_corrections.squarefree_shifted_polynomial (natDegree_map_le.trans hpd) ?_ ?_
    · rw [← polynomial_condition_of_integral_corrections.map_shifted_polynomial_rat,
        natDegree_map_eq_of_injective (RingHom.injective_int _), hfd]
    · rw [homogenize_map, h_loc_3522]
      exact hsq
  have hLp : ∀ i ≤ d, |(p.coeff i : ℝ)| ≤ L := by
    intro i hi
    have := hL (Finsupp.single 0 i + Finsupp.single 1 (d - i))
    rw [← h_loc_3522, coeff_homogenize, if_pos (by simp; omega)] at this
    simpa using this
  refine ⟨polynomial_condition_of_integral_corrections.shifted_polynomial_1 p d t, t, htd, eq_zero_of_rat_mul_integral, hfd,
    polynomial_condition_of_integral_corrections.discr_ne_zero_of_squarefree_map_rat h_loc_13016, ?_, ?_⟩
  · unfold size
    rcases (polynomial_condition_of_integral_corrections.shifted_polynomial_1 p d (t : ℤ)).support.eq_empty_or_nonempty with he | eva_108
    · have h0 : (0 : ℝ) ≤ ((d : ℝ) + 1) ^ (d + 1) * L :=
        mul_nonneg (by positivity) ((abs_nonneg _).trans (hLp 0 (Nat.zero_le _)))
      rw [he]
      simpa using h0
    · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup _ eva_108
        (fun i => ((polynomial_condition_of_integral_corrections.shifted_polynomial_1 p d (t : ℤ)).coeff i).natAbs)
      rw [hk, Nat.cast_natAbs, Int.cast_abs]
      exact polynomial_condition_of_integral_corrections.transformed_coeff_mem p d t htd L hLp k
  · intro x y
    rw [polynomial_condition_of_integral_corrections.homogenize_shifted_polynomial, polynomial_condition_of_integral_corrections.eval_shifted_homogenize hpd, h_loc_3522]

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
