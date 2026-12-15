module
public import P.FinitePrimeConditionOfWeierstrass_M83014

public section

namespace Corollaries_1

open MvPolynomial

private noncomputable def left_bivariate_polynomial (A B : ℤ) (i : ℕ) : MvPolynomial (Fin 2) ℚ :=
  map (Int.castRingHom ℚ) (iterate_coordinate_polynomials A B i 0)

private noncomputable def right_bivariate_polynomial (A B : ℤ) (i : ℕ) : MvPolynomial (Fin 2) ℚ :=
  map (Int.castRingHom ℚ) (iterate_coordinate_polynomials A B i 1)

private noncomputable def word_polynomial (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    MvPolynomial (Fin 2) ℚ :=
  ∏ i : Fin j, left_bivariate_polynomial A B i ^ (a i : ℕ) * right_bivariate_polynomial A B i ^ (3 - (a i : ℕ))

private lemma left_bivariate_zero (A B : ℤ) : left_bivariate_polynomial A B 0 = X 0 := by
  simp [left_bivariate_polynomial, iterate_coordinate_polynomials]

private lemma right_bivariate_zero (A B : ℤ) : right_bivariate_polynomial A B 0 = X 1 := by
  simp [right_bivariate_polynomial, iterate_coordinate_polynomials]

private lemma left_bivariate_polynomial_succ (A B : ℤ) (i : ℕ) :
    left_bivariate_polynomial A B (i + 1) =
      ((1 : ℤ) : MvPolynomial (Fin 2) ℚ) * (left_bivariate_polynomial A B i ^ 4 * right_bivariate_polynomial A B i ^ 0) +
      ((-2 * A : ℤ) : MvPolynomial (Fin 2) ℚ) * (left_bivariate_polynomial A B i ^ 2 * right_bivariate_polynomial A B i ^ 2) +
      ((-8 * B : ℤ) : MvPolynomial (Fin 2) ℚ) * (left_bivariate_polynomial A B i ^ 1 * right_bivariate_polynomial A B i ^ 3) +
      ((A ^ 2 : ℤ) : MvPolynomial (Fin 2) ℚ) * (left_bivariate_polynomial A B i ^ 0 * right_bivariate_polynomial A B i ^ 4) := by
  simp only [left_bivariate_polynomial, right_bivariate_polynomial, iterate_coordinate_polynomials, weierstrass_coordinate_map]
  simp
  ring

private lemma right_bivariate_polynomial_succ (A B : ℤ) (i : ℕ) :
    right_bivariate_polynomial A B (i + 1) =
      ((4 : ℤ) : MvPolynomial (Fin 2) ℚ) * (left_bivariate_polynomial A B i ^ 3 * right_bivariate_polynomial A B i ^ 1) +
      ((4 * A : ℤ) : MvPolynomial (Fin 2) ℚ) * (left_bivariate_polynomial A B i ^ 1 * right_bivariate_polynomial A B i ^ 3) +
      ((4 * B : ℤ) : MvPolynomial (Fin 2) ℚ) * (left_bivariate_polynomial A B i ^ 0 * right_bivariate_polynomial A B i ^ 4) := by
  simp only [left_bivariate_polynomial, right_bivariate_polynomial, iterate_coordinate_polynomials, weierstrass_coordinate_map]
  simp
  ring

private lemma is_homogeneous_int_cast (n : ℤ) :
    (n : MvPolynomial (Fin 2) ℚ).IsHomogeneous 0 := by
  simpa using isHomogeneous_C (Fin 2) (n : ℚ)

private lemma is_homogeneous_quartic_monomial {u v : MvPolynomial (Fin 2) ℚ} {d : ℕ} (hu : u.IsHomogeneous d)
    (wed_100 : v.IsHomogeneous d) (c : ℤ) {k l : ℕ} (exists_compatible_local_transform : k + l = 4) :
    ((c : MvPolynomial (Fin 2) ℚ) * (u ^ k * v ^ l)).IsHomogeneous (4 * d) := by
  have h := (is_homogeneous_int_cast c).mul ((hu.pow k).mul (wed_100.pow l))
  convert h using 1
  rw [← exists_compatible_local_transform]
  ring

private lemma bivariate_polynomials_homogeneous (A B : ℤ) (i : ℕ) :
    (left_bivariate_polynomial A B i).IsHomogeneous (4 ^ i) ∧ (right_bivariate_polynomial A B i).IsHomogeneous (4 ^ i) := by
  induction i with
  | zero =>
    rw [left_bivariate_zero, right_bivariate_zero, pow_zero]
    exact ⟨isHomogeneous_X ℚ 0, isHomogeneous_X ℚ 1⟩
  | succ i ih =>
    obtain ⟨hu, wed_100⟩ := ih
    rw [left_bivariate_polynomial_succ, right_bivariate_polynomial_succ, pow_succ' (4 : ℕ) i]
    refine ⟨?_, ?_⟩
    · exact (((is_homogeneous_quartic_monomial hu wed_100 _ (k := 4) (l := 0) rfl).add
        (is_homogeneous_quartic_monomial hu wed_100 _ (k := 2) (l := 2) rfl)).add
        (is_homogeneous_quartic_monomial hu wed_100 _ (k := 1) (l := 3) rfl)).add
        (is_homogeneous_quartic_monomial hu wed_100 _ (k := 0) (l := 4) rfl)
    · exact ((is_homogeneous_quartic_monomial hu wed_100 _ (k := 3) (l := 1) rfl).add
        (is_homogeneous_quartic_monomial hu wed_100 _ (k := 1) (l := 3) rfl)).add
        (is_homogeneous_quartic_monomial hu wed_100 _ (k := 0) (l := 4) rfl)

private lemma is_rel_prime_pow_left {x y : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime x y) (m : ℕ) :
    IsRelPrime (x ^ m) y := by
  induction m with
  | zero => simpa using isRelPrime_one_left
  | succ m ih => rw [pow_succ]; exact ih.mul_left h

private lemma is_rel_prime_pow_pow {x y : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime x y) (m n : ℕ) :
    IsRelPrime (x ^ m) (y ^ n) :=
  is_rel_prime_pow_left (is_rel_prime_pow_left h.symm n).symm m

private lemma is_unit_four_mul_invariant {A B : ℤ} (hΔ : weierstrass_invariant A B ≠ 0) :
    IsUnit ((4 * weierstrass_invariant A B : ℤ) : MvPolynomial (Fin 2) ℚ) := by
  rw [← map_intCast (C : ℚ →+* MvPolynomial (Fin 2) ℚ)]
  refine (isUnit_iff_ne_zero.mpr ?_).map C
  exact_mod_cast mul_ne_zero four_ne_zero hΔ

private lemma bivariate_pair_rel_prime {A B : ℤ} (hΔ : weierstrass_invariant A B ≠ 0) (i : ℕ) :
    IsRelPrime (left_bivariate_polynomial A B i) (right_bivariate_polynomial A B i) := by
  induction i with
  | zero =>
    rw [left_bivariate_zero, right_bivariate_zero]
    exact (X_prime (i := (0 : Fin 2))).irreducible.isRelPrime_iff_not_dvd.mpr
      (by rw [X_dvd_X]; decide)
  | succ i ih =>
    intro d hU hV
    set u := left_bivariate_polynomial A B i
    set v := right_bivariate_polynomial A B i
    have h_loc_3030 : ((4 * weierstrass_invariant A B : ℤ) : MvPolynomial (Fin 2) ℚ) * v ^ 7 =
        (12 * u ^ 2 * v + 16 * (A : MvPolynomial (Fin 2) ℚ) * v ^ 3) * left_bivariate_polynomial A B (i + 1) -
        (3 * u ^ 3 - 5 * (A : MvPolynomial (Fin 2) ℚ) * u * v ^ 2 -
          27 * (B : MvPolynomial (Fin 2) ℚ) * v ^ 3) * right_bivariate_polynomial A B (i + 1) := by
      rw [left_bivariate_polynomial_succ, right_bivariate_polynomial_succ, weierstrass_invariant]
      push_cast
      ring
    have h_loc_24676 : ((4 * weierstrass_invariant A B : ℤ) : MvPolynomial (Fin 2) ℚ) * u ^ 7 =
        (4 * ((weierstrass_invariant A B : ℤ) : MvPolynomial (Fin 2) ℚ) * u ^ 3 -
          4 * (A : MvPolynomial (Fin 2) ℚ) ^ 2 * (B : MvPolynomial (Fin 2) ℚ) * u ^ 2 * v +
          4 * (A : MvPolynomial (Fin 2) ℚ) * (3 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            22 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u * v ^ 2 +
          12 * (B : MvPolynomial (Fin 2) ℚ) * ((A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            8 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * v ^ 3) * left_bivariate_polynomial A B (i + 1) +
        ((A : MvPolynomial (Fin 2) ℚ) ^ 2 * (B : MvPolynomial (Fin 2) ℚ) * u ^ 3 +
          (A : MvPolynomial (Fin 2) ℚ) * (5 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            32 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u ^ 2 * v +
          2 * (B : MvPolynomial (Fin 2) ℚ) * (13 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            96 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u * v ^ 2 -
          3 * (A : MvPolynomial (Fin 2) ℚ) ^ 2 * ((A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            8 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * v ^ 3) * right_bivariate_polynomial A B (i + 1) := by
      rw [left_bivariate_polynomial_succ, right_bivariate_polynomial_succ, weierstrass_invariant]
      push_cast
      ring
    have h_loc_17015 : d ∣ v ^ 7 := (is_unit_four_mul_invariant hΔ).dvd_mul_left.mp
      (h_loc_3030 ▸ dvd_sub (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _))
    have hdu : d ∣ u ^ 7 := (is_unit_four_mul_invariant hΔ).dvd_mul_left.mp
      (h_loc_24676 ▸ dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _))
    exact is_rel_prime_pow_pow ih 7 7 hdu h_loc_17015

private lemma right_bivariate_ne_zero {A B : ℤ} (hΔ : weierstrass_invariant A B ≠ 0) (i : ℕ) :
    right_bivariate_polynomial A B i ≠ 0 := by
  intro h0
  have hunit : IsUnit (left_bivariate_polynomial A B i) :=
    bivariate_pair_rel_prime hΔ i dvd_rfl (h0 ▸ dvd_zero _)
  have hle := totalDegree_le_of_dvd_of_isDomain hunit.dvd one_ne_zero
  rw [totalDegree_one, (bivariate_polynomials_homogeneous A B i).1.totalDegree hunit.ne_zero] at hle
  have hpos : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
  omega

private lemma coeff_eq_zero_of_dvd_sum {u v a : MvPolynomial (Fin 2) ℚ} {d m k : ℕ} (huv : IsRelPrime u v)
    (wed_100 : v.IsHomogeneous d) (height_cons_one_le_sum : v ≠ 0) (ha : a.IsHomogeneous m) (hm : m < d)
    (hdvd : v ∣ a * u ^ k) : a = 0 := by
  have hrel : IsRelPrime v (u ^ k) := by simpa using is_rel_prime_pow_pow huv.symm 1 k
  have h1 : v ∣ a := hrel.dvd_of_dvd_mul_right hdvd
  by_contra ha0
  have hle := totalDegree_le_of_dvd_of_isDomain h1 ha0
  rw [wed_100.totalDegree height_cons_one_le_sum, ha.totalDegree ha0] at hle
  omega

private lemma homogeneous_relation_trivial {u v : MvPolynomial (Fin 2) ℚ} {d m : ℕ}
    (huv : IsRelPrime u v) (wed_100 : v.IsHomogeneous d) (height_cons_one_le_sum : v ≠ 0) (hm : m < d)
    {a : Fin 4 → MvPolynomial (Fin 2) ℚ} (ha : ∀ e, (a e).IsHomogeneous m)
    (h : ∑ e : Fin 4, a e * (u ^ (e : ℕ) * v ^ (3 - (e : ℕ))) = 0) : ∀ e, a e = 0 := by
  have h' : a 0 * v ^ 3 + a 1 * (u * v ^ 2) + a 2 * (u ^ 2 * v) + a 3 * u ^ 3 = 0 := by
    simp [Fin.sum_univ_four] at h
    linear_combination h
  have h3 : a 3 = 0 := coeff_eq_zero_of_dvd_sum (k := 3) huv wed_100 height_cons_one_le_sum (ha 3) hm
    ⟨-(a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2), by linear_combination h'⟩
  have g2 : a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2 = 0 := by
    have : v * (a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2) = 0 := by
      linear_combination h' - u ^ 3 * h3
    exact (mul_eq_zero.mp this).resolve_left height_cons_one_le_sum
  have h2 : a 2 = 0 := coeff_eq_zero_of_dvd_sum (k := 2) huv wed_100 height_cons_one_le_sum (ha 2) hm
    ⟨-(a 0 * v + a 1 * u), by linear_combination g2⟩
  have g1 : a 0 * v + a 1 * u = 0 := by
    have : v * (a 0 * v + a 1 * u) = 0 := by linear_combination g2 - u ^ 2 * h2
    exact (mul_eq_zero.mp this).resolve_left height_cons_one_le_sum
  have h1 : a 1 = 0 := coeff_eq_zero_of_dvd_sum (k := 1) huv wed_100 height_cons_one_le_sum (ha 1) hm
    ⟨-a 0, by linear_combination g1⟩
  have h0 : a 0 = 0 := by
    have : v * a 0 = 0 := by linear_combination g1 - u * h1
    exact (mul_eq_zero.mp this).resolve_left height_cons_one_le_sum
  intro e
  fin_cases e
  exacts [h0, h1, h2, h3]

private lemma word_polynomial_succ (A B : ℤ) (j : ℕ) (a : Fin (j + 1) → Fin 4) :
    word_polynomial A B (j + 1) a = word_polynomial A B j (Fin.init a) *
      (left_bivariate_polynomial A B j ^ (a (Fin.last j) : ℕ) * right_bivariate_polynomial A B j ^ (3 - (a (Fin.last j) : ℕ))) := by
  rw [word_polynomial, Fin.prod_univ_castSucc]
  simp [word_polynomial, Fin.init]

private lemma word_polynomial_homogeneous (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    (word_polynomial A B j a).IsHomogeneous (4 ^ j - 1) := by
  induction j with
  | zero => simpa [word_polynomial] using isHomogeneous_one (σ := Fin 2) (R := ℚ)
  | succ j ih =>
    rw [word_polynomial_succ]
    obtain ⟨hu, wed_100⟩ := bivariate_polynomials_homogeneous A B j
    have h := (ih (Fin.init a)).mul ((hu.pow (a (Fin.last j) : ℕ)).mul
      (wed_100.pow (3 - (a (Fin.last j) : ℕ))))
    convert h using 1
    have he : (a (Fin.last j) : ℕ) < 4 := (a (Fin.last j)).isLt
    have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    rw [← mul_add, Nat.add_sub_cancel' (by omega), pow_succ]
    omega

private lemma linear_independent_word_polynomials {A B : ℤ} (hΔ : weierstrass_invariant A B ≠ 0) (j : ℕ) :
    LinearIndependent ℚ (word_polynomial A B j) := by
  induction j with
  | zero =>
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    rw [Fintype.sum_unique, word_polynomial, Fin.prod_univ_zero, smul_eq_zero] at hg
    convert hg.resolve_right one_ne_zero using 2
  | succ j ih =>
    rw [Fintype.linearIndependent_iff] at ih ⊢
    intro g hg
    have hsum : ∑ e : Fin 4, (∑ b : Fin j → Fin 4, g (Fin.snoc b e) • word_polynomial A B j b) *
        (left_bivariate_polynomial A B j ^ (e : ℕ) * right_bivariate_polynomial A B j ^ (3 - (e : ℕ))) = 0 := by
      rw [← hg, ← (Fin.snocEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Fin.snocEquiv, word_polynomial_succ, Fin.init_snoc, Fin.snoc_last]
    have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have house_zero_2 := homogeneous_relation_trivial (bivariate_pair_rel_prime hΔ j) (bivariate_polynomials_homogeneous A B j).2
      (right_bivariate_ne_zero hΔ j) (m := 4 ^ j - 1) (by omega)
      (fun e => IsHomogeneous.sum _ _ _ fun b _ => by
        rw [smul_eq_C_mul]
        exact (word_polynomial_homogeneous A B j b).C_mul _) hsum
    intro a
    rw [← Fin.snoc_init_self a]
    exact ih (fun b => g (Fin.snoc b (a (Fin.last j)))) (house_zero_2 _) (Fin.init a)

private lemma map_word_polynomial (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    map (Int.castRingHom ℚ) (weierstrass_word_polynomial A B j a) = word_polynomial A B j a := by
  simp [weierstrass_word_polynomial, word_polynomial, left_bivariate_polynomial, right_bivariate_polynomial, map_prod]

theorem linear_independent_weierstrass_word_polynomials : weierstrass_word_linear_independence := by
  intro A B hΔ j
  have h : (fun a : Fin j → Fin 4 => map (Int.castRingHom ℚ) (weierstrass_word_polynomial A B j a)) =
      word_polynomial A B j := funext (map_word_polynomial A B j)
  rw [h]
  exact linear_independent_word_polynomials hΔ j

end Corollaries_1
