import P.MapNormAdjoinRoot_M33800
import P.NestedCoeffEq_M83573
import P.FgAdjoinAndIsTranscendenceBasis_M04365

noncomputable section
namespace w_arith.D
open Polynomial

variable {K : Type} [Field K]

theorem coeff_coefficient_derivative (u : K[X][X]) (i : ℕ) : (det_eq_vandermonde_sum u).coeff i = derivative (u.coeff i) := by
  simp only [det_eq_vandermonde_sum, Polynomial.sum_def, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem vandermonde_sum_additive (u v : K[X][X]) : det_eq_vandermonde_sum (u + v) = det_eq_vandermonde_sum u + det_eq_vandermonde_sum v := by
  ext1 i; simp [coeff_coefficient_derivative]

theorem vandermonde_operator_on_constants (c : K[X]) : det_eq_vandermonde_sum (C c) = C (derivative c) := by
  ext1 i; rw [coeff_coefficient_derivative, coeff_C, coeff_C]; split_ifs <;> simp

theorem vandermonde_transform_mul_variable (u : K[X][X]) : det_eq_vandermonde_sum (u * X) = det_eq_vandermonde_sum u * X := by
  ext1 i; rcases i with _ | i <;> simp [coeff_coefficient_derivative]

theorem coeff_deriv_mul_const (u : K[X][X]) (c : K[X]) : det_eq_vandermonde_sum (u * C c) = det_eq_vandermonde_sum u * C c + u * C (derivative c) := by
  ext1 i; simp [coeff_coefficient_derivative, coeff_mul_C, derivative_mul]

theorem derivative_tripotent_polynomial (F : OrthogonalTripotentDecomposition K) : derivative (tripotent_polynomial_2 F) = tripotent_polynomial_2 (MvPolynomial.pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [tripotent_polynomial_2]
  | add P Q hP hQ => simp only [tripotent_polynomial_2, map_add, derivative_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [tripotent_polynomial_2, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

theorem derivative_ternary_to_bivariate (P : MvPolynomial (Fin 3) K) : derivative (ternary_to_bivariate_1 P) = ternary_to_bivariate_1 (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [ternary_to_bivariate_1]
  | add P Q hP hQ => simp only [ternary_to_bivariate_1, map_add, derivative_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [ternary_to_bivariate_1, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

theorem coeff_deriv_ternary_to_bivariate (P : MvPolynomial (Fin 3) K) : det_eq_vandermonde_sum (ternary_to_bivariate_1 P) = ternary_to_bivariate_1 (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [ternary_to_bivariate_1, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, vandermonde_operator_on_constants]
  | add P Q hP hQ => simp only [ternary_to_bivariate_1, map_add, vandermonde_sum_additive] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [ternary_to_bivariate_1, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simpa [MvPolynomial.pderiv_X, Pi.single_apply] using hP
    · simp [MvPolynomial.pderiv_X, Pi.single_apply, vandermonde_transform_mul_variable, hP]; ring
    · simp [MvPolynomial.pderiv_X, Pi.single_apply, coeff_deriv_mul_const, hP]; ring

theorem coeff_pderiv_1 (i : Fin 2) (G : (OrthogonalTripotentDecomposition K)[X]) (n : ℕ) : (exists_monic_division_degree_bound i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  simp only [exists_monic_division_degree_bound, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

theorem derivative_dehomogenize (G : (OrthogonalTripotentDecomposition K)[X]) : derivative (dehomogenize_ne_zero_of_is_homogeneous G) = dehomogenize_ne_zero_of_is_homogeneous (derivative G) := by
  simp only [dehomogenize_ne_zero_of_is_homogeneous, derivative_map]

theorem dehomogenize_partial_derivative_1 (G : (OrthogonalTripotentDecomposition K)[X]) : dehomogenize_ne_zero_of_is_homogeneous (exists_monic_division_degree_bound 1 G) = det_eq_vandermonde_sum (dehomogenize_ne_zero_of_is_homogeneous G) := by
  ext1 n; rw [nested_coeff_eq, coeff_coefficient_derivative, nested_coeff_eq, coeff_pderiv_1, derivative_tripotent_polynomial]

theorem coeff_x_mul_derivative {R : Type*} [CommSemiring R] (q : R[X]) (n : ℕ) :
    (X * derivative q).coeff n = n * q.coeff n := by
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

theorem euler_derivative_identity {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) :
    C (MvPolynomial.X 0) * exists_monic_division_degree_bound 0 G + C (MvPolynomial.X 1) * exists_monic_division_degree_bound 1 G + C (a : OrthogonalTripotentDecomposition K) * (X * derivative G) =
      C ((a * N : ℕ) : OrthogonalTripotentDecomposition K) * G := by
  ext1 n
  simp only [coeff_add, coeff_C_mul, coeff_pderiv_1, coeff_x_mul_derivative]
  by_cases hn : n ≤ N
  · have e := (hG.hom n hn).sum_X_mul_pderiv
    rw [Fin.sum_univ_two, nsmul_eq_mul] at e
    have h2 : a * (N - n) + a * n = a * N := by rw [← mul_add, Nat.sub_add_cancel hn]
    have h3 : ((a * (N - n) : ℕ) : OrthogonalTripotentDecomposition K) + (a : OrthogonalTripotentDecomposition K) * n = ((a * N : ℕ) : OrthogonalTripotentDecomposition K) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, h2]
    linear_combination e + G.coeff n * h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp

theorem weighted_euler_identity_3 {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) :
    dehomogenize_ne_zero_of_is_homogeneous (exists_monic_division_degree_bound 0 G) + C X * det_eq_vandermonde_sum (dehomogenize_ne_zero_of_is_homogeneous G) + C (a : K[X]) * (X * derivative (dehomogenize_ne_zero_of_is_homogeneous G)) =
      C ((a * N : ℕ) : K[X]) * dehomogenize_ne_zero_of_is_homogeneous G := by
  have e := congrArg (Polynomial.map (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom) (euler_derivative_identity hG)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ← derivative_map] at e
  rw [← dehomogenize_partial_derivative_1]
  simpa [dehomogenize_ne_zero_of_is_homogeneous] using e

private theorem map_to_trivariate {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (to_trivariate_polynomial G) = to_trivariate_polynomial (G.map (MvPolynomial.map f)) := by
  simp only [to_trivariate_polynomial, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp

theorem trivariate_reduction_eq_dehomogenization (G : (OrthogonalTripotentDecomposition K)[X]) : ternary_to_bivariate_1 (to_trivariate_polynomial G) = dehomogenize_ne_zero_of_is_homogeneous G := by
  rw [ternary_to_bivariate_1, to_trivariate_polynomial, dehomogenize_ne_zero_of_is_homogeneous, Polynomial.map]
  rw [show (MvPolynomial.aeval ![(1 : K[X][X]), X, C X]) (eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom
      (MvPolynomial.X 1) G) = eval₂ ((MvPolynomial.aeval ![(1 : K[X][X]), X, C X]).toRingHom.comp
      (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom) (MvPolynomial.aeval ![(1 : K[X][X]), X, C X] (MvPolynomial.X 1)) G
    from Polynomial.hom_eval₂ _ _ _ _]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [Polynomial.algebraMap_apply]
    · fin_cases i <;> simp
  · simp

theorem weight_zero_1 (a : ℕ) (n : ℤ) : DifferentialHeightData a n (0 : K[X][X]) := fun i h => (h (coeff_zero i)).elim

theorem differential_height_of_entry_bound (a : ℕ) : DifferentialHeightData a 0 (1 : K[X][X]) := by
  intro i hi
  rw [coeff_one] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h; simp
  · exact (hi rfl).elim

theorem fixed_or_fixed_iff_ad_eigenvalue {a : ℕ} {n : ℤ} {u : K[X][X]} :
    DifferentialHeightData a n u ↔ ∀ i j, (u.coeff i).coeff j ≠ 0 → (j + a * i : ℤ) ≤ n := by
  constructor
  · intro h i j hij
    have hi : u.coeff i ≠ 0 := fun e => hij (by rw [e, coeff_zero])
    have h1 := h i hi
    have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast le_natDegree_of_ne_zero hij
    linarith
  · intro h i hi
    exact h i _ (leadingCoeff_ne_zero.mpr hi)

theorem differential_height_const_mul {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : DifferentialHeightData a n u) (c : K[X]) : DifferentialHeightData a (n + c.natDegree) (C c * u) := by
  intro i hi
  rw [coeff_C_mul] at hi ⊢
  have h1 := hu i (right_ne_zero_of_mul hi)
  have h2 : ((c * u.coeff i).natDegree : ℤ) ≤ c.natDegree + (u.coeff i).natDegree := by
    exact_mod_cast natDegree_mul_le
  linarith

theorem differential_height_block_diagonal (h0 : number_field_polynomial_hypothesis_1) {a : ℕ} {n : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K[X][X])
    (hf : ∀ i ∈ s, DifferentialHeightData a n (f i)) : DifferentialHeightData a n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (DifferentialHeightData a n) (fun u v hu wed_100 => ((h0 K a).2.1 n u v hu wed_100).1) (weight_zero_1 a n) hf

theorem eigenvalue_shift_of_pow (h0 : number_field_polynomial_hypothesis_1) {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : DifferentialHeightData a n u) (k : ℕ) : DifferentialHeightData a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using differential_height_of_entry_bound (K := K) a
  | succ k ih =>
    rw [pow_succ]
    have := (h0 K a).1 _ _ _ _ ih hu
    convert this using 1; push_cast; ring

theorem dehomogenize_height_bound {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) : DifferentialHeightData a (a * N) (dehomogenize_ne_zero_of_is_homogeneous G) := by
  intro i hi
  rw [nested_coeff_eq] at hi ⊢
  by_cases nonnegative_scale_3 : i ≤ N
  · have h1 := nat_degree_tripotent_polynomial_le (hG.hom i nonnegative_scale_3)
    have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel nonnegative_scale_3]
    have h3 : ((tripotent_polynomial_2 (G.coeff i)).natDegree : ℤ) + a * i ≤ ((a * (N - i) + a * i : ℕ) : ℤ) := by
      push_cast; exact_mod_cast Nat.add_le_add_right h1 _
    rw [h2] at h3; exact_mod_cast h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hi; exact (hi (by simp [tripotent_polynomial_2])).elim

theorem ternary_to_bivariate_eq_sum_1 (P : MvPolynomial (Fin 3) K) :
    ternary_to_bivariate_1 P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 2) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [ternary_to_bivariate_1, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

theorem weighted_degree_bound_of_homogeneous {a e : ℕ} {P : MvPolynomial (Fin 3) K} (hP : P.IsWeightedHomogeneous (analytic_tensor_entry a) e) :
    DifferentialHeightData a e (ternary_to_bivariate_1 P) := by
  rw [fixed_or_fixed_iff_ad_eigenvalue]
  intro i j hij
  rw [ternary_to_bivariate_eq_sum_1, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  by_cases h1 : m 1 ≤ i
  · rw [if_pos h1] at hm0
    split_ifs at hm0 with h2
    · rw [coeff_C_mul_X_pow] at hm0
      split_ifs at hm0 with h3
      · have hw := hP (MvPolynomial.mem_support_iff.mp hm)
        simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, analytic_tensor_entry] at hw
        have hi : i = m 1 := by omega
        subst hi h3
        have : m 2 + a * m 1 ≤ e := by rw [← hw]; nlinarith
        exact_mod_cast this
      · exact (hm0 rfl).elim
    · exact (hm0 (by simp)).elim
  · rw [if_neg h1] at hm0; exact (hm0 (by simp)).elim

def monic_polynomial_transform (G : K[X][X]) (hG : G.Monic) : K[X][X] :=
  ∑ k ∈ Finset.range G.natDegree, C (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1)) *
      derivative G ^ k

theorem minpoly_derivative_remainder_identity (G : K[X][X]) (hG : G.Monic) :
    G ∣ C (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))) - monic_polynomial_transform G hG * derivative G := by
  rw [← AdjoinRoot.mk_eq_zero]
  set B := (AdjoinRoot.powerBasis' hG).basis
  set x := AdjoinRoot.mk G (derivative G)
  set χ := (Algebra.leftMulMatrix B x).charpoly
  have h_loc_15655 : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective B
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  have exists_weighted_homogeneous_monic_relation : χ.natDegree = G.natDegree := by rw [Matrix.charpoly_natDegree_eq_dim]; simp [B]
  have hnorm : Algebra.norm K[X] x = (-1) ^ G.natDegree * χ.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det B, Matrix.det_eq_sign_charpoly_coeff]; simp [B, χ]
  rw [aeval_eq_sum_range, exists_weighted_homogeneous_monic_relation, Finset.sum_range_succ', pow_zero, ← Algebra.algebraMap_eq_smul_one] at h_loc_15655
  have hb : AdjoinRoot.mk G (monic_polynomial_transform G hG) * x =
      (-1) ^ (G.natDegree + 1) * ∑ k ∈ Finset.range G.natDegree, χ.coeff (k + 1) • x ^ (k + 1) := by
    rw [monic_polynomial_transform, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq, x, χ, B, pow_succ]
    ring
  rw [map_sub, map_mul, hb, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, hnorm, map_mul, map_pow, map_neg, map_one]
  linear_combination (-1 : AdjoinRoot G) ^ G.natDegree * h_loc_15655

theorem monic_transform_height_bound (h0 : number_field_polynomial_hypothesis_1) (h_loc_23187 : nat_degree_charpoly_coeff_left_mul_le) {a N : ℕ} {G : K[X][X]} (hG : G.Monic) (exists_weighted_homogeneous_monic_relation : G.natDegree = N)
    (hN : 1 ≤ N) (hw : DifferentialHeightData a (a * N) G) : DifferentialHeightData a (a * (N - 1) * (N - 1)) (monic_polynomial_transform G hG) := by
  have hw' : DifferentialHeightData a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : DifferentialHeightData a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    have := (h0 K a).2.2.2.2.1 _ _ hw
    convert this using 1; push_cast [Nat.cast_sub hN]; ring
  refine differential_height_block_diagonal h0 _ _ fun k hk => ?_
  rw [Finset.mem_range, exists_weighted_homogeneous_monic_relation] at hk
  have hc := differential_height_const_mul (eigenvalue_shift_of_pow h0 hd k) (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1))
  refine (h0 K a).2.2.1 _ _ _ ?_ hc
  have h1 := h_loc_23187 K a N (a * (N - 1)) G (derivative G) hG exists_weighted_homogeneous_monic_relation hw' hd (N - 1 - k) (by omega)
  rw [show N - (N - 1 - k) = k + 1 by omega] at h1
  have h2 := (natDegree_C_mul_le ((-1 : K) ^ (G.natDegree + 1)) _).trans h1
  have e1 : k * (a * (N - 1)) + (N - 1 - k) * (a * (N - 1)) = (N - 1) * (a * (N - 1)) := by
    rw [← add_mul]; congr 1; omega
  have h3 : k * (a * (N - 1)) + (C ((-1 : K) ^ (G.natDegree + 1)) *
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff
        (k + 1)).natDegree ≤ (N - 1) * (a * (N - 1)) := e1 ▸ Nat.add_le_add_left h2 _
  have h4 := (Nat.cast_le (α := ℤ)).mpr h3
  push_cast [Nat.cast_sub hN] at h4 ⊢
  linarith

theorem nat_cast_add_one_homogeneous (n : ℕ) : ((n : OrthogonalTripotentDecomposition K) + 1).IsHomogeneous 0 := by
  simpa using MvPolynomial.isHomogeneous_C (Fin 2) ((n : K) + 1)

theorem derivative_coeff_homogeneous_1 {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have := (hG.hom (i + 1) hi).mul (nat_cast_add_one_homogeneous (K := K) i)
    convert this using 1
    rw [← mul_tsub, add_zero, show N - 1 - i = N - (i + 1) by omega]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem derivative_coeff_eq_zero_of_le {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) {i : ℕ}
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have := lt_of_mul_lt_mul_left hi (Nat.zero_le a)
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem coeff_directional_derivative (G : (OrthogonalTripotentDecomposition K)[X]) (α β : K) (lam : OrthogonalTripotentDecomposition K) (i : ℕ) :
    (specialize_bivariate_coeffs_2 G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) + lam * (G.coeff (i + 1) * ((i : OrthogonalTripotentDecomposition K) + 1)) := by
  simp [specialize_bivariate_coeffs_2, coeff_pderiv_1, coeff_derivative]

theorem specialize_coeff_eq_zero {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) (α β : K) (lam : OrthogonalTripotentDecomposition K) {i : ℕ}
    (hi : N ≤ i) : (specialize_bivariate_coeffs_2 G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | h
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h)]; simp⟩
    · subst h; exact ⟨1, by rw [← hG.deg, hG.monic.coeff_natDegree]; simp⟩
  rw [coeff_directional_derivative, coeff_eq_zero_of_natDegree_lt (p := G) (n := i + 1) (by rw [hG.deg]; omega), hc]
  simp

theorem specialized_coeff_homogeneous_1 {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) (ha : 1 ≤ a) (α β : K)
    {lam : OrthogonalTripotentDecomposition K} (homogeneous_pred : lam.IsHomogeneous (a - 1)) (i : ℕ) :
    ((specialize_bivariate_coeffs_2 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - (i + 1)) = a * N - a * (i + 1) := mul_tsub a N (i + 1)
    have spe_100 : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a hi
    rw [mul_add, mul_one] at e2 spe_100
    have t1 := (MvPolynomial.isHomogeneous_C (Fin 2) α).mul (MvPolynomial.IsHomogeneous.pderiv (i := 0) (hG.hom i hi.le))
    have t2 := (MvPolynomial.isHomogeneous_C (Fin 2) β).mul (MvPolynomial.IsHomogeneous.pderiv (i := 1) (hG.hom i hi.le))
    have matrix_submodule_bound_combined := homogeneous_pred.mul ((hG.hom (i + 1) hi).mul (nat_cast_add_one_homogeneous (K := K) i))
    rw [e1] at t1 t2
    rw [e2] at matrix_submodule_bound_combined
    rw [coeff_directional_derivative]
    generalize a * N = P at *
    generalize a * i = Q at *
    rw [show 0 + (P - Q - 1) = P - 1 - Q by omega] at t1 t2
    rw [show a - 1 + (P - (Q + a) + 0) = P - 1 - Q by omega] at matrix_submodule_bound_combined
    exact (t1.add t2).add matrix_submodule_bound_combined
  · rw [specialize_coeff_eq_zero hG α β lam (by omega)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem specialized_coeff_zero_of_degree_lt {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) (ha : 1 ≤ a) (α β : K) (lam : OrthogonalTripotentDecomposition K)
    {i : ℕ} (hi : a * N - 1 < a * i) : (specialize_bivariate_coeffs_2 G α β lam).coeff i = 0 := by
  refine specialize_coeff_eq_zero hG α β lam (not_lt.mp fun h => ?_)
  have spe_100 : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a h
  rw [mul_add, mul_one] at spe_100
  generalize a * N = P at *
  generalize a * i = Q at *
  omega

theorem dehomogenize_directional_derivative (G : (OrthogonalTripotentDecomposition K)[X]) (α β : K) (lam : OrthogonalTripotentDecomposition K) :
    dehomogenize_ne_zero_of_is_homogeneous (specialize_bivariate_coeffs_2 G α β lam) = C (C α) * dehomogenize_ne_zero_of_is_homogeneous (exists_monic_division_degree_bound 0 G) + C (C β) * det_eq_vandermonde_sum (dehomogenize_ne_zero_of_is_homogeneous G) + C (tripotent_polynomial_2 lam) * derivative (dehomogenize_ne_zero_of_is_homogeneous G) := by
  rw [← dehomogenize_partial_derivative_1, derivative_dehomogenize]
  simp [specialize_bivariate_coeffs_2, dehomogenize_ne_zero_of_is_homogeneous, tripotent_polynomial_2, Polynomial.map_add, Polynomial.map_mul, Polynomial.algebraMap_apply]

theorem homogeneous_of_weighted_coeff_bounds (h0 : number_field_polynomial_hypothesis_1) (h_loc_23187 : nat_degree_charpoly_coeff_left_mul_le)
    (hres : ∀ {K : Type} [Field K] {a N w : ℕ} {G H : (OrthogonalTripotentDecomposition K)[X]}, CommonFormallyEtaleHypersurfaceChart a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
        (exists_residue_specialization G H).IsHomogeneous (N * w)) : polynomial_specialization_condition_1 := by
  intro p _ K _ _ _ a N chart_arithmetic_condition C0 hL
  obtain ⟨α, β, lam, hd⟩ := hL.data
  have hF := hd.form
  have hm := dehomogenize_monic hF
  have exists_weighted_homogeneous_monic_relation := degree_dehomogenize hF
  have ha := hd.a1
  have hN2 := hd.N2
  have hD := hres hF (derivative_coeff_homogeneous_1 hF) (fun i hi => derivative_coeff_eq_zero_of_le hF hi)
  have hΦ := hres hF (specialized_coeff_homogeneous_1 hF ha α β hd.homogeneous_pred) (fun i hi => specialized_coeff_zero_of_degree_lt hF ha α β lam hi)
  have hnorm : tripotent_polynomial_2 (exists_residue_specialization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)) (derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)))) =
      Algebra.norm K[X] (AdjoinRoot.mk (dehomogenize_ne_zero_of_is_homogeneous (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)))
        (derivative (dehomogenize_ne_zero_of_is_homogeneous (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))))) := by
    rw [derivative_dehomogenize]; exact map_norm_adjoin_root_1 (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
  have h_le_6955 : (tripotent_polynomial_2 (exists_residue_specialization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)) (derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))))).natDegree =
      a * N * (N - 1) := by
    rw [nat_degree_of_nonzero_at_infinity hD hL.residue_specialization_eval_ne_zero]; ring
  have hpos : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  refine ⟨monic_polynomial_transform _ hm, ?_⟩
  refine ⟨ha, hN2, hm, exists_weighted_homogeneous_monic_relation, dehomogenize_height_bound hF, irreducible_dehomogenization hF hd.minimal_relation_of_independent_eval, hnorm, h_le_6955,
    monic_transform_height_bound h0 h_loc_23187 hm exists_weighted_homogeneous_monic_relation (by omega) (dehomogenize_height_bound hF), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnorm]; exact minpoly_derivative_remainder_identity _ hm
  · have := weighted_degree_bound_of_homogeneous hL.hom
    convert this using 1; push_cast; ring
  · have h1 : ternary_to_bivariate_1 (MvPolynomial.pderiv 1 (to_trivariate_polynomial (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)))) =
        derivative (dehomogenize_ne_zero_of_is_homogeneous (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))) := by rw [← derivative_ternary_to_bivariate, trivariate_reduction_eq_dehomogenization]
    have h2 := trivariate_reduction_eq_dehomogenization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))
    have h3 : ternary_to_bivariate_1 (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by simp [ternary_to_bivariate_1]
    rw [derivative_ternary_to_bivariate, hL.bounded_relation_complexity_of_projection 1, map_to_trivariate]
    simp only [ternary_to_bivariate_1] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3]
  · have h1 : ternary_to_bivariate_1 (MvPolynomial.pderiv 2 (to_trivariate_polynomial (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)))) =
        det_eq_vandermonde_sum (dehomogenize_ne_zero_of_is_homogeneous (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))) := by rw [← coeff_deriv_ternary_to_bivariate, trivariate_reduction_eq_dehomogenization]
    have h2 := trivariate_reduction_eq_dehomogenization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))
    have h3 : ternary_to_bivariate_1 (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) = C X := by simp [ternary_to_bivariate_1]
    rw [coeff_deriv_ternary_to_bivariate, hL.bounded_relation_complexity_of_projection 2, map_to_trivariate]
    simp only [ternary_to_bivariate_1] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3, sum_vanishes_iff_on_uniqueness_sets]
  · refine ⟨C (tripotent_polynomial_2 lam) - C (C ((a : K) * α)) * X, C (C β - C α * X), fun h hΔ h_analytic_55 => ?_⟩
    have key : AdjoinRoot.mk (dehomogenize_ne_zero_of_is_homogeneous (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)))
        ((C (tripotent_polynomial_2 lam) - C (C ((a : K) * α)) * X) * derivative (dehomogenize_ne_zero_of_is_homogeneous (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))) +
          C (C β - C α * X) * det_eq_vandermonde_sum (dehomogenize_ne_zero_of_is_homogeneous (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)))) =
        AdjoinRoot.mk (dehomogenize_ne_zero_of_is_homogeneous (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1))) (dehomogenize_ne_zero_of_is_homogeneous (specialize_bivariate_coeffs_2 (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)) α β lam)) := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨C (C (-(((a * N : ℕ) : K) * α))), ?_⟩
      have e := weighted_euler_identity_3 hF
      rw [dehomogenize_directional_derivative]
      simp only [map_mul, map_sub, map_neg, map_natCast] at e ⊢
      push_cast at e ⊢
      linear_combination (-(C (C α) : K[X][X])) * e
    have hn2 : tripotent_polynomial_2 (exists_residue_specialization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)) (specialize_bivariate_coeffs_2 (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)) α β lam)) =
        Algebra.norm K[X] (AdjoinRoot.mk (dehomogenize_ne_zero_of_is_homogeneous (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)))
          (dehomogenize_ne_zero_of_is_homogeneous (specialize_bivariate_coeffs_2 (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)) α β lam))) :=
      map_norm_adjoin_root_1 (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
    rw [key, ← hn2] at h_analytic_55
    have hD0 : tripotent_polynomial_2 (exists_residue_specialization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)) (derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff_1)))) ≠ 0 := by
      intro e; rw [e, natDegree_zero] at h_le_6955; omega
    have h_loc_23187 : h ≠ 0 := by rintro rfl; exact hD0 (zero_dvd_iff.mp hΔ)
    have := hd.R (induced_element_map h.natDegree h) (homogenize_dvd_of_dehomogenize_dvd hD hΔ) (homogenize_dvd_of_dehomogenize_dvd hΦ h_analytic_55)
    rwa [total_degree_homogenize h_loc_23187] at this

theorem polynomial_condition_of_number_field_1 (h0 : number_field_polynomial_hypothesis_1) (h_loc_23187 : nat_degree_charpoly_coeff_left_mul_le) : polynomial_specialization_condition_1 :=
  homogeneous_of_weighted_coeff_bounds h0 h_loc_23187 fun hG hH h_le_7456 => residue_specialization_homogeneous hG hH h_le_7456

end w_arith.D
