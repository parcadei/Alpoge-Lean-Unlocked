import P.OptionalVariableCoefficientFormula_M27491
import P.FgAdjoinAndIsTranscendenceBasis_M52566
import P.FgAdjoinAndIsTranscendenceBasis_M51297
import P.LeftMulMatrixEqRemainderCoeff_M78197

noncomputable section
namespace ExplicitBounds_1.Curves_1
open Polynomial

variable {K : Type} [Field K]

theorem coeff_bivariate_transform (u : K[X][X]) (i : ℕ) : (differentiate_coefficients u).coeff i = derivative (u.coeff i) := by
  simp only [differentiate_coefficients, Polynomial.sum_def, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem bivariate_transform_add (u v : K[X][X]) : differentiate_coefficients (u + v) = differentiate_coefficients u + differentiate_coefficients v := by
  ext1 i; simp [coeff_bivariate_transform]

private theorem coeff_derivation_const (c : K[X]) : differentiate_coefficients (C c) = C (derivative c) := by
  ext1 i; rw [coeff_bivariate_transform, coeff_C, coeff_C]; split_ifs <;> simp

private theorem bivariate_transform_mul_var (u : K[X][X]) : differentiate_coefficients (u * X) = differentiate_coefficients u * X := by
  ext1 i; rcases i with _ | i <;> simp [coeff_bivariate_transform]

private theorem bivariate_transform_mul_constant (u : K[X][X]) (c : K[X]) :
    differentiate_coefficients (u * C c) = differentiate_coefficients u * C c + u * C (derivative c) := by
  ext1 i; simp [coeff_bivariate_transform, coeff_mul_C, derivative_mul]

private theorem derivative_tripotent_polynomial_1 (F : w_arith.D.OrthogonalTripotentDecomposition K) :
    derivative (tripotent_polynomial F) = tripotent_polynomial (MvPolynomial.pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [tripotent_polynomial]
  | add P Q hP hQ => simp only [tripotent_polynomial, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [tripotent_polynomial, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul,
      map_add] at *
    rw [hP]
    fin_cases j
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]; ring

private theorem derivative_ternary_to_bivariate_1 (P : MvPolynomial (Fin 3) K) :
    derivative (ternary_to_bivariate P) = ternary_to_bivariate (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [ternary_to_bivariate]
  | add P Q hP hQ => simp only [ternary_to_bivariate, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [ternary_to_bivariate, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul,
      map_add] at *
    rw [hP]
    fin_cases j
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]; ring
    · simp [MvPolynomial.pderiv_X]; ring

private theorem transform_ternary_to_bivariate (P : MvPolynomial (Fin 3) K) :
    differentiate_coefficients (ternary_to_bivariate P) = ternary_to_bivariate (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [ternary_to_bivariate, Polynomial.algebraMap_apply, coeff_derivation_const]
  | add P Q hP hQ => simp only [ternary_to_bivariate, map_add, bivariate_transform_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [ternary_to_bivariate, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simpa [MvPolynomial.pderiv_X] using hP
    · simp [MvPolynomial.pderiv_X, bivariate_transform_mul_var, hP]; ring
    · simp [MvPolynomial.pderiv_X, bivariate_transform_mul_constant, hP]; ring

theorem coeff_partial_derivation (i : Fin 2) (G : (w_arith.D.OrthogonalTripotentDecomposition K)[X]) (n : ℕ) : (w_arith.D.exists_monic_division_degree_bound i G).coeff n
    = MvPolynomial.pderiv i (G.coeff n) := by
  simp only [w_arith.D.exists_monic_division_degree_bound, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

private theorem derivative_atlas_endomorphism (G : (w_arith.D.OrthogonalTripotentDecomposition K)[X]) :
    derivative (atlas_endomorphism G) = atlas_endomorphism (derivative G) := by
  simp only [atlas_endomorphism, derivative_map]

private theorem atlas_endomorphism_partial_derivative (G : (w_arith.D.OrthogonalTripotentDecomposition K)[X]) :
    atlas_endomorphism (w_arith.D.exists_monic_division_degree_bound 1 G) = differentiate_coefficients (atlas_endomorphism G) := by
  ext1 n
  rw [optional_variable_coefficient_formula, coeff_bivariate_transform, optional_variable_coefficient_formula, coeff_partial_derivation,
    derivative_tripotent_polynomial_1]

private theorem coeff_x_mul_derivative {R : Type*} [CommSemiring R] (q : R[X]) (n : ℕ) :
    (X * derivative q).coeff n = n * q.coeff n := by
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

private theorem polynomial_derivative_identity {a N : ℕ} {G : (w_arith.D.OrthogonalTripotentDecomposition K)[X]} (hG : w_arith.D.CommonFormallyEtaleHypersurfaceChart a N G) :
    C (MvPolynomial.X 0) * w_arith.D.exists_monic_division_degree_bound 0 G + C (MvPolynomial.X 1) * w_arith.D.exists_monic_division_degree_bound 1 G +
      C (a : w_arith.D.OrthogonalTripotentDecomposition K) * (X * derivative G) = C ((a * N : ℕ) : w_arith.D.OrthogonalTripotentDecomposition K) * G := by
  ext1 n
  simp only [coeff_add, coeff_C_mul, coeff_partial_derivation, coeff_x_mul_derivative]
  by_cases hn : n ≤ N
  · have e := (hG.hom n hn).sum_X_mul_pderiv
    rw [Fin.sum_univ_two, nsmul_eq_mul] at e
    have h : ((a * (N - n) : ℕ) : w_arith.D.OrthogonalTripotentDecomposition K) + (a : w_arith.D.OrthogonalTripotentDecomposition K) * n = ((a * N : ℕ) :
        w_arith.D.OrthogonalTripotentDecomposition K) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, ← mul_add, Nat.sub_add_cancel hn]
    linear_combination e + G.coeff n * h
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp

private theorem weighted_euler_identity_2 {a N : ℕ} {G : (w_arith.D.OrthogonalTripotentDecomposition K)[X]}
    (hG : w_arith.D.CommonFormallyEtaleHypersurfaceChart a N G) :
    atlas_endomorphism (w_arith.D.exists_monic_division_degree_bound 0 G) + C X * differentiate_coefficients (atlas_endomorphism G) +
      C (a : K[X]) * (X * derivative (atlas_endomorphism G)) =
      C ((a * N : ℕ) : K[X]) * atlas_endomorphism G := by
  have e := congrArg (Polynomial.map (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom)
    (polynomial_derivative_identity hG)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    ← derivative_map] at e
  rw [← atlas_endomorphism_partial_derivative]
  simpa [atlas_endomorphism] using e

private theorem map_flatten_trivariate {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (flatten_trivariate G) = flatten_trivariate (G.map (MvPolynomial.map f)) := by
  simp only [flatten_trivariate, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp

private theorem flatten_trivariate_spec (G : (w_arith.D.OrthogonalTripotentDecomposition K)[X]) :
    ternary_to_bivariate (flatten_trivariate G) = atlas_endomorphism G := by
  change (MvPolynomial.aeval _).toRingHom (eval₂ _ _ G) = _
  rw [atlas_endomorphism, Polynomial.map, Polynomial.hom_eval₂]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [Polynomial.algebraMap_apply]
    · fin_cases i <;> simp
  · simp

private theorem weighted_bound_iff_coeff {a : ℕ} {n : ℤ} {u : K[X][X]} :
    iterated_polynomial_condition_1 a n u ↔ ∀ i j, (u.coeff i).coeff j ≠ 0 → (j + a * i : ℤ) ≤ n := by
  refine ⟨fun h i j hij => ?_, fun h i hi => h i _ (leadingCoeff_ne_zero.mpr hi)⟩
  have h1 := h i fun e => hij (by rw [e, coeff_zero])
  have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast le_natDegree_of_ne_zero hij
  linarith

private theorem weighted_bound_constant_mul {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : iterated_polynomial_condition_1 a n u) (c : K[X]) :
    iterated_polynomial_condition_1 a (n + c.natDegree) (C c * u) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using iterated_polynomial_condition_1.exists_bounded_local_ideal_expansion (K := K) (a := a) _
  · exact (iterated_polynomial_condition_1.height_const_mul_iff hc).mpr hu

private theorem weighted_bound_sum_1 {a : ℕ} {n : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K[X][X])
    (hf : ∀ i ∈ s, iterated_polynomial_condition_1 a n (f i)) : iterated_polynomial_condition_1 a n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (iterated_polynomial_condition_1 a n) (fun _ _ => iterated_polynomial_condition_1.add) (iterated_polynomial_condition_1.exists_bounded_local_ideal_expansion n) hf

private theorem polynomial_ideal_pow {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : iterated_polynomial_condition_1 a n u) (k : ℕ) :
    iterated_polynomial_condition_1 a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using iterated_polynomial_condition_1.abs_monomial_le_sup_pow (K := K) (a := a) 0 0
  | succ k ih => rw [pow_succ]; convert ih.mul hu using 1; push_cast; ring

private theorem atlas_endomorphism_ideal_condition {a N : ℕ} {G : (w_arith.D.OrthogonalTripotentDecomposition K)[X]}
    (hG : w_arith.D.CommonFormallyEtaleHypersurfaceChart a N G) : iterated_polynomial_condition_1 a (a * N) (atlas_endomorphism G) := by
  intro i hi
  rw [optional_variable_coefficient_formula] at hi ⊢
  by_cases nonnegative_scale_3 : i ≤ N
  · have h1 := nat_degree_tripotent_polynomial_le_1 (hG.hom i nonnegative_scale_3)
    have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel nonnegative_scale_3]
    have h3 : ((tripotent_polynomial (G.coeff i)).natDegree + a * i : ℕ) ≤ a * N := by omega
    exact_mod_cast h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hi
    exact (hi (by simp [tripotent_polynomial])).elim

private theorem ternary_to_bivariate_eq_sum (P : MvPolynomial (Fin 3) K) :
    ternary_to_bivariate P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 2) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [ternary_to_bivariate, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

private theorem weighted_bound_of_ternary_homogeneous {a e : ℕ} {P : MvPolynomial (Fin 3) K}
    (hP : P.IsWeightedHomogeneous (ternary_exponent a) e) : iterated_polynomial_condition_1 a e (ternary_to_bivariate P) := by
  rw [weighted_bound_iff_coeff]
  intro i j hij
  rw [ternary_to_bivariate_eq_sum, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  split_ifs at hm0 with h1 h2
  · rw [coeff_C_mul_X_pow] at hm0
    split_ifs at hm0 with h3
    · have : m 2 + a * m 1 ≤ e := by
        rw [← hP (MvPolynomial.mem_support_iff.mp hm)]
        simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, ternary_exponent]
        nlinarith
      obtain rfl : i = m 1 := by omega
      subst h3
      exact_mod_cast this
    · exact (hm0 rfl).elim
  · exact (hm0 (coeff_zero j)).elim
  · exact (hm0 (coeff_zero j)).elim

private def monic_polynomial_transform (G : K[X][X]) (hG : G.Monic) : K[X][X] :=
  ∑ k ∈ Finset.range G.natDegree, C (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis
      (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1)) * derivative G ^ k

private theorem minpoly_derivative_remainder_identity (G : K[X][X]) (hG : G.Monic) :
    G ∣ C (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))) -
      monic_polynomial_transform G hG * derivative G := by
  rw [← AdjoinRoot.mk_eq_zero]
  set B := (AdjoinRoot.powerBasis' hG).basis
  set x := AdjoinRoot.mk G (derivative G)
  set χ := (Algebra.leftMulMatrix B x).charpoly
  have h_loc_15655 : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective B
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  have exists_weighted_homogeneous_monic_relation : χ.natDegree = G.natDegree := by rw [Matrix.charpoly_natDegree_eq_dim]; simp
  have hnorm : Algebra.norm K[X] x = (-1) ^ G.natDegree * χ.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det B, Matrix.det_eq_sign_charpoly_coeff]; simp [χ]
  rw [aeval_eq_sum_range, exists_weighted_homogeneous_monic_relation, Finset.sum_range_succ', pow_zero,
    ← Algebra.algebraMap_eq_smul_one] at h_loc_15655
  have hb : AdjoinRoot.mk G (monic_polynomial_transform G hG) * x =
      (-1) ^ (G.natDegree + 1) * ∑ k ∈ Finset.range G.natDegree, χ.coeff (k + 1) • x ^ (k + 1) := by
    rw [monic_polynomial_transform, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq, x, χ, B, pow_succ]
    ring
  rw [map_sub, map_mul, hb, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, hnorm, map_mul, map_pow,
    map_neg, map_one]
  linear_combination (-1 : AdjoinRoot G) ^ G.natDegree * h_loc_15655

private theorem weighted_bound_monic_matrix {a N : ℕ} {G : K[X][X]} (hG : G.Monic)
    (exists_weighted_homogeneous_monic_relation : G.natDegree = N) (hN : 1 ≤ N) (hw : iterated_polynomial_condition_1 a (a * N) G) :
    iterated_polynomial_condition_1 a (a * (N - 1) * (N - 1)) (monic_polynomial_transform G hG) := by
  have hw' : iterated_polynomial_condition_1 a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : iterated_polynomial_condition_1 a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    convert hw.derivative_size_le_iterate using 1; push_cast [Nat.cast_sub hN]; ring
  refine weighted_bound_sum_1 _ _ fun k hk => ?_
  rw [Finset.mem_range, exists_weighted_homogeneous_monic_relation] at hk
  refine iterated_polynomial_condition_1.mono ?_ (weighted_bound_constant_mul (polynomial_ideal_pow hd k) _)
  have h1 := left_mul_matrix_entry_bound hG exists_weighted_homogeneous_monic_relation hw' hd (i := N - 1 - k) (by omega)
  rw [show N - (N - 1 - k) = k + 1 by omega] at h1
  have h2 := (natDegree_C_mul_le ((-1 : K) ^ (G.natDegree + 1)) _).trans h1
  have e1 : k * (a * (N - 1)) + (N - 1 - k) * (a * (N - 1)) = (N - 1) * (a * (N - 1)) := by
    rw [← add_mul]; congr 1; omega
  have h3 := (Nat.cast_le (α := ℤ)).mpr (e1 ▸ Nat.add_le_add_left h2 (k * (a * (N - 1))))
  push_cast [Nat.cast_sub hN] at h3 ⊢
  linarith

private theorem nat_cast_add_one_homogeneous (n : ℕ) :
    ((n : w_arith.D.OrthogonalTripotentDecomposition K) + 1).IsHomogeneous 0 := by
  simpa using MvPolynomial.isHomogeneous_C (Fin 2) ((n : K) + 1)

theorem derivative_coeff_homogeneous_1 {a N : ℕ} {G : (w_arith.D.OrthogonalTripotentDecomposition K)[X]}
    (hG : w_arith.D.CommonFormallyEtaleHypersurfaceChart a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · convert (hG.hom (i + 1) hi).mul (nat_cast_add_one_homogeneous (K := K) i)
      using 1
    rw [← mul_tsub, add_zero, show N - 1 - i = N - (i + 1) by omega]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem derivative_coeff_eq_zero_of_le {a N : ℕ} {G : (w_arith.D.OrthogonalTripotentDecomposition K)[X]} (hG : w_arith.D.CommonFormallyEtaleHypersurfaceChart a N G)
    {i : ℕ} (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have := lt_of_mul_lt_mul_left hi (Nat.zero_le a)
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem specialized_coeff_partial_formula (G : (w_arith.D.OrthogonalTripotentDecomposition K)[X]) (α β : K) (lam : w_arith.D.OrthogonalTripotentDecomposition K) (i : ℕ) :
    (w_arith.D.specialize_bivariate_coeffs_2 G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) + lam * (G.coeff (i + 1) *
        ((i : w_arith.D.OrthogonalTripotentDecomposition K) + 1)) := by
  simp [w_arith.D.specialize_bivariate_coeffs_2, coeff_partial_derivation, coeff_derivative]

private theorem specialized_coeff_eq_zero_of_ge {a N : ℕ} {G : (w_arith.D.OrthogonalTripotentDecomposition K)[X]}
    (hG : w_arith.D.CommonFormallyEtaleHypersurfaceChart a N G) (α β : K) (lam : w_arith.D.OrthogonalTripotentDecomposition K) {i : ℕ} (hi : N ≤ i) :
    (w_arith.D.specialize_bivariate_coeffs_2 G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | rfl
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h)]; simp⟩
    · exact ⟨1, by rw [← hG.deg, hG.monic.coeff_natDegree]; simp⟩
  rw [specialized_coeff_partial_formula, coeff_eq_zero_of_natDegree_lt (p := G) (n := i + 1)
    (by rw [hG.deg]; omega), hc]
  simp

private theorem specialized_coeff_homogeneous_2 {a N : ℕ} {G : (w_arith.D.OrthogonalTripotentDecomposition K)[X]}
    (hG : w_arith.D.CommonFormallyEtaleHypersurfaceChart a N G) (ha : 1 ≤ a) (α β : K) {lam : w_arith.D.OrthogonalTripotentDecomposition K}
    (homogeneous_pred : lam.IsHomogeneous (a - 1)) (i : ℕ) :
    ((w_arith.D.specialize_bivariate_coeffs_2 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - (i + 1)) = a * N - a * (i + 1) := mul_tsub a N (i + 1)
    have spe_100 : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a hi
    rw [mul_add, mul_one] at e2 spe_100
    have t1 := (MvPolynomial.isHomogeneous_C (Fin 2) α).mul
      ((hG.hom i hi.le).pderiv (i := 0))
    have t2 := (MvPolynomial.isHomogeneous_C (Fin 2) β).mul
      ((hG.hom i hi.le).pderiv (i := 1))
    have matrix_submodule_bound_combined := homogeneous_pred.mul ((hG.hom (i + 1) hi).mul
      (nat_cast_add_one_homogeneous (K := K) i))
    rw [e1] at t1 t2
    rw [e2] at matrix_submodule_bound_combined
    rw [specialized_coeff_partial_formula]
    generalize a * N = P at *
    generalize a * i = Q at *
    rw [show 0 + (P - Q - 1) = P - 1 - Q by omega] at t1 t2
    rw [show a - 1 + (P - (Q + a) + 0) = P - 1 - Q by omega] at matrix_submodule_bound_combined
    exact (t1.add t2).add matrix_submodule_bound_combined
  · rw [specialized_coeff_eq_zero_of_ge hG α β lam (by omega)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem specialized_coeff_eq_zero {a N : ℕ} {G : (w_arith.D.OrthogonalTripotentDecomposition K)[X]}
    (hG : w_arith.D.CommonFormallyEtaleHypersurfaceChart a N G) (ha : 1 ≤ a) (α β : K) (lam : w_arith.D.OrthogonalTripotentDecomposition K)
    {i : ℕ} (hi : a * N - 1 < a * i) : (w_arith.D.specialize_bivariate_coeffs_2 G α β lam).coeff i = 0 := by
  refine specialized_coeff_eq_zero_of_ge hG α β lam (not_lt.mp fun h => ?_)
  have spe_100 : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a h
  rw [mul_add, mul_one] at spe_100
  generalize a * N = P at *
  generalize a * i = Q at *
  omega

private theorem atlas_derivative_formula (G : (w_arith.D.OrthogonalTripotentDecomposition K)[X]) (α β : K)
    (lam : w_arith.D.OrthogonalTripotentDecomposition K) :
    atlas_endomorphism (w_arith.D.specialize_bivariate_coeffs_2 G α β lam) = C (C α) * atlas_endomorphism (w_arith.D.exists_monic_division_degree_bound 0 G) +
      C (C β) * differentiate_coefficients (atlas_endomorphism G) +
        C (tripotent_polynomial lam) * derivative (atlas_endomorphism G) := by
  rw [← atlas_endomorphism_partial_derivative, derivative_atlas_endomorphism]
  simp [w_arith.D.specialize_bivariate_coeffs_2, atlas_endomorphism, tripotent_polynomial, Polynomial.map_add, Polynomial.map_mul]

theorem exists_bivariate_of_witness {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [IsAlgClosed K] [CharP K p]
    {a N : ℕ} {chart_arithmetic_condition : (MvPolynomial (Fin 2) (WittVector p K))[X]} {C0 : MvPolynomial (Fin 3) K}
    (hL : WittPolynomialWitness_2 p K a N chart_arithmetic_condition C0) :
    ∃ b : K[X][X], MonicDegreeHypotheses p a N (atlas_endomorphism (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff))) b
      (ternary_to_bivariate C0)
      (tripotent_polynomial (w_arith.D.exists_residue_specialization (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff))
        (derivative (chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff))))) := by
  obtain ⟨α, β, lam, hd⟩ := hL.exists_orthogonal_tripotent_decomposition
  set G := chart_arithmetic_condition.map (MvPolynomial.map witt_constant_coeff) with h_loc_7129
  have hF := hd.singular_etale_chart_2
  have hm := chart_polynomial_monic hF
  have exists_weighted_homogeneous_monic_relation := nat_degree_chart_polynomial_1 hF
  have ha := hd.one_le
  have hN2 := hd.two_le
  have hD := homogeneous_residue_specialization hF (derivative_coeff_homogeneous_1 hF)
    fun i hi => derivative_coeff_eq_zero_of_le hF hi
  have hΦ := homogeneous_residue_specialization hF
    (specialized_coeff_homogeneous_2 hF ha α β hd.lambda_homogeneous)
    fun i hi => specialized_coeff_eq_zero hF ha α β lam hi
  have hnorm : tripotent_polynomial (w_arith.D.exists_residue_specialization G (derivative G)) =
      Algebra.norm K[X] (AdjoinRoot.mk (atlas_endomorphism G) (derivative (atlas_endomorphism G))) := by
    rw [derivative_atlas_endomorphism]
    exact map_norm_adjoin_root_1 (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
  have h_le_6955 : (tripotent_polynomial (w_arith.D.exists_residue_specialization G (derivative G))).natDegree =
      a * N * (N - 1) := by
    rw [tripotent_polynomial_nat_degree hD hL.residue_eval_ne_zero]; ring
  have hpos : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  refine ⟨monic_polynomial_transform _ hm, ha, hN2, hm, exists_weighted_homogeneous_monic_relation, atlas_endomorphism_ideal_condition hF,
    irreducible_atlas_endomorphism hF hd.irreducible, hnorm, h_le_6955,
    weighted_bound_monic_matrix hm exists_weighted_homogeneous_monic_relation (by omega) (atlas_endomorphism_ideal_condition hF), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnorm]; exact minpoly_derivative_remainder_identity _ hm
  · convert weighted_bound_of_ternary_homogeneous hL.is_weighted_homogeneous_of_mem using 1; push_cast; ring
  · have h1 : ternary_to_bivariate (MvPolynomial.pderiv 1 (flatten_trivariate G)) =
        derivative (atlas_endomorphism G) := by
      rw [← derivative_ternary_to_bivariate_1, flatten_trivariate_spec]
    have h2 := flatten_trivariate_spec G
    have h3 : ternary_to_bivariate (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by
      simp [ternary_to_bivariate]
    rw [derivative_ternary_to_bivariate_1, hL.pderiv_eq 1, map_flatten_trivariate, ← h_loc_7129]
    simp only [ternary_to_bivariate] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3]
  · have h1 : ternary_to_bivariate (MvPolynomial.pderiv 2 (flatten_trivariate G)) =
        differentiate_coefficients (atlas_endomorphism G) := by
      rw [← transform_ternary_to_bivariate, flatten_trivariate_spec]
    have h2 := flatten_trivariate_spec G
    have h3 : ternary_to_bivariate (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) = C X := by
      simp [ternary_to_bivariate]
    rw [transform_ternary_to_bivariate, hL.pderiv_eq 2, map_flatten_trivariate, ← h_loc_7129]
    simp only [ternary_to_bivariate] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3, iterated_polynomial]
  · refine ⟨C (tripotent_polynomial lam) - C (C ((a : K) * α)) * X, C (C β - C α * X),
      fun h hΔ h_analytic_55 => ?_⟩
    have key : AdjoinRoot.mk (atlas_endomorphism G)
        ((C (tripotent_polynomial lam) - C (C ((a : K) * α)) * X) * derivative (atlas_endomorphism G) +
          C (C β - C α * X) * differentiate_coefficients (atlas_endomorphism G)) =
        AdjoinRoot.mk (atlas_endomorphism G) (atlas_endomorphism (w_arith.D.specialize_bivariate_coeffs_2 G α β lam)) := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨C (C (-(((a * N : ℕ) : K) * α))), ?_⟩
      have e := weighted_euler_identity_2 hF
      rw [atlas_derivative_formula]
      simp only [map_mul, map_sub, map_neg, map_natCast] at e ⊢
      push_cast at e ⊢
      linear_combination (-(C (C α) : K[X][X])) * e
    have hn2 : tripotent_polynomial (w_arith.D.exists_residue_specialization G (w_arith.D.specialize_bivariate_coeffs_2 G α β lam)) =
        Algebra.norm K[X] (AdjoinRoot.mk (atlas_endomorphism G)
          (atlas_endomorphism (w_arith.D.specialize_bivariate_coeffs_2 G α β lam))) :=
      map_norm_adjoin_root_1 (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
    rw [key, ← hn2] at h_analytic_55
    have h0 : h ≠ 0 := by
      rintro rfl
      rw [zero_dvd_iff.mp hΔ, natDegree_zero] at h_le_6955
      omega
    have := hd.exists_polynomials_for_divisors (polynomial_decomposition h.natDegree h) (homogenization_dvd_of_dehomogenization_dvd hD hΔ)
      (homogenization_dvd_of_dehomogenization_dvd hΦ h_analytic_55)
    rwa [homogenization_total_degree h0] at this

end ExplicitBounds_1.Curves_1
