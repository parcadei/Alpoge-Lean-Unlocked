import P.HomogeneousPolynomialLift_M69242

namespace ExplicitBounds_1.ArithmeticCoordinates
open w_arith
open Polynomial D

private theorem map_tripotent_decomposition_1 {F K : Type} [Field F] [Field K] (φ : F →+* K) (f : F[X]) (n : ℕ) :
    MvPolynomial.map φ (polynomial_tripotent_decomposition f n) = polynomial_tripotent_decomposition (f.map φ) n := by
  simp [polynomial_tripotent_decomposition, MvPolynomial.map_rename, Polynomial.homogenize_map]

private theorem map_auxiliary_polynomial_lift {F K : Type} [Field F] [Field K] (φ : F →+* K) (f : F[X]) (n N : ℕ) :
    (auxiliary_polynomial_lift f n N).map (MvPolynomial.map φ) = auxiliary_polynomial_lift (f.map φ) n N := by
  simp [auxiliary_polynomial_lift, map_tripotent_decomposition_1]

private theorem dehomogenize_homogenization {K : Type} [Field K] {p : K[X]} {m : ℕ} (hm : p.natDegree ≤ m) :
    MvPolynomial.aeval ![(1 : K[X]), X] (polynomial_tripotent_decomposition p m) = p := by
  rw [polynomial_tripotent_decomposition, MvPolynomial.aeval_rename]
  have hc : (![(1 : K[X]), X] ∘ Equiv.swap (0 : Fin 2) 1) = ![X, 1] := by
    funext i; fin_cases i <;> rfl
  rw [hc, Polynomial.aeval_homogenize_X_one p hm]

private theorem irreducible_pow_sub_constant {K : Type} [Field K] {g l : OrthogonalTripotentDecomposition K} (hl : Prime l)
    (hg : l ∣ g) (hg2 : ¬ l ^ 2 ∣ g) {N : ℕ} (hN : 1 ≤ N) :
    Irreducible (X ^ N - C g : (OrthogonalTripotentDecomposition K)[X]) := by
  have hP : (Ideal.span {l}).IsPrime := (Ideal.span_singleton_prime hl.ne_zero).mpr hl
  have h_monic_17 : (X ^ N - C g : (OrthogonalTripotentDecomposition K)[X]).Monic := monic_X_pow_sub_C _ (by omega)
  have exists_weighted_homogeneous_monic_relation : (X ^ N - C g : (OrthogonalTripotentDecomposition K)[X]).degree = N := degree_X_pow_sub_C (by omega) g
  refine irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ h_monic_17.isPrimitive
  · rw [h_monic_17.leadingCoeff]
    exact (Ideal.ne_top_iff_one _).mp hP.ne_top
  · intro k hk
    rw [exists_weighted_homogeneous_monic_relation, Nat.cast_lt] at hk
    rw [coeff_sub, coeff_X_pow, coeff_C, ite_eq_right hk.ne]
    split_ifs
    · rw [zero_sub]
      exact neg_mem (Ideal.mem_span_singleton.mpr hg)
    · simp
  · rw [exists_weighted_homogeneous_monic_relation]
    exact_mod_cast (show 0 < N by omega)
  · rw [coeff_sub, coeff_X_pow, coeff_C, ite_eq_right (show (0 : ℕ) ≠ N by omega), ite_eq_left rfl,
        zero_sub,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_neg]
    exact hg2

private theorem irreducible_auxiliary_lift_of_root {K : Type} [Field K] {f : K[X]} (hf : Squarefree f)
    {r : K} (hr : f.IsRoot r) {n N : ℕ} (hn : f.natDegree = n) (hN : 1 ≤ N) :
    Irreducible (auxiliary_polynomial_lift f n N) := by
  obtain ⟨q, hfq⟩ : ∃ q, (X - C r) * q = f := ⟨_, mul_divByMonic_eq_iff_isRoot.mpr hr⟩
  have tan_101 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hfq
    exact hf.ne_zero hfq.symm
  have h_loc_14663 : q.natDegree + 1 = n := by
    rw [← hn, ← hfq, natDegree_mul (X_sub_C_ne_zero r) tan_101, natDegree_X_sub_C, add_comm]
  have hl : polynomial_tripotent_decomposition (X - C r) 1 = MvPolynomial.X 1 - MvPolynomial.C r * MvPolynomial.X 0 := by
    simp [polynomial_tripotent_decomposition, homogenize_sub, homogenize_X, homogenize_C]
  have height_ratio_le : polynomial_tripotent_decomposition (X - C r) 1 ∣ polynomial_tripotent_decomposition f n := by
    rw [← hfq, ← h_loc_14663, add_comm]
    simp only [polynomial_tripotent_decomposition]
    rw [homogenize_mul _ _ (natDegree_X_sub_C r).le le_rfl, map_mul]
    exact dvd_mul_right _ _
  have hnot : ¬ polynomial_tripotent_decomposition (X - C r) 1 ^ 2 ∣ polynomial_tripotent_decomposition f n := by
    rintro ⟨h, hh⟩
    have hT := congrArg (MvPolynomial.aeval ![(1 : K[X]), X]) hh
    rw [map_mul, map_pow, dehomogenize_homogenization hn.le, dehomogenize_homogenization (natDegree_X_sub_C r).le] at hT
    exact not_isUnit_X_sub_C r (hf _ ⟨MvPolynomial.aeval ![(1 : K[X]), X] h, by rw [hT, sq]⟩)
  have hprime : Prime (polynomial_tripotent_decomposition (X - C r) 1) := by
    rw [hl]
    apply Irreducible.prime
    apply MvPolynomial.irreducible_of_totalDegree_eq_one
    · apply le_antisymm
      · refine (MvPolynomial.totalDegree_sub _ _).trans
            (max_le (MvPolynomial.totalDegree_X _).le ?_)
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
      · have hmem : Finsupp.single (1 : Fin 2) 1 ∈
            (MvPolynomial.X 1 - MvPolynomial.C r * MvPolynomial.X 0 : OrthogonalTripotentDecomposition K).support := by
          rw [MvPolynomial.mem_support_iff]
          simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, Finsupp.single_eq_single_iff]
        simpa using MvPolynomial.le_totalDegree hmem
    · intro x hx
      have h1 := hx (Finsupp.single 1 1)
      have hc : (MvPolynomial.X 1 - MvPolynomial.C r * MvPolynomial.X 0 : OrthogonalTripotentDecomposition K).coeff
          (Finsupp.single 1 1) = 1 := by
        simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, Finsupp.single_eq_single_iff]
      rw [hc] at h1
      exact isUnit_of_dvd_one h1
  exact irreducible_pow_sub_constant hprime height_ratio_le hnot hN

private theorem irreducible_auxiliary_lift_of_degree {K : Type} [Field K] {f : K[X]} (hf : f ≠ 0) {n N : ℕ}
    (hn : f.natDegree + 1 = n) (hN : 1 ≤ N) : Irreducible (auxiliary_polynomial_lift f n N) := by
  have height_ratio_le : MvPolynomial.X 0 ∣ polynomial_tripotent_decomposition f n := by
    have h := homogenize_mul (1 : K[X]) f (m := 1) (n := f.natDegree) (by simp) le_rfl
    rw [one_mul, add_comm, hn, homogenize_one, pow_one] at h
    rw [polynomial_tripotent_decomposition, h, map_mul]
    simp only [MvPolynomial.rename_X, Equiv.swap_apply_right]
    exact dvd_mul_right _ _
  have hnot : ¬ MvPolynomial.X 0 ^ 2 ∣ polynomial_tripotent_decomposition f n := by
    rintro ⟨h, hh⟩
    have hc := congrArg
      (fun p : OrthogonalTripotentDecomposition K => p.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 f.natDegree)) hh
    have hle : ¬ Finsupp.single (0 : Fin 2) 2 ≤
        Finsupp.single 0 1 + Finsupp.single 1 f.natDegree := by
      intro hle
      have h0 := hle 0
      simp at h0
    have hs : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 f.natDegree =
        (Finsupp.single (0 : Fin 2) f.natDegree + Finsupp.single 1 1).mapDomain
          (Equiv.swap (0 : Fin 2) 1) := by
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul', ite_eq_right hle, hs,
        polynomial_tripotent_decomposition,
      MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective,
      Polynomial.coeff_homogenize] at hc
    simp [hn, hf] at hc
  exact irreducible_pow_sub_constant MvPolynomial.X_prime height_ratio_le hnot hN

theorem auxiliary_map_closure {F : Type} [Field F] [CharZero F] {f : F[X]} (hf : Squarefree f)
    {n N : ℕ}
    (hN : 1 ≤ N) (hn : f.natDegree = n ∨ f.natDegree + 1 = n) (hn1 : 1 ≤ n) :
    Irreducible ((auxiliary_polynomial_lift f n N).map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) := by
  rw [map_auxiliary_polynomial_lift]
  have hsq : Squarefree (f.map (algebraMap F (AlgebraicClosure F))) :=
    (PerfectField.separable_iff_squarefree.mpr hf).map.squarefree
  have exists_weighted_homogeneous_monic_relation : (f.map (algebraMap F (AlgebraicClosure F))).natDegree = f.natDegree := natDegree_map _
  rcases hn with hn | hn
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (f.map (algebraMap F (AlgebraicClosure F))) (by
      rw [degree_eq_natDegree hsq.ne_zero, exists_weighted_homogeneous_monic_relation]
      exact_mod_cast (show f.natDegree ≠ 0 by omega))
    exact irreducible_auxiliary_lift_of_root hsq hr (exists_weighted_homogeneous_monic_relation.trans hn) hN
  · exact irreducible_auxiliary_lift_of_degree hsq.ne_zero (by rw [exists_weighted_homogeneous_monic_relation]; exact hn) hN

end ExplicitBounds_1.ArithmeticCoordinates
