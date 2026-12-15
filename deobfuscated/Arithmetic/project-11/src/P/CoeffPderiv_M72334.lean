import P.HomogeneousPolynomialLift_M69242
import P.ExistsHomogeneousExtension_M06486

namespace ExplicitBounds_1.ArithmeticCoordinates
open w_arith
open Polynomial D

section Helpers
variable {F : Type} [Field F]

private theorem coeff_pderiv_1 (i : Fin 2) (G : (OrthogonalTripotentDecomposition F)[X]) (k : ℕ) :
    (exists_monic_division_degree_bound i G).coeff k = MvPolynomial.pderiv i (G.coeff k) := by
  classical
  rw [exists_monic_division_degree_bound, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with hk
  · rfl
  · rw [not_not.mp hk, map_zero]

private theorem auxiliary_lift_partial_derivative (f : F[X]) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (i : Fin 2) :
    exists_monic_division_degree_bound i (auxiliary_polynomial_lift f n N) = C (-MvPolynomial.pderiv i (polynomial_tripotent_decomposition f n)) := by
  ext k : 1
  rw [coeff_pderiv_1, auxiliary_polynomial_lift, coeff_sub, coeff_X_pow, coeff_C, coeff_C]
  by_cases hk : k = 0
  · subst hk
    simp [show (0 : ℕ) ≠ N by omega]
  · by_cases h_loc_21313 : k = N <;> simp [hk, h_loc_21313, show N ≠ 0 by omega]

private theorem dehomogenize_partial_derivative (P : OrthogonalTripotentDecomposition F) :
    atlas_endomorphism (MvPolynomial.pderiv 1 P) = derivative (atlas_endomorphism P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [atlas_endomorphism]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, hp, derivative_mul]
    fin_cases i <;> simp [atlas_endomorphism, MvPolynomial.pderiv_X]

private theorem atlas_of_polynomial_decomposition {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) :
    atlas_endomorphism (polynomial_tripotent_decomposition f n) = f := by
  have h := Polynomial.aeval_homogenize_of_eq_one (A := F[X]) hn
      (![Polynomial.X, 1] : Fin 2 → F[X]) rfl
  rw [polynomial_tripotent_decomposition, atlas_endomorphism, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
  have hc : ((![1, Polynomial.X] : Fin 2 → F[X]) ∘ Equiv.swap (0 : Fin 2) 1) =
      ![Polynomial.X, 1] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [hc]
  simpa [MvPolynomial.aeval_def] using h

private theorem decomposition_eq_pow_mul {f : F[X]} {n : ℕ} (hn : f.natDegree ≤ n) :
    polynomial_tripotent_decomposition f n = MvPolynomial.X 0 ^ (n - f.natDegree) * polynomial_tripotent_decomposition f f.natDegree := by
  refine homogeneous_ext_of_atlas_eq (homogeneous_polynomial_lift f n) ?_ ?_
  · have := (MvPolynomial.isHomogeneous_X_pow (R := F) (0 : Fin 2) (n - f.natDegree)).mul
      (homogeneous_polynomial_lift f f.natDegree)
    rwa [Nat.sub_add_cancel hn] at this
  · rw [map_mul, map_pow, atlas_of_polynomial_decomposition hn, atlas_of_polynomial_decomposition le_rfl]
    simp [atlas_endomorphism]

private theorem eval_decomposition_ne_zero {f : F[X]} (hf : f ≠ 0) :
    MvPolynomial.eval ![0, 1] (polynomial_tripotent_decomposition f f.natDegree) ≠ 0 := by
  rw [eval_zero_one_eq_top_coeff (homogeneous_polynomial_lift f _), atlas_of_polynomial_decomposition le_rfl]
  exact leadingCoeff_ne_zero.mpr hf

private theorem is_unit_of_total_degree_zero {p : OrthogonalTripotentDecomposition F} (hp : p ≠ 0) (h : p.totalDegree = 0) :
    IsUnit p := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h
  rw [h] at hp ⊢
  exact (isUnit_iff_ne_zero.mpr fun e => hp (by rw [e, map_zero])).map MvPolynomial.C

private theorem common_factor_pderiv [CharZero F] {f : F[X]} (hf : Squarefree f) {n : ℕ}
    (hn : f.natDegree = n ∨ f.natDegree + 1 = n) {β : F} (hβ : f.eval β ≠ 0) {π : OrthogonalTripotentDecomposition F}
    (hπ : Prime π)
    (hg : π ∣ polynomial_tripotent_decomposition f n)
    (hw : π ∣ MvPolynomial.pderiv 0 (polynomial_tripotent_decomposition f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (polynomial_tripotent_decomposition f n)) : False := by
  have hdn : f.natDegree ≤ n := by omega
  have eq_zero_of_rat_mul_integral : f ≠ 0 := hf.ne_zero
  have h_loc_25103 : atlas_endomorphism (polynomial_tripotent_decomposition f n) = f := atlas_of_polynomial_decomposition hdn
  have h_loc_4448 := congrArg atlas_endomorphism (homogeneous_polynomial_lift f n).sum_X_mul_pderiv
  have h_loc_24386 : atlas_endomorphism (MvPolynomial.X 0 : OrthogonalTripotentDecomposition F) = 1 := by simp [atlas_endomorphism]
  have hX1 : atlas_endomorphism (MvPolynomial.X 1 : OrthogonalTripotentDecomposition F) = Polynomial.X := by simp [atlas_endomorphism]
  have h_le_8199 : atlas_endomorphism (MvPolynomial.C β : OrthogonalTripotentDecomposition F) = Polynomial.C β := by simp [atlas_endomorphism]
  simp only [Fin.sum_univ_two, map_add, map_mul, map_nsmul, dehomogenize_partial_derivative, h_loc_25103, h_loc_24386, hX1,
    one_mul] at h_loc_4448
  have h_loc_17515 : atlas_endomorphism (MvPolynomial.pderiv 0 (polynomial_tripotent_decomposition f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (polynomial_tripotent_decomposition f n)) =
          n • f + (C β - X) * derivative f := by
    rw [map_add, map_mul, dehomogenize_partial_derivative, h_loc_25103, h_le_8199, ← h_loc_4448]
    ring
  have hunit : IsUnit (atlas_endomorphism π) := by
    have hsep : IsCoprime f (derivative f) := PerfectField.separable_iff_squarefree.mpr hf
    have coefficient_linear_map_3 : IsCoprime f (C β - X) := by
      have h1 : IsCoprime (X - C β) f := by
        refine (irreducible_X_sub_C β).coprime_iff_not_dvd.mpr ?_
        rw [dvd_iff_isRoot]
        exact hβ
      have h2 : (C β - X : F[X]) = -(X - C β) := by ring
      rw [h2]
      exact h1.symm.neg_right
    have h1 : atlas_endomorphism π ∣ f := h_loc_25103 ▸ map_dvd atlas_endomorphism hg
    have h2 : atlas_endomorphism π ∣ n • f + (C β - X) * derivative f := h_loc_17515 ▸ map_dvd atlas_endomorphism hw
    have h3 : atlas_endomorphism π ∣ (C β - X) * derivative f := by
      refine (dvd_add_right ?_).mp h2
      rw [nsmul_eq_mul]
      exact dvd_mul_of_dvd_right h1 _
    exact (coefficient_linear_map_3.mul_right hsep).isUnit_of_dvd' h1 h3
  have uniformizer_ne_zero_1 : π ≠ 0 := hπ.ne_zero
  have hg0 : MvPolynomial.eval ![0, 1] (polynomial_tripotent_decomposition f f.natDegree) ≠ 0 := eval_decomposition_ne_zero eq_zero_of_rat_mul_integral
  have hsplit : polynomial_tripotent_decomposition f n = MvPolynomial.X 0 ^ (n - f.natDegree) * polynomial_tripotent_decomposition f f.natDegree :=
    decomposition_eq_pow_mul hdn
  have h_loc_13240 : MvPolynomial.X 0 ∣ π := by
    have hg' := hg
    rw [hsplit] at hg'
    rcases hπ.dvd_or_dvd hg' with h | h
    · obtain ⟨q, hq⟩ := hπ.dvd_of_dvd_pow h
      have tan_101 : q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hq
        exact MvPolynomial.X_ne_zero _ hq
      have htd := congrArg MvPolynomial.totalDegree hq
      rw [MvPolynomial.totalDegree_mul_of_isDomain uniformizer_ne_zero_1 tan_101, MvPolynomial.totalDegree_X] at htd
      have exists_weighted_homogeneous_monic_relation : π.totalDegree ≠ 0 := fun h0 =>
          hπ.not_isUnit (is_unit_of_total_degree_zero uniformizer_ne_zero_1 h0)
      have h_loc_10071 : IsUnit q := is_unit_of_total_degree_zero tan_101 (by omega)
      exact h_loc_10071.dvd_mul_right.mp (dvd_of_eq hq)
    · exfalso
      have := total_degree_le_specialized_degree (homogeneous_polynomial_lift f _) hg0 h
      rw [natDegree_eq_zero_of_isUnit hunit] at this
      exact hπ.not_isUnit (is_unit_of_total_degree_zero uniformizer_ne_zero_1 (by omega))
  have heval : ∀ P : OrthogonalTripotentDecomposition F, MvPolynomial.X 0 ∣ P → MvPolynomial.eval ![0, 1] P = 0 := by
    rintro P ⟨q, rfl⟩
    simp
  rcases hn with hn | hn
  · have h := heval _ (h_loc_13240.trans hg)
    rw [hsplit, show n - f.natDegree = 0 by omega, pow_zero, one_mul] at h
    exact hg0 h
  · have h := heval _ (h_loc_13240.trans hw)
    rw [hsplit, show n - f.natDegree = 1 by omega, pow_one] at h
    apply hg0
    simpa [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply] using h

end Helpers

theorem auxiliary_derivative_specialization {F : Type} [Field F] [CharZero F] {f : F[X]}
    (hf : Squarefree f)
    {n N : ℕ} (hN : 1 ≤ N) (hn : f.natDegree = n ∨ f.natDegree + 1 = n) {β : F} (hβ : f.eval β ≠ 0)
    {h : OrthogonalTripotentDecomposition F}
    (h1 : h ∣ exists_residue_specialization (auxiliary_polynomial_lift f n N) (derivative (auxiliary_polynomial_lift f n N)))
    (h2 : h ∣ exists_residue_specialization (auxiliary_polynomial_lift f n N) (specialize_bivariate_coeffs_2 (auxiliary_polynomial_lift f n N) 1 β 0)) : h.totalDegree = 0 := by
  have h_monic_17 : (auxiliary_polynomial_lift f n N).Monic := auxiliary_lift_monic f n hN
  have hdim : (AdjoinRoot.powerBasis' h_monic_17).dim = N := auxiliary_lift_nat_degree f n N
  have hnorm : ∀ u : OrthogonalTripotentDecomposition F, Algebra.norm (OrthogonalTripotentDecomposition F) (AdjoinRoot.of (auxiliary_polynomial_lift f n N) u) = u ^ N := by
    intro u
    rw [← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap_of_basis
        (AdjoinRoot.powerBasis' h_monic_17).basis,
      Fintype.card_fin, hdim]
  have scaled_root_bound : AdjoinRoot.root (auxiliary_polynomial_lift f n N) ^ N =
      AdjoinRoot.of (auxiliary_polynomial_lift f n N) (polynomial_tripotent_decomposition f n) := by
    have h0 : AdjoinRoot.mk (auxiliary_polynomial_lift f n N) (X ^ N - C (polynomial_tripotent_decomposition f n)) = 0 := AdjoinRoot.mk_self
    rwa [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0
  have hrN : Algebra.norm (OrthogonalTripotentDecomposition F) (AdjoinRoot.root (auxiliary_polynomial_lift f n N)) ^ N = polynomial_tripotent_decomposition f n ^ N := by
    rw [← map_pow, scaled_root_bound, hnorm]
  have has_deriv_at_radial_eval : derivative (auxiliary_polynomial_lift f n N) = C (N : OrthogonalTripotentDecomposition F) * X ^ (N - 1) := by
    simp [auxiliary_polynomial_lift, derivative_X_pow]
  have h_loc_21614 : exists_residue_specialization (auxiliary_polynomial_lift f n N) (derivative (auxiliary_polynomial_lift f n N)) =
      (N : OrthogonalTripotentDecomposition F) ^ N * Algebra.norm (OrthogonalTripotentDecomposition F) (AdjoinRoot.root (auxiliary_polynomial_lift f n N)) ^ (N - 1) := by
    rw [exists_residue_specialization, has_deriv_at_radial_eval, map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X, map_mul, map_pow, hnorm]
  have h_loc_4093 : specialize_bivariate_coeffs_2 (auxiliary_polynomial_lift f n N) 1 β 0 = C (-(MvPolynomial.pderiv 0 (polynomial_tripotent_decomposition f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (polynomial_tripotent_decomposition f n))) := by
    rw [specialize_bivariate_coeffs_2, auxiliary_lift_partial_derivative f n hN, auxiliary_lift_partial_derivative f n hN]
    simp only [map_one, map_zero, zero_mul, add_zero, one_mul, ← Polynomial.C_mul,
        ← Polynomial.C_add]
    congr 1
    ring
  have h_loc_11674 : exists_residue_specialization (auxiliary_polynomial_lift f n N) (specialize_bivariate_coeffs_2 (auxiliary_polynomial_lift f n N) 1 β 0) =
      (-(MvPolynomial.pderiv 0 (polynomial_tripotent_decomposition f n) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (polynomial_tripotent_decomposition f n))) ^ N := by
    rw [exists_residue_specialization, h_loc_4093, AdjoinRoot.mk_C, hnorm]
  rw [h_loc_21614] at h1
  rw [h_loc_11674] at h2
  have eq_zero_of_rat_mul_integral : f ≠ 0 := hf.ne_zero
  have hg0 : polynomial_tripotent_decomposition f n ≠ 0 := homogenization_ne_zero eq_zero_of_rat_mul_integral (by omega)
  have hr0 : Algebra.norm (OrthogonalTripotentDecomposition F) (AdjoinRoot.root (auxiliary_polynomial_lift f n N)) ≠ 0 := by
    intro h0
    apply pow_ne_zero N hg0
    rw [← hrN, h0, zero_pow (by omega)]
  have h_le_634 : IsUnit ((N : OrthogonalTripotentDecomposition F) ^ N) := by
    refine IsUnit.pow _ ?_
    rw [← map_natCast (MvPolynomial.C (σ := Fin 2) (R := F)) N]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))).map _
  have log_height_linear_family : h ≠ 0 := by
    rintro rfl
    exact mul_ne_zero h_le_634.ne_zero (pow_ne_zero _ hr0) (zero_dvd_iff.mp h1)
  suffices hu : IsUnit h by
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hb
      exact zero_ne_one hb
    have := congrArg MvPolynomial.totalDegree hb
    rw [MvPolynomial.totalDegree_mul_of_isDomain log_height_linear_family analytic_polynomial_condition_of_special_linear, MvPolynomial.totalDegree_one] at this
    omega
  by_contra hu
  obtain ⟨π, hπi, h_arg_4451⟩ := WfDvdMonoid.exists_irreducible_factor hu log_height_linear_family
  have hπ : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπi
  have h_loc_23130 : π ∣ Algebra.norm (OrthogonalTripotentDecomposition F) (AdjoinRoot.root (auxiliary_polynomial_lift f n N)) := by
    rcases hπ.dvd_or_dvd (h_arg_4451.trans h1) with h | h
    · exact absurd (isUnit_of_dvd_unit h h_le_634) hπ.not_isUnit
    · exact hπ.dvd_of_dvd_pow h
  have h_loc_12852 : π ∣ polynomial_tripotent_decomposition f n := by
    refine hπ.dvd_of_dvd_pow (n := N) ?_
    rw [← hrN]
    exact dvd_pow h_loc_23130 (by omega)
  have h_loc_19231 := dvd_neg.mp (hπ.dvd_of_dvd_pow (h_arg_4451.trans h2))
  exact common_factor_pderiv hf hn hβ hπ h_loc_12852 h_loc_19231

end ExplicitBounds_1.ArithmeticCoordinates
