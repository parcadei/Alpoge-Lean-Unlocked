import P.FinsuppWeightScale_M09440
import P.TruncateEqIffCoeffEq_M14500

open MvPolynomial
namespace w_arith.witt_lift_polynomial_condition
open Ari_102.Pri_101.PolynomialElimination_2

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem pow_mem_range_iterate_verschiebung [CharP S p] {w : WittVector p S}
    (hw : w.coeff 0 = 0) (k : ℕ) : ∃ y, w ^ k = WittVector.verschiebung^[k] y := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    have h_loc_7563 : w = WittVector.verschiebung^[1] (w.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact hw
    have h := WittVector.iterate_verschiebung_mul y (w.shift 1) k 1
    rw [← h_loc_7563, ← hy, ← pow_succ] at h
    exact ⟨_, h⟩

private theorem truncate_verschiebung_mul_eq_zero (n : ℕ) (y d : WittVector p S) :
    WittVector.truncate n (WittVector.verschiebung^[n] y * d) = 0 :=
  RingHom.mem_ker.1 <| (WittVector.mem_ker_truncate n _).2 fun j hj => by
    rw [WittVector.iterate_verschiebung_mul_left,
      WittVector.iterate_verschiebung_coeff_eq_zero _ hj]

private theorem truncate_teichmuller_pow_eq_mul [CharP S p] (u : WittVector p S) (e m : ℕ) :
    ∃ c, WittVector.truncate (m + 1) (WittVector.teichmuller p (u.coeff 0) ^ (e + m)) =
      WittVector.truncate (m + 1) (u ^ e * c) := by
  have hw : (WittVector.teichmuller p (u.coeff 0) - u).coeff 0 = 0 := by
    have h := WittVector.add_coeff_zero u (WittVector.teichmuller p (u.coeff 0) - u)
    rw [add_sub_cancel, WittVector.teichmuller_coeff_zero] at h
    linear_combination -h
  obtain ⟨y, hy⟩ := pow_mem_range_iterate_verschiebung hw (m + 1)
  have hmem : (u + (WittVector.teichmuller p (u.coeff 0) - u)) ^ (e + m) ∈
      Ideal.span {u ^ e, (WittVector.teichmuller p (u.coeff 0) - u) ^ (m + 1)} :=
    Ideal.add_pow_mem_of_pow_mem_of_le (m := e) (n := m + 1) _ (Ideal.subset_span (by simp))
      (Ideal.subset_span (by simp)) (by omega)
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hmem
  refine ⟨c, ?_⟩
  rw [add_sub_cancel] at hcd
  rw [← hcd, map_add, hy, mul_comm d, truncate_verschiebung_mul_eq_zero, add_zero, mul_comm c]

private theorem truncate_map_congr {S' : Type} [CommRing S'] (f : S →+* S') {n : ℕ}
    {a b : WittVector p S} (h : WittVector.truncate n a = WittVector.truncate n b) :
    WittVector.truncate n (WittVector.map f a) = WittVector.truncate n (WittVector.map f b) :=
  MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j hj => by
    rw [WittVector.map_coeff, WittVector.map_coeff, MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.1 h j hj]

end Witt

section RationalUltrascale
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {S : Type} [CommRing S] [Algebra K S]

private theorem universal_witt_monomial_scaling {ι : Type} {dep : ι → ℕ} (a : S) (J : Mat_100 dep) :
    ev K dep (fun l => WittVector.teichmuller p (C a) * exists_universal_support_polynomial p dep S l) (monomial J 1) =
      monomial J (a ^ PolynomialIdentities_1.wt p J) := by
  have h : ∀ v : RelationTerm dep, (WittVector.teichmuller p (C a) * exists_universal_support_polynomial p dep S v.1.1).coeff v.1.2 =
      C a ^ p ^ v.1.2 * X v := fun v => by
    rw [MultivariatePolynomial_2.teichmuller_mul_coeff_2, MultivariatePolynomialTheory.support_polynomial_top_coeff]
  rw [ev, aeval_monomial, map_one, one_mul, monomial_eq]
  simp only [h, mul_pow, ← pow_mul, Finsupp.prod_mul, map_pow]
  congr 1
  rw [Finsupp.prod, PolynomialIdentities_1.wt, Finsupp.weight_apply, Finsupp.sum,
    Finset.prod_pow_eq_pow_sum]
  simp only [smul_eq_mul, mul_comm]

private theorem arithmetic_action_smul_2 {n : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p K))
    (t : WittVector p S) (z : Fin n → WittVector p S) :
    MultivariatePolynomial_2.arithmeticAction_1 B (fun i => t * z i) = fun i => t * MultivariatePolynomial_2.arithmeticAction_1 B z i :=
  Matrix.mulVec_smul _ t z

end RationalUltrascale

section Subst
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

private abbrev prime_polynomial_data (K : Type) [Field K] (m : ℕ) : Type := Pol_101 K (exponent_vector 3 (m + 1))

private abbrev field_coordinate_space (K : Type) [Field K] (m : ℕ) : Type :=
  Pol_101 (prime_polynomial_data K m) (exponent_vector 2 (m + 1))

private theorem eval_arithmetic_action_map (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (hB : B' * B = 1) (e : ℕ) :
    ∃ φ : prime_polynomial_data K m →ₐ[K] field_coordinate_space K m,
      φ (X (relation_term_value m)) = C (X (relation_term_value m)) ∧ ∀ Q : Pol_101 K (exponent_vector 2 (m + 1)),
        φ (ev K _ (MultivariatePolynomial_2.arithmeticAction_1 B' (binary_witt_polynomials p K m e)) Q) =
          ev K _ (WittCoordinateLift.map (IsScalarTower.toAlgHom K (prime_polynomial_data K m) (field_coordinate_space K m) : _ →+* _)
                (MultivariatePolynomial_2.arithmeticAction_1 B' (binary_witt_polynomials p K m e)) +
            fun l => WittVector.teichmuller p (C (X (relation_term_value m) ^ (e + m)) : field_coordinate_space K m) *
              exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) (prime_polynomial_data K m) l) Q := by
  obtain ⟨c, hc⟩ := truncate_teichmuller_pow_eq_mul (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 1) e m
  have hu : (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 1).coeff 0 = X (relation_term_value m) := MultivariatePolynomialTheory.support_polynomial_top_coeff (relation_term_value m)
  rw [hu] at hc
  set incl : prime_polynomial_data K m →+* field_coordinate_space K m :=
    ↑(IsScalarTower.toAlgHom K (prime_polynomial_data K m) (field_coordinate_space K m)) with hincl
  set ε := exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) (prime_polynomial_data K m)
  set t := WittVector.teichmuller p (C (X (relation_term_value m) ^ (e + m)) : field_coordinate_space K m) with ht
  have h_loc_22376 : WittVector.truncate (m + 1) t = WittVector.truncate (m + 1)
      (WittVector.map incl (exists_universal_support_polynomial p _ K 1) ^ e * WittVector.map incl c) := by
    have h := truncate_map_congr incl hc
    simp only [map_mul, map_pow, WittVector.map_teichmuller] at h
    rw [map_mul, map_pow, ← h, ht]
    simp [hincl, algebraMap_eq]
  set z : WittCoordinateLift p (Fin 3) (field_coordinate_space K m) :=
    ![WittVector.map incl (exists_universal_support_polynomial p _ K 0) + t * MultivariatePolynomial_2.arithmeticAction_1 B ε 1,
      WittVector.map incl (exists_universal_support_polynomial p _ K 1),
      WittVector.map incl (exists_universal_support_polynomial p _ K 2) + WittVector.map incl c * MultivariatePolynomial_2.arithmeticAction_1 B ε 0] with hz
  have h_loc_7144 : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (ev K (exponent_vector 3 (m + 1)) z : prime_polynomial_data K m →+* _) (exists_universal_support_polynomial p _ K l)) =
        WittVector.truncate (m + 1) (z l) := truncate_eval_universal_witt z
  refine ⟨ev K _ z, ?_, fun Q => ?_⟩
  · rw [ev_variable]
    simp [relation_term_value, hz, WittVector.map_coeff, hu, hincl]
  rw [map_coordinate_eval]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  simp only [WittCoordinateLift.map, Pi.add_apply, exponent_vector]
  have hshift : t * ε l = MultivariatePolynomial_2.arithmeticAction_1 B' (fun i => t * MultivariatePolynomial_2.arithmeticAction_1 B ε i) l := by
    rw [arithmetic_action_smul_2, MultivariatePolynomial_2.matrix_action_comp_1, hB, MultivariatePolynomial_2.one_matrix_action]
  rw [MultivariatePolynomial_2.witt_map_action, MultivariatePolynomial_2.witt_map_action, hshift, ← congrFun (MultivariatePolynomial_2.witt_action_add B' _ _) l]
  refine MultivariatePolynomial_2.truncate_action_congr B' (fun i => ?_) l
  fin_cases i
  · simp only [Fin.zero_eta, binary_witt_polynomials, Matrix.cons_val_zero, map_mul, map_pow, map_add, h_loc_7144,
      h_loc_22376]
    rw [hz]
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_zero, map_add, map_mul]
    ring
  · simp only [Fin.mk_one, binary_witt_polynomials, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h_loc_7144, hz]
    rfl

end Subst

theorem prime_matrix_comparison : parameter_fiber_polynomial_elimination := by
  intro p _ K _ _ m B B' e g P I hB hP
  obtain ⟨φ, h_loc_6306, hφ⟩ := eval_arithmetic_action_map (m := m) B B' hB e
  have hdvd := map_dvd φ hP
  rw [map_pow, h_loc_6306, hφ P, exists_eval_sub_eq_sum _ _ P subset_rfl, ← map_pow, C_dvd_iff_dvd_coeff] at hdvd
  have h := hdvd I
  simp only [← map_coordinate_eval, universal_witt_monomial_scaling, IsScalarTower.toAlgHom_apply, algebraMap_eq,
    C_mul_monomial, coeff_sum, coeff_monomial, Finset.sum_ite_eq'] at h
  split_ifs at h with hI
  · rwa [← weight_decomposition, ← pow_mul, mul_comm] at h
  · rw [derivation_eq_sum_pderiv_1, notMem_support_iff.1 hI, map_zero, mul_zero]
    exact dvd_zero _

end w_arith.witt_lift_polynomial_condition
