import P.ExistsChartForParameterFiber_M53904
import P.ExistsUniformTraceBound_M44118
import Q.OneMatrixAction_M97701

open MvPolynomial
noncomputable section
namespace w_arith.witt_lift_polynomial_condition
open Ari_102.Pri_101.PolynomialElimination_2

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem pow_mem_range_iterate_verschiebung [CharP S p] {N : WittVector p S} (hN : N.coeff 0 = 0)
    (k : ℕ) : ∃ y, N ^ k = WittVector.verschiebung^[k] y := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    have hV : N = WittVector.verschiebung^[1] (N.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact hN
    have h := WittVector.iterate_verschiebung_mul y (N.shift 1) k 1
    rw [← hV, ← hy, ← pow_succ] at h
    exact ⟨_, h⟩

private theorem truncate_verschiebung_mul_eq_zero [CharP S p] (n : ℕ) (y d : WittVector p S) :
    WittVector.truncate n (WittVector.verschiebung^[n] y * d) = 0 := by
  rw [WittVector.iterate_verschiebung_mul_left, ← map_zero (WittVector.truncate n)]
  exact MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j hj => by
    rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hj, WittVector.zero_coeff]

private theorem truncate_teichmuller_pow_eq_mul [CharP S p] (u : WittVector p S) (e m : ℕ) :
    ∃ c, WittVector.truncate (m + 1) (WittVector.teichmuller p (u.coeff 0) ^ (e + m)) =
      WittVector.truncate (m + 1) (u ^ e * c) := by
  have hN : (WittVector.teichmuller p (u.coeff 0) - u).coeff 0 = 0 := by
    have h := WittVector.add_coeff_zero u (WittVector.teichmuller p (u.coeff 0) - u)
    rw [add_sub_cancel, WittVector.teichmuller_coeff_zero] at h
    linear_combination -h
  obtain ⟨y, hy⟩ := pow_mem_range_iterate_verschiebung hN (m + 1)
  have hmem : (u + (WittVector.teichmuller p (u.coeff 0) - u)) ^ (e + m) ∈
      Ideal.span {u ^ e, (WittVector.teichmuller p (u.coeff 0) - u) ^ (m + 1)} :=
    Ideal.add_pow_mem_of_pow_mem_of_le (m := e) (n := m + 1) _ (Ideal.subset_span (by simp))
      (Ideal.subset_span (by simp)) (by omega)
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hmem
  refine ⟨c, ?_⟩
  rw [add_sub_cancel] at hcd
  rw [← hcd, map_add, hy, mul_comm d, truncate_verschiebung_mul_eq_zero, add_zero, mul_comm c]

private theorem truncate_map_congr {S' : Type} [CommRing S'] (f : S →+* S') {n : ℕ} {a b : WittVector p S}
    (h : WittVector.truncate n a = WittVector.truncate n b) :
    WittVector.truncate n (WittVector.map f a) = WittVector.truncate n (WittVector.map f b) :=
  MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j hj => by
    rw [WittVector.map_coeff, WittVector.map_coeff, MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.1 h j hj]

end Witt

section RationalUltrascale
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {S : Type} [CommRing S] [Algebra K S]

private theorem universal_witt_monomial_scaling {ι : Type} {dep : ι → ℕ} (a : S) (J : Mat_100 dep) :
    ev K dep (fun l => WittVector.teichmuller p (C a) * exists_universal_support_polynomial p dep S l) (monomial J 1) =
      monomial J (a ^ J.sum fun v k => p ^ v.1.2 * k) := by
  have h : ∀ v : RelationTerm dep, (WittVector.teichmuller p (C a) * exists_universal_support_polynomial p dep S v.1.1).coeff v.1.2 =
      C a ^ p ^ v.1.2 * X v := fun v => by
    rw [MultivariatePolynomial_2.teichmuller_mul_coeff_2, MultivariatePolynomialTheory.support_polynomial_top_coeff]
  rw [ev, aeval_monomial, map_one, one_mul, monomial_eq]
  simp only [h, mul_pow, ← pow_mul, Finsupp.prod_mul, map_pow]
  congr 1
  rw [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]

private theorem arithmetic_action_smul_1 {n : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p K)) (t : WittVector p S)
    (z : Fin n → WittVector p S) : MultivariatePolynomial_2.arithmeticAction_1 B (fun i => t * z i) = fun i => t * MultivariatePolynomial_2.arithmeticAction_1 B z i := by
  funext i
  simp only [MultivariatePolynomial_2.arithmeticAction_1, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end RationalUltrascale

private theorem weighted_sum_eq_two_parts (p m : ℕ) (J : Mat_100 (exponent_vector 2 (m + 1))) :
    (J.sum fun v k => p ^ v.1.2 * k) = exists_ring_maps_with_nilpotent_images p J 0 + exists_ring_maps_with_nilpotent_images p J 1 := by
  rw [exists_ring_maps_with_nilpotent_images, exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.weight_apply, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l <;> simp [mul_comm]

section Subst
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

private theorem exists_relation_variable_specialization (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (hB : B' * B = 1) (e : ℕ) :
    ∃ φ : Pol_101 K (exponent_vector 3 (m + 1)) →ₐ[K] Pol_101 (Pol_101 K (exponent_vector 3 (m + 1))) (exponent_vector 2 (m + 1)),
      φ (X (relation_term_value m)) = C (X (relation_term_value m)) ∧ ∀ Q : Pol_101 K (exponent_vector 2 (m + 1)),
        φ (ev K _ (MultivariatePolynomial_2.arithmeticAction_1 B' (binary_witt_polynomials p K m e)) Q) =
          ev K _ (WittCoordinateLift.map (IsScalarTower.toAlgHom K (Pol_101 K (exponent_vector 3 (m + 1)))
              (Pol_101 (Pol_101 K (exponent_vector 3 (m + 1))) (exponent_vector 2 (m + 1))) : _ →+* _) (MultivariatePolynomial_2.arithmeticAction_1 B' (binary_witt_polynomials p K m e)) +
            fun l => WittVector.teichmuller p
                (C (X (relation_term_value m) ^ (e + m)) : Pol_101 (Pol_101 K (exponent_vector 3 (m + 1))) (exponent_vector 2 (m + 1))) *
              exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) (Pol_101 K (exponent_vector 3 (m + 1))) l) Q := by
  obtain ⟨c, hc⟩ := truncate_teichmuller_pow_eq_mul (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 1) e m
  have hu : (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 1).coeff 0 = X (relation_term_value m) := MultivariatePolynomialTheory.support_polynomial_top_coeff (relation_term_value m)
  rw [hu] at hc
  set isa_101 := IsScalarTower.toAlgHom K (Pol_101 K (exponent_vector 3 (m + 1))) (Pol_101 (Pol_101 K (exponent_vector 3 (m + 1))) (exponent_vector 2 (m + 1)))
    with h_loc_24499
  set ε := exists_universal_support_polynomial p (exponent_vector 2 (m + 1)) (Pol_101 K (exponent_vector 3 (m + 1))) with hε
  set t := WittVector.teichmuller p (C (X (relation_term_value m) ^ (e + m)) : Pol_101 (Pol_101 K (exponent_vector 3 (m + 1))) (exponent_vector 2 (m + 1)))
    with ht
  have htc : WittVector.truncate (m + 1) t =
      WittVector.truncate (m + 1) (WittVector.map (isa_101 : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 (Pol_101 K (exponent_vector 3 (m + 1))) (exponent_vector 2 (m + 1))) (exists_universal_support_polynomial p _ K 1) ^ e *
        WittVector.map (isa_101 : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 (Pol_101 K (exponent_vector 3 (m + 1))) (exponent_vector 2 (m + 1))) c) := by
    have h := truncate_map_congr (isa_101 : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 (Pol_101 K (exponent_vector 3 (m + 1))) (exponent_vector 2 (m + 1))) hc
    simp only [map_mul, map_pow, WittVector.map_teichmuller] at h
    rw [map_mul, map_pow, ← h, ht]
    simp [h_loc_24499, algebraMap_eq]
  set z : WittCoordinateLift p (Fin 3) (Pol_101 (Pol_101 K (exponent_vector 3 (m + 1))) (exponent_vector 2 (m + 1))) :=
    ![WittVector.map (isa_101 : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 (Pol_101 K (exponent_vector 3 (m + 1))) (exponent_vector 2 (m + 1))) (exists_universal_support_polynomial p _ K 0) + t * MultivariatePolynomial_2.arithmeticAction_1 B ε 1,
      WittVector.map (isa_101 : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 (Pol_101 K (exponent_vector 3 (m + 1))) (exponent_vector 2 (m + 1))) (exists_universal_support_polynomial p _ K 1),
      WittVector.map (isa_101 : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 (Pol_101 K (exponent_vector 3 (m + 1))) (exponent_vector 2 (m + 1))) (exists_universal_support_polynomial p _ K 2) + WittVector.map (isa_101 : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 (Pol_101 K (exponent_vector 3 (m + 1))) (exponent_vector 2 (m + 1))) c * MultivariatePolynomial_2.arithmeticAction_1 B ε 0]
    with hz
  have hzu : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (ev K (exponent_vector 3 (m + 1)) z : Pol_101 K (exponent_vector 3 (m + 1)) →+* _) (exists_universal_support_polynomial p _ K l)) =
        WittVector.truncate (m + 1) (z l) := truncate_eval_universal_witt z
  refine ⟨ev K _ z, ?_, fun Q => ?_⟩
  · rw [ev_variable]
    show (z 1).coeff 0 = _
    rw [hz]
    simp [WittVector.map_coeff, hu, h_loc_24499]
  rw [map_coordinate_eval]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  show WittVector.truncate (m + 1) (WittVector.map _ (MultivariatePolynomial_2.arithmeticAction_1 B' (binary_witt_polynomials p K m e) l)) =
    WittVector.truncate (m + 1) (WittVector.map _ (MultivariatePolynomial_2.arithmeticAction_1 B' (binary_witt_polynomials p K m e) l) + t * ε l)
  have hη : t * ε l = MultivariatePolynomial_2.arithmeticAction_1 B' (fun i => t * MultivariatePolynomial_2.arithmeticAction_1 B ε i) l := by
    rw [arithmetic_action_smul_1, MultivariatePolynomial_2.matrix_action_comp_1, hB, MultivariatePolynomial_2.one_matrix_action]
  rw [MultivariatePolynomial_2.witt_map_action, MultivariatePolynomial_2.witt_map_action, hη, ← congrFun (MultivariatePolynomial_2.witt_action_add B' _ _) l]
  refine MultivariatePolynomial_2.truncate_action_congr B' (fun i => ?_) l
  fin_cases i
  · show WittVector.truncate (m + 1) (WittVector.map _ (exists_universal_support_polynomial p _ K 1 ^ e * exists_universal_support_polynomial p _ K 2)) =
      WittVector.truncate (m + 1) (WittVector.map _ (exists_universal_support_polynomial p _ K 1 ^ e * exists_universal_support_polynomial p _ K 2) + t * MultivariatePolynomial_2.arithmeticAction_1 B ε 0)
    simp only [map_mul, map_pow, map_add, hzu, htc]
    rw [hz]
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_zero,
      map_add, map_mul]
    ring
  · show WittVector.truncate (m + 1) (WittVector.map _ (exists_universal_support_polynomial p _ K 0)) =
      WittVector.truncate (m + 1) (WittVector.map _ (exists_universal_support_polynomial p _ K 0) + t * MultivariatePolynomial_2.arithmeticAction_1 B ε 1)
    rw [hzu, hz]
    rfl

end Subst

theorem prime_matrix_comparison : parameter_fiber_polynomial_elimination := by
  intro p _ K _ _ m B B' e g P I hB hP
  obtain ⟨φ, h_loc_6306, hφ⟩ := exists_relation_variable_specialization (m := m) B B' hB e
  have hdvd := map_dvd φ hP
  rw [map_pow, h_loc_6306, hφ P, exists_eval_sub_eq_sum _ _ P subset_rfl, ← map_pow, C_dvd_iff_dvd_coeff] at hdvd
  have h := hdvd I
  simp only [← map_coordinate_eval, universal_witt_monomial_scaling, IsScalarTower.toAlgHom_apply, algebraMap_eq,
    C_mul_monomial, coeff_sum, coeff_monomial, Finset.sum_ite_eq'] at h
  split_ifs at h with hI
  · rwa [weighted_sum_eq_two_parts, ← pow_mul, mul_comm] at h
  · rw [derivation_eq_sum_pderiv_1, notMem_support_iff.1 hI, map_zero, mul_zero]
    exact dvd_zero _

end w_arith.witt_lift_polynomial_condition
