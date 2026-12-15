import P.FieldTuple_M62871
import P.WeightedEvalMemFiltration_M25421
import Q.ArithmeticAction_M31110

section

noncomputable section

namespace ExplicitBounds_1.PolynomialAlgebra_2

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  {x : η → WittVector p S}

variable (p K n x) in
theorem witt_evaluation_submodule_mono : Monotone (witt_evaluation_submodule p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => mem_iff_support_weight_le.2 fun d hd => (mem_iff_support_weight_le.1 hQ d hd).trans hab

variable (p n x) in
theorem algebra_map_mem_witt_evaluation (c : K) : algebraMap K S c ∈ witt_evaluation_submodule p K n x 0 := by
  classical
  refine ⟨MvPolynomial.C c, mem_iff_support_weight_le.2 fun d hd => ?_, by simp⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
  obtain rfl : 0 = d := by by_contra h; simp [h] at hd
  simp [finrank_adjoin_le_card_of_galois_labels]

variable (p K n x) in
theorem one_mem_witt_evaluation_zero : (1 : S) ∈ witt_evaluation_submodule p K n x 0 := by
  simpa using algebra_map_mem_witt_evaluation p n x (1 : K)

theorem mul_mem_witt_evaluation_submodule {a b : ℝ} {y z : S} (hy : y ∈ witt_evaluation_submodule p K n x a)
    (hz : z ∈ witt_evaluation_submodule p K n x b) : y * z ∈ witt_evaluation_submodule p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, mul_mem_weight_filtration_add_2 hQ hR, by simp⟩

theorem pow_mem_witt_evaluation_submodule_1 {a : ℝ} {y : S} (hy : y ∈ witt_evaluation_submodule p K n x a) (e : ℕ) :
    y ^ e ∈ witt_evaluation_submodule p K n x (e * a) := by
  induction e with
  | zero => simpa using one_mem_witt_evaluation_zero p K n x
  | succ e ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact mul_mem_witt_evaluation_submodule ih hy

theorem int_mul_mem_witt_evaluation (m : ℤ) {k : ℝ} {y : S} (hy : y ∈ witt_evaluation_submodule p K n x k) :
    (m : S) * y ∈ witt_evaluation_submodule p K n x k := by
  rw [← zsmul_eq_mul]
  exact zsmul_mem hy m

theorem aeval_mem_witt_submodule {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ witt_evaluation_submodule p K n x (u v))
    (P : MvPolynomial σ K) {k : ℝ} (hP : ∀ d ∈ P.support, Finsupp.weight u d ≤ k) :
    MvPolynomial.aeval g P ∈ witt_evaluation_submodule p K n x k :=
  ExplicitBounds_1.AlgebraFiltration.weighted_eval_mem_filtration _ (witt_evaluation_submodule_mono p K n x) (one_mem_witt_evaluation_zero p K n x)
    (fun _ _ _ _ => mul_mem_witt_evaluation_submodule) u g hg P k hP

variable (p K) in
theorem variable_mem_weight_filtration_const_two (v : RelationTerm fun _ : η => n) :
    (MvPolynomial.X v : Pol_101 K fun _ : η => n) ∈ weight_filtration_1 p (fun _ : η => n) K 1 (exists_monic_division_degree_bound p v) :=
  mem_iff_support_weight_le.2 fun d hd => by
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
    simp [hd, finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single]

variable (K x) in
theorem witt_matrix_lift_bound (v : RelationTerm fun _ : η => n) :
    (x v.1.1).coeff v.1.2 ∈ witt_evaluation_submodule p K n x (exists_monic_division_degree_bound p v) :=
  ⟨MvPolynomial.X v, variable_mem_weight_filtration_const_two p K v, by simp [ev]⟩

variable (K n x) in
theorem witt_coordinate_size_bound (l : η) : witt_vector_size_bound p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact witt_matrix_lift_bound K x ⟨(l, j), hj⟩

variable (K n x) in
theorem witt_size_bound_int_cast (m : ℤ) : witt_vector_size_bound p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul,
    zero_div]
  exact algebra_map_mem_witt_evaluation p n x _

variable (p K n x) in
private def ring_complexity_filtration : MultivariatePolynomial_2.Mri_100 S where
  F z := (witt_evaluation_submodule p K n x (z / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using one_mem_witt_evaluation_zero p K n x
  mul ha hb := by simpa [add_div] using mul_mem_witt_evaluation_submodule ha hb

private theorem witt_coefficient_step {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
    witt_vector_size_bound p K n x c a ↔ MultivariatePolynomial_2.witt_coefficient_condition (ring_complexity_filtration p K n x) c (n - 1) a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key (j : ℕ) : (c : ℝ) * p ^ (j + 1) / p ^ n = ((c * p ^ j : ℤ) : ℝ) / p ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    field_simp
    push_cast
    ring
  refine forall_congr' fun j => ?_
  rw [key]
  exact ⟨fun h hj => h (by omega), fun h hj => h (by omega)⟩

omit [Fact p.Prime] in
private theorem witt_vector_size_bound.witt_size_bound_of_pos_imp {c : ℝ} {a : WittVector p S}
    (h : 0 < n → witt_vector_size_bound p K n x c a) : witt_vector_size_bound p K n x c a :=
  fun j hj => h (by omega) j hj

section CharP

variable [CharP K p]

theorem witt_vector_size_bound.add {c : ℕ} {a b : WittVector p S} (ha : witt_vector_size_bound p K n x c a)
    (hb : witt_vector_size_bound p K n x c b) : witt_vector_size_bound p K n x c (a + b) :=
  .witt_size_bound_of_pos_imp fun hn => (witt_coefficient_step hn).2
    (((witt_coefficient_step hn).1 ha).add ((witt_coefficient_step hn).1 hb))

theorem witt_vector_size_bound.exi_106 {c : ℕ} {a : WittVector p S} (ha : witt_vector_size_bound p K n x c a) :
    witt_vector_size_bound p K n x c (-a) :=
  .witt_size_bound_of_pos_imp fun hn => (witt_coefficient_step hn).2 ((witt_coefficient_step hn).1 ha).exi_106

theorem witt_vector_size_bound.mul {c c' : ℕ} {a b : WittVector p S} (ha : witt_vector_size_bound p K n x c a)
    (hb : witt_vector_size_bound p K n x c' b) : witt_vector_size_bound p K n x (c + c' : ℕ) (a * b) :=
  .witt_size_bound_of_pos_imp fun hn => (witt_coefficient_step hn).2
    ((((witt_coefficient_step hn).1 ha).mul ((witt_coefficient_step hn).1 hb)).ideal_morphism_transport (by push_cast; rfl))

theorem witt_evaluation_submodule_le_scaled {η' : Type} {y : η' → WittVector p S} {c : ℕ}
    (hy : ∀ l, witt_vector_size_bound p K n x c (y l)) (k : ℝ) :
    witt_evaluation_submodule p K n y k ≤ witt_evaluation_submodule p K n x (c * k) := by
  rintro _ ⟨Q, hQ, rfl⟩
  refine aeval_mem_witt_submodule (fun v : RelationTerm fun _ : η' => n => (y v.1.1).coeff v.1.2)
    (fun v => c * exists_monic_division_degree_bound p v) (fun v => ?_) Q fun d hd => ?_
  · simpa [mul_div_assoc, exists_monic_division_degree_bound] using hy v.1.1 v.1.2 v.2
  · have hw : Finsupp.weight (fun v : RelationTerm fun _ : η' => n => (c : ℝ) * exists_monic_division_degree_bound p v) d =
        c * finrank_adjoin_le_card_of_galois_labels p 1 d := by
      simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
    rw [hw]
    exact mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 hQ d hd) c.cast_nonneg

end CharP

theorem polynomial_model_condition_holds : polynomial_model_condition_3 := fun p _ K _ _ n _ _ _ _ x =>
  ⟨witt_evaluation_submodule_mono p K n x, one_mem_witt_evaluation_zero p K n x, fun _ _ _ _ => mul_mem_witt_evaluation_submodule,
    witt_coordinate_size_bound K n x, witt_size_bound_int_cast K n x, fun _ _ _ ha hb => ⟨ha.add hb, ha.exi_106⟩,
    fun _ _ _ _ => witt_vector_size_bound.mul, fun _ _ _ k hy => witt_evaluation_submodule_le_scaled hy k⟩

end ExplicitBounds_1.PolynomialAlgebra_2
