module
public import P.WeightSingle_M64897

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialIndependence_3
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

section ring
variable {K : Type} [CommRing K] {y : RelationTerm dep}

theorem first_derivative_mul (x : RelationTerm dep) (Q R : Pol_101 K dep) :
    D p K (Finsupp.single x 1) (Q * R) = Q * D p K (Finsupp.single x 1) R + R * D p K (Finsupp.single x 1) Q := by
  rw [derivation_eq_sum_pderiv_3 x (Q * R), derivation_eq_sum_pderiv_3 x Q, derivation_eq_sum_pderiv_3 x R, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pderiv_mul]
  ring

omit [Fintype ι] in
theorem derivative_variable_mem_criterion (hy : y.1.2 + 1 = dep y.1.1) (x u : RelationTerm dep) :
    D p K (Finsupp.single x 1) (X u) ∈ uniform_polynomial_criterion K y := by
  refine supported_mono ?_ (relation_derivative_variable x u).2.2
  rintro t ⟨h1, h2⟩ rfl
  have := u.2
  rw [← h1] at this
  omega

theorem derivation_mem_polynomial_criterion (hy : y.1.2 + 1 = dep y.1.1) (x : RelationTerm dep) {a : Pol_101 K dep} (ha : a ∈ uniform_polynomial_criterion K y) :
    D p K (Finsupp.single x 1) a ∈ uniform_polynomial_criterion K y := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, -, rfl⟩ := ha; exact derivative_variable_mem_criterion hy x u
  | algebraMap c =>
    rw [derivation_eq_sum_pderiv_3]
    exact sum_mem fun u _ => by rw [algebraMap_eq, pderiv_C, mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb => rw [first_derivative_mul]; exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

theorem derivative_single_eq_pderiv (hy : y.1.2 + 1 = dep y.1.1) (Q : Pol_101 K dep) : D p K (Finsupp.single y 1) Q = pderiv y Q := by
  rw [derivation_eq_sum_pderiv_3, Finset.sum_eq_single y, (relation_derivative_variable y y).1 rfl, one_mul]
  · intro u _ hu
    rw [(relation_derivative_variable y u).2.1, zero_mul]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have h1 : u.1.1 = y.1.1 := not_not.1 h1
    have := u.2
    rw [h1] at this
    exact hu (Subtype.ext (Prod.ext h1 (by omega)))
  · simp

variable (K y) in
def conj (E : Module.End K (Pol_101 K dep)) : Polynomial (uniform_polynomial_criterion K y) →+ Polynomial (uniform_polynomial_criterion K y) :=
  AddMonoidHom.mk' (fun f => θ K y (E (ε K y f))) fun f g => by rw [map_add, map_add, map_add]

omit [Fintype ι] in
theorem conj_apply_1 (E : Module.End K (Pol_101 K dep)) (f : Polynomial (uniform_polynomial_criterion K y)) :
    conj K y E f = θ K y (E (ε K y f)) := rfl

omit [Fintype ι] in
theorem iterate_conjugate_apply (E : Module.End K (Pol_101 K dep)) (i : ℕ) (Q : Pol_101 K dep) :
    (conj K y E)^[i] (θ K y Q) = θ K y ((E ^ i) Q) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, conj_apply_1, epsilon_theta, pow_succ', Module.End.mul_apply]

theorem conjugate_derivative_indicator_decomposition (hy : y.1.2 + 1 = dep y.1.1) (x : RelationTerm dep) : IndicatorDecomposition (conj K y (D p K (Finsupp.single x 1))) where
  mul f g := by
    rw [conj_apply_1, conj_apply_1, conj_apply_1, map_mul, first_derivative_mul, map_add, map_mul, map_mul, theta_epsilon, theta_epsilon]
  const a := ⟨⟨_, derivation_mem_polynomial_criterion hy x a.2⟩, by rw [conj_apply_1, epsilon_constant]; exact theta_eq_constant ⟨_, derivation_mem_polynomial_criterion hy x a.2⟩⟩
  var := ⟨⟨_, derivative_variable_mem_criterion hy x y⟩, by rw [conj_apply_1, eval_variable_eq_variable]; exact theta_eq_constant ⟨_, derivative_variable_mem_criterion hy x y⟩⟩

theorem derivative_mem_lower_weight_space {ω : ι → ℝ} {γ : ℝ} {Q : Pol_101 K dep} (h : Q ∈ weighted_polynomial_subspace p dep K ω γ) (I : Mat_100 dep) (i : ℕ) :
    (D p K I ^ i) Q ∈ weighted_polynomial_subspace p dep K ω (γ - i * finrank_adjoin_le_card_of_galois_labels p ω I) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact derivative_mem_weighted_subspace I ih

omit [Fintype ι] [DecidableEq ι] in
theorem terminal_relation_degree_eq_one (hy : y.1.2 + 1 = dep y.1.1) : exists_monic_division_degree_bound p y = 1 := by
  rw [exists_monic_division_degree_bound, hy, div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]

theorem galois_label_rank_mul {ω : ι → ℝ} {I J : Mat_100 dep} {k : ℕ} (h : exists_ring_maps_with_nilpotent_images p J = k • exists_ring_maps_with_nilpotent_images p I) :
    finrank_adjoin_le_card_of_galois_labels p ω J = k * finrank_adjoin_le_card_of_galois_labels p ω I := by
  rw [adjoint_weight_one_eq_sum, adjoint_weight_one_eq_sum, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  ring
end ring

variable {K : Type} [Field K] [Infinite K]

theorem bounded_derivative_set_description (I : Mat_100 dep) (i : ℕ) {c : ℝ} (h : i * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ c) (Q : Pol_101 K dep) :
    (D p K I ^ i) Q ∈ Ideal.span {x | ∃ J : Mat_100 dep, finrank_adjoin_le_card_of_galois_labels p 1 J ≤ c ∧ x = D p K J Q} := by
  have hE := derivative_pow_mem_submodule (p := p) (K := K) I i
  generalize D p K I ^ i = E at hE
  induction hE using Submodule.span_induction with
  | mem E hE =>
    obtain ⟨J, blo_104, rfl⟩ := hE
    exact Ideal.subset_span ⟨J, (galois_label_rank_mul blo_104).trans_le h, rfl⟩
  | zero => exact zero_mem _
  | add E E' _ _ hE hle_121 => exact add_mem hE hle_121
  | smul a E _ hE =>
    rw [LinearMap.smul_apply, smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ hE

theorem local_implicit_function_estimate [CharP K p] {y : RelationTerm dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0) :
    ∃ x : RelationTerm dep, exists_monic_division_degree_bound p x * p = 1 ∧ ∀ Q : Pol_101 K dep, (D p K (Finsupp.single x 1) ^ p) Q = pderiv y Q := by
  obtain ⟨⟨l, j⟩, hj⟩ := y
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy0
  refine ⟨⟨(l, j), by dsimp only at hj ⊢; omega⟩, ?_, fun Q => ?_⟩
  · have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hy' : j + 1 + 1 = dep l := hy
    change (p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l * p = 1
    rw [← hy', div_mul_eq_mul_div, ← pow_succ, div_self (pow_ne_zero _ hp)]
  · rw [single_relation_pow_prime l j 1 hj]
    exact derivative_single_eq_pderiv hy Q

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialIndependence_3
