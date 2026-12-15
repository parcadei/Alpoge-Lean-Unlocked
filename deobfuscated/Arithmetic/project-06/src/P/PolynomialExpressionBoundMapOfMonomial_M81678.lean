import P.IntegralSubsetMonomials_M04125

noncomputable section
namespace w_arith.IntegralPoints_1.intermediate_number_field_condition_2
open Polynomial

variable {R : Type} [CommRing R]

def binary_specialization_1 (G : MvPolynomial (Fin 2) R) (N : ℕ) : R[X] :=
  ∑ d ∈ G.support, if d 0 + d 1 = N then monomial (d 0) (G.coeff d) else 0

def polynomial_expression_bound_map_of_monomials (a c : R) : R[X][X] := C (C a * X) + C (C c) * X

def chart_comparison_of_graded_generators (a c : R) (p : ℕ) : R[X][X] :=
  ∑ i ∈ Finset.range p, polynomial_expression_bound_map_of_monomials a c ^ i * (C (C c) * X) ^ (p - 1 - i)

def term (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) (d : Fin 2 →₀ ℕ) : R[X][X] :=
  if d 0 + d 1 < N then C (C (G.coeff d * a ^ (N - 1 - (d 0 + d 1)))) * polynomial_expression_bound_map_of_monomials a c ^ d 0 * X ^ d 1
  else C (C (G.coeff d) * X) * chart_comparison_of_graded_generators a c (d 0) * X ^ d 1

def finite_polynomial_system_estimate (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) : R[X][X] :=
  X ^ N + ∑ d ∈ G.support, term G N a c d

theorem linear_form_pow_decomposition (a c : R) (p : ℕ) : chart_comparison_of_graded_generators a c p * C (C a * X) + (C (C c) * X) ^ p = polynomial_expression_bound_map_of_monomials a c ^ p :=
  geom_sum₂_mul_add _ _ p

theorem support_degree_le_product {G : MvPolynomial (Fin 2) R} {N : ℕ} (hG : G.totalDegree ≤ N) {d : Fin 2 →₀ ℕ}
    (hd : d ∈ G.support) : d 0 + d 1 ≤ N := by
  have h := (MvPolynomial.le_totalDegree hd).trans hG
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h

def iterated_polynomial_degree_condition (A : R[X][X]) (e : ℕ) : Prop := ∀ j, (A.coeff j).natDegree ≤ e - j ∧ (e < j → A.coeff j = 0)

theorem iterated_polynomial_degree_condition.norm_sum_le_homogeneous_card {A : R[X][X]} {e : ℕ} (h : iterated_polynomial_degree_condition A e) : conjugate_point_condition A e := fun j hj ↦ by
  have h1 := (h j).1
  have h2 : j ≤ e := by
    by_contra h'
    exact hj ((h j).2 (by omega))
  omega

theorem iterated_polynomial_degree_condition.mono {A : R[X][X]} {e f : ℕ} (h : iterated_polynomial_degree_condition A e) (he : e ≤ f) : iterated_polynomial_degree_condition A f := fun j ↦
  ⟨(h j).1.trans (by omega), fun hj ↦ (h j).2 (by omega)⟩

theorem bivariate_degree_zero_polynomial (e : ℕ) : iterated_polynomial_degree_condition (0 : R[X][X]) e := fun j ↦ by simp

theorem iterated_polynomial_degree_condition.add {A B : R[X][X]} {e : ℕ} (ha : iterated_polynomial_degree_condition A e) (hb : iterated_polynomial_degree_condition B e) : iterated_polynomial_degree_condition (A + B) e := fun j ↦ by
  rw [coeff_add]
  exact ⟨(natDegree_add_le _ _).trans (max_le (ha j).1 (hb j).1),
    fun hj ↦ by rw [(ha j).2 hj, (hb j).2 hj, add_zero]⟩

theorem iterated_polynomial_degree_condition.mul {A B : R[X][X]} {e f : ℕ} (ha : iterated_polynomial_degree_condition A e) (hb : iterated_polynomial_degree_condition B f) : iterated_polynomial_degree_condition (A * B) (e + f) := fun j ↦ by
  rw [coeff_mul]
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ (fun x hx ↦ ?_)
    replace hx : x.1 + x.2 = j := by simpa using hx
    by_cases h1 : x.1 ≤ e
    · by_cases h2 : x.2 ≤ f
      · have h3 := (ha x.1).1
        have h4 := (hb x.2).1
        exact natDegree_mul_le.trans (by omega)
      · rw [(hb x.2).2 (by omega), mul_zero, natDegree_zero]
        exact Nat.zero_le _
    · rw [(ha x.1).2 (by omega), zero_mul, natDegree_zero]
      exact Nat.zero_le _
  · intro hj
    refine Finset.sum_eq_zero (fun x hx ↦ ?_)
    replace hx : x.1 + x.2 = j := by simpa using hx
    by_cases h1 : x.1 ≤ e
    · rw [(hb x.2).2 (by omega), mul_zero]
    · rw [(ha x.1).2 (by omega), zero_mul]

theorem bivariate_degree_constant_1 (p : R[X]) {e : ℕ} (hp : p.natDegree ≤ e) : iterated_polynomial_degree_condition (C p) e := fun j ↦ by
  rw [coeff_C]
  split_ifs with h
  · subst h
    exact ⟨by simpa using hp, fun h ↦ absurd h (Nat.not_lt_zero _)⟩
  · exact ⟨by simp, fun _ ↦ rfl⟩

theorem bivariate_degree_variable : iterated_polynomial_degree_condition (X : R[X][X]) 1 := fun j ↦ by
  rw [coeff_X]
  split_ifs with h
  · subst h
    simp
  · exact ⟨by simp, fun _ ↦ rfl⟩

theorem iterated_polynomial_degree_condition.pow {A : R[X][X]} {e : ℕ} (ha : iterated_polynomial_degree_condition A e) (n : ℕ) : iterated_polynomial_degree_condition (A ^ n) (n * e) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul, ← C_1]
    exact bivariate_degree_constant_1 _ (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul ha

theorem iterated_polynomial_degree_condition.pol_100 {ι : Type*} {e : ℕ} (s : Finset ι) (F : ι → R[X][X]) (h : ∀ i ∈ s, iterated_polynomial_degree_condition (F i) e) :
    iterated_polynomial_degree_condition (∑ i ∈ s, F i) e :=
  Finset.sum_induction F (fun A ↦ iterated_polynomial_degree_condition A e) (fun _ _ ha hb ↦ ha.add hb) (bivariate_degree_zero_polynomial e) h

theorem nat_degree_constant_mul_variable_le (a : R[X]) : (C a * X : R[X][X]).natDegree ≤ 1 :=
  (natDegree_C_mul_le _ _).trans natDegree_X_le

theorem bivariate_degree_scalar_mul_variable (c : R) : iterated_polynomial_degree_condition (C (C c) * X : R[X][X]) 1 := by
  have h := (bivariate_degree_constant_1 (C c) (e := 0) (natDegree_C c).le).mul bivariate_degree_variable
  rwa [zero_add] at h

theorem bivariate_degree_linear_form (a c : R) : iterated_polynomial_degree_condition (polynomial_expression_bound_map_of_monomials a c) 1 :=
  (bivariate_degree_constant_1 _ ((natDegree_C_mul_le a X).trans natDegree_X_le)).add (bivariate_degree_scalar_mul_variable c)

theorem chart_polynomial_bidegree_bound (a c : R) (p : ℕ) : iterated_polynomial_degree_condition (chart_comparison_of_graded_generators a c p) (p - 1) :=
  iterated_polynomial_degree_condition.pol_100 _ _ fun i hi ↦ by
    rw [Finset.mem_range] at hi
    exact (((bivariate_degree_linear_form a c).pow i).mul ((bivariate_degree_scalar_mul_variable c).pow (p - 1 - i))).mono (by omega)

theorem conjugate_point_condition_of_degree_le (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) (hG : G.totalDegree ≤ N) :
    conjugate_point_condition (finite_polynomial_system_estimate G N a c) N := by
  refine iterated_polynomial_degree_condition.norm_sum_le_homogeneous_card (iterated_polynomial_degree_condition.add ?_ (iterated_polynomial_degree_condition.pol_100 _ _ fun d hd ↦ ?_))
  · have h := (bivariate_degree_variable (R := R)).pow N
    rwa [mul_one] at h
  · have hs := support_degree_le_product hG hd
    unfold term
    split_ifs with h
    · exact (((bivariate_degree_constant_1 _ (natDegree_C _).le).mul ((bivariate_degree_linear_form a c).pow _)).mul (bivariate_degree_variable.pow _)).mono (by omega)
    · rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
      · rw [h0, show chart_comparison_of_graded_generators a c 0 = 0 by simp [chart_comparison_of_graded_generators], mul_zero, zero_mul]
        exact bivariate_degree_zero_polynomial N
      · exact (((bivariate_degree_constant_1 _ ((natDegree_C_mul_le _ _).trans natDegree_X_le)).mul (chart_polynomial_bidegree_bound a c _)).mul
          (bivariate_degree_variable.pow _)).mono (by omega)

theorem nat_degree_linear_factor_le_one (a c : R) : (polynomial_expression_bound_map_of_monomials a c).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C _).le.trans (Nat.zero_le _)) (nat_degree_constant_mul_variable_le _))

theorem chart_polynomial_nat_degree_le (a c : R) (p : ℕ) : (chart_comparison_of_graded_generators a c p).natDegree ≤ p - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have h1 := natDegree_pow_le_of_le i (nat_degree_linear_factor_le_one a c)
    have h2 := natDegree_pow_le_of_le (p - 1 - i) (nat_degree_constant_mul_variable_le (C c))
    exact natDegree_mul_le.trans (by omega)

theorem system_polynomial_monic_and_degree [Nontrivial R] (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) (hN : 1 ≤ N) (hG : G.totalDegree ≤ N) :
    (finite_polynomial_system_estimate G N a c).Monic ∧ (finite_polynomial_system_estimate G N a c).natDegree = N := by
  have htail : (∑ d ∈ G.support, term G N a c d).natDegree ≤ N - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun d hd ↦ by
      have hs := support_degree_le_product hG hd
      unfold term
      split_ifs with h
      · have h1 := natDegree_pow_le_of_le (d 0) (nat_degree_linear_factor_le_one a c)
        have h2 := natDegree_X_pow_le (R := R[X]) (d 1)
        have h3 := natDegree_C (R := R[X]) (C (G.coeff d * a ^ (N - 1 - (d 0 + d 1))))
        refine natDegree_mul_le.trans ?_
        have h4 := (natDegree_mul_le (p := C (C (G.coeff d * a ^ (N - 1 - (d 0 + d 1))))) (q := polynomial_expression_bound_map_of_monomials a c ^ d 0))
        omega
      · rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
        · rw [h0, show chart_comparison_of_graded_generators a c 0 = 0 by simp [chart_comparison_of_graded_generators], mul_zero, zero_mul, natDegree_zero]
          exact Nat.zero_le _
        · have h1 := chart_polynomial_nat_degree_le a c (d 0)
          have h2 := natDegree_X_pow_le (R := R[X]) (d 1)
          have h3 := natDegree_C (R := R[X]) (C (G.coeff d) * X)
          refine natDegree_mul_le.trans ?_
          have h4 := (natDegree_mul_le (p := C (C (G.coeff d) * X)) (q := chart_comparison_of_graded_generators a c (d 0)))
          omega
  have exists_weighted_homogeneous_monic_relation : (∑ d ∈ G.support, term G N a c d).degree < (N : WithBot ℕ) :=
    (degree_le_of_natDegree_le htail).trans_lt (by exact_mod_cast (by omega : N - 1 < N))
  refine ⟨monic_X_pow_add exists_weighted_homogeneous_monic_relation, ?_⟩
  rw [finite_polynomial_system_estimate, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem affine_specialization_identity {L : Type*} [CommRing L] (φ : R →+* L) (G : MvPolynomial (Fin 2) R) (N : ℕ) (c : R)
    (hN : 1 ≤ N) (hG : G.totalDegree ≤ N) (t y : L) :
    φ ((binary_specialization_1 G N).eval c) * (finite_polynomial_system_estimate G N ((binary_specialization_1 G N).eval c) c).eval₂ (eval₂RingHom φ t) (φ ((binary_specialization_1 G N).eval c) * y)
      = φ ((binary_specialization_1 G N).eval c) ^ N * MvPolynomial.eval₂ φ ![t + φ c * y, y] G := by
  set a := (binary_specialization_1 G N).eval c with ha
  set A := φ a with hA
  set ev : R[X][X] →+* L := eval₂RingHom (eval₂RingHom φ t) (A * y) with exi_115
  change A * ev (finite_polynomial_system_estimate G N a c) = _
  have h_loc_12429 : ∀ x, ev (C (C x)) = φ x := fun x ↦ by simp [ev]
  have hCX : ∀ x, ev (C (C x * X)) = φ x * t := fun x ↦ by simp [ev]
  have hX : ev X = A * y := by simp [ev]
  have h_subset_83 : ev (C (C c) * X) = φ c * (A * y) := by rw [map_mul, h_loc_12429, hX]
  have coefficient_linear_map_3 : ev (polynomial_expression_bound_map_of_monomials a c) = A * (t + φ c * y) := by
    rw [polynomial_expression_bound_map_of_monomials, map_add, hCX, h_subset_83]
    ring
  have htail : ∀ p, ev (chart_comparison_of_graded_generators a c p) * (A * t) = (A * (t + φ c * y)) ^ p - (φ c * (A * y)) ^ p := fun p ↦ by
    have h := congrArg ev (linear_form_pow_decomposition a c p)
    rw [map_add, map_mul, map_pow, map_pow, hCX, h_subset_83, coefficient_linear_map_3] at h
    linear_combination h
  have h_loc_5629 : ∀ d ∈ G.support, A * ev (term G N a c d) = A ^ N * (φ (G.coeff d) * ((t + φ c * y) ^ d 0 * y ^ d 1))
      - A ^ N * y ^ N * (if d 0 + d 1 = N then φ (G.coeff d) * φ c ^ d 0 else 0) := by
    intro d hd
    have hs := support_degree_le_product hG hd
    unfold term
    split_ifs with h1 h2 h2
    · omega
    · rw [map_mul, map_mul, map_pow, map_pow, coefficient_linear_map_3, h_loc_12429, hX, map_mul, map_pow]
      have hN' : N = (N - 1 - (d 0 + d 1)) + d 0 + d 1 + 1 := by omega
      generalize N - 1 - (d 0 + d 1) = k at hN' ⊢
      rw [← hA, hN']
      simp only [mul_pow]
      ring
    · rw [map_mul, map_mul, map_pow, hX, hCX]
      have h := htail (d 0)
      rw [← h2]
      simp only [mul_pow] at h ⊢
      linear_combination (φ (G.coeff d) * (A * y) ^ d 1) * h
    · omega
  have htop : A = ∑ d ∈ G.support, if d 0 + d 1 = N then φ (G.coeff d) * φ c ^ d 0 else 0 := by
    rw [hA, ha, binary_specialization_1, eval_finset_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp [eval_monomial]
  have h_loc_10308 : MvPolynomial.eval₂ φ ![t + φ c * y, y] G =
      ∑ d ∈ G.support, φ (G.coeff d) * ((t + φ c * y) ^ d 0 * y ^ d 1) := by
    rw [MvPolynomial.eval₂_eq']
    simp [Fin.prod_univ_two]
  calc A * ev (finite_polynomial_system_estimate G N a c) = A * (A * y) ^ N + ∑ d ∈ G.support, A * ev (term G N a c d) := by
        rw [finite_polynomial_system_estimate, map_add, map_pow, hX, map_sum, mul_add, Finset.mul_sum]
    _ = A * (A * y) ^ N + ∑ d ∈ G.support, (A ^ N * (φ (G.coeff d) * ((t + φ c * y) ^ d 0 * y ^ d 1))
          - A ^ N * y ^ N * (if d 0 + d 1 = N then φ (G.coeff d) * φ c ^ d 0 else 0)) := by
        rw [Finset.sum_congr rfl h_loc_5629]
    _ = A * (A * y) ^ N + A ^ N * MvPolynomial.eval₂ φ ![t + φ c * y, y] G - A ^ N * y ^ N * A := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← htop, h_loc_10308]
        ring
    _ = A ^ N * MvPolynomial.eval₂ φ ![t + φ c * y, y] G := by ring

end w_arith.IntegralPoints_1.intermediate_number_field_condition_2
