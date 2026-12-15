import P.WittPolynomialCoeffBound_M16729
import P.CartierImageCondition_M63012

open scoped BigOperators
noncomputable section

namespace ExplicitBounds_1.PolynomialDegreeBounds_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

omit [CharP K p] [Finite α] [Finite β] in
private theorem eval_support_inl {I : Mat_100 fun _ : α ⊕ β => n}
    {v : RelationTerm fun _ : α ⊕ β => n} (wed_100 : v ∈ I.support) {a : α} (ha : v.1.1 = .inl a) :
    ev K _ (extended_variable_polynomial p K n den num) (monomial I 1) = 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_eq_zero wed_100 ?_
  rw [ha]
  simp [extended_variable_polynomial, Finsupp.mem_support_iff.1 wed_100]

omit [CharP K p] in
private theorem derivative_pull_inl_eq_zero (N : IntegralPolynomialModel.polynomial_coordinate_index K n α) {J : Mat_100 fun _ : α ⊕ β => n}
    {v : RelationTerm fun _ : α ⊕ β => n} (wed_100 : v ∈ J.support) {l : β} (hl : v.1.1 = .inr l) :
    D p K J (IntegralPolynomialModel.torus_approximation_of_linear_maps p K n .inl N) = 0 := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  let ω : α ⊕ β → ℝ := Sum.elim 0 1
  have hω : ∀ x, 0 ≤ ω x := by rintro (_ | _) <;> simp [ω]
  have hN : IntegralPolynomialModel.torus_approximation_of_linear_maps p K n .inl N ∈ weight_filtration_1 p _ K ω 0 := by
    rw [model_map_eq_rename]
    exact rename_mem_weight_filtration_of_le p K Sum.inl_injective ω 0
      (mem_iff_support_weight_le.2 fun a _ => by simp [ω, finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply])
  have blo_104 : 0 < finrank_adjoin_le_card_of_galois_labels p ω J := by
    rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_pos' (fun u _ => smul_nonneg (Nat.zero_le _)
      (mul_nonneg (hω _) (monic_division_degree_bound_pos u).le)) ⟨v, wed_100, ?_⟩
    rw [hl]
    exact smul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 wed_100))
      (by simpa [ω] using monic_division_degree_bound_pos v)
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  linarith [mem_iff_support_weight_le.1 (derivative_mem_weight_filtration_2 J hN) a ha, degree_nonneg_of_effective (p := p) hω a]

theorem torus_substitution_mul (t : ℕ) (N : IntegralPolynomialModel.polynomial_coordinate_index K n α) (A :
    IntegralPolynomialModel.polynomial_coordinate_index K n (α ⊕ β)) :
    polynomial_index_endomorphism p K n den num t (IntegralPolynomialModel.torus_approximation_of_linear_maps p K n .inl N * A) =
      IntegralPolynomialModel.torus_approximation_of_linear_maps p K n .inl N * polynomial_index_endomorphism p K n den num t A := by
  classical
  rw [cleared_witt_coefficient_formula, cleared_witt_coefficient_formula, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : ∃ v ∈ I.support, ∃ a, v.1.1 = .inl a
  · obtain ⟨v, wed_100, a, ha⟩ := hI
    simp [eval_support_inl den num wed_100 ha]
  simp only [not_exists, not_and] at hI
  rw [← mul_assoc, derivative_mul_antidiagonal, Finset.sum_eq_single (0, I), degree_zero_1, Module.End.one_apply]
  · dsimp only
    ring
  · rintro ⟨J, J'⟩ hq eva_108
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    obtain ⟨v, wed_100⟩ : J.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      simp_all
    have h_mem_1099 : v ∈ I.support := by
      simp only [← hq, Finsupp.mem_support_iff, Finsupp.add_apply] at wed_100 ⊢
      omega
    rcases h : v.1.1 with a | l
    · exact absurd h (hI v h_mem_1099 a)
    · rw [derivative_pull_inl_eq_zero N wed_100 h, zero_mul]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)) h

theorem torus_substitution_one {t : ℕ} (hn : 0 < n) (ht : 0 < t) :
    polynomial_index_endomorphism p K n den num t 1 = IntegralPolynomialModel.sum_variable_polynomial p K n (β := β) den ^ (n * t) :=
        by
  classical
  rw [cleared_witt_coefficient_formula, Finset.sum_eq_single 0]
  · simp only [degree_zero_1, Module.End.one_apply, relation_term_weight_2, map_zero, Nat.sub_zero, ← one_def,
      map_one, mul_one, one_mul, IntegralPolynomialModel.sum_variable_polynomial, sum_indexed_witt_vector, ← pow_mul]
    ring_nf
  · intro I _ hI
    simp [derivation_eq_sum_pderiv_1, coeff_one, Ne.symm hI]
  · intro h
    exact absurd (mem_prime_finset_iff_rank_lt.2 (by rw [weighted_rank_zero]; exact_mod_cast ht)) h

omit [CharP K p] in
private theorem eval_monomial_mem {ι κ : Type} {τ : ι → ℝ} (z : WittCoordinateLift p κ (IntegralPolynomialModel.polynomial_coordinate_index K n
    ι)) (a : ℝ)
    (hz : ∀ v : RelationTerm fun _ : κ => n, (z v.1.1).coeff v.1.2 ∈ weight_filtration_1 p _ K τ (a * exists_monic_division_degree_bound p v))
    (I : Mat_100 fun _ : κ => n) : ev K _ z (monomial I 1) ∈ weight_filtration_1 p _ K τ (a * finrank_adjoin_le_card_of_galois_labels p 1 I) := by
  classical
  have key (s : Finset (RelationTerm fun _ : κ => n)) : ∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v ∈
      weight_filtration_1 p _ K τ (∑ v ∈ s, (I v : ℝ) * (a * exists_monic_division_degree_bound p v)) := by
    induction s using Finset.induction_on with
    | empty => simpa using one_mem_weight_filtration_zero_1 (p := p) (K := K) (ω := τ) le_rfl
    | insert v s wed_100 ih =>
      rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
      exact mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (hz v) _) ih
  have e : a * finrank_adjoin_le_card_of_galois_labels p 1 I = ∑ v ∈ I.support, (I v : ℝ) * (a * exists_monic_division_degree_bound p v) := by
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

omit [Finite α] [Finite β] in
private theorem extended_variable_coeff_identity {c : ℕ} (hden : den.totalDegree ≤ c)
    (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (v : RelationTerm fun _ : α ⊕ β => n) :
    (extended_variable_polynomial p K n den num v.1.1).coeff v.1.2 ∈ weight_filtration_1 p _ K τ (t₀ * (n * c + 1) * exists_monic_division_degree_bound p v) := by
  have wed_100 : v.1.2 < n := v.2
  rcases h : v.1.1 with a | l
  · simp [extended_variable_polynomial]
  let u : ℝ := t₀ * p / (p : ℝ) ^ n
  have hrel : MultivariatePolynomial_2.witt_coefficient_condition (real_weight_polynomial_complexity_filtration p K n τ u) ((c : ℤ) + 1) (n - 1)
      (IntegralPolynomialModel.right_witt_coordinate_lift p K n den num l) := by
    intro j hj
    have hb := rational_substitution_weight_bound (n := n) den num hden hnum ht₀ hτ l (j := j) (by omega)
    rw [mem_scaled_filtration_iff_1]
    convert hb using 2
    simp only [u]
    push_cast
    ring
  have hinv : MultivariatePolynomial_2.witt_coefficient_condition (real_weight_polynomial_complexity_filtration p K n τ u) (((n : ℤ) - 1) * c) (n - 1)
      (-witt_component_operator n (sum_indexed_witt_vector p K n (β := β) den)) := by
    intro j hj
    have hb := neg_sum_coeff_weight_bound
      (fun j hj => witt_polynomial_coeff_bound (n := n) den hden ht₀ hτ hj) (j := j) (by omega)
    rw [mem_scaled_filtration_iff_1]
    convert hb using 2
    simp only [u]
    push_cast
    ring
  have hb := MultivariatePolynomial_2.witt_coefficient_condition.mul hrel hinv v.1.2 (by omega)
  rw [mem_scaled_filtration_iff_1] at hb
  simp only [extended_variable_polynomial, Sum.elim_inr]
  convert hb using 2
  simp only [u, exists_monic_division_degree_bound]
  push_cast
  ring

theorem torus_substitution_weight_bound {c t : ℕ} (hn : 0 < n) (hden : den.totalDegree ≤ c)
    (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ γ : ℝ} {A : IntegralPolynomialModel.polynomial_coordinate_index K n
        (α ⊕ β)}
    (ht₀ : 0 ≤ t₀) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (hA : A ∈ weight_filtration_1 p _ K τ γ) :
    polynomial_index_endomorphism p K n den num t A ∈ weight_filtration_1 p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ)) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [cleared_witt_coefficient_formula]
  refine Submodule.sum_mem _ fun I hI => ?_
  have hd := mem_prime_finset_iff_rank_lt.1 hI
  have hL := multi_index_weight_le_1 hn hd.le
  have h_loc_18266 := pow_mem_weight_filtration_4 (witt_polynomial_coeff_bound den hden ht₀ hτ hn)
    (n * (p ^ (n - 1) * t - relation_term_weight_2 p I))
  have h_loc_25038 := eval_monomial_mem (extended_variable_polynomial p K n den num) (t₀ * (n * c + 1))
    (extended_variable_coeff_identity den num hden hnum ht₀ hτ) I
  refine mem_weight_filtration_mono_2 ?_ (mul_mem_weight_filtration_add_2 (derivative_mem_weight_filtration_2 I hA) (mul_mem_weight_filtration_add_2 h_loc_18266 h_loc_25038))
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpn : ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
    rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ hp.ne')]
  have exists_weighted_homogeneous_monic_relation := weight_at_one (p := p) I
  have he : ((n * (p ^ (n - 1) * t - relation_term_weight_2 p I) : ℕ) : ℝ) *
      (t₀ * c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) = n * t₀ * c * (t - finrank_adjoin_le_card_of_galois_labels p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub hL, Nat.cast_mul, zero_add, pow_one, exists_weighted_homogeneous_monic_relation]
    linear_combination (n * t₀ * c * t) * hpn
  rw [he]
  have h1 : t₀ * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ t₀ * t := mul_le_mul_of_nonneg_left hd.le ht₀
  have h2 : 0 ≤ t₀ * c * t := by positivity
  have h3 := degree_nonneg_of_effective (p := p) (fun l => (hτ l).1) I
  push_cast
  nlinarith

end ExplicitBounds_1.PolynomialDegreeBounds_1
