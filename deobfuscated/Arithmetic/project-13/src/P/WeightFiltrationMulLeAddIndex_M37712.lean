import P.ExistsUniformGrowthExponent_M67765

section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β : Type}

omit [Fact p.Prime] in
theorem weight_at_one {ι : Type} (I : Mat_100 fun _ : ι => n) :
    finrank_adjoin_le_card_of_galois_labels p 1 I = relation_term_weight_2 p I * (p : ℝ) / (p : ℝ) ^ n := by
  simp only [finrank_adjoin_le_card_of_galois_labels, relation_term_weight_2, Finsupp.weight_apply, Finsupp.sum, exists_monic_division_degree_bound, Pi.one_apply, one_mul,
      Nat.cast_sum,
    Finset.sum_mul, Finset.sum_div, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  exact Finset.sum_congr rfl fun v _ => by rw [pow_succ]; ring

theorem eval_support_inl (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {I : Mat_100 fun _ : α ⊕ β => n}
    {v : RelationTerm fun _ : α ⊕ β => n}
    (wed_100 : v ∈ I.support) {a : α} (ha : v.1.1 = Sum.inl a) :
    ev K _ (extended_variable_polynomial p K n den num) (monomial I 1) = 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_eq_zero wed_100 ?_
  rw [ha]
  simp [extended_variable_polynomial, Finsupp.mem_support_iff.1 wed_100]

omit [Fact p.Prime] in
theorem relation_term_inl_map (N : AnalyticCoordinateData K n α) :
    pull p K n (Sum.inl : α → α ⊕ β) N =
      rename (fun v : RelationTerm fun _ : α => n =>
          (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : RelationTerm fun _ : α ⊕ β => n)) N := by
  refine congrArg (fun f : AnalyticCoordinateData K n α →ₐ[K] AnalyticCoordinateData K n (α ⊕ β) => f N)
      (MvPolynomial.algHom_ext fun v => ?_)
  rw [pull, ev_variable]
  erw [rename_X]
  simp [exists_universal_support_polynomial, v.2]
  rfl

theorem derivative_pull_inl_eq_zero [Fintype α] [Fintype β] (N : AnalyticCoordinateData K n α) {J : Mat_100 fun _ : α ⊕ β => n}
    {v : RelationTerm fun _ : α ⊕ β => n}
    (wed_100 : v ∈ J.support) {l : β} (hl : v.1.1 = Sum.inr l) :
    D p K J (pull p K n Sum.inl N) = 0 := by
  classical
  let ω : α ⊕ β → ℝ := Sum.elim (fun _ => 0) fun _ => 1
  have hω : ∀ x, 0 ≤ ω x := by intro x; cases x <;> simp [ω]
  have h0 : pull p K n Sum.inl N ∈ weight_filtration_1 p _ K ω 0 := by
    rw [relation_term_inl_map]
    refine mem_iff_support_weight_le.2 fun b hb => ?_
    have hme_109 : ∀ u ∈ b.support, ω u.1.1 = 0 := by
      intro u hu
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1
          (vars_rename _ _ ((mem_vars_iff_mem_support u).2 ⟨b, hb, hu⟩))
      simp [ω]
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum]
    exact (Finset.sum_eq_zero fun u hu => by rw [hme_109 u hu, zero_mul, smul_zero]).le
  have h1 := derivative_mem_weight_filtration_2 J h0
  have hpos : 0 < finrank_adjoin_le_card_of_galois_labels p ω J := by
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_pos' (fun u _ => smul_nonneg (Nat.zero_le _)
        (mul_nonneg (hω _) (monic_division_degree_bound_pos u).le))
      ⟨v, wed_100, ?_⟩
    rw [hl]
    exact smul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 wed_100)) (by simpa [ω] using monic_division_degree_bound_pos v)
  rw [← MvPolynomial.support_eq_empty]
  by_contra eva_108
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 eva_108
  have := (mem_iff_support_weight_le.1 h1) a ha
  have := degree_nonneg_of_effective (p := p) hω a
  linarith

theorem derivative_one_eq_zero {ι : Type} {dep : ι → ℕ} {I : Mat_100 dep} (hI : I ≠ 0) : D p K I 1 = 0 := by
  classical
  rw [derivation_eq_sum_pderiv_1, map_one, coeff_one]
  exact ite_eq_right_iff.2 fun h => absurd h (Ne.symm hI)

theorem growth_coefficient_eq_sum [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (t : ℕ) (A : AnalyticCoordinateData K n (α ⊕ β)) :
    exists_uniform_growth_exponent p K n den num t A = ∑ I ∈ bou_104 p (fun _ : α ⊕ β => n) t, D p K I A *
      ((coordinate_witt_vector p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - relation_term_weight_2 p I)) *
        ev K _ (extended_variable_polynomial p K n den num) (monomial I 1)) := by
  simp [exists_uniform_growth_exponent, LinearMap.sum_apply, mul_assoc]

theorem filtered_indices_const_iff {ι : Type} [Finite ι] {t : ℝ} {I : Mat_100 fun _ : ι => n} :
    I ∈ bou_104 p (fun _ : ι => n) t ↔ finrank_adjoin_le_card_of_galois_labels p 1 I < t := by
  simp only [bou_104, bounded_adjoint_spans, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

end

theorem witt_polynomial_condition_holds_2 : witt_operator_pull_mul := by
  intro p _ K _ _ n α β _ _ den num t N A
  classical
  rw [growth_coefficient_eq_sum, growth_coefficient_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : ∃ v ∈ I.support, ∃ a, v.1.1 = Sum.inl a
  · obtain ⟨v, wed_100, a, ha⟩ := hI
    rw [eval_support_inl den num wed_100 ha]
    simp
  simp only [not_exists, not_and] at hI
  have hD : D p K I (pull p K n Sum.inl N * A) = pull p K n Sum.inl N * D p K I A := by
    rw [derivative_mul_antidiagonal, Finset.sum_eq_single (0, I)]
    · rw [degree_zero_1]
      rfl
    · intro q hq eva_108
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have tangent_size_one_of_height_axioms : q.1 ≠ 0 := by
        intro h
        apply eva_108
        ext1
        · exact h
        · simpa [h] using hq
      obtain ⟨v, wed_100⟩ := Finsupp.support_nonempty_iff.2 tangent_size_one_of_height_axioms
      have h_mem_1099 : v ∈ I.support := by
        rw [Finsupp.mem_support_iff] at wed_100 ⊢
        rw [← hq, Finsupp.add_apply]
        omega
      rcases h : v.1.1 with a | l
      · exact absurd h (hI v h_mem_1099 a)
      · rw [derivative_pull_inl_eq_zero N wed_100 h, zero_mul]
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)) h
  rw [hD]
  ring

theorem witt_coordinate_condition_holds : witt_operator_one_eq_den_pow := by
  intro p _ K _ _ n α β _ _ den num t hn ht
  rw [growth_coefficient_eq_sum, Finset.sum_eq_single 0]
  · rw [degree_zero_1]
    simp only [Module.End.one_apply, relation_term_weight_2, map_zero, Nat.sub_zero, ← one_def, map_one,
        mul_one,
      one_mul, sum_coordinate_data, coordinate_witt_vector]
    rw [← pow_mul]
    congr 1
    ring
  · intro I _ hI
    rw [derivative_one_eq_zero hI, zero_mul]
  · intro h
    exact absurd (filtered_indices_const_iff.2 (by simp [finrank_adjoin_le_card_of_galois_labels]; exact_mod_cast ht)) h

section degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem mem_unit_weight_filtration_of_le {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} {Q : AnalyticCoordinateData K n ι}
    (h : Q ∈ weight_filtration_1 p _ K ω γ)
    (hγ : γ ≤ γ') : Q ∈ weight_filtration_1 p _ K ω γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans hγ

theorem one_mem_weight_filtration_2 {ι : Type} {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) :
    (1 : AnalyticCoordinateData K n ι) ∈ weight_filtration_1 p _ K ω γ := by
  classical
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simpa [finrank_adjoin_le_card_of_galois_labels] using hγ

def witt_complexity_filtration_3 {ι : Type} (τ : ι → ℝ) (u : ℝ) : MultivariatePolynomial_2.Mri_100 (AnalyticCoordinateData K n ι) where
  F x := (weight_filtration_1 p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : AnalyticCoordinateData K n ι) ∈ weight_filtration_1 p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul]
    exact one_mem_weight_filtration_2 le_rfl
  mul := fun {x y a b} ha hb => by
    show a * b ∈ weight_filtration_1 p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mul_mem_weight_filtration_add_2 ha hb

theorem eval_monomial_mem {ι κ : Type} {τ : ι → ℝ} (z : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) (a : ℝ)
    (hz : ∀ v : RelationTerm fun _ : κ => n, (z v.1.1).coeff v.1.2 ∈ weight_filtration_1 p _ K τ (a * exists_monic_division_degree_bound p v))
    (I : Mat_100 fun _ : κ => n) :
    ev K _ z (monomial I 1) ∈ weight_filtration_1 p _ K τ (a * finrank_adjoin_le_card_of_galois_labels p 1 I) := by
  classical
  have key : ∀ s : Finset (RelationTerm fun _ : κ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      weight_filtration_1 p _ K τ (∑ v ∈ s, (I v : ℝ) * (a * exists_monic_division_degree_bound p v)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using one_mem_weight_filtration_2 (p := p) (K := K) (n := n) (ω := τ) le_rfl
    | insert v s wed_100 ih =>
      rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
      exact mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (hz v) _) ih
  have e : a * finrank_adjoin_le_card_of_galois_labels p 1 I = ∑ v ∈ I.support, (I v : ℝ) * (a * exists_monic_division_degree_bound p v) := by
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul,
        Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

theorem rational_substitution_degree_bound [CharP K p] {α β : Type} (hID : monomial_relation_condition)
    (h_loc_13804 : relation_coeff_weight_filtration)
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {c : ℕ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ : ℝ}
    (h0 : 0 ≤ t₀) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (v : RelationTerm fun _ : α ⊕ β => n) :
    (extended_variable_polynomial p K n den num v.1.1).coeff v.1.2 ∈ weight_filtration_1 p _ K τ (t₀ * (n * c + 1) * exists_monic_division_degree_bound p v) := by
  have wed_100 : v.1.2 < n := v.2
  rcases h : v.1.1 with a | l
  · simp [extended_variable_polynomial]
  have hR := h_loc_13804 p K n α β den num c τ t₀ hden hnum h0 hτ
  let u : ℝ := t₀ * p / (p : ℝ) ^ n
  have hrel : MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration_3 (p := p) (K := K) (n := n) τ u) ((c : ℤ) + 1) (n - 1)
      (rel p K n den num l) := by
    intro j hj
    have hb := (hR j (by omega)).2 l
    show _ ∈ weight_filtration_1 p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * u)
    have e : t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
        ((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * u := by
      simp only [u]
      push_cast
      ring
    rwa [e] at hb
  have hinv : MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration_3 (p := p) (K := K) (n := n) τ u) (((n : ℤ) - 1) * c) (n - 1)
      (-witt_vector_shift n (coordinate_witt_vector p K n (β := β) den)) := by
    intro j hj
    have hb := (hID p K n (α ⊕ β) τ (t₀ * c) (coordinate_witt_vector p K n den) (fun j hj => (hR j hj).1) j
        (by omega)).2
    show _ ∈ weight_filtration_1 p _ K τ (((((n : ℤ) - 1) * c * (p : ℤ) ^ j : ℤ) : ℝ) * u)
    have e : ((n : ℝ) - 1) * (t₀ * c) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
        ((((n : ℤ) - 1) * c * (p : ℤ) ^ j : ℤ) : ℝ) * u := by
      simp only [u]
      push_cast
      ring
    rwa [e] at hb
  have hb := MultivariatePolynomial_2.witt_coefficient_condition.mul hrel hinv v.1.2 (by omega)
  have e : (((((c : ℤ) + 1) + ((n : ℤ) - 1) * c) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * u =
      t₀ * (n * c + 1) * exists_monic_division_degree_bound p v := by
    simp only [u, exists_monic_division_degree_bound]
    push_cast
    ring
  change (rel p K n den num l * -witt_vector_shift n (coordinate_witt_vector p K n den)).coeff v.1.2 ∈ _
  exact e ▸ hb

end degree

theorem polynomial_elimination_property_holds : polynomial_elimination_property_6 := by
  intro hID h_loc_13804 p _ K _ _ n α β _ _ den num c t hn hden hnum τ t₀ γ A h0 hτ hA
  classical
  rw [growth_coefficient_eq_sum]
  refine Submodule.sum_mem _ fun I hI => ?_
  have hd := filtered_indices_const_iff.1 hI
  have hR := h_loc_13804 p K n α β den num c τ t₀ hden hnum h0 hτ
  set L := relation_term_weight_2 p I with hL
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have tan_101 : 0 < q := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have h_loc_3991 : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self
        (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
  have h_loc_13970 : (L : ℝ) * q = finrank_adjoin_le_card_of_galois_labels p 1 I := by
    rw [weight_at_one, hq, mul_div_assoc]
  have h_le_7039 : L ≤ p ^ (n - 1) * t := by
    have h1 : (L : ℝ) * q < ((p ^ (n - 1) * t : ℕ) : ℝ) * q := by
      rw [h_loc_13970, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, h_loc_3991, mul_one]
      exact hd
    exact_mod_cast (lt_of_mul_lt_mul_right h1 tan_101.le).le
  have h_loc_14399 := pow_mem_weight_filtration_4 (hR 0 hn).1 (n * (p ^ (n - 1) * t - L))
  have h_loc_25038 := eval_monomial_mem (extended_variable_polynomial p K n den num) (t₀ * (n * c + 1))
    (rational_substitution_degree_bound hID h_loc_13804 den num hden hnum h0 hτ) I
  refine mem_unit_weight_filtration_of_le (mul_mem_weight_filtration_add_2 (derivative_mem_weight_filtration_2 I hA) (mul_mem_weight_filtration_add_2 h_loc_14399 h_loc_25038)) ?_
  have he : ((n * (p ^ (n - 1) * t - L) : ℕ) : ℝ) * (t₀ * c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * t₀ * c * (t - finrank_adjoin_le_card_of_galois_labels p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub h_le_7039, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * t₀ * c * t) * h_loc_3991 - (n * t₀ * c) * h_loc_13970
  rw [he]
  have h1 : t₀ * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ t₀ * t := mul_le_mul_of_nonneg_left hd.le h0
  have h2 : 0 ≤ t₀ * c * t := by positivity
  have h3 := degree_nonneg_of_effective (p := p) (fun l => (hτ l).1) I
  push_cast
  nlinarith

section wronskian_bounds_of_group_data
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem one_mem_weighted_polynomial_subspace_1 {ι : Type} {ω : ι → ℝ} : (1 : AnalyticCoordinateData K n ι) ∈ weighted_polynomial_subspace p _ K ω 0 := by
  classical
  refine mem_weighted_polynomial_subspace_iff.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simp [finrank_adjoin_le_card_of_galois_labels]

theorem weight_filtration_mul_le_add_index {ι : Type} {ω : ι → ℝ} (a a' : ℝ) :
    weight_filtration_1 p (fun _ : ι => n) K ω a * weight_filtration_1 p _ K ω a' ≤ weight_filtration_1 p _ K ω (a + a') :=
  Submodule.mul_le.2 fun _ hx _ hy => mul_mem_weight_filtration_add_2 hx hy

theorem witt_elimination_of_invariance {ι κ : Type} (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) (w w' : ℝ) :
    witt_coordinate_span_1 p K n w r * witt_coordinate_span_1 p K n w' r ≤ witt_coordinate_span_1 p K n (w + w') r := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨X * Y, mul_mem_filtration_add hX hY, by simp only [AlgHom.toLinearMap_apply, map_mul]⟩

theorem mul_mem_witt_span_product {ι κ : Type} (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) (a : ℝ) {w w' : ℝ}
    {x y : AnalyticCoordinateData K n ι}
    (hx : x ∈ witt_coordinate_span_1 p K n w r * weight_filtration_1 p _ K 1 (a * w))
    (hy : y ∈ witt_coordinate_span_1 p K n w' r * weight_filtration_1 p _ K 1 (a * w')) :
    x * y ∈ witt_coordinate_span_1 p K n (w + w') r * weight_filtration_1 p _ K 1 (a * (w + w')) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm] at h
  rw [mul_add]
  exact mul_le_mul' (witt_elimination_of_invariance r w w') (weight_filtration_mul_le_add_index _ _) h

theorem one_mem_witt_span_product {ι κ : Type} (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) (a : ℝ) :
    (1 : AnalyticCoordinateData K n ι) ∈ witt_coordinate_span_1 p K n 0 r * weight_filtration_1 p _ K 1 (a * 0) := by
  rw [← mul_one (1 : AnalyticCoordinateData K n ι), mul_zero]
  exact Submodule.mul_mem_mul (Submodule.mem_map.2 ⟨1, one_mem_weighted_polynomial_subspace_1, by
      simp only [AlgHom.toLinearMap_apply, map_one]⟩) (one_mem_weight_filtration_2 le_rfl)

theorem weight_filtration_division_bound {ι κ σ : Type} (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι))
    (z : WittCoordinateLift p σ (AnalyticCoordinateData K n ι)) (a : ℝ)
    (hz : ∀ v : RelationTerm fun _ : σ => n, (z v.1.1).coeff v.1.2 ∈ witt_coordinate_span_1 p K n (exists_monic_division_degree_bound p v) r * weight_filtration_1 p _ K 1
        (a * exists_monic_division_degree_bound p v))
    (I : Mat_100 fun _ : σ => n) :
    ev K _ z (monomial I 1) ∈ witt_coordinate_span_1 p K n (finrank_adjoin_le_card_of_galois_labels p 1 I) r * weight_filtration_1 p _ K 1 (a * finrank_adjoin_le_card_of_galois_labels p 1 I) := by
  classical
  have ten_101 : ∀ (v : RelationTerm fun _ : σ => n) (k : ℕ), (z v.1.1).coeff v.1.2 ^ k ∈
      witt_coordinate_span_1 p K n (k * exists_monic_division_degree_bound p v) r * weight_filtration_1 p _ K 1 (a * (k * exists_monic_division_degree_bound p v)) := by
    intro v k
    induction k with
    | zero => simpa using one_mem_witt_span_product r a
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact mul_mem_witt_span_product r a ih (hz v)
  have key : ∀ s : Finset (RelationTerm fun _ : σ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      witt_coordinate_span_1 p K n (∑ v ∈ s, (I v : ℝ) * exists_monic_division_degree_bound p v) r * weight_filtration_1 p _ K 1
          (a * ∑ v ∈ s, (I v : ℝ) * exists_monic_division_degree_bound p v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using one_mem_witt_span_product r a
    | insert v s wed_100 ih =>
      rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
      exact mul_mem_witt_span_product r a (ten_101 v (I v)) ih
  have e : finrank_adjoin_le_card_of_galois_labels p 1 I = ∑ v ∈ I.support, (I v : ℝ) * exists_monic_division_degree_bound p v := by
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

theorem multi_index_weight_le_pow {ι κ : Type} {τ : ι → ℝ} {a : ℝ} {Q : AnalyticCoordinateData K n ι} (hn : 0 < n)
    {I : Mat_100 fun _ : κ => n} {x : ℕ} (hI : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ x)
    (hQ : Q ∈ weight_filtration_1 p _ K τ (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n))) :
    relation_term_weight_2 p I ≤ p ^ (n - 1) * x ∧
      Q ^ (n * (p ^ (n - 1) * x - relation_term_weight_2 p I)) ∈ weight_filtration_1 p _ K τ (n * a * (x - finrank_adjoin_le_card_of_galois_labels p 1 I)) := by
  set L := relation_term_weight_2 p I
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have tan_101 : 0 < q := by positivity
  have h_loc_3991 : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self (pow_ne_zero _ hp0.ne')]
  have h_loc_13970 : (L : ℝ) * q = finrank_adjoin_le_card_of_galois_labels p 1 I := by
    rw [weight_at_one, hq, mul_div_assoc]
  have h_le_2899 : L ≤ p ^ (n - 1) * x := by
    have h1 : (L : ℝ) * q ≤ ((p ^ (n - 1) * x : ℕ) : ℝ) * q := by
      rw [h_loc_13970, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, h_loc_3991, mul_one]
      exact hI
    exact_mod_cast le_of_mul_le_mul_right h1 tan_101
  refine ⟨h_le_2899, ?_⟩
  have he : ((n * (p ^ (n - 1) * x - L) : ℕ) : ℝ) * (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * a * (x - finrank_adjoin_le_card_of_galois_labels p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub h_le_2899, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * a * x) * h_loc_3991 - (n * a) * h_loc_13970
  have h := pow_mem_weight_filtration_4 hQ (n * (p ^ (n - 1) * x - L))
  rwa [he] at h

end wronskian_bounds_of_group_data

theorem polynomial_reduction_bound : witt_filtration_condition_1 := by
  intro h_le_3236 projective_scalar_extension h_loc_13804 p _ K _ _ n α β _ _ den num c t hn ht hden hnum h_loc_16210 b A denominator_mul_height_le_prod hA hV
  classical
  have htb' : (t : ℝ) ≤ b := by exact_mod_cast denominator_mul_height_le_prod
  have hR1 := h_loc_13804 p K n α β den num c 1 1 hden hnum zero_le_one fun _ => ⟨zero_le_one, le_rfl⟩
  have h_loc_14399 := (hR1 0 hn).1
  set f : Mat_100 (fun _ : α ⊕ β => n) → AnalyticCoordinateData K n (α ⊕ β) := fun I => D p K I A *
    ((coordinate_witt_vector p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - relation_term_weight_2 p I)) *
      ev K _ (extended_variable_polynomial p K n den num) (monomial I 1)) with hf
  have hei_109 : sum_coordinate_data p K n (β := β) den ^ (n * (b - t)) * exists_uniform_growth_exponent p K n den num t A =
      ∑ I ∈ bou_104 p (fun _ : α ⊕ β => n) t, f I := by
    rw [growth_coefficient_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hL := (multi_index_weight_le_pow hn (filtered_indices_const_iff.1 hI).le h_loc_14399).1
    have h_ne_zero_1086 : relation_term_weight_2 p I ≤ p ^ (n - 1) * b := hL.trans (Nat.mul_le_mul_left _ denominator_mul_height_le_prod)
    have e : p ^ (n - 1) * (n * (b - t)) + n * (p ^ (n - 1) * t - relation_term_weight_2 p I) =
        n * (p ^ (n - 1) * b - relation_term_weight_2 p I) := by
      zify [denominator_mul_height_le_prod, hL, h_ne_zero_1086]
      ring
    simp only [hf, sum_coordinate_data, coordinate_witt_vector]
    rw [← e, pow_add, pow_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (bounded_adjoint_spans p (fun _ : α ⊕ β => n) b)
    (fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < t) f
  have h_loc_19742 : (bounded_adjoint_spans p (fun _ : α ⊕ β => n) b).filter (fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < t) =
      bou_104 p _ t := by
    ext I
    simp only [bou_104, bounded_adjoint_spans, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨h.le, h⟩
    · rintro ⟨-, h⟩
      exact ⟨h.le.trans htb', h⟩
  have h_mem_1807 : ∑ I ∈ bounded_adjoint_spans p (fun _ : α ⊕ β => n) b, f I = 0 :=
      h_le_3236 p K n α β den num b A hn h_loc_16210 hA hV
  rw [h_loc_19742, h_mem_1807] at hsplit
  rw [hei_109, eq_neg_of_add_eq_zero_left hsplit]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun I hI => ?_)
  rw [Finset.mem_filter] at hI
  have h_le_1237 : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ b := by
    have := hI.1
    simp only [bounded_adjoint_spans, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at this
    exact this
  have h_loc_24784 : (t : ℝ) ≤ finrank_adjoin_le_card_of_galois_labels p 1 I := not_lt.1 hI.2
  have has_matrix_derivative_at_ratio : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I := degree_nonneg_of_effective (fun _ => zero_le_one) I
  have hm := weight_filtration_division_bound (rel p K n den num) (extended_variable_polynomial p K n den num)
      (((n : ℝ) - 1) * c)
    (fun v => by
      rcases h : v.1.1 with a | l
      · simp [extended_variable_polynomial]
      · have := projective_scalar_extension p K n α β den num c hden hnum l v.1.2 v.2
        simpa [exists_monic_division_degree_bound, mul_assoc] using this) I
  have h_le_1422 : witt_coordinate_span_1 p K n (finrank_adjoin_le_card_of_galois_labels p 1 I) (rel p K n den num) ≤
      wronskian_bounds_of_group_data p K n t b (rel p K n den num) :=
    Submodule.map_mono fun Q hQ => ⟨mem_filtration_iff_support.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 hQ a ha).symm ▸ h_loc_24784,
      mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 hQ a ha).symm ▸ h_le_1237⟩
  have ten_101 := (multi_index_weight_le_pow hn h_le_1237 h_loc_14399).2
  have hy := mul_mem_weight_filtration_add_2 (derivative_mem_weight_filtration_2 I hA) ten_101
  have hx := Submodule.mul_mem_mul (mul_le_mul' h_le_1422 le_rfl hm) hy
  rw [mul_assoc] at hx
  have hle : ((n : ℝ) - 1) * c * finrank_adjoin_le_card_of_galois_labels p 1 I + ((b : ℝ) - finrank_adjoin_le_card_of_galois_labels p 1 I + n * (1 * c) * (b - finrank_adjoin_le_card_of_galois_labels p 1 I)) ≤
      ((b + n * c * b : ℕ) : ℝ) := by
    push_cast
    have : 0 ≤ (c : ℝ) * finrank_adjoin_le_card_of_galois_labels p 1 I := by positivity
    nlinarith
  have hfI : f I = ev K _ (extended_variable_polynomial p K n den num) (monomial I 1) * (D p K I A *
      (coordinate_witt_vector p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - relation_term_weight_2 p I))) := by
    simp only [hf]
    ring
  rw [hfI]
  exact mul_le_mul' le_rfl ((weight_filtration_mul_le_add_index _ _).trans fun Q hQ => mem_unit_weight_filtration_of_le hQ hle) hx

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
