import P.ExistsBoundedCounterexampleCondition_M07462

section

namespace ExplicitBounds_1.PolynomialAlgebra_2

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2

private theorem relation_weight_single_1 {p : ℕ} {ι : Type} {dep : ι → ℕ} (w : RelationTerm dep) (e : ℕ) :
    finrank_adjoin_le_card_of_galois_labels p (1 : ι → ℝ) (Finsupp.single w e) = e * exists_monic_division_degree_bound p w := by
  simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem ev_monomial_single_add {p : ℕ} {K : Type} [Field K] {ι S : Type} [CommRing S]
    [Algebra K S] {dep : ι → ℕ} (z : ι → WittVector p S) (w : RelationTerm dep) (e : ℕ) (a : Mat_100 dep) :
    ev K dep z (MvPolynomial.monomial (Finsupp.single w e + a) 1) =
      (z w.1.1).coeff w.1.2 ^ e * ev K dep z (MvPolynomial.monomial a 1) := by
  rw [MvPolynomial.monomial_single_add, map_mul, map_pow]
  simp [ev]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

private theorem scaled_eval_inverse_mem_submodule (x : η → WittVector p S) {v u : S} {c : ℕ}
    (hvu : v * u = 1) (wed_100 : v ∈ witt_evaluation_submodule p K n x (c * (p / p ^ n))) (a : Mat_100 fun _ : Option η => n)
    (N : ℕ) (hN : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ N * (p / p ^ n)) :
    v ^ N * ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x)
        (MvPolynomial.monomial a 1) ∈ witt_evaluation_submodule p K n x (c * N * (p / p ^ n) + finrank_adjoin_le_card_of_galois_labels p 1 a) := by
  have hq : (0 : ℝ) < p / p ^ n := by have := (Fact.out : p.Prime).pos; positivity
  induction a using Finsupp.induction generalizing N with
  | zero =>
    have h := pow_mem_witt_evaluation_submodule_1 wed_100 N
    rw [show (N : ℝ) * (c * (p / p ^ n)) = c * N * (p / p ^ n) by ring] at h
    simpa [finrank_adjoin_le_card_of_galois_labels] using h
  | single_add w e a _ he ih =>
    rw [ev_monomial_single_add]
    rw [support_partial_degree_add, relation_weight_single_1] at hN ⊢
    have ha : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 a := degree_nonneg_of_effective (fun _ => zero_le_one) a
    obtain ⟨⟨_ | l, j⟩, hj⟩ := w
    · obtain rfl | hj0 := j.eq_zero_or_pos
      swap
      · simp [WittVector.teichmuller_coeff_pos (p := p) u j hj0, zero_pow he]
      have h_loc_17015 : exists_monic_division_degree_bound (dep := fun _ : Option η => n) p ⟨(none, 0), hj⟩ = p / p ^ n := by simp [exists_monic_division_degree_bound]
      rw [h_loc_17015] at hN ⊢
      have heN : (e : ℝ) * (p / p ^ n) ≤ N * (p / p ^ n) := by linarith
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le (by exact_mod_cast le_of_mul_le_mul_right heN hq)
      simp only [Option.elim_none, WittVector.teichmuller_coeff_zero]
      rw [pow_add, mul_mul_mul_comm, ← mul_pow, hvu, one_pow, one_mul]
      refine witt_evaluation_submodule_mono p K n x ?_ (ih N (by push_cast at hN; linarith))
      have : 0 ≤ (c : ℝ) * e * (p / p ^ n) + e * (p / p ^ n) := by positivity
      push_cast
      linarith
    · have h_loc_17015 : exists_monic_division_degree_bound (dep := fun _ : η => n) p ⟨(l, j), hj⟩ =
          exists_monic_division_degree_bound (dep := fun _ : Option η => n) p ⟨(some l, j), hj⟩ := rfl
      have := monic_division_degree_bound_pos (dep := fun _ : η => n) (p := p) ⟨(l, j), hj⟩
      have hx := pow_mem_witt_evaluation_submodule_1 (witt_matrix_lift_bound K x (⟨(l, j), hj⟩ : RelationTerm fun _ : η => n)) e
      rw [mul_left_comm]
      convert mul_mem_witt_evaluation_submodule hx (ih N (by nlinarith)) using 2
      · rw [h_loc_17015]
        ring
      · rfl

variable (p K n) in
theorem eval_teichmuller_option (x : η → WittVector p S) (u : S) (a : Mat_100 fun _ : Option η => n) :
    ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x)
        (MvPolynomial.monomial a 1) = 0 ∨
      ∃ (m : ℕ) (b : Mat_100 fun _ : η => n),
        ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x)
            (MvPolynomial.monomial a 1) = u ^ m * ev K _ x (MvPolynomial.monomial b 1) ∧
        finrank_adjoin_le_card_of_galois_labels p 1 a = m * ((p : ℝ) / p ^ n) + finrank_adjoin_le_card_of_galois_labels p 1 b := by
  induction a using Finsupp.induction with
  | zero => exact Or.inr ⟨0, 0, by simp, by simp [finrank_adjoin_le_card_of_galois_labels]⟩
  | single_add w e a _ he ih =>
    rw [ev_monomial_single_add, support_partial_degree_add, relation_weight_single_1]
    rcases ih with h | ⟨m, b, h, hd⟩
    · exact Or.inl (by rw [h, mul_zero])
    obtain ⟨⟨_ | l, j⟩, hj⟩ := w
    · obtain rfl | hpos := j.eq_zero_or_pos
      · refine Or.inr ⟨e + m, b, ?_, ?_⟩
        · simp only [Option.elim_none, WittVector.teichmuller_coeff_zero]
          rw [h]
          ring
        · have h_loc_17015 : exists_monic_division_degree_bound (dep := fun _ : Option η => n) p ⟨(none, 0), hj⟩ = p / p ^ n := by
            simp [exists_monic_division_degree_bound]
          rw [h_loc_17015, hd]
          push_cast
          ring
      · left
        simp [WittVector.teichmuller_coeff_pos (p := p) u j hpos, zero_pow he]
    · have hj' : j < n := hj
      let w : RelationTerm fun _ : η => n := ⟨(l, j), hj'⟩
      refine Or.inr ⟨m, Finsupp.single w e + b, ?_, ?_⟩
      · calc _ = (x l).coeff j ^ e * (u ^ m * ev K _ x (MvPolynomial.monomial b 1)) :=
              congrArg (fun t => (x l).coeff j ^ e * t) h
          _ = u ^ m * ((x l).coeff j ^ e * ev K _ x (MvPolynomial.monomial b 1)) := by ring
          _ = _ := congrArg (fun t => u ^ m * t) (ev_monomial_single_add x w e b).symm
      · rw [support_partial_degree_add, relation_weight_single_1, hd]
        have h_loc_17015 : exists_monic_division_degree_bound p w = exists_monic_division_degree_bound (dep := fun _ : Option η => n) p ⟨(some l, j), hj⟩ := rfl
        rw [h_loc_17015]
        ring

theorem polynomial_parametrization_condition_holds : polynomial_parametrization_condition_1 := by
  intro p _ K _ _ n η S _ _ x v u c k hn hvu wed_100 y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  have height_cons_one_le_sum : v ∈ witt_evaluation_submodule p K n x (c * (p / p ^ n)) := by simpa [mul_div_assoc] using wed_100 0 hn
  have hk : ((k * p ^ (n - 1) : ℕ) : ℝ) * (p / p ^ n) = k := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have := (Fact.out : p.Prime).pos
    rw [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, pow_succ]
    field_simp
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ k := mem_iff_support_weight_le.1 hQ a ha
  rw [show MvPolynomial.monomial a (Q.coeff a) = Q.coeff a • MvPolynomial.monomial a 1 by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ (witt_evaluation_submodule_mono p K n x ?_ (scaled_eval_inverse_mem_submodule x hvu height_cons_one_le_sum a
    (k * p ^ (n - 1)) (by rwa [hk])))
  rw [mul_assoc, hk]
  push_cast
  linarith

end ExplicitBounds_1.PolynomialAlgebra_2
