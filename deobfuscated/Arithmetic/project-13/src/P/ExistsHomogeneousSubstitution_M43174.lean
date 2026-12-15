import P.PolynomialSizeBounds_M30886

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial w_arith.V
open w_arith.V.EffectiveForm_1 (Bounded_1)

section number_field_polynomial_hypothesis_2
variable {γ ι ω : Type}

private def iterated_polynomial_size {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem polynomial_size_eq_sum_of_support_subset_2 {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : iterated_polynomial_size P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem nested_polynomial_size_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    iterated_polynomial_size (P + Q) ≤ iterated_polynomial_size P + iterated_polynomial_size Q := by
  classical
  rw [polynomial_size_eq_sum_of_support_subset_2 (support_add (p := P) (q := Q)),
    polynomial_size_eq_sum_of_support_subset_2 (Finset.subset_union_left (s₂ := Q.support)),
    polynomial_size_eq_sum_of_support_subset_2 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem polynomial_size_monomial_le {σ : Type} (m : σ →₀ ℕ) (a : ℤ) :
    iterated_polynomial_size (monomial m a) = a.natAbs := by
  classical
  unfold iterated_polynomial_size
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem polynomial_size_sum_le_1 {σ κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    iterated_polynomial_size (∑ j ∈ s, f j) ≤ ∑ j ∈ s, iterated_polynomial_size (f j) := by
  classical
  refine Finset.induction_on s (by simp [iterated_polynomial_size]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (nested_polynomial_size_add_le _ _).trans (Nat.add_le_add_left ih _)

private def polynomial_variable_embedding : γ ⊕ ι → Option γ ⊕ Option ι ⊕ ω :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

private def sum_index_degree (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => e) (fun _ => 0) v

private def split_adjoint_index (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => 0) (fun _ => e) v

private theorem split_degrees_add (s : γ ⊕ ι →₀ ℕ) :
    sum_index_degree s + split_adjoint_index s = s.sum fun _ e => e := by
  unfold sum_index_degree split_adjoint_index
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v <;> simp

private def adapted_exponent_vector (ω : Type) (K : ℕ) (s : γ ⊕ ι →₀ ℕ) : Option γ ⊕ Option ι ⊕ ω →₀ ℕ :=
  s.mapDomain polynomial_variable_embedding + Finsupp.single (.inl none) (K - sum_index_degree s) +
    Finsupp.single (.inr (.inl none)) (K - split_adjoint_index s)

private def exists_homogeneous_substitution (ω : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial (Option γ ⊕ Option ι ⊕ ω) ℤ :=
  ∑ s ∈ P.support, monomial (adapted_exponent_vector ω K s) (P.coeff s)

private theorem eval_nested_monomial {κ μ R : Type} [CommRing R] (c : κ → R) (x : μ → R)
    (m : κ ⊕ μ →₀ ℕ) (a : ℤ) :
    eval_nested_mv_polynomial c x (monomial m a) = a * m.prod fun v e => Sum.elim c x v ^ e := by
  simp [eval_nested_mv_polynomial, eval₂_monomial]

private theorem product_split_by_index_degree {R : Type} [CommRing R] (N M : R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v e => Sum.elim (fun _ => N) (fun _ => M) v ^ e) =
      N ^ sum_index_degree s * M ^ split_adjoint_index s := by
  unfold sum_index_degree split_adjoint_index Finsupp.sum Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp

private theorem homogeneous_evaluation_formula (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hK : P.totalDegree ≤ K)
    {R : Type} [CommRing R] (c' : Option γ → R) (x : Option ι ⊕ ω → R) (c : γ → R) (t : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    eval_nested_mv_polynomial c' x (exists_homogeneous_substitution ω K P) = (c' none * x (.inl none)) ^ K * eval_nested_mv_polynomial c t P := by
  have wed_100 : ∀ v, Sum.elim c' x (polynomial_variable_embedding (ω := ω) v) =
      Sum.elim (fun _ => c' none) (fun _ => x (.inl none)) v * Sum.elim c t v := by
    rintro (g | l) <;> simp [polynomial_variable_embedding, hc, hx]
  have h_monic_17 : ∀ s ∈ P.support, eval_nested_mv_polynomial c' x (monomial (adapted_exponent_vector ω K s) (P.coeff s)) =
      (c' none * x (.inl none)) ^ K * eval_nested_mv_polynomial c t (monomial s (P.coeff s)) := by
    intro s hs
    have hd := (le_totalDegree hs).trans hK
    have hlr := split_degrees_add s
    have e1 : c' none ^ sum_index_degree s * c' none ^ (K - sum_index_degree s) = c' none ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have e2 :
        x (.inl none) ^ split_adjoint_index s * x (.inl none) ^ (K - split_adjoint_index s) = x (.inl none) ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [eval_nested_monomial, eval_nested_monomial, adapted_exponent_vector,
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ => pow_add _ _ _)]
    simp only [wed_100, mul_pow, Finsupp.prod_mul, product_split_by_index_degree, Sum.elim_inl, Sum.elim_inr]
    rw [← e1, ← e2]
    ring
  simp only [exists_homogeneous_substitution, map_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl h_monic_17

private theorem homogeneous_substitution_bounded (K : ℕ) {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded_1 K P) :
    Bounded_1 (2 * K) (exists_homogeneous_substitution ω K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hd := (le_totalDegree hs).trans hP.1
    have hlr := split_degrees_add s
    rw [adapted_exponent_vector, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    change (s.sum fun _ e => e) + _ + _ ≤ _
    simp only [id_eq]
    omega
  · have h : iterated_polynomial_size (exists_homogeneous_substitution ω K P) ≤ iterated_polynomial_size P :=
      (polynomial_size_sum_le_1 _ _).trans_eq (by simp only [polynomial_size_monomial_le]; rfl)
    exact h.trans (hP.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

end number_field_polynomial_hypothesis_2

theorem exists_bounded_polynomial_lift {γ ι κ ω : Type} (ρ : κ → MvPolynomial (γ ⊕ ι) ℤ) (K : ℕ)
    (hρ : ∀ i, Bounded_1 K (ρ i)) :
    ∃ ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ ω) ℤ, (∀ i, Bounded_1 (2 * K) (ρ' i)) ∧
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : Option ι ⊕ ω → R) (c : γ → R) (t : ι → R),
        (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ i, eval_nested_mv_polynomial c' x (ρ' i) = (c' none * x (.inl none)) ^ K * eval_nested_mv_polynomial c t (ρ i) :=
  ⟨fun i => exists_homogeneous_substitution ω K (ρ i), fun i => homogeneous_substitution_bounded K (hρ i),
    fun _ _ c' x c t hc hx i => homogeneous_evaluation_formula K (ρ i) (hρ i).1 c' x c t hc hx⟩

end w_arith.FixedDegree_1
