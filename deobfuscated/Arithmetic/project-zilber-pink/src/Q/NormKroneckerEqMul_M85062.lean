module
public import Q.MemFiltrationIffSupported_M28486
public import Q.Count_M57844
public import Q.AdditionFormulaDerivatives_M49862

@[expose] public section

noncomputable section
namespace MultivariatePolynomial_2
open MvPolynomial
open scoped Polynomial ENNReal

namespace RationalSpecialization

def field_tower_polynomial_criterion (n m : ℕ) : Fin n × Fin (m + 1) ↪ V n :=
  ⟨fun v => (v.1, v.2.val), fun x y h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)⟩

def exists_map_of_aeval_eq_zero_iff {n m : ℕ} (a : Mat_100 n m) : V n →₀ ℕ :=
  Finsupp.embDomain (field_tower_polynomial_criterion n m) (Finsupp.equivFunOnFinite.symm a)

variable {n m : ℕ}

theorem initial_term_embedding_injective : Function.Injective (exists_map_of_aeval_eq_zero_iff (n := n) (m := m)) := by
  exact (Finsupp.embDomain_injective _).comp Finsupp.equivFunOnFinite.symm.injective
theorem initial_term_apply (a : Mat_100 n m) (v : Fin n × Fin (m + 1)) : exists_map_of_aeval_eq_zero_iff a (v.1, v.2.val) = a v := by
  change Finsupp.embDomain (field_tower_polynomial_criterion n m) (Finsupp.equivFunOnFinite.symm a) (field_tower_polynomial_criterion n m v) = a v
  rw [Finsupp.embDomain_apply_self]
  simp
theorem weight_initial_term (w : V n → ℕ) (a : Mat_100 n m) : Finsupp.weight w (exists_map_of_aeval_eq_zero_iff a) = a.wt w := by
  rw [Finsupp.weight_apply, exists_map_of_aeval_eq_zero_iff, Finsupp.sum_embDomain,
    Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [Mat_100.wt, field_tower_polynomial_criterion, smul_eq_mul]
  rfl
theorem exists_embedding_of_subset {d : V n →₀ ℕ} (hd : ∀ v ∈ d.support, v.2 ≤ m) : ∃ a : Mat_100 n m, exists_map_of_aeval_eq_zero_iff a = d := by
  refine ⟨fun v => d (v.1, v.2.val), ?_⟩
  ext ⟨i, j⟩
  by_cases hj : j ≤ m
  · exact initial_term_apply _ (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  · have hr : ((i, j) : V n) ∉ Set.range (field_tower_polynomial_criterion n m) := by
      rintro ⟨v, wed_100⟩
      have h2 : (v.2 : ℕ) = j := congrArg Prod.snd wed_100
      have := v.2.isLt
      omega
    rw [exists_map_of_aeval_eq_zero_iff, Finsupp.embDomain_of_notMem_range _ _ _ hr]
    by_contra h
    exact hj (hd _ (Finsupp.mem_support_iff.2 (Ne.symm h)))
theorem exists_initial_term_of_mem_support {k : Type*} [CommRing k] {Q : MvPolynomial (V n) k}
    (hQ : Q ∈ supported k {v : V n | v.2 ≤ m}) {d : V n →₀ ℕ} (hd : d ∈ Q.support) :
    ∃ a : Mat_100 n m, exists_map_of_aeval_eq_zero_iff a = d := by
  refine exists_embedding_of_subset fun v wed_100 => ?_
  exact (mem_supported.1 hQ) (Finset.mem_coe.2 ((mem_vars_iff_mem_support v).2 ⟨d, hd, wed_100⟩))
theorem coordinate_weight_eq_exponent (a : Mat_100 n m) (i : Fin n) : a.wt (wei_121 i) = a (i, 0) := by
  unfold Mat_100.wt
  rw [Finset.sum_eq_single (i, 0)]
  · simp [wei_121]
  · intro v _ wed_100
    have eva_108 : ((v.1, v.2.val) : V n) ≠ (i, 0) := fun h => wed_100 (by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Fin.ext (by simpa using h.2)))
    simp only [wei_121, if_neg eva_108, mul_zero]
  · simp
theorem vector_weight_eq_sum_coordinate_orders (p : ℕ) (a : Mat_100 n m) : a.wt (vector_weight_1 p) = ∑ i, a.wt (coordinate_order p i) := by
  simp only [Mat_100.wt, vector_weight_1, coordinate_order]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [mul_ite]
theorem initial_monomial_relation {k : Type*} [CommRing k] (w : V n → ℕ) (a : Mat_100 n m) :
    weighted_polynomial_relation_1 w (a.wt w) (monomial (exists_map_of_aeval_eq_zero_iff a) (1 : k)) := by
  intro d hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), weight_initial_term]

private theorem support_snd_le (a : Mat_100 n m) {v : V n} (wed_100 : v ∈ (exists_map_of_aeval_eq_zero_iff a).support) : v.2 ≤ m := by
  by_contra h
  have hr : v ∉ Set.range (field_tower_polynomial_criterion n m) := by
    rintro ⟨w, rfl⟩
    exact h (Nat.le_of_lt_succ w.2.isLt)
  exact Finsupp.mem_support_iff.1 wed_100 (Finsupp.embDomain_of_notMem_range _ _ _ hr)
section Poly
variable {k : Type*} [CommRing k]

def map_pow_and_aeval_of_map_mul_right (u : Mat_100 n m →₀ k) : MvPolynomial (V n) k :=
  ∑ a ∈ u.support, monomial (exists_map_of_aeval_eq_zero_iff a) (u a)

theorem nested_coefficient_eq (u : Mat_100 n m →₀ k) (a : Mat_100 n m) :
    AddMonoidAlgebra.coeff (map_pow_and_aeval_of_map_mul_right u) (exists_map_of_aeval_eq_zero_iff a) = u a := by
  classical
  simp [map_pow_and_aeval_of_map_mul_right, coeff_sum, coeff_monomial, initial_term_embedding_injective.eq_iff]
  exact fun h => h.symm
theorem polynomial_solution_ne_zero {u : Mat_100 n m →₀ k} (hu : u ≠ 0) : map_pow_and_aeval_of_map_mul_right u ≠ 0 := by
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 hu
  intro h
  apply ha
  rw [← nested_coefficient_eq u a, h]
  simp
theorem solution_mem_supported (u : Mat_100 n m →₀ k) : map_pow_and_aeval_of_map_mul_right u ∈ supported k {v : V n | v.2 ≤ m} := by
  refine Subalgebra.sum_mem _ fun a _ => ?_
  rw [mem_supported]
  intro v wed_100
  obtain ⟨d, hd, h_loc_15804⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 wed_100)
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)] at h_loc_15804
  exact support_snd_le a h_loc_15804
theorem coeff_image_eq_sum_monomials (φ : MvPolynomial (V n) k →ₐ[k] MvPolynomial (V n) k) (u : Mat_100 n m →₀ k)
    (d : V n →₀ ℕ) :
    AddMonoidAlgebra.coeff (φ (map_pow_and_aeval_of_map_mul_right u)) d =
      u.sum fun a t => t * AddMonoidAlgebra.coeff (φ (monomial (exists_map_of_aeval_eq_zero_iff a) 1)) d := by
  simp only [map_pow_and_aeval_of_map_mul_right, map_sum, coeff_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : monomial (exists_map_of_aeval_eq_zero_iff a) (u a) = u a • monomial (exists_map_of_aeval_eq_zero_iff a) (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coeff_smul, smul_eq_mul]
end Poly

section valuation_sequence_condition_2
variable (p n m l c T : ℕ)

abbrev index_space_1 := Σ i : Fin n, {a : Mat_100 n m // a.wt (coordinate_order p i) < l * T}
abbrev comparison_pair := Σ i : Fin n, {a : Mat_100 n m // (l + c) * T < a.wt (coordinate_order p i)}
abbrev permutation_network := Σ (e : Fin n → ℕ) (i0 : Fin n),
  {a : Mat_100 n m // (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (coordinate_exponent_2 p i0)}
abbrev valuation_sequence_condition_2 := index_space_1 p n m l T ⊕ comparison_pair p n m l c T ⊕ permutation_network p n m l c T

def norm_kronecker_eq_mul : valuation_sequence_condition_2 p n m l c T → ℕ
  | .inl x => x.2.1.wt (vector_weight p)
  | .inr (.inl x) => x.2.1.wt (vector_weight p)
  | .inr (.inr x) => x.2.2.1.wt (prime_order p)

def exists_invertible_matrix_of_embeddings [Fact p.Prime] {k : Type*} [CommRing k] (block_fractional_action : Matrix (Fin n) (Fin n) (WittVector p k)) :
    valuation_sequence_condition_2 p n m l c T → Mat_100 n m → k
  | .inl x, a' => AddMonoidAlgebra.coeff (ev k (arithmeticAction_1 block_fractional_action (exists_universal_support_polynomial p k)) (monomial (exists_map_of_aeval_eq_zero_iff a') 1)) (exists_map_of_aeval_eq_zero_iff x.2.1)
  | .inr (.inl x), a' =>
    AddMonoidAlgebra.coeff (ev k (arithmeticAction_1 block_fractional_action (exists_universal_support_polynomial p k)) (monomial (exists_map_of_aeval_eq_zero_iff a') 1)) (exists_map_of_aeval_eq_zero_iff x.2.1)
  | .inr (.inr x), a' =>
    AddMonoidAlgebra.coeff
      (ev k (arithmeticAction_1 block_fractional_action (exists_chart_for_parameter_fiber p x.1 x.2.1 (X : V n → MvPolynomial (V n) k))) (monomial (exists_map_of_aeval_eq_zero_iff a') 1))
      (exists_map_of_aeval_eq_zero_iff x.2.2.1)

theorem tsum_weight_eq_series (x : ℝ≥0∞) (w : V n → ℕ) (P : Mat_100 n m → Prop) :
    ∑' a : {a : Mat_100 n m // P a}, x ^ a.1.wt w = paired_integrals_eq_diagonal x w P := by
  unfold paired_integrals_eq_diagonal
  refine (tsum_subtype {a : Mat_100 n m | P a} fun a => x ^ a.wt w).trans (tsum_congr fun a => ?_)
  by_cases h : P a <;> simp [Set.indicator_apply, h]
theorem kronecker_norm_eq_diagonal_sum (q : ℕ) (x : ℝ≥0∞) :
    ∑' cc : Option (Fin q) × valuation_sequence_condition_2 p n m l c T, x ^ norm_kronecker_eq_mul p n m l c T cc.2 =
      ((q + 1 : ℕ) : ℝ≥0∞) *
        (∑ i : Fin n, paired_integrals_eq_diagonal (m := m) x (vector_weight p) (fun a => a.wt (coordinate_order p i) < l * T)
        + ∑ i : Fin n, paired_integrals_eq_diagonal (m := m) x (vector_weight p) (fun a => (l + c) * T < a.wt (coordinate_order p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, paired_integrals_eq_diagonal (m := m) x (prime_order p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
              (l + c) * T + 2 * T * ∑ i, e i < a.wt (coordinate_exponent_2 p i0))) := by
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_option,
    Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,
    Summable.tsum_sum ENNReal.summable ENNReal.summable, ← add_assoc]
  simp only [norm_kronecker_eq_mul, ENNReal.tsum_sigma', tsum_fintype, tsum_weight_eq_series]
end valuation_sequence_condition_2

section Main
variable {p : ℕ} [Fact p.Prime] {n m l c T : ℕ} {k : Type*} [Field k] [CharP k p]

theorem kronecker_norm_le_vector_weight (block_fractional_action : Matrix (Fin n) (Fin n) (WittVector p k)) (cc : valuation_sequence_condition_2 p n m l c T)
    (a' : Mat_100 n m) (h : exists_invertible_matrix_of_embeddings p n m l c T block_fractional_action cc a' ≠ 0) : norm_kronecker_eq_mul p n m l c T cc ≤ a'.wt (vector_weight p) := by
  have hw := initial_monomial_relation (k := k) (vector_weight p) a'
  rcases cc with x | x | x
  · have := matrix_eval_preserves_weight block_fractional_action hw (exists_map_of_aeval_eq_zero_iff x.2.1) (mem_support_iff.2 h)
    rwa [weight_initial_term] at this
  · have := matrix_eval_preserves_weight block_fractional_action hw (exists_map_of_aeval_eq_zero_iff x.2.1) (mem_support_iff.2 h)
    rwa [weight_initial_term] at this
  · have := chart_action_evaluation_bound block_fractional_action x.1 x.2.1 hw (exists_map_of_aeval_eq_zero_iff x.2.2.1) (mem_support_iff.2 h)
    rwa [weight_initial_term] at this
variable {block_fractional_action : Matrix (Fin n) (Fin n) (WittVector p k)} {u : Mat_100 n m →₀ k}

theorem padic_subfield_transport (hu : ∀ cc, (u.sum fun a t => t * exists_invertible_matrix_of_embeddings p n m l c T block_fractional_action cc a) = 0) (i : Fin n) :
    weighted_polynomial_relation_1 (coordinate_order p i) ((l + c) * T) (ev k (arithmeticAction_1 block_fractional_action (exists_universal_support_polynomial p k)) (map_pow_and_aeval_of_map_mul_right u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := exists_initial_term_of_mem_support (witt_matrix_preserves_support (universal_coeff_mem_supported m) block_fractional_action (solution_mem_supported u)) hd
  rw [weight_initial_term]
  by_contra hlt
  refine mem_support_iff.1 hd ?_
  rw [coeff_image_eq_sum_monomials]
  exact hu (.inr (.inl ⟨i, a, not_le.1 hlt⟩))
theorem filtration_chain_estimate (hu : ∀ cc, (u.sum fun a t => t * exists_invertible_matrix_of_embeddings p n m l c T block_fractional_action cc a) = 0) (i : Fin n) :
    le_support_weight (coordinate_order p i) (l * T) (ev k (arithmeticAction_1 block_fractional_action (exists_universal_support_polynomial p k)) (map_pow_and_aeval_of_map_mul_right u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := exists_initial_term_of_mem_support (witt_matrix_preserves_support (universal_coeff_mem_supported m) block_fractional_action (solution_mem_supported u)) hd
  rw [weight_initial_term]
  by_contra hlt
  refine mem_support_iff.1 hd ?_
  rw [coeff_image_eq_sum_monomials]
  exact hu (.inl ⟨i, a, not_le.1 hlt⟩)
theorem chart_relation_of_vanishing_sum (hu : ∀ cc, (u.sum fun a t => t * exists_invertible_matrix_of_embeddings p n m l c T block_fractional_action cc a) = 0)
    (e : Fin n → ℕ) (i0 : Fin n) :
    weighted_polynomial_relation_1 (coordinate_exponent_2 p i0) ((l + c) * T + 2 * T * ∑ i, e i)
      (ev k (arithmeticAction_1 block_fractional_action (exists_chart_for_parameter_fiber p e i0 (X : V n → MvPolynomial (V n) k))) (map_pow_and_aeval_of_map_mul_right u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ :=
    exists_initial_term_of_mem_support (witt_matrix_preserves_support (chart_coeff_mem_supported m e i0) block_fractional_action (solution_mem_supported u)) hd
  rw [weight_initial_term]
  by_contra hlt
  have hlo : ∀ i, l * T ≤ a (i, 0) := fun i => by
    have := weighted_degree_of_evaluated_action block_fractional_action e i0 i (filtration_chain_estimate hu i) (exists_map_of_aeval_eq_zero_iff a) hd
    rwa [weight_initial_term, coordinate_weight_eq_exponent] at this
  refine mem_support_iff.1 hd ?_
  rw [coeff_image_eq_sum_monomials]
  exact hu (.inr (.inr ⟨e, i0, a, hlo, not_le.1 hlt⟩))
end Main

end RationalSpecialization

open RationalSpecialization in
theorem exists_uniform_place_bound (n q : ℕ) : ∃ c : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (T : ℕ),
    (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
      (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)),
      ∃ P, WittAuxiliaryPolynomial B' m (l * T) ((l + c) * T) T P := by
  obtain ⟨c, hc⟩ := count_1 n (q + 1)
  refine ⟨c, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ T hT k _ _ B' => ?_⟩
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : Nat.Prime p).pos T hT
  let M : Option (Fin q) × valuation_sequence_condition_2 p n m l c T → Mat_100 n m → k :=
    fun cc a => exists_invertible_matrix_of_embeddings p n m l c T (cc.1.elim 1 B') cc.2 a
  obtain ⟨u, hu0, hu⟩ := exists_nonzero_relation_of_card_lt (fun a : Mat_100 n m => a.wt (vector_weight p))
    (fun cc : Option (Fin q) × valuation_sequence_condition_2 p n m l c T => norm_kronecker_eq_mul p n m l c T cc.2) hx0 hx1
    (by rw [kronecker_norm_eq_diagonal_sum]; convert hx using 1; simp [paired_integrals_eq_diagonal]) M
    (fun cc a h => kronecker_norm_le_vector_weight _ cc.2 a h)
  have hB : ∀ (o : Option (Fin q)) (cc : valuation_sequence_condition_2 p n m l c T),
      (u.sum fun a t => t * exists_invertible_matrix_of_embeddings p n m l c T (o.elim 1 B') cc a) = 0 :=
    fun o cc => hu (o, cc)
  refine ⟨map_pow_and_aeval_of_map_mul_right u, polynomial_solution_ne_zero hu0, solution_mem_supported u, ?_, fun b i => padic_subfield_transport (hB (some b)) i,
    fun b e i0 i => weighted_degree_of_evaluated_action _ e i0 i (filtration_chain_estimate (hB (some b)) i),
    fun b e i0 => chart_relation_of_vanishing_sum (hB (some b)) e i0⟩
  have height_linear_forms_le : ∀ i, weighted_polynomial_relation_1 (coordinate_order p i) ((l + c) * T) (map_pow_and_aeval_of_map_mul_right u) := fun i => by
    have := padic_subfield_transport (block_fractional_action := 1) (hB none) i
    rwa [one_matrix_action, eval_elimination_coordinate] at this
  intro d hd
  obtain ⟨a, rfl⟩ := exists_initial_term_of_mem_support (solution_mem_supported u) hd
  rw [weight_initial_term, vector_weight_eq_sum_coordinate_orders]
  calc ∑ i, a.wt (coordinate_order p i) ≤ ∑ _i : Fin n, (l + c) * T :=
        Finset.sum_le_sum fun i _ => by
          have := height_linear_forms_le i (exists_map_of_aeval_eq_zero_iff a) hd
          rwa [weight_initial_term] at this
    _ = n * ((l + c) * T) := by simp
end MultivariatePolynomial_2
