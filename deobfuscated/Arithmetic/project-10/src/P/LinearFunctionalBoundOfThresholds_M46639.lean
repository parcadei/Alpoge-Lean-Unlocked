module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M72789

@[expose] public section

open Finset

namespace Ari_102.OrderDual

open LogarithmicSum

set_option linter.unusedSectionVars false

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

theorem zero_tensor_comparison [Nonempty V] (T : (∀ v, Y v) → ℚ) : tensor_comparison (0 : (∀ v, X v) → ℚ) T :=
  ⟨fun _ _ _ => 0, fun x => by simp [map_sum_bilinear_columns]⟩

theorem tensor_comparison_sum_1 {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ} {T : ι → (∀ v, Y v) → ℚ}
    (μ : ∀ v, Y v → ι) (hμ : ∀ i y, T i y ≠ 0 → ∀ v, μ v (y v) = i) (h : ∀ i, tensor_comparison (S i) (T i)) :
    tensor_comparison (∑ i, S i) (∑ i, T i) := by
  refine (tensor_comparison.tensor_growth_sum (W := fun _ => Y) h).trans
    (tensor_comparison.fg_adjoin_and_is_transcendence_basis (fun v z => if z.1 = μ v z.2 then 1 else 0) (fun _ z => z.2) fun z => ?_)
  rw [weighted_deriv_eq_sum, Finset.sum_apply, Finset.sum_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h_loc_5629 : tensor_component (W := fun _ => Y) T i z = if ∀ v, (z v).1 = i then T i fun v => (z v).2 else 0 := by
    unfold tensor_component
    split_ifs with hz
    · exact congrArg _ (funext fun v => eq_rec_constant ..)
    · rfl
  rw [h_loc_5629]
  by_cases h0 : T i (fun v => (z v).2) = 0
  · simp [h0]
  · simp [hμ i _ h0, apply_ite (Int.cast : ℤ → ℚ), Fintype.prod_boole]

theorem weighted_law_comparison_reindex {ι : Type} [Fintype ι] [Nonempty ι] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} {θ acc J H M : ℝ} (h : weighted_law_comparison θ acc J H S T) (φ : ι → (∀ v, X' v) → ∀ v, X v)
    (m : ι → (∀ v, X' v) → ℚ) (hm : ∀ i, Integral (m i)) (hM1 : 1 ≤ M) (hM : ∀ x, ∑ i, |(m i x : ℝ)| ≤ M)
    (hres : ∀ Q : (∀ v, X v) → ℚ, tensor_comparison Q T → tensor_comparison (∑ i, fun x => Q (φ i x) * m i x) T') :
    weighted_law_comparison θ (acc * M) J (H * M) (∑ i, fun x => S (φ i x) * m i x) T' := by
  obtain ⟨κ, _, R, c, W, blo_104, hR, h⟩ := h
  choose w hw using hm
  have key : ∀ (f : (∀ v, X v) → ℝ) (b : ℝ) (x : ∀ v, X' v), 0 ≤ b → (∀ y, |f y| ≤ b) →
      |∑ i, f (φ i x) * m i x| ≤ b * M := fun f b x hb hf => by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hM x) hb))
    rw [mul_sum]
    exact sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)
  refine ⟨κ, _, fun k => ∑ i, fun x => R k (φ i x) * m i x, c, fun x => ∑ i, W (φ i x) * w i x, blo_104,
    fun k => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · obtain ⟨q, hq, h_mem_18, int_109⟩ := (hR k).1
    refine ⟨q, hq, h_mem_18.trans (le_mul_of_one_le_right ((Nat.cast_nonneg q).trans h_mem_18) hM1), ?_⟩
    convert hres _ int_109 using 1
    funext x
    simp [Finset.sum_apply, mul_sum, mul_assoc]
  · simpa [Finset.sum_apply] using key _ H x (zero_le_one.trans (hR k).1.one_le_log_norm_discr_sum) (hR k).2
  · convert key _ acc x ((abs_nonneg _).trans (h (φ (Classical.arbitrary ι) x))) h using 2
    simp only [Finset.sum_apply, hw, sub_mul, sum_sub_distrib, sum_mul, mul_assoc]
    push_cast
    rw [sum_comm, mul_sum]
    simp only [mul_sum]

def prime_bound_finset_combination {n : ℕ} (s : Finset (Fin n)) (R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) : ℚ :=
  ∏ i ∈ s, R fun v => x v i

theorem prime_bound_combination_compl_product (n : ℕ) (S R : (∀ v, X v) → ℚ) :
    exists_uniform_valuation_bound_of_is_algebraic n (S + R) = ∑ s : Finset (Fin n), fun x => prime_bound_finset_combination s S x * prime_bound_finset_combination sᶜ R x := by
  funext x
  simp only [exists_uniform_valuation_bound_of_is_algebraic, prime_bound_finset_combination, Pi.add_apply, Finset.sum_apply]
  exact Fintype.prod_add _ _

theorem integral_prime_bound_combination {n : ℕ} (s : Finset (Fin n)) {R : (∀ v, X v) → ℚ} (hR : Integral R) :
    Integral (prime_bound_finset_combination s R) := fun x => by
  choose r hr using hR
  exact ⟨∏ i ∈ s, r fun v => x v i, by simp [prime_bound_finset_combination, hr]⟩

theorem abs_complement_product_le_exp (n : ℕ) (R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    ∑ s : Finset (Fin n), |(prime_bound_finset_combination sᶜ R x : ℝ)| ≤ Real.exp (exists_quartic_decomposition R * n) := by
  have h := Fintype.prod_add (fun _ : Fin n => (1 : ℝ)) fun i => |(R fun v => x v i : ℝ)|
  simp only [prod_const_one, one_mul] at h
  simp only [prime_bound_finset_combination, Rat.cast_prod, abs_prod]
  rw [← h, mul_comm, Real.exp_nat_mul, ← Fin.prod_const]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  linarith [abs_eval_le_quartic_bound R fun v => x v i, Real.add_one_le_exp (exists_quartic_decomposition R)]

def quadruple_pair_condition (T R : (∀ v, X v) → ℚ) : Prop :=
  ∃ μ : ∀ v, X v → Prop, (∀ x, T x ≠ 0 → ∀ v, μ v (x v)) ∧ ∀ x, R x ≠ 0 → ∀ v, ¬μ v (x v)

theorem quadruple_pair_condition.tensor_comparison_subset_sum {T R : (∀ v, X v) → ℚ} (h : quadruple_pair_condition T R) {n : ℕ} {Q : Finset (Fin n) → (∀ v, Y v) → ℚ}
    (hQ : ∀ s, tensor_comparison (Q s) fun x => prime_bound_finset_combination s T x * prime_bound_finset_combination sᶜ R x) : tensor_comparison (∑ s, Q s) (exists_uniform_valuation_bound_of_is_algebraic n (T + R)) := by
  classical
  obtain ⟨μ, hT, hR⟩ := h
  rw [prime_bound_combination_compl_product]
  refine tensor_comparison_sum_1 (fun v x => univ.filter fun i => μ v (x i)) (fun s x hx v => ?_) hQ
  ext i
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun hi => by_contra fun his => ?_, fun hi => ?_⟩
  · exact hR _ (prod_ne_zero_iff.1 (right_ne_zero_of_mul hx) i (mem_compl.2 his)) v hi
  · exact hT _ (prod_ne_zero_iff.1 (left_ne_zero_of_mul hx) i hi) v

theorem prime_bound_combination_map {k n : ℕ} (a : Fin k ↪ Fin n) (S : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    prime_bound_finset_combination (univ.map a) S x = exists_uniform_valuation_bound_of_is_algebraic k S fun v j => x v (a j) := prod_map ..

theorem tensor_term_reindex {k n : ℕ} (a : Fin k ↪ Fin n) {T : (∀ v, X v) → ℚ} (R : (∀ v, X v) → ℚ)
    {Q : (∀ v, Fin k → X v) → ℚ} (hQ : tensor_comparison Q (exists_uniform_valuation_bound_of_is_algebraic k T)) :
    tensor_comparison (fun x : ∀ v, Fin n → X v => Q (fun v j => x v (a j)) * prime_bound_finset_combination (univ.map a)ᶜ R x)
      fun x => prime_bound_finset_combination (univ.map a) T x * prime_bound_finset_combination (univ.map a)ᶜ R x := by
  refine (tensor_comparison.sub' (T := exists_bounded_integer_kernel_generators Q (prime_bound_finset_combination (univ.map a)ᶜ R)) (fun v x => (fun j => x (a j), x)) fun _ => rfl).trans
    ((hQ.exists_bounded_integer_kernel_generators (tensor_comparison.exists_root_reflection_matrix _)).trans (tensor_comparison.sub' (fun v z => Function.extend a z.1 z.2) fun z => ?_))
  rw [prime_bound_combination_map, exists_bounded_integer_kernel_generators]
  simp only [a.injective.extend_apply]
  congr 1
  refine prod_congr rfl fun i hi => congrArg R (funext fun v => (Function.extend_apply' _ _ _ ?_).symm)
  simpa using hi

def linear_functional_bound_of_thresholds (n k : ℕ) (S R : (∀ v, X v) → ℚ) : (∀ v, Fin n → X v) → ℚ :=
  ∑ s : Finset (Fin n), fun x => prime_bound_finset_combination s S x * if s.card = k then prime_bound_finset_combination sᶜ R x else 0

theorem tensor_power_add_eq_sum (n : ℕ) (S R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    exists_uniform_valuation_bound_of_is_algebraic n (S + R) x = ∑ k : Fin (n + 1), linear_functional_bound_of_thresholds n k S R x := by
  simp only [prime_bound_combination_compl_product, linear_functional_bound_of_thresholds, Finset.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have hs : s.card < n + 1 := Nat.lt_succ_of_le ((card_le_univ s).trans_eq (Fintype.card_fin n))
  rw [Fintype.sum_eq_single ⟨s.card, hs⟩ fun k hk => ?_, ite_eq_left rfl]
  rw [ite_eq_right fun e => hk (Fin.ext e.symm), mul_zero]

theorem quadruple_pair_condition.weighted_law_comparison_add [Nonempty V] {S T R : (∀ v, X v) → ℚ} (h : quadruple_pair_condition T R) (hR : Integral R) {n k : ℕ}
    (hk : k ≤ n) {θ acc J H : ℝ} (hA : weighted_law_comparison θ acc J H (exists_uniform_valuation_bound_of_is_algebraic k S) (exists_uniform_valuation_bound_of_is_algebraic k T)) :
    weighted_law_comparison θ (acc * Real.exp (exists_quartic_decomposition R * n)) J (H * Real.exp (exists_quartic_decomposition R * n)) (linear_functional_bound_of_thresholds n k S R) (exists_uniform_valuation_bound_of_is_algebraic n (T + R)) := by
  have ha : ∀ s : Finset (Fin n), ∃ a : Fin k ↪ Fin n, s.card = k → univ.map a = s := fun s => by
    by_cases hs : s.card = k
    · exact ⟨(s.orderEmbOfFin hs).toEmbedding, fun _ => s.map_orderEmbOfFin_univ hs⟩
    · exact ⟨Fin.castLEEmb hk, fun e => absurd e hs⟩
  choose a ha using ha
  have key := weighted_law_comparison_reindex (T' := exists_uniform_valuation_bound_of_is_algebraic n (T + R)) hA (fun s (x : ∀ v, Fin n → X v) v j => x v (a s j))
    (fun s x => if s.card = k then prime_bound_finset_combination sᶜ R x else 0) (fun s x => ?_)
    (Real.one_le_exp (mul_nonneg (rational_family_bound_nonneg R) n.cast_nonneg))
    (fun x => le_trans (sum_le_sum fun s _ => ?_) (abs_complement_product_le_exp n R x)) fun Q hQ => h.tensor_comparison_subset_sum fun s => ?_
  · convert key using 1
    refine sum_congr rfl fun s _ => funext fun x => ?_
    split_ifs with hs
    · rw [← prime_bound_combination_map, ha s hs]
    · simp
  · split_ifs
    exacts [integral_prime_bound_combination _ hR x, ⟨0, rfl⟩]
  · split_ifs <;> simp
  · by_cases hs : s.card = k
    · simpa only [ha s hs, hs, ite_true] using tensor_term_reindex (a s) R hQ
    · simp only [hs, ite_false, mul_zero]
      exact zero_tensor_comparison _

theorem tensor_power_comparison [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (k : ℕ) (θ : ℝ) : weighted_law_comparison θ 0 (Fintype.card (∀ v, X v)) (exists_quartic_decomposition T ^ k) S (exists_uniform_valuation_bound_of_is_algebraic k T) := by
  classical
  have bounded_field_representation_one : rational_family_comparison (exists_quartic_decomposition T ^ k) (exists_uniform_valuation_bound_of_is_algebraic 0 T) (exists_uniform_valuation_bound_of_is_algebraic k T) := rational_family_comparison.comparison_span_powers hT h0 (abs_eval_le_quartic_bound T) k.zero_le
  refine ⟨∀ v, X v, inferInstance, fun x₀ x => if x = x₀ then 1 else 0, fun x₀ => θ * S x₀, 0, le_rfl,
    fun x₀ => ⟨tensor_comparison.functional_comparison_trans ?_ bounded_field_representation_one, fun x => ?_⟩, fun x => ?_⟩
  · refine tensor_comparison.fg_adjoin_and_is_transcendence_basis (fun v x => if x = x₀ v then 1 else 0) (fun _ _ => Fin.elim0) fun x => ?_
    simp [exists_uniform_valuation_bound_of_is_algebraic, apply_ite (Int.cast : ℤ → ℚ), Fintype.prod_boole, funext_iff]
  · have := bounded_field_representation_one.one_le_log_norm_discr_sum
    by_cases hx : x = x₀ <;> simp [hx, this, zero_le_one.trans this]
  · simp [apply_ite (Rat.cast : ℚ → ℝ)]

end Ari_102.OrderDual
