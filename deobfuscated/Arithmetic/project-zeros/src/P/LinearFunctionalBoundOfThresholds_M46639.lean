module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M72789

@[expose] public section

open Finset

namespace Ari_102.OrderDual

open LogarithmicSum

set_option linter.unusedSectionVars false

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

theorem zero_tensor_comparison [Nonempty V] (T : (∀ v, Y v) → ℚ) : tensor_comparison (0 : (∀ v, X v) → ℚ) T :=
  ⟨fun _ _ _ => 0, fun x => by simp [map_sum_bilinear_columns]⟩

theorem tensor_comparison_sum_1 {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : ι → (∀ v, Y v) → ℚ} (μ : ∀ v, Y v → ι) (hμ : ∀ i y, T i y ≠ 0 → ∀ v, μ v (y v) = i)
    (h : ∀ i, tensor_comparison (S i) (T i)) :
    tensor_comparison (∑ i, S i) (∑ i, T i) := by
  refine (tensor_comparison.tensor_growth_sum h).trans (tensor_comparison.fg_adjoin_and_is_transcendence_basis (fun v z => if z.1 = μ v z.2 then 1 else 0)
    (fun _ z => z.2) fun z => ?_)
  simp only [weighted_deriv_eq_sum, tensor_component, eq_rec_constant, Finset.sum_apply, apply_ite Int.cast,
    Int.cast_one, Int.cast_zero, Fintype.prod_boole, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hT : T i (fun v => (z v).2) = 0
  · simp [hT]
  · simp [hμ i _ hT]

theorem weighted_law_comparison_reindex {ι : Type} [Fintype ι] [Nonempty ι] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ} {θ acc J H M : ℝ} (h : weighted_law_comparison θ acc J H S T)
    (φ : ι → (∀ v, X' v) → ∀ v, X v) (m : ι → (∀ v, X' v) → ℚ) (hm : ∀ i, Integral (m i))
    (hM1 : 1 ≤ M) (hM : ∀ x, ∑ i, |(m i x : ℝ)| ≤ M)
    (hres : ∀ Q : (∀ v, X v) → ℚ, tensor_comparison Q T → tensor_comparison (∑ i, fun x => Q (φ i x) * m i x) T') :
    weighted_law_comparison θ (acc * M) J (H * M) (∑ i, fun x => S (φ i x) * m i x) T' := by
  obtain ⟨κ, _, R, c, Z, hc, hR, h⟩ := h
  choose w hw using hm
  have key : ∀ (f : (∀ v, X v) → ℝ) b, (∀ y, |f y| ≤ b) →
      ∀ x, |∑ i, f (φ i x) * (m i x : ℝ)| ≤ b * M :=
    fun f b hf x => (abs_sum_le_sum_abs _ _).trans <| by
      simp only [abs_mul, ← mul_sum]
      grw [sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hf (φ i x)) (abs_nonneg _),
        ← mul_sum, hM]
      exact (abs_nonneg _).trans (hf (φ (Classical.arbitrary ι) x))
  refine ⟨κ, _, fun k x => ∑ i, R k (φ i x) * m i x, c, fun x => ∑ i, Z (φ i x) * w i x, hc,
    fun k => ?_, fun x => ?_⟩
  · obtain ⟨⟨q, hq, h_mem_18, hz⟩, hb⟩ := hR k
    refine ⟨⟨q, hq, h_mem_18.trans (le_mul_of_one_le_right (by linarith [(hR k).1.one_le_log_norm_discr_sum]) hM1), ?_⟩,
      fun x => by push_cast; exact key _ _ hb x⟩
    convert hres _ hz using 1
    ext x; simp [Finset.sum_apply, mul_sum, mul_assoc]
  · convert key _ _ h x using 2
    simp only [Finset.sum_apply, hw]; push_cast
    simp only [sub_mul, sum_sub_distrib, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]

def prime_bound_finset_combination {n : ℕ} (s : Finset (Fin n)) (R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) : ℚ :=
  ∏ i ∈ s, R fun v => x v i

theorem prime_bound_combination_compl_product (n : ℕ) (S R : (∀ v, X v) → ℚ) :
    exists_uniform_valuation_bound_of_is_algebraic n (S + R) = ∑ s : Finset (Fin n), fun x => prime_bound_finset_combination s S x * prime_bound_finset_combination sᶜ R x := by
  ext x; simp [exists_uniform_valuation_bound_of_is_algebraic, prime_bound_finset_combination, Finset.sum_apply, Fintype.prod_add]

theorem abs_complement_product_le_exp (n : ℕ) (R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    ∑ s : Finset (Fin n), |(prime_bound_finset_combination sᶜ R x : ℝ)| ≤ Real.exp (exists_quartic_decomposition R * n) := by
  simp only [prime_bound_finset_combination, Rat.cast_prod, abs_prod]
  rw [mul_comm, Real.exp_nat_mul]
  calc _ = ∏ i, (1 + |(R fun v => x v i : ℝ)|) := by
        rw [Fintype.prod_add]; simp
    _ ≤ ∏ _i : Fin n, Real.exp (exists_quartic_decomposition R) := by
        gcongr with i
        exact (add_comm _ _).trans_le <| (Real.add_one_le_exp _).trans <| Real.exp_le_exp.2 <|
          single_le_sum (f := fun y => |(R y : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ _)
    _ = _ := by simp

def quadruple_pair_condition (T R : (∀ v, X v) → ℚ) : Prop :=
  ∃ μ : ∀ v, X v → Prop, (∀ x, T x ≠ 0 → ∀ v, μ v (x v)) ∧ ∀ x, R x ≠ 0 → ∀ v, ¬μ v (x v)

theorem quadruple_pair_condition.tensor_comparison_subset_sum {T R : (∀ v, X v) → ℚ} (h : quadruple_pair_condition T R) {n : ℕ}
    {Q : Finset (Fin n) → (∀ v, Y v) → ℚ}
    (hQ : ∀ s, tensor_comparison (Q s) fun x => prime_bound_finset_combination s T x * prime_bound_finset_combination sᶜ R x) :
    tensor_comparison (∑ s, Q s) (exists_uniform_valuation_bound_of_is_algebraic n (T + R)) := by
  classical
  obtain ⟨μ, hT, hR⟩ := h
  rw [prime_bound_combination_compl_product]
  refine tensor_comparison_sum_1 (fun v y => univ.filter fun i => μ v (y i)) (fun s y hy v => ?_) hQ
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hy
  ext i; by_cases hi : i ∈ s
  · simp [hi, hT _ (prod_ne_zero_iff.1 h1 i hi) v]
  · simp [hi, hR _ (prod_ne_zero_iff.1 h2 i (by simpa)) v]

theorem prime_bound_combination_map {k n : ℕ} (a : Fin k ↪ Fin n) (S : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    prime_bound_finset_combination (univ.map a) S x = exists_uniform_valuation_bound_of_is_algebraic k S fun v j => x v (a j) := by
  simp [prime_bound_finset_combination, exists_uniform_valuation_bound_of_is_algebraic, prod_map]

theorem tensor_term_reindex {k n : ℕ} (a : Fin k ↪ Fin n) {T : (∀ v, X v) → ℚ} (R : (∀ v, X v) → ℚ)
    {Q : (∀ v, Fin k → X v) → ℚ} (hQ : tensor_comparison Q (exists_uniform_valuation_bound_of_is_algebraic k T)) :
    tensor_comparison (fun x : ∀ v, Fin n → X v => Q (fun v j => x v (a j)) * prime_bound_finset_combination (univ.map a)ᶜ R x)
      fun x => prime_bound_finset_combination (univ.map a) T x * prime_bound_finset_combination (univ.map a)ᶜ R x := by
  refine (tensor_comparison.sub' (fun v x => ((fun j => x (a j)), x)) fun _ => rfl).trans <|
    (hQ.exists_bounded_integer_kernel_generators (tensor_comparison.exists_root_reflection_matrix _)).trans <| tensor_comparison.sub' (fun v p => Function.extend a p.1 p.2) fun p => ?_
  simp only [exists_bounded_integer_kernel_generators, prime_bound_combination_map, a.injective.extend_apply]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  congr; ext v
  exact (Function.extend_apply' _ _ _ (by simpa using hi)).symm

def linear_functional_bound_of_thresholds (n k : ℕ) (S R : (∀ v, X v) → ℚ) : (∀ v, Fin n → X v) → ℚ :=
  ∑ s : Finset (Fin n), fun x => prime_bound_finset_combination s S x * if s.card = k then prime_bound_finset_combination sᶜ R x else 0

theorem tensor_power_add_eq_sum (n : ℕ) (S R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    exists_uniform_valuation_bound_of_is_algebraic n (S + R) x = ∑ k : Fin (n + 1), linear_functional_bound_of_thresholds n k S R x := by
  rw [prime_bound_combination_compl_product]; simp only [linear_functional_bound_of_thresholds, Finset.sum_apply]; rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single ⟨s.card, by simpa [Nat.lt_succ_iff] using card_le_univ s⟩] <;> simp +contextual
  exact fun b hb h => (hb (Fin.ext h).symm).elim

theorem quadruple_pair_condition.weighted_law_comparison_add [Nonempty V] {S T R : (∀ v, X v) → ℚ} (h : quadruple_pair_condition T R) (hR : Integral R)
    {n k : ℕ} (hk : k ≤ n) {θ acc J H : ℝ} (hA : weighted_law_comparison θ acc J H (exists_uniform_valuation_bound_of_is_algebraic k S) (exists_uniform_valuation_bound_of_is_algebraic k T)) :
    weighted_law_comparison θ (acc * Real.exp (exists_quartic_decomposition R * n)) J (H * Real.exp (exists_quartic_decomposition R * n)) (linear_functional_bound_of_thresholds n k S R)
      (exists_uniform_valuation_bound_of_is_algebraic n (T + R)) := by
  let a : Finset (Fin n) → Fin k ↪ Fin n := fun s =>
    if hs : s.card = k then (s.orderEmbOfFin hs).toEmbedding else Fin.castLEEmb hk
  have ha : ∀ s : Finset (Fin n), s.card = k → univ.map (a s) = s := fun s hs => by
    simp only [a, hs, dite_true, map_orderEmbOfFin_univ]
  let m : Finset (Fin n) → (∀ v, Fin n → X v) → ℚ := fun s x =>
    if s.card = k then prime_bound_finset_combination sᶜ R x else 0
  choose f hf using hR
  have := weighted_law_comparison_reindex hA (fun s (x : ∀ v, Fin n → X v) v j => x v (a s j)) m
    (fun s x => ⟨if s.card = k then ∏ i ∈ sᶜ, f fun v => x v i else 0, by
      by_cases hs : s.card = k <;> simp [m, hs, prime_bound_finset_combination, hf]⟩)
    (Real.one_le_exp (by unfold exists_quartic_decomposition; positivity))
    (fun x => (sum_le_sum fun s _ => by by_cases hs : s.card = k <;> simp [m, hs]).trans
      (abs_complement_product_le_exp n R x))
    fun Q hQ => h.tensor_comparison_subset_sum fun s => ?_
  · convert this using 1
    ext x; simp only [linear_functional_bound_of_thresholds, Finset.sum_apply]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : s.card = k
    · simp only [m, hs, if_true, ← prime_bound_combination_map, ha s hs]
    · simp [m, hs]
  · by_cases hs : s.card = k
    · simpa [m, hs, ha s hs] using tensor_term_reindex (a s) R hQ
    · convert zero_tensor_comparison (X := fun v => Fin n → X v) (Y := fun v => Fin n → X v) _ using 1
      ext x; simp [m, hs]

theorem tensor_power_comparison [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (k : ℕ) (θ : ℝ) : weighted_law_comparison θ 0 (Fintype.card (∀ v, X v)) (exists_quartic_decomposition T ^ k) S (exists_uniform_valuation_bound_of_is_algebraic k T) := by
  classical
  have hq : ∀ x₀ : ∀ v, X v, rational_family_comparison (exists_quartic_decomposition T ^ k) (fun x => if x = x₀ then 1 else 0) (exists_uniform_valuation_bound_of_is_algebraic k T) :=
    fun x₀ => tensor_comparison.functional_comparison_trans (tensor_comparison.fg_adjoin_and_is_transcendence_basis (T := exists_uniform_valuation_bound_of_is_algebraic 0 T) (fun v y => if y = x₀ v then 1 else 0)
      (fun _ _ => Fin.elim0) fun x => by
      simp [apply_ite Int.cast, Fintype.prod_boole, exists_uniform_valuation_bound_of_is_algebraic, funext_iff])
      (by simpa [exists_quartic_decomposition] using rational_family_comparison.comparison_span_powers hT h0 (fun y => single_le_sum (f := fun y => |(T y : ℝ)|)
        (fun _ _ => abs_nonneg _) (mem_univ y)) k.zero_le)
  refine ⟨_, inferInstance, fun x₀ x => if x = x₀ then 1 else 0, fun x₀ => θ * S x₀, 0, le_rfl,
    fun x₀ => ⟨hq x₀, fun x => ?_⟩, fun x => by simp [apply_ite (Rat.cast (K := ℝ))]⟩
  by_cases hx : x = x₀ <;> simp [hx, (hq x₀).one_le_log_norm_discr_sum, zero_le_one.trans (hq x₀).one_le_log_norm_discr_sum]

end Ari_102.OrderDual
