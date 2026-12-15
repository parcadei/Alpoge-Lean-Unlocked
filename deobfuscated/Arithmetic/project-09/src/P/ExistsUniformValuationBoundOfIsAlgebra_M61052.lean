module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M72789

@[expose] public section

open Finset

namespace Ari_102.WeightedRingFiltration

open LogarithmicSum

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def functional_comparison_bound (J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ S = ∑ t, R t ∧
    ∀ t, rational_family_comparison H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {J J' H H' : ℝ}

namespace functional_comparison_bound

theorem tensor_estimate_sum {τ : Type} [Fintype τ] (R : τ → (∀ v, X v) → ℚ) (blo_104 : (Fintype.card τ : ℝ) ≤ J)
    (hS : S = ∑ t, R t) (hR : ∀ t, rational_family_comparison H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H) : functional_comparison_bound J H S T :=
  ⟨_, fun t => R ((Fintype.equivFin τ).symm t), blo_104, hS.trans (Equiv.sum_comp _ R).symm, fun _ => hR _⟩

theorem mono (h : functional_comparison_bound J H S T) (blo_104 : J ≤ J') (hH : H ≤ H') : functional_comparison_bound J' H' S T :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn.trans blo_104, hS, fun t => ⟨(hR t).1.mono hH, fun x => ((hR t).2 x).trans hH⟩⟩

theorem functional_comparison_trans (h : functional_comparison_bound J H S T) (h' : rational_family_comparison H' T U) : functional_comparison_bound J (H * H') S U :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn, hS, fun t => ⟨(hR t).1.trans h', fun x => ((hR t).2 x).trans
    (le_mul_of_one_le_right (zero_le_one.trans (hR t).1.one_le_log_norm_discr_sum) h'.one_le_log_norm_discr_sum)⟩⟩

theorem functional_comparison_of_tensor_comparison (h : functional_comparison_bound J H S T) (h' : tensor_comparison T U) : functional_comparison_bound J H S U := by
  simpa using h.functional_comparison_trans (h'.rational_comparison_of_tensor le_rfl)

theorem fg_adjoin_and_is_transcendence_basis (h : functional_comparison_bound J H T U) (g : ∀ v, X v → Y v) (hS : ∀ x, S x = T fun v => g v (x v)) :
    functional_comparison_bound J H S U := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  refine ⟨n, fun t x => R t fun v => g v (x v), hn, funext fun x => ?_, fun t =>
    ⟨(tensor_comparison.sub' g fun _ => rfl).functional_comparison_trans (hR t).1, fun x => (hR t).2 _⟩⟩
  rw [hS, Finset.sum_apply, Finset.sum_apply]

protected theorem family_comparison_of_pointwise {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (X i v)]
    [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} {J H : ι → ℝ}
    (h : ∀ i, functional_comparison_bound (J i) (H i) (S i) (T i)) : functional_comparison_bound (∏ i, J i) (∏ i, H i) (family_comparison_of_pointwise S) (family_comparison_of_pointwise T) := by
  choose n R hn hS hR using h
  refine tensor_estimate_sum (fun t : ∀ i, Fin (n i) => family_comparison_of_pointwise fun i => R i (t i)) ?_ (funext fun x => ?_) fun t =>
    ⟨rational_family_comparison.family_comparison_of_pointwise fun i => (hR i (t i)).1, fun x => ?_⟩
  · simpa [Fintype.card_pi] using prod_le_prod₀ (fun i _ => (n i).cast_nonneg) fun i _ => hn i
  · simp only [family_comparison_of_pointwise, hS, Finset.sum_apply, Fintype.prod_sum]
  · simp only [family_comparison_of_pointwise, Rat.cast_prod, abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => (hR i (t i)).2 _

protected theorem exists_uniform_valuation_bound_of_is_algebraic (h : functional_comparison_bound J H S T) (n : ℕ) : functional_comparison_bound (J ^ n) (H ^ n) (exists_uniform_valuation_bound_of_is_algebraic n S) (exists_uniform_valuation_bound_of_is_algebraic n T) := by
  simpa [tensor_power_eq_family_comparison] using functional_comparison_bound.family_comparison_of_pointwise (ι := Fin n) (X := fun _ => X) (Y := fun _ => Y) (J := fun _ => J)
    (H := fun _ => H) fun _ => h

protected theorem exists_bounded_integer_kernel_generators {X' Y' : V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : functional_comparison_bound J H S T) (h' : functional_comparison_bound J' H' S' T') :
    functional_comparison_bound (J * J') (H * H') (exists_bounded_integer_kernel_generators S S') (exists_bounded_integer_kernel_generators T T') := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  obtain ⟨n', R', hn', rfl, hR'⟩ := h'
  refine tensor_estimate_sum (fun t : Fin n × Fin n' => exists_bounded_integer_kernel_generators (R t.1) (R' t.2)) ?_ (funext fun x => ?_) fun t =>
    ⟨(hR t.1).1.exists_bounded_integer_kernel_generators (hR' t.2).1, fun x => ?_⟩
  · simpa using mul_le_mul hn hn' n'.cast_nonneg (n.cast_nonneg.trans hn)
  · simp only [exists_bounded_integer_kernel_generators, Finset.sum_apply, sum_mul_sum, Fintype.sum_prod_type]
  · simp only [exists_bounded_integer_kernel_generators, Rat.cast_mul, abs_mul]
    exact mul_le_mul ((hR t.1).2 _) ((hR' t.2).2 _) (abs_nonneg _) (zero_le_one.trans (hR t.1).1.one_le_log_norm_discr_sum)

variable [Nonempty V]

theorem labelled_relation_of_based_comparison {A : Type} [Fintype A] [DecidableEq A] (h : BasedComparisonFamily S (exists_bounded_integer_kernel_generators (finite_product_integrality (A := A) univ) T)) :
    ∃ H, 1 ≤ H ∧ functional_comparison_bound (Fintype.card A) H S T := by
  obtain ⟨H, q, hq, hH, h⟩ := h.exists_rational_comparison
  obtain ⟨R, hS, hR⟩ := h.exi_105
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have hl : 0 ≤ ∑ a, exists_quartic_decomposition ((q : ℚ)⁻¹ • R a) := sum_nonneg fun _ _ => rational_family_bound_nonneg _
  have hle_101 : 1 ≤ H := (Nat.one_le_cast.2 hq).trans hH
  refine ⟨H + ∑ a, exists_quartic_decomposition ((q : ℚ)⁻¹ • R a), by linarith, tensor_estimate_sum (fun a => (q : ℚ)⁻¹ • R a) le_rfl ?_ fun a =>
    ⟨⟨q, hq, by linarith, ?_⟩, fun x => ?_⟩⟩
  · rw [← smul_sum, ← hS, inv_smul_smul₀ hq']
  · rw [smul_inv_smul₀ hq']
    exact hR a
  · have := single_le_sum (f := fun a => exists_quartic_decomposition ((q : ℚ)⁻¹ • R a)) (fun _ _ => rational_family_bound_nonneg _) (mem_univ a)
    linarith [abs_eval_le_quartic_bound ((q : ℚ)⁻¹ • R a) x]

theorem smul_one_add_smul_apply (S : (∀ v, X v) → ℚ) (hT : T ≠ 0) : ∃ H, 1 ≤ H ∧ functional_comparison_bound (Fintype.card (∀ v, X v)) H S T := by
  classical
  refine labelled_relation_of_based_comparison ((BasedComparisonFamily.exists_adjoin_coeffs_of_valuation_cover S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have h1 : BasedComparisonFamily (fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) T := BasedComparisonFamily.product_comparison_of_ne_zero (fun _ _ => 1) hT
  exact BasedComparisonFamily.trans (BasedComparisonFamily.sub' (fun _ x => (x, ())) fun x => by simp [exists_bounded_integer_kernel_generators]) ((BasedComparisonFamily.exists_root_reflection_matrix _).exists_bounded_integer_kernel_generators h1)

theorem exists_subobject_reindexing (hT : T ≠ 0) {η : ℝ} (hη : 0 ≤ η) {m J : ℕ} (hm : 0 < m) (blo_104 : (J : ℝ) ≤ Real.exp (η * m))
    (h : BasedComparisonFamily (exists_uniform_valuation_bound_of_is_algebraic m S) (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin J) univ) (exists_uniform_valuation_bound_of_is_algebraic m T))) :
    ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n : ℕ, functional_comparison_bound (K * Real.exp (η * n)) (H ^ n) (exists_uniform_valuation_bound_of_is_algebraic n S) (exists_uniform_valuation_bound_of_is_algebraic n T) := by
  obtain ⟨H₁, hH₁, h₁⟩ := labelled_relation_of_based_comparison h
  obtain ⟨H₀, h_loc_107, h₀⟩ := smul_one_add_smul_apply S hT
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  refine ⟨(c + 1) ^ m, H₀ * H₁, by positivity, one_le_mul_of_one_le_of_one_le h_loc_107 hH₁, fun n => ?_⟩
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  obtain ⟨g₀, g₁, hg⟩ := span_bound_factorization l m r S
  have int_109 : tensor_comparison (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic r T) (exists_uniform_valuation_bound_of_is_algebraic l (exists_uniform_valuation_bound_of_is_algebraic m T))) (exists_uniform_valuation_bound_of_is_algebraic (l * m + r) T) :=
    ((generator_swap_relation _ _).1.trans ((mul_le_pow_add T l m).2.exists_bounded_integer_kernel_generators (tensor_comparison.exists_root_reflection_matrix _))).trans (matrix_pow_prod_add_single T _ _).2
  refine ((((h₀.exists_uniform_valuation_bound_of_is_algebraic r).exists_bounded_integer_kernel_generators (h₁.exists_uniform_valuation_bound_of_is_algebraic l)).functional_comparison_of_tensor_comparison int_109).fg_adjoin_and_is_transcendence_basis (fun v x => (g₀ v x, g₁ v x)) hg).mono ?_ ?_
  · refine mul_le_mul ((pow_le_pow_left₀ hc (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr.le)) ?_
      (by positivity) (by positivity)
    rw [Fintype.card_fin]
    refine (pow_le_pow_left₀ J.cast_nonneg blo_104 l).trans ?_
    rw [← Real.exp_nat_mul, mul_left_comm]
    gcongr
    exact_mod_cast Nat.le_add_right _ _
  · rw [mul_pow]
    have : l ≤ l * m + r := (Nat.le_mul_of_pos_right l hm).trans (Nat.le_add_right _ _)
    gcongr
    omega

end functional_comparison_bound

end Ari_102.WeightedRingFiltration
