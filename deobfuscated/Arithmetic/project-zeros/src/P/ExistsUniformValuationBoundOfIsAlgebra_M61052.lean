module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M72789

@[expose] public section

open Finset

namespace Ari_102.WeightedRingFiltration

open LogarithmicSum

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

def functional_comparison_bound (J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ S = ∑ t, R t ∧
    ∀ t, rational_family_comparison H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {J J' H H' : ℝ}

namespace functional_comparison_bound

theorem tensor_estimate_sum {τ : Type} [Fintype τ] (R : τ → (∀ v, X v) → ℚ) (blo_104 : (Fintype.card τ : ℝ) ≤ J)
    (hS : S = ∑ t, R t) (hR : ∀ t, rational_family_comparison H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H) : functional_comparison_bound J H S T := by
  exact ⟨_, R ∘ (Fintype.equivFin τ).symm, blo_104, hS.trans (Equiv.sum_comp _ R).symm, fun i => hR _⟩

theorem mono (h : functional_comparison_bound J H S T) (blo_104 : J ≤ J') (hH : H ≤ H') : functional_comparison_bound J' H' S T := by
  obtain ⟨n, R, hn, hS, hR⟩ := h
  exact ⟨n, R, hn.trans blo_104, hS, fun t => ⟨(hR t).1.mono hH, fun x => ((hR t).2 x).trans hH⟩⟩

theorem functional_comparison_trans (h : functional_comparison_bound J H S T) (h' : rational_family_comparison H' T U) : functional_comparison_bound J (H * H') S U := by
  obtain ⟨n, R, hn, hS, hR⟩ := h
  refine ⟨n, R, hn, hS, fun t => ⟨(hR t).1.trans h', fun x => ?_⟩⟩
  exact ((hR t).2 x).trans (le_mul_of_one_le_right ((abs_nonneg _).trans ((hR t).2 x)) h'.one_le_log_norm_discr_sum)

theorem functional_comparison_of_tensor_comparison (h : functional_comparison_bound J H S T) (h' : tensor_comparison T U) : functional_comparison_bound J H S U := by
  obtain ⟨n, R, hn, hS, hR⟩ := h
  exact ⟨n, R, hn, hS, fun t => ⟨(hR t).1.functional_comparison_of_tensor_comparison h', (hR t).2⟩⟩

theorem fg_adjoin_and_is_transcendence_basis (h : functional_comparison_bound J H T U) (g : ∀ v, X v → Y v) (hS : ∀ x, S x = T fun v => g v (x v)) :
    functional_comparison_bound J H S U := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  refine ⟨n, fun t x => R t fun v => g v (x v), hn, funext fun x => by simp [hS, Finset.sum_apply],
    fun t => ⟨(tensor_comparison.sub' g fun _ => rfl).functional_comparison_trans (hR t).1, fun x => (hR t).2 _⟩⟩

protected theorem family_comparison_of_pointwise {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type}
    [∀ i v, Fintype (X i v)] [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ}
    {T : ∀ i, (∀ v, Y i v) → ℚ} {J H : ι → ℝ}
    (h : ∀ i, functional_comparison_bound (J i) (H i) (S i) (T i)) : functional_comparison_bound (∏ i, J i) (∏ i, H i) (family_comparison_of_pointwise S) (family_comparison_of_pointwise T) := by
  choose n R hn hS hR using h
  refine tensor_estimate_sum (τ := ∀ i, Fin (n i)) (fun f => Ari_102.family_comparison_of_pointwise fun i => R i (f i)) ?_ ?_
    fun f => ⟨rational_family_comparison.family_comparison_of_pointwise fun i => (hR i (f i)).1, fun z => ?_⟩
  · simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
    gcongr
    exact hn _
  · funext z
    simp only [Ari_102.family_comparison_of_pointwise, hS, Finset.sum_apply, Fintype.prod_sum]
  · simp only [Ari_102.family_comparison_of_pointwise, Rat.cast_prod, abs_prod]
    gcongr
    exact (hR _ _).2 _

protected theorem exists_uniform_valuation_bound_of_is_algebraic (h : functional_comparison_bound J H S T) (n : ℕ) : functional_comparison_bound (J ^ n) (H ^ n) (exists_uniform_valuation_bound_of_is_algebraic n S) (exists_uniform_valuation_bound_of_is_algebraic n T) := by
  exact (functional_comparison_bound.family_comparison_of_pointwise (ι := Fin n) fun _ => h).mono (by simp) (by simp)

protected theorem exists_bounded_integer_kernel_generators {X' Y' : V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : functional_comparison_bound J H S T) (h' : functional_comparison_bound J' H' S' T') :
    functional_comparison_bound (J * J') (H * H') (exists_bounded_integer_kernel_generators S S') (exists_bounded_integer_kernel_generators T T') := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  obtain ⟨n', R', hn', rfl, hR'⟩ := h'
  refine tensor_estimate_sum (τ := Fin n × Fin n') (fun p => Ari_102.exists_bounded_integer_kernel_generators (R p.1) (R' p.2)) ?_ ?_
    fun p => ⟨(hR p.1).1.exists_bounded_integer_kernel_generators (hR' p.2).1, fun z => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact mul_le_mul hn hn' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hn)
  · funext z
    simp only [Ari_102.exists_bounded_integer_kernel_generators, Finset.sum_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
  · simp only [Ari_102.exists_bounded_integer_kernel_generators, Rat.cast_mul, abs_mul]
    exact mul_le_mul ((hR p.1).2 _) ((hR' p.2).2 _) (abs_nonneg _)
      (zero_le_one.trans (hR p.1).1.one_le_log_norm_discr_sum)

variable [Nonempty V]

theorem labelled_relation_of_based_comparison {A : Type} [Fintype A] [DecidableEq A] (h : BasedComparisonFamily S (exists_bounded_integer_kernel_generators (finite_product_integrality (A := A) univ) T)) :
    ∃ H, 1 ≤ H ∧ functional_comparison_bound (Fintype.card A) H S T := by
  obtain ⟨H, q, hq, h_mem_18, hz⟩ := h.exists_rational_comparison
  obtain ⟨R, hR, hRT⟩ := hz.exi_105
  have tan_101 : (q : ℚ) ≠ 0 := by positivity
  have hl : 0 ≤ ∑ a, exists_quartic_decomposition (R a) := sum_nonneg fun a _ => rational_family_bound_nonneg _
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨H + ∑ a, exists_quartic_decomposition (R a), by linarith, tensor_estimate_sum (fun a => (q : ℚ)⁻¹ • R a) le_rfl ?_
    fun a => ⟨⟨q, hq, by linarith, by rw [smul_inv_smul₀ tan_101]; exact hRT a⟩, fun x => ?_⟩⟩
  · rw [← Finset.smul_sum, ← hR, inv_smul_smul₀ tan_101]
  calc _ ≤ |(R a x : ℝ)| := by
        simpa [abs_mul] using mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ tangent_size_one_of_height_axioms)
    _ ≤ exists_quartic_decomposition (R a) := single_le_sum (fun y _ => abs_nonneg ((R a y : ℚ) : ℝ)) (mem_univ x)
    _ ≤ ∑ b, exists_quartic_decomposition (R b) := single_le_sum (fun b _ => rational_family_bound_nonneg (R b)) (mem_univ a)
    _ ≤ _ := by linarith

theorem smul_one_add_smul_apply (S : (∀ v, X v) → ℚ) (hT : T ≠ 0) :
    ∃ H, 1 ≤ H ∧ functional_comparison_bound (Fintype.card (∀ v, X v)) H S T := by
  classical
  have h1 := BasedComparisonFamily.product_comparison_of_ne_zero (X := fun _ => Unit) (fun _ _ => (1 : ℚ)) hT
  have h2 : BasedComparisonFamily S (finite_product_integrality (A := ∀ v, X v) univ) := BasedComparisonFamily.exists_adjoin_coeffs_of_valuation_cover S id fun x _ => ⟨x, rfl⟩
  exact labelled_relation_of_based_comparison ((BasedComparisonFamily.sub' (fun v x => (x, ())) fun x => by simp [exists_bounded_integer_kernel_generators]).trans (h2.exists_bounded_integer_kernel_generators h1))

theorem exists_subobject_reindexing (hT : T ≠ 0) {η : ℝ} (hη : 0 ≤ η) {m J : ℕ} (hm : 0 < m)
    (blo_104 : (J : ℝ) ≤ Real.exp (η * m))
    (h : BasedComparisonFamily (exists_uniform_valuation_bound_of_is_algebraic m S) (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Fin J) univ) (exists_uniform_valuation_bound_of_is_algebraic m T))) :
    ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧
      ∀ n : ℕ, functional_comparison_bound (K * Real.exp (η * n)) (H ^ n) (exists_uniform_valuation_bound_of_is_algebraic n S) (exists_uniform_valuation_bound_of_is_algebraic n T) := by
  obtain ⟨H₀, h_loc_107, h₀⟩ := smul_one_add_smul_apply S hT
  obtain ⟨H₁, hH₁, h₁⟩ := labelled_relation_of_based_comparison h
  refine ⟨((Fintype.card (∀ v, X v) : ℝ) + 1) ^ m, H₀ * H₁, by positivity,
    one_le_mul_of_one_le_of_one_le h_loc_107 hH₁, fun n => ?_⟩
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  obtain ⟨g₀, g₁, hg⟩ := span_bound_factorization l m r S
  refine ((((h₀.exists_uniform_valuation_bound_of_is_algebraic r).exists_bounded_integer_kernel_generators (h₁.exists_uniform_valuation_bound_of_is_algebraic l)).fg_adjoin_and_is_transcendence_basis (fun v y => (g₀ v y, g₁ v y)) hg).functional_comparison_of_tensor_comparison
    (by rw [add_comm]; exact ((tensor_comparison.exists_root_reflection_matrix _).exists_bounded_integer_kernel_generators (mul_le_pow_add T l m).2).trans (matrix_pow_prod_add_single T r _).2)).mono ?_ ?_
  · rw [Fintype.card_fin]
    gcongr ?_ * ?_
    · exact (pow_le_pow_left₀ (by positivity) (by linarith) r).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) hr.le)
    · exact (pow_le_pow_left₀ (by positivity) blo_104 l).trans
        (by rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast
            nlinarith [mul_nonneg hη (Nat.cast_nonneg (α := ℝ) r)])
  · rw [mul_pow]
    gcongr ?_ * ?_ <;> apply pow_le_pow_right₀ <;> nlinarith

end functional_comparison_bound

end Ari_102.WeightedRingFiltration
