module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M22201

@[expose] public section


open Finset Filter Topology

namespace Ari_102

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

def rational_family_comparison (H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ H ∧ tensor_comparison ((q : ℚ) • S) T

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {H H' : ℝ}

theorem tensor_comparison.tensor_comparison_int_smul [Nonempty V] (c : ℤ) (S : (∀ v, X v) → ℚ) : tensor_comparison ((c : ℚ) • S) S := by
  obtain ⟨o⟩ := ‹Nonempty V›
  exact tensor_comparison.fg_adjoin_and_is_transcendence_basis (fun v _ => if v = o then c else 1) (fun _ x => x) fun x => by
    simp [apply_ite (Int.cast : ℤ → ℚ), Finset.prod_ite_eq']

theorem rational_family_comparison.one_le_log_norm_discr_sum (h : rational_family_comparison H S T) : 1 ≤ H := by
  obtain ⟨q, hq, hH, -⟩ := h
  exact le_trans (by exact_mod_cast hq) hH

theorem tensor_comparison.rational_comparison_of_tensor (h : tensor_comparison S T) (hH : 1 ≤ H) : rational_family_comparison H S T :=
  ⟨1, one_pos, by simpa using hH, by simpa using h⟩

theorem BasedComparisonFamily.exists_rational_comparison [Nonempty V] (h : BasedComparisonFamily S T) : ∃ H, rational_family_comparison H S T := by
  obtain ⟨q, hq, h⟩ := h.exists_nat_smul_tensor_comparison
  exact ⟨_, q ^ Fintype.card V, pow_pos hq _, le_rfl, by rwa [Nat.cast_pow]⟩

theorem rational_family_comparison.mono (h : rational_family_comparison H S T) (hH : H ≤ H') : rational_family_comparison H' S T := by
  obtain ⟨q, hq, h_le_7456, h⟩ := h
  exact ⟨q, hq, h_le_7456.trans hH, h⟩

protected theorem rational_family_comparison.trans (h : rational_family_comparison H S T) (h' : rational_family_comparison H' T U) : rational_family_comparison (H * H') S U := by
  obtain ⟨q, hq, hH, A, hA⟩ := h
  obtain ⟨q', hq', h_le_7456, h'⟩ := h'
  have h1 : tensor_comparison ((q' : ℚ) • (q : ℚ) • S) ((q' : ℚ) • T) :=
    ⟨A, fun x => by rw [Pi.smul_apply, hA x, map_sum_bilinear_columns_smul, Pi.smul_apply]⟩
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hH h_le_7456 (by positivity) ((Nat.cast_nonneg _).trans hH)
  · simpa [smul_smul, mul_comm] using h1.trans h'

theorem rational_family_comparison.functional_comparison_of_tensor_comparison (h : rational_family_comparison H S T) (h' : tensor_comparison T U) : rational_family_comparison H S U := by
  simpa using h.trans (h'.rational_comparison_of_tensor le_rfl)

theorem tensor_comparison.functional_comparison_trans (h : tensor_comparison S T) (h' : rational_family_comparison H T U) : rational_family_comparison H S U := by
  simpa using (h.rational_comparison_of_tensor le_rfl).trans h'

protected theorem rational_family_comparison.exists_bounded_integer_kernel_generators {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : rational_family_comparison H S T) (h' : rational_family_comparison H' S' T') :
    rational_family_comparison (H * H') (exists_bounded_integer_kernel_generators S S') (exists_bounded_integer_kernel_generators T T') := by
  obtain ⟨q, hq, hH, h⟩ := h
  obtain ⟨q', hq', h_le_7456, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hH h_le_7456 (by positivity) ((Nat.cast_nonneg _).trans hH)
  · convert tensor_comparison.exists_bounded_integer_kernel_generators h h' using 1
    funext z
    simp [exists_bounded_integer_kernel_generators]
    ring

protected theorem rational_family_comparison.family_comparison_of_pointwise {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type}
    [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ}
    {H : ι → ℝ} (h : ∀ i, rational_family_comparison (H i) (S i) (T i)) :
    rational_family_comparison (∏ i, H i) (family_comparison_of_pointwise S) (family_comparison_of_pointwise T) := by
  choose q hq hH h using h
  refine ⟨∏ i, q i, Finset.prod_pos fun i _ => hq i, ?_, ?_⟩
  · push_cast
    exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hH i
  · convert tensor_comparison.family_comparison_of_pointwise h using 1
    funext z
    simp [family_comparison_of_pointwise, Finset.prod_mul_distrib]

protected theorem rational_family_comparison.exists_uniform_valuation_bound_of_is_algebraic (h : rational_family_comparison H S T) (n : ℕ) : rational_family_comparison (H ^ n) (exists_uniform_valuation_bound_of_is_algebraic n S) (exists_uniform_valuation_bound_of_is_algebraic n T) := by
  have := rational_family_comparison.family_comparison_of_pointwise (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this

theorem rational_family_comparison.comparison_span_powers [Nonempty V] (hT : Integral T) (h0 : T ≠ 0) (hH : ∀ y, |(T y : ℝ)| ≤ H)
    {m n : ℕ} (h : m ≤ n) : rational_family_comparison (H ^ (n - m)) (exists_uniform_valuation_bound_of_is_algebraic m T) (exists_uniform_valuation_bound_of_is_algebraic n T) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y, hy⟩ := Function.ne_iff.mp h0
  obtain ⟨t, ht⟩ := hT y
  have exc_101 : t ≠ 0 := by rintro rfl; simp [ht] at hy
  have h_loc_12231 : tensor_comparison ((t : ℚ) ^ k • exists_uniform_valuation_bound_of_is_algebraic m T) (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic m T) (exists_uniform_valuation_bound_of_is_algebraic k T)) :=
    tensor_comparison.sub' (fun v z => (z, fun _ => y v)) fun x => by simp [exists_bounded_integer_kernel_generators, exists_uniform_valuation_bound_of_is_algebraic, ht, mul_comm]
  have e : ((t.sign ^ k : ℤ) : ℚ) * (t : ℚ) ^ k = ((t.natAbs ^ k : ℕ) : ℚ) := by
    rw [← Int.cast_pow, ← Int.cast_mul, ← mul_pow, Int.sign_mul_self_eq_natAbs]
    norm_cast
  refine ⟨t.natAbs ^ k, pow_pos (Int.natAbs_pos.mpr exc_101) k, ?_, ?_⟩
  · rw [Nat.add_sub_cancel_left]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by simpa [ht] using hH y) k
  · rw [← e, ← smul_smul]
    exact (tensor_comparison.tensor_comparison_int_smul _ _).trans (h_loc_12231.trans (matrix_pow_prod_add_single T m k).2)

theorem tensor_transform_column_expansion [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (B : ∀ v, X v → A × Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    map_sum_bilinear_columns B (exists_bounded_integer_kernel_generators (finite_product_integrality (A := A) univ) T) x = ∑ a, map_sum_bilinear_columns (fun v x y => B v x (a, y)) T x := by
  obtain ⟨o⟩ := ‹Nonempty V›
  simp only [map_sum_bilinear_columns, exists_bounded_integer_kernel_generators]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun p v => (p.1, p.2 v)) ?_ _ _ ?_ fun p => ?_
  · intro p p' hp
    exact Prod.ext (congrArg Prod.fst (congrFun hp o) :)
      (funext fun v => (congrArg Prod.snd (congrFun hp v) :))
  · intro z hz
    have hc : ¬∀ u ∈ univ, ∀ v ∈ univ, (z u).1 = (z v).1 := fun szp_100 => hz ⟨((z o).1,
      fun v => (z v).2), funext fun v => Prod.ext (szp_100 o (mem_univ _) v (mem_univ _)) rfl⟩
    simp only [finite_product_integrality, hc, ite_false, zero_mul, mul_zero]
  · simp [finite_product_integrality]

theorem tensor_comparison.exi_105 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (h : tensor_comparison S (exists_bounded_integer_kernel_generators (finite_product_integrality (A := A) univ) T)) :
    ∃ R : A → (∀ v, X v) → ℚ, S = ∑ a, R a ∧ ∀ a, tensor_comparison (R a) T := by
  obtain ⟨B, hB⟩ := h
  refine ⟨fun a => map_sum_bilinear_columns (fun v x y => (B v x (a, y) : ℚ)) T, funext fun x => ?_,
    fun a => ⟨fun v x y => B v x (a, y), fun _ => rfl⟩⟩
  rw [hB x, tensor_transform_column_expansion, Finset.sum_apply]

end Ari_102
