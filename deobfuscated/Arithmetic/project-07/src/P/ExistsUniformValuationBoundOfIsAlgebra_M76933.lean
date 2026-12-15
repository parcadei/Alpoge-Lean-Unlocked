module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M22201

@[expose] public section

open Finset Filter Topology

namespace Ari_102

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def rational_family_comparison (H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ H ∧ tensor_comparison ((q : ℚ) • S) T

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {H H' : ℝ}

theorem tensor_comparison.tensor_comparison_rat_smul (h : tensor_comparison S T) (c : ℚ) : tensor_comparison (c • S) (c • T) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, fun x => by rw [map_sum_bilinear_columns_smul, Pi.smul_apply, Pi.smul_apply, hA]⟩

theorem tensor_comparison.tensor_comparison_int_smul [Nonempty V] (c : ℤ) (S : (∀ v, X v) → ℚ) : tensor_comparison ((c : ℚ) • S) S := by
  obtain ⟨u⟩ := ‹Nonempty V›
  refine tensor_comparison.fg_adjoin_and_is_transcendence_basis (fun v _ => if v = u then c else 1) (fun _ x => x) fun x => ?_
  simp [apply_ite (Int.cast : ℤ → ℚ), Finset.prod_ite_eq']

theorem rational_family_comparison.one_le_log_norm_discr_sum (h : rational_family_comparison H S T) : 1 ≤ H := by
  obtain ⟨q, hq, hH, -⟩ := h
  exact (Nat.one_le_cast.2 hq).trans hH

theorem tensor_comparison.rational_comparison_of_tensor (h : tensor_comparison S T) (hH : 1 ≤ H) : rational_family_comparison H S T :=
  ⟨1, one_pos, by simpa using hH, by simpa using h⟩

theorem BasedComparisonFamily.exists_rational_comparison [Nonempty V] (h : BasedComparisonFamily S T) : ∃ H, rational_family_comparison H S T := by
  obtain ⟨q, hq, h⟩ := h.exists_nat_smul_tensor_comparison
  exact ⟨_, q ^ Fintype.card V, pow_pos hq _, le_rfl, by simpa using h⟩

theorem rational_family_comparison.mono (h : rational_family_comparison H S T) (hH : H ≤ H') : rational_family_comparison H' S T :=
  let ⟨q, hq, h_mem_18, h⟩ := h
  ⟨q, hq, h_mem_18.trans hH, h⟩

protected theorem rational_family_comparison.trans (h : rational_family_comparison H S T) (h' : rational_family_comparison H' T U) : rational_family_comparison (H * H') S U := by
  obtain ⟨q, hq, h_mem_18, h⟩ := h
  obtain ⟨q', hq', h_arg_6045, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul h_mem_18 h_arg_6045 (by positivity) ((Nat.cast_nonneg q).trans h_mem_18)
  · have := (h.tensor_comparison_rat_smul q').trans h'
    rwa [smul_smul, mul_comm, ← Nat.cast_mul] at this

theorem rational_family_comparison.functional_comparison_of_tensor_comparison (h : rational_family_comparison H S T) (h' : tensor_comparison T U) : rational_family_comparison H S U := by
  simpa using h.trans (h'.rational_comparison_of_tensor le_rfl)

theorem tensor_comparison.functional_comparison_trans (h : tensor_comparison S T) (h' : rational_family_comparison H T U) : rational_family_comparison H S U := by
  simpa using (h.rational_comparison_of_tensor le_rfl).trans h'

protected theorem rational_family_comparison.exists_bounded_integer_kernel_generators {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ}
    (h : rational_family_comparison H S T) (h' : rational_family_comparison H' S' T') : rational_family_comparison (H * H') (exists_bounded_integer_kernel_generators S S') (exists_bounded_integer_kernel_generators T T') := by
  obtain ⟨q, hq, h_mem_18, h⟩ := h
  obtain ⟨q', hq', h_arg_6045, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul h_mem_18 h_arg_6045 (by positivity) ((Nat.cast_nonneg q).trans h_mem_18)
  · convert h.exists_bounded_integer_kernel_generators h' using 1
    funext z
    simp only [exists_bounded_integer_kernel_generators, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
    ring

protected theorem rational_family_comparison.family_comparison_of_pointwise {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} {H : ι → ℝ} (h : ∀ i, rational_family_comparison (H i) (S i) (T i)) :
    rational_family_comparison (∏ i, H i) (family_comparison_of_pointwise S) (family_comparison_of_pointwise T) := by
  choose q hq h_mem_18 h using h
  refine ⟨∏ i, q i, prod_pos fun i _ => hq i, ?_, ?_⟩
  · push_cast
    exact prod_le_prod₀ (fun i _ => by positivity) fun i _ => h_mem_18 i
  · convert tensor_comparison.family_comparison_of_pointwise h using 1
    funext z
    simp [family_comparison_of_pointwise, prod_mul_distrib]

protected theorem rational_family_comparison.exists_uniform_valuation_bound_of_is_algebraic (h : rational_family_comparison H S T) (n : ℕ) : rational_family_comparison (H ^ n) (exists_uniform_valuation_bound_of_is_algebraic n S) (exists_uniform_valuation_bound_of_is_algebraic n T) := by
  simpa [tensor_power_eq_family_comparison] using rational_family_comparison.family_comparison_of_pointwise (ι := Fin n) (X := fun _ => X) (Y := fun _ => Y) (H := fun _ => H) fun _ => h

theorem rational_family_comparison.comparison_span_powers [Nonempty V] (hT : Integral T) (h0 : T ≠ 0) (hH : ∀ y, |(T y : ℝ)| ≤ H) {m n : ℕ}
    (h : m ≤ n) : rational_family_comparison (H ^ (n - m)) (exists_uniform_valuation_bound_of_is_algebraic m T) (exists_uniform_valuation_bound_of_is_algebraic n T) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  obtain ⟨t, ht⟩ := hT y
  have exc_101 : t ≠ 0 := by
    rintro rfl
    exact hy (by simpa using ht)
  have h_le_1525 : (t.natAbs : ℝ) ≤ H := by simpa [ht] using hH y
  rw [Nat.add_sub_cancel_left]
  refine ⟨t.natAbs ^ k, pow_pos (Int.natAbs_pos.2 exc_101) k, ?_, ?_⟩
  · push_cast
    exact pow_le_pow_left₀ (by positivity) h_le_1525 k
  · have h1 : tensor_comparison ((t : ℚ) ^ k • exists_uniform_valuation_bound_of_is_algebraic m T) (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic m T) (exists_uniform_valuation_bound_of_is_algebraic k T)) :=
      tensor_comparison.sub' (fun v x => (x, fun _ => y v)) fun x => by simp [exists_bounded_integer_kernel_generators, exists_uniform_valuation_bound_of_is_algebraic, ht, mul_comm]
    have h2 := ((tensor_comparison.tensor_comparison_int_smul (t.sign ^ k) _).trans h1).trans (matrix_pow_prod_add_single T m k).2
    have h3 : ((t.sign ^ k : ℤ) : ℚ) * (t : ℚ) ^ k = ((t.natAbs ^ k : ℕ) : ℚ) := by
      rw [Int.cast_pow, ← mul_pow, ← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast, Nat.cast_pow]
    rwa [smul_smul, h3] at h2

theorem tensor_transform_column_expansion [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] (B : ∀ v, X v → A × Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    map_sum_bilinear_columns B (exists_bounded_integer_kernel_generators (finite_product_integrality (A := A) univ) T) x = ∑ a, map_sum_bilinear_columns (fun v x y => B v x (a, y)) T x := by
  obtain ⟨u⟩ := ‹Nonempty V›
  simp only [map_sum_bilinear_columns]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun p : A × ∀ v, Y v => fun v => (p.1, p.2 v)) ?_ _ _ ?_ ?_
  · rintro ⟨a, y⟩ ⟨a', y'⟩ h
    have h' : ∀ v, a = a' ∧ y v = y' v := fun v => Prod.ext_iff.1 (congrFun h v)
    exact Prod.ext (h' u).1 (funext fun v => (h' v).2)
  · intro z hz
    have : ¬∀ v w, (z v).1 = (z w).1 := fun h =>
      hz ⟨((z u).1, fun v => (z v).2), funext fun v => Prod.ext (h u v) rfl⟩
    simp [exists_bounded_integer_kernel_generators, finite_product_integrality, this]
  · intro p
    simp [exists_bounded_integer_kernel_generators, finite_product_integrality]

theorem tensor_comparison.exi_105 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (h : tensor_comparison S (exists_bounded_integer_kernel_generators (finite_product_integrality (A := A) univ) T)) :
    ∃ R : A → (∀ v, X v) → ℚ, S = ∑ a, R a ∧ ∀ a, tensor_comparison (R a) T := by
  obtain ⟨B, hB⟩ := h
  refine ⟨fun a => map_sum_bilinear_columns (fun v x y => (B v x (a, y) : ℚ)) T, funext fun x => ?_,
    fun a => ⟨fun v x y => B v x (a, y), fun _ => rfl⟩⟩
  rw [hB, tensor_transform_column_expansion, Finset.sum_apply]

end Ari_102
