module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M64375

@[expose] public section

open Finset Filter Topology

namespace Ari_102

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem map_sum_bilinear_columns_smul (A : ∀ v, X v → Y v → ℚ) (c : ℚ) (T : (∀ v, Y v) → ℚ) : map_sum_bilinear_columns A (c • T) = c • map_sum_bilinear_columns A T := by
  funext x
  simp only [map_sum_bilinear_columns, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun y _ => mul_left_comm _ _ _

theorem map_sum_bilinear_columns_zero (A : ∀ v, X v → Y v → ℚ) : map_sum_bilinear_columns A (0 : (∀ v, Y v) → ℚ) = 0 := by
  funext x
  simp only [map_sum_bilinear_columns, Pi.zero_apply, mul_zero, sum_const_zero]

theorem bilinear_columns_sum {ι : Type} (s : Finset ι) (A : ∀ v, X v → Y v → ℚ) (T : ι → (∀ v, Y v) → ℚ) :
    map_sum_bilinear_columns A (∑ i ∈ s, T i) = ∑ i ∈ s, map_sum_bilinear_columns A (T i) := by
  funext x
  simp only [map_sum_bilinear_columns, Finset.sum_apply, mul_sum]
  exact sum_comm

theorem map_bilinear_columns_comp_1 (A : ∀ v, X v → Y v → ℚ) (B : ∀ v, Y v → Z v → ℚ) (T : (∀ v, Z v) → ℚ) :
    map_sum_bilinear_columns A (map_sum_bilinear_columns B T) = map_sum_bilinear_columns (fun v x z => ∑ y, A v x y * B v y z) T := by
  funext x
  simp only [map_sum_bilinear_columns, Fintype.prod_sum, prod_mul_distrib, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

theorem bilinear_columns_sum_1 {ι : V → Type} [∀ v, Fintype (ι v)] (A : ∀ v, ι v → X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) :
    map_sum_bilinear_columns (fun v x y => ∑ i, A v i x y) T = ∑ i : ∀ v, ι v, map_sum_bilinear_columns (fun v => A v (i v)) T := by
  funext x
  simp only [map_sum_bilinear_columns, Finset.sum_apply, Fintype.prod_sum, sum_mul]
  exact sum_comm

theorem bilinear_columns_prod {X' Y' : V → Type} [∀ v, Fintype (Y' v)] (A : ∀ v, X v → Y v → ℚ) (B : ∀ v, X' v → Y' v → ℚ)
    (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) :
    exists_bounded_integer_kernel_generators (map_sum_bilinear_columns A S) (map_sum_bilinear_columns B T) = map_sum_bilinear_columns (fun v x y => A v x.1 y.1 * B v x.2 y.2) (exists_bounded_integer_kernel_generators S T) := by
  funext x
  rw [map_sum_bilinear_columns, ← (Equiv.arrowProdEquivProdArrow V Y Y').symm.sum_comp, Fintype.sum_prod_type]
  simp only [exists_bounded_integer_kernel_generators, map_sum_bilinear_columns, sum_mul_sum, prod_mul_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  ring

theorem bilinear_columns_pi {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    (A : ∀ i v, X i v → Y i v → ℚ) (T : ∀ i, (∀ v, Y i v) → ℚ) :
    family_comparison_of_pointwise (fun i => map_sum_bilinear_columns (A i) (T i)) = map_sum_bilinear_columns (fun v x y => ∏ i, A i v (x i) (y i)) (family_comparison_of_pointwise T) := by
  funext x
  simp only [family_comparison_of_pointwise, map_sum_bilinear_columns, Fintype.prod_sum, prod_mul_distrib]
  refine Fintype.sum_equiv (Equiv.piComm Y) _ _ fun y => ?_
  rw [Finset.prod_comm]
  rfl

theorem range_of_nonvanishing {ι : Type} [Fintype ι] {X : V → Type} (A : ∀ v, X v → Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (φ : ι → ∀ v, Y v) (hφ : Function.Injective φ)
    (h : ∀ y, (∀ v, A v (x v) (y v) ≠ 0) → T y ≠ 0 → y ∈ Set.range φ) :
    map_sum_bilinear_columns A T x = ∑ i, (∏ v, A v (x v) (φ i v)) * T (φ i) := by
  refine (Fintype.sum_of_injective φ hφ _ _ (fun y hy => ?_) fun _ => rfl).symm
  by_contra eva_108
  exact hy (h y (fun v => prod_ne_zero_iff.1 (left_ne_zero_of_mul eva_108) v (mem_univ v)) (right_ne_zero_of_mul eva_108))

theorem bilinear_columns_of_single_support {X : V → Type} (A : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (y₀ : ∀ v, Y v)
    (h : ∀ y, (∀ v, A v (x v) (y v) ≠ 0) → T y ≠ 0 → y = y₀) :
    map_sum_bilinear_columns A T x = (∏ v, A v (x v) (y₀ v)) * T y₀ := by
  rw [range_of_nonvanishing A T x (fun _ : Unit => y₀) (fun _ _ _ => rfl) fun y hA hT => ⟨(), (h y hA hT).symm⟩,
    Fintype.sum_unique]

theorem map_bilinear_columns_comp {X : V → Type} (A : ∀ v, X v → Z v → ℚ) {U : (∀ v, Z v) → ℚ} (e : ∀ v, Y v → Z v)
    (he : ∀ v, Function.Injective (e v)) (h0 : ∀ z, U z ≠ 0 → ∀ v, z v ∈ Set.range (e v)) :
    map_sum_bilinear_columns A U = map_sum_bilinear_columns (fun v x y => A v x (e v y)) fun y => U fun v => e v (y v) := by
  funext x
  refine range_of_nonvanishing A U x (fun y v => e v (y v)) (fun y y' h => funext fun v => he v (congrFun h v)) ?_
  intro z _ hz
  choose y hy using h0 z hz
  exact ⟨y, funext hy⟩

theorem tensor_graph_transform [∀ v, DecidableEq (Y v)] (a : ∀ v, X v → ℚ) (g : ∀ v, X v → Y v) (T : (∀ v, Y v) → ℚ) (x) :
    map_sum_bilinear_columns (fun v x y => if y = g v x then a v x else 0) T x = (∏ v, a v (x v)) * T fun v => g v (x v) := by
  rw [bilinear_columns_of_single_support _ T x (fun v => g v (x v))]
  · simp only [ite_true]
  · intro y hy _
    funext v
    by_contra eva_108
    exact hy v (ite_eq_right eva_108)

theorem abs_map_sum_bilinear_columns_le {A : ∀ v, X v → Y v → ℚ} {T : (∀ v, Y v) → ℚ} {a : V → ℝ} {t : ℝ}
    (hA : ∀ v x y, |(A v x y : ℝ)| ≤ a v) (hT : ∀ y, |(T y : ℝ)| ≤ t) (x) :
    |(map_sum_bilinear_columns A T x : ℝ)| ≤ (∏ v, a v * Fintype.card (Y v)) * t := by
  have h_loc_5629 : ∀ y : ∀ v, Y v, |(∏ v, (A v (x v) (y v) : ℝ)) * T y| ≤ (∏ v, a v) * t := fun y => by
    have height_bound_prod : ∏ v, |(A v (x v) (y v) : ℝ)| ≤ ∏ v, a v :=
      prod_le_prod₀ (fun _ _ => abs_nonneg _) fun v _ => hA v _ _
    rw [abs_mul, abs_prod]
    exact mul_le_mul height_bound_prod (hT y) (abs_nonneg _) ((prod_nonneg fun _ _ => abs_nonneg _).trans height_bound_prod)
  calc |(map_sum_bilinear_columns A T x : ℝ)| = |∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * T y| := by
        simp only [map_sum_bilinear_columns, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]
    _ ≤ ∑ _y : ∀ v, Y v, (∏ v, a v) * t := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => h_loc_5629 y)
    _ = (∏ v, a v * Fintype.card (Y v)) * t := by
        rw [sum_const, card_univ, Fintype.card_pi, nsmul_eq_mul, Nat.cast_prod, prod_mul_distrib]
        ring

theorem tensor_power_eq_family_comparison (n : ℕ) (T : (∀ v, X v) → ℚ) : exists_uniform_valuation_bound_of_is_algebraic n T = family_comparison_of_pointwise (X := fun _ : Fin n => X) fun _ => T := rfl

end Ari_102
