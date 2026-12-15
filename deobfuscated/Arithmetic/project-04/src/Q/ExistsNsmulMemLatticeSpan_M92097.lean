module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Q.AlgebraicIndependentOfAdjoinEqTop_M17382
public import Q.FinitePolynomialSystemEstimate_M58372
public import Q.ExistsAlgEquivOfFixedValues_M64183
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace ContinuousFiniteSums_1.TranslatedThresholdFamily
open Finset Filter Topology PadicComplexValuation
variable {K : Type} [Field K] {Z : Type} {D : Z → Z → ℝ}

lemma exists_nsmul_mem_lattice_span (h : Spec K Z D) : ∃ (Y : Type) (E : Y → Y → ℝ) (i : Z → Y) (m : Z → Z → ℝ → Y), Spec K Y E ∧
    (∀ u v, E (i u) (i v) = D u v) ∧ (∀ x y, ∀ r ∈ Set.Icc (0:ℝ) 1, M.is_metric_interpolant E (i x) (i y) r (m x y r)) ∧
    ∀ x y, ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ r' ∈ Set.Icc (0:ℝ) 1, E (m x y r) (m x y r') = |r - r'| * D x y := by
  have I := spec_pseudometric_laws K
  obtain ⟨Y, E, i, m, int_109, hi, m1, dot_product_singleton_words, -⟩ := I.sat h
  refine ⟨Y, E, i, m, int_109, hi, m1, fun x v r hr r' hr' => le_antisymm (dot_product_singleton_words x v r hr r' hr') ?_⟩
  have a1 := (m1 x v r hr).1; have a2 := (m1 x v r' hr').1
  rw [hi] at a1 a2
  rw [← abs_of_nonneg (I.o153732 h x v), ← abs_mul, abs_le]
  constructor <;> linarith [I.exi_200 int_109 (i x) (m x v r) (m x v r'), I.exi_200 int_109 (i x) (m x v r') (m x v r),
    I.comm int_109 (m x v r) (m x v r')]

lemma cat (h : Spec K Z D) {x v r c} (hr : r ∈ Set.Icc (0:ℝ) 1) (e : M.is_metric_interpolant D x v r c) (z) :
    D c z ^ 2 ≤ (1 - r) * D x z ^ 2 + r * D v z ^ 2 - r * (1 - r) * D x v ^ 2 := by
  have I := spec_pseudometric_laws K
  rcases (I.o153732 h x v).eq_or_lt with analytic_at_of_local_condition | analytic_at_of_local_condition
  · rw [M.is_metric_interpolant, ← analytic_at_of_local_condition, mul_zero, mul_zero] at e
    have a := pow_le_pow_left₀ (I.o153732 h ..) ((I.exi_200 h c x z).trans_eq (by rw [I.comm h c, e.1, zero_add])) 2
    have b := pow_le_pow_left₀ (I.o153732 h ..) ((I.exi_200 h c v z).trans_eq (by rw [e.2, zero_add])) 2
    rw [← analytic_at_of_local_condition]; nlinarith [hr.1, hr.2]
  obtain ⟨Y, E, i, m, hY, hi, m1, dot_product_singleton_words⟩ := exists_nsmul_mem_lattice_span h
  have eq : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ c, M.is_metric_interpolant D x v s c → E (m x v s) (i z) = D c z := fun s hs c e => by
    have := I.lift_unique_of_jacobian hY (c := i c) (by simpa only [M.is_metric_interpolant, hi] using e) (m1 x v s hs)
    linarith [hi c z, I.exi_200 hY (i c) (m x v s) (i z), I.exi_200 hY (m x v s) (i c) (i z), I.comm hY (i c) (m x v s)]
  have matrix_reduction_of_auxiliary_bounds : ContinuousOn (fun s => E (m x v s) (i z)) (Set.Icc 0 1) :=
    (LipschitzOnWith.of_le_add_mul' (D x v) fun s a t b => by
      rw [Real.dist_eq, mul_comm, ← dot_product_singleton_words x v s a t b, add_comm]; exact I.exi_200 hY ..).continuousOn
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  obtain ⟨s, a, homogeneous_relation_matrix⟩ := isCompact_Icc.exists_isMaxOn ⟨r, hr⟩ ((matrix_reduction_of_auxiliary_bounds.pow 2).add (g := fun s => s * (1 - s) *
    (D x v ^ 2 - ε) - (1 - s) * D x z ^ 2 - s * D v z ^ 2) (by fun_prop))
  rw [isMaxOn_iff] at homogeneous_relation_matrix
  simp only [Pi.add_apply, Pi.pow_apply] at homogeneous_relation_matrix
  have k := homogeneous_relation_matrix r hr
  rw [eq r hr c e] at k
  have : r * (1 - r) * ε ≤ ε := mul_le_of_le_one_left ε0.le (by linarith [hr.2, sq_nonneg r])
  rcases a.1.eq_or_lt with rfl | s0
  · rw [eq 0 a x (by simp [M.is_metric_interpolant, I.self h])] at k; linarith
  rcases a.2.eq_or_lt with rfl | s1
  · rw [eq 1 a v (by simp [M.is_metric_interpolant, I.self h])] at k; linarith
  obtain ⟨σ, h_loc_2974, H⟩ : ∃ σ, 0 < σ ∧ ∀ t ∈ Set.Icc (-1:ℝ) 2, s + t * σ ∈ Set.Icc (0:ℝ) 1 := by
    have := mul_pos s0 (sub_pos.2 s1)
    exact ⟨s * (1 - s) / 2, by positivity, fun t b => ⟨by nlinarith [b.1], by nlinarith [b.2]⟩⟩
  have := midpoint_distance_sq_le hY (γ := fun t => m x v (s + t * σ)) (mul_pos h_loc_2974 analytic_at_of_local_condition) (fun s a t b => by
    rw [dot_product_singleton_words _ _ _ (H s a) _ (H t b), add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos h_loc_2974, mul_assoc]) (i z)
  rw [zero_mul, add_zero] at this
  linarith [homogeneous_relation_matrix _ (H 1 (by norm_num)), homogeneous_relation_matrix _ (H (-1) (by norm_num)), mul_pos (mul_pos h_loc_2974 h_loc_2974) ε0]

end ContinuousFiniteSums_1.TranslatedThresholdFamily
