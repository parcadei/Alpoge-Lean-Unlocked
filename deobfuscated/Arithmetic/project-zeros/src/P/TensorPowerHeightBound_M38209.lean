module

public import P.IndependentTriple_M95056
public import P.PairedIntegralsEqDiagonal_M09279
import P.HomCongruenceOfTraceNondegenerate_M91265
import P.ExistsSolutionOfFinitelySatisfiable_M11587
import P.FamilyValueEqImageLift_M67288

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V : Type} {satisfies_polynomial_system_1 Wo h_arg_2154 h_arg_2459 : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (satisfies_polynomial_system_1 v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (h_arg_2154 v)] [∀ v, Fintype (h_arg_2459 v)]

theorem rational_family_order_bound.order_bound_add {S : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ} {T : (∀ v, h_arg_2154 v × h_arg_2459 v) → ℚ} {ord : V → ℕ}
    {h h' : ℝ} (hS : rational_family_order_bound S ord h) (hT : rational_family_order_bound T ord h') : rational_family_order_bound (order_bound_add S T) ord (h + h') :=
  FiniteSumIntegrals.rational_family_order_bound_add hS hT

theorem rational_family_order_bound.tensor_power_height_bound {T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : rational_family_order_bound T ord h)
    (n : ℕ) : rational_family_order_bound (tensor_power_height_bound n T) ord (n * h) :=
  FiniteSumIntegrals.tensor_power_order_bound hT n

theorem fiber_sum_exponential_bound {T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ} {ord : V → ℕ} (h_loc_11950 : Function.Injective ord)
    (t : V) (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (satisfies_polynomial_system_1 t)] (hW : ∀ v ≠ t, Subsingleton (Wo v))
    {h : ℝ} (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) :
    rational_family_order_bound T ord h :=
  FiniteSumIntegrals.fiber_sum_exponential_bound h_loc_11950 t ht hW hh

variable {T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ} {m R ν : ℕ}
  {u : (V → Fin m) → (Fin ν → (∀ v, satisfies_polynomial_system_1 v) × Fin R) → Fin ν → ∀ v, Wo v}
  {θ : (V → Fin m) → (Fin ν → (∀ v, satisfies_polynomial_system_1 v) × Fin R) → ℚ}

theorem integral_differential_family (hT : Integral T) (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) :
    Integral (((independent_triple_family T m R).exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ) := fun x => by
  rw [FiniteSumIntegrals.differential_family_estimate_eq_transform]
  simpa using FiniteSumIntegrals.exists_det_fourth_power_index _ hθ (G := fun _ => exists_uniform_valuation_bound_of_is_algebraic ν T) (N := 1) (e := fun _ => 0)
    (fun _ w => (hT.exists_uniform_valuation_bound_of_is_algebraic ν w).imp fun n h => by simp [h]) x

theorem abs_eval_le_exp_height {ord : V → ℕ} {h : ℝ} (hT : rational_family_order_bound T ord h) (hR : 0 < R)
    (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) (x) :
    |((((independent_triple_family T m R).exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ x : ℚ) : ℝ)| ≤
      Real.exp (ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  rw [FiniteSumIntegrals.differential_family_eq_det]
  refine (le_of_eq (by congr!)).trans ((FiniteSumIntegrals.rational_family_order_estimate (c := (R : ℝ) ^ ν)
    (FiniteSumIntegrals.tensor_power_order_bound hT ν) (by positivity)
    (fun q a v => (fun i => (a i).1 v, fun i => u q a i v)) hθ (fun _ => FiniteSumIntegrals.sum_reindex_lattice_pairs)
    fun s => (fun i => (x s i).1, fun i => (x s i).2)).trans ?_)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ (by exact_mod_cast hR))
    (Nat.pow_le_pow_left m.le_succ _)) (by positivity)).trans_eq ?_
  rw [← mul_pow, ← Real.exp_log (pow_pos (Nat.cast_pos.2 hR) ν), ← Real.exp_add,
    ← Real.exp_nat_mul, Real.log_pow]
  push_cast
  ring_nf

set_option linter.unusedVariables false in
theorem integral_flat_evaluation_bound (F : Flat) (y : V → double_block_equiv) (hT : Integral T) (h0 : T ≠ 0)
    {Y : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ} (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n)
    {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (is_term_eval_section Y y) ≤ F.val (is_term_eval_section T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν : ℕ) u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) →
      ∃ a : (∀ s : IndependentTriple V m, Fin ν → satisfies_polynomial_system_1 s.1.2 × Wo s.1.2) → ℚ, Integral a ∧
        (∀ x, |(a x : ℝ)| ≤ Real.exp (H * ν)) ∧
        (∀ x, ∃ n : ℤ, ((independent_triple_family T m R).exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ x - a x =
          N ^ ⌊(1 - κ) * (ν * (m + 1) ^ Fintype.card V)⌋₊ * n) ∧
        (a ≠ 0 → F.val (is_term_eval_section a fun s => indexed_block_value y s.1) ≤
          ν * (m + 1) ^ Fintype.card V * (F.val (is_term_eval_section T y) + Flat.half_support_integral y * Real.log 4 - κ * η) +
            (Flat.half_support_integral fun s : IndependentTriple V m => indexed_block_value y s.1) *
              ((m + 1) ^ Fintype.card V * Real.log (ν + 1))) := by
  classical
  have hE : Integral (T - Y) := fun x => (hN x).imp' (N * ·) fun n h => by simp [h]
  have hg0 := mul_nonneg (F.g_nonneg_1 y) (Real.log_nonneg one_le_two)
  set f := fun x => |(Y x : ℝ)| + |((T - Y) x : ℝ)|
  set D : ℝ := (Fintype.card ((∀ v, satisfies_polynomial_system_1 v) × Fin R) : ℝ) ^ m ^ Fintype.card V *
    (2 * ∑ x, f x) ^ (m + 1) ^ Fintype.card V
  refine ⟨Real.log (D + 1), fun ν u θ hθ => ⟨FiniteSumIntegrals.exists_solution_of_finitely_satisfiable Y (T - Y)
    (fun q a v i => ((a i).1 v, u q a i v)) θ (κ * (ν * (m + 1) ^ Fintype.card V)),
    FiniteSumIntegrals.integral_transform_of_integral _ hθ hY hE _, fun x => ?_, fun x => ?_, fun ha => ?_⟩⟩
  · refine (FiniteSumIntegrals.abs_integral_transform_le _ hθ (fun x => single_le_sum (f := f)
      (fun _ _ => by positivity) (mem_univ x)) (sum_nonneg fun _ _ => by positivity) _ x).trans ?_
    rw [← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < D + 1), Real.rpow_natCast]
    calc _ = D ^ ν := by simp only [Fintype.card_fun, Fintype.card_fin, D]; push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) ν
  · refine (FiniteSumIntegrals.exists_integer_det_multiple _ hθ hY (E := T - Y) hN ?_ x).imp fun n hn => by
      rw [FiniteSumIntegrals.differential_family_estimate_eq_transform, ← hn, add_sub_cancel]
    linarith [Nat.floor_le (mul_nonneg (sub_nonneg.2 hκ.2)
      (by positivity : (0 : ℝ) ≤ ν * (m + 1) ^ Fintype.card V))]
  · refine (FiniteSumIntegrals.flat_bound_of_nonzero_component _ F y hη (fun h => (hF h).trans (by linarith))
      (FiniteSumIntegrals.valuation_sub_le_add_log_two _ y fun h => (hF h).trans (by linarith)) ha).trans_eq ?_
    simp only [FiniteCounting_1.family_value_eq_image_lift, ← half_support_integral_eq_range, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring

end Ari_102.FiniteConfigurations
