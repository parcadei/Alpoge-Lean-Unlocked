module

public import P.IndependentTriple_M95056
public import P.PairedIntegralsEqDiagonal_M09279
import P.HomCongruenceOfTraceNondegenerate_M91265
import P.ExistsSolutionOfFinitelySatisfiable_M11587

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V : Type} {satisfies_polynomial_system_1 Wo h_arg_2154 h_arg_2459 : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (satisfies_polynomial_system_1 v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (h_arg_2154 v)] [∀ v, Fintype (h_arg_2459 v)]

theorem rational_family_order_bound.order_bound_add {S : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ} {T : (∀ v, h_arg_2154 v × h_arg_2459 v) → ℚ} {ord : V → ℕ} {h h' : ℝ}
    (hS : rational_family_order_bound S ord h) (hT : rational_family_order_bound T ord h') : rational_family_order_bound (order_bound_add S T) ord (h + h') :=
  FiniteSumIntegrals.rational_family_order_bound_add hS hT

theorem rational_family_order_bound.tensor_power_height_bound {T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : rational_family_order_bound T ord h) (n : ℕ) :
    rational_family_order_bound (tensor_power_height_bound n T) ord (n * h) :=
  FiniteSumIntegrals.tensor_power_order_bound hT n

theorem fiber_sum_exponential_bound {T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ} {ord : V → ℕ} (h_loc_11950 : Function.Injective ord) (t : V)
    (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (satisfies_polynomial_system_1 t)] (hW : ∀ v ≠ t, Subsingleton (Wo v)) {h : ℝ}
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) : rational_family_order_bound T ord h :=
  FiniteSumIntegrals.fiber_sum_exponential_bound h_loc_11950 t ht hW hh

variable {T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ} {m R ν : ℕ}
  {u : (V → Fin m) → (Fin ν → (∀ v, satisfies_polynomial_system_1 v) × Fin R) → Fin ν → ∀ v, Wo v}
  {θ : (V → Fin m) → (Fin ν → (∀ v, satisfies_polynomial_system_1 v) × Fin R) → ℚ}

theorem integral_differential_family (hT : Integral T) (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) :
    Integral (((independent_triple_family T m R).exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ) := fun x => by
  rw [FiniteSumIntegrals.differential_family_estimate_eq_transform]
  simpa using FiniteSumIntegrals.exists_det_fourth_power_index (N := 1) (e := fun _ => 0) (fun q a v i => ((a i).1 v, u q a i v)) hθ
    (fun _ w => by simpa using hT.exists_uniform_valuation_bound_of_is_algebraic ν w) x

theorem abs_eval_le_exp_height {ord : V → ℕ} {h : ℝ} (hT : rational_family_order_bound T ord h) (hR : 0 < R)
    (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) (x) : |((((independent_triple_family T m R).exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ x : ℚ) : ℝ)| ≤
      Real.exp (ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [FiniteSumIntegrals.differential_family_eq_det]
  refine (FiniteSumIntegrals.rational_family_order_estimate (hT.tensor_power_height_bound ν) (by positivity) _ hθ (fun _ => FiniteSumIntegrals.sum_reindex_lattice_pairs) _).trans ?_
  have nodes : ((R : ℝ) ^ ν) ^ m ^ Fintype.card V ≤ (R ^ ν) ^ (m + 1) ^ Fintype.card V :=
    pow_le_pow_right₀ (one_le_pow₀ hR') (Nat.pow_le_pow_left m.le_succ _)
  refine (mul_le_mul_of_nonneg_left nodes (by positivity)).trans_eq ?_
  rw [← mul_pow, Real.exp_nat_mul, ← mul_pow, ← pow_mul, ← Real.exp_log (zero_lt_one.trans_le hR'), ← Real.exp_add,
    ← Real.exp_nat_mul, Real.log_exp]
  push_cast
  rfl

set_option linter.unusedVariables false in
theorem integral_flat_evaluation_bound (F : Flat) (y : V → double_block_equiv) (hT : Integral T) (h0 : T ≠ 0) {Y : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ}
    (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (is_term_eval_section Y y) ≤ F.val (is_term_eval_section T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν : ℕ) u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) →
      ∃ a : (∀ s : IndependentTriple V m, Fin ν → satisfies_polynomial_system_1 s.1.2 × Wo s.1.2) → ℚ, Integral a ∧ (∀ x, |(a x : ℝ)| ≤ Real.exp (H * ν)) ∧
        (∀ x, ∃ n : ℤ, ((independent_triple_family T m R).exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ x - a x =
          N ^ ⌊(1 - κ) * (ν * (m + 1) ^ Fintype.card V)⌋₊ * n) ∧
        (a ≠ 0 → F.val (is_term_eval_section a fun s => indexed_block_value y s.1) ≤
          ν * (m + 1) ^ Fintype.card V * (F.val (is_term_eval_section T y) + Flat.half_support_integral y * Real.log 4 - κ * η) +
            (Flat.half_support_integral fun s : IndependentTriple V m => indexed_block_value y s.1) * ((m + 1) ^ Fintype.card V * Real.log (ν + 1))) := by
  set E := T - Y with hE
  have h_ne_zero_976 : T = Y + E := (add_sub_cancel Y T).symm
  have h_loc_287 : Integral E := fun x => let ⟨n, hn⟩ := hN x; ⟨N * n, by simpa [hE] using hn⟩
  let M : ℝ := ∑ x, (|(Y x : ℝ)| + |(E x : ℝ)|)
  have hM (x) : |(Y x : ℝ)| + |(E x : ℝ)| ≤ M :=
    single_le_sum (f := fun x => |(Y x : ℝ)| + |(E x : ℝ)|) (fun _ _ => by positivity) (mem_univ x)
  let C : ℝ := Fintype.card ((∀ v, satisfies_polynomial_system_1 v) × Fin R)
  let D : ℝ := C ^ m ^ Fintype.card V * (2 * M) ^ (m + 1) ^ Fintype.card V
  refine ⟨Real.log (D + 1), fun ν u θ hθ => ⟨FiniteSumIntegrals.exists_solution_of_finitely_satisfiable Y E (fun q a v i => ((a i).1 v, u q a i v)) θ
    (κ * (ν * (m + 1) ^ Fintype.card V)), FiniteSumIntegrals.integral_transform_of_integral _ hθ hY h_loc_287 _, fun x => ?_, fun x => ?_, fun ha => ?_⟩⟩
  · refine (FiniteSumIntegrals.abs_integral_transform_le _ hθ hM (by positivity) _ x).trans ?_
    rw [mul_comm _ (ν : ℝ), Real.exp_nat_mul, Real.exp_log (by positivity), Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, ← pow_mul, mul_comm ν, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) ν
  · rw [FiniteSumIntegrals.differential_family_estimate_eq_transform, show exists_uniform_valuation_bound_of_is_algebraic ν T = exists_uniform_valuation_bound_of_is_algebraic ν (Y + E) from congrArg _ h_ne_zero_976]
    refine FiniteSumIntegrals.exists_integer_det_multiple _ hθ hY hN ?_ x
    have := Nat.floor_le (a := (1 - κ) * (ν * (m + 1) ^ Fintype.card V))
      (mul_nonneg (sub_nonneg.2 hκ.2) (by positivity))
    linarith
  · have hg : 0 ≤ F.g y * Real.log 2 := mul_nonneg (F.g_nonneg_1 y) (Real.log_nonneg one_le_two)
    refine (FiniteSumIntegrals.flat_bound_of_nonzero_component _ F y (β := F.val (is_term_eval_section T y) + F.g y * Real.log 2) hη (fun h => by linarith [hF h])
      (FiniteSumIntegrals.valuation_sub_le_add_log_two F.toMonotoneTensorFunctional y fun h => by linarith [hF h]) ha).trans_eq ?_
    rw [FiniteSumIntegrals.flat_eq_half_support_integral, FiniteSumIntegrals.flat_eq_half_support_integral, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring

end Ari_102.FiniteConfigurations
