module

public import P.ExistsRescaledParameterBounds_M33708
import P.UniformBoundOnCompactFlats_M65373
import P.SubLeSubOfStep_M14080
import P.BasedComparisonLabel_M92760
import P.ColoredExtensionWeightNeZero_M63947
import P.EffectiveBoundOfPrimePowerWindow_M61303

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.ContinuousFiniteFamilies
variable {V X I G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
  [Nonempty I] [Group G] [MulAction G I] [MulAction.IsPretransitive G I]
variable (F : Flat) {T : (V → X) → ℚ} {u : V} {c : X → I} {y : V → double_block_equiv} {a p b : double_block_equiv}

theorem prepend_difference_bound (hG : TranslatedFrame G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p)
    (hp : p ∈ segment ℝ (y u) b) (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) {R : ℕ}
    (hR : Fintype.card I < 2 ^ R) :
    (F.g (prepend_point p y) - F.g (prepend_point a y)) * Real.log (Fintype.card I) -
        (F.g (prepend_point p y) * Real.log 2 + 2 * F.g (prepend_point p y) * Real.log R) ≤
      F.val (is_term_eval_section (colored_extension_weight T u c) (prepend_point b y)) -
        F.val (is_term_eval_section (colored_extension_weight T u c) (prepend_point p y)) := by
  obtain ⟨m, w, A, h_loc_6888, h_ne_zero_553, hA, hinj⟩ := exists_large_separating_subsets G I
  have hm : 0 < m := by have := Fintype.card_pos (α := I); omega
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h_le_1258 := (convex_on_prepend_eval F (semilinear_degree_transfer w T u c) (prepend_point p y)).2 (Set.mem_univ a)
    (Set.mem_univ b) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [← mid, smul_eq_mul] at h_le_1258
  have hmid := colored_extension_section_bound F.toMonotoneTensorFunctional w u c y p A hinj fun j =>
    colored_extension_weight_ne_zero_1 F.toMonotoneTensorFunctional u c hG h0 (hA j) hR (prepend_point p y)
  have h1 := extension_log_bound_right F.toMonotoneTensorFunctional w T u c y a p
  have h2 := extension_log_bound_left F.toMonotoneTensorFunctional w T u c y b p hG
  have h3 := effective_bound_of_prime_power_window T u c F ha
  have h4 := rescaled_parameter_symmetry T u c F.toMonotoneTensorFunctional y b p
  have h5 := effective_bound_of_prime_power_window T u c F hp
  rw [Fintype.card_fin] at h1 h2 hmid
  have l1 : Real.log m ≤ Real.log (Fintype.card I) :=
    Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h_ne_zero_553)
  have exists_square_decomposition_of_quartic : Real.log (Fintype.card I) ≤ Real.log 2 + Real.log m := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast h_loc_6888)
  nlinarith [mul_le_mul_of_nonneg_left l1 (F.g_nonneg_1 (prepend_point a y)),
    mul_le_mul_of_nonneg_left exists_square_decomposition_of_quartic (F.g_nonneg_1 (prepend_point p y))]

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [MulAction.IsPretransitive G I] in
theorem TranslatedFrame.exists_uniform_valuation_bound_of_is_algebraic (hG : TranslatedFrame G T u c) (k : ℕ) :
    TranslatedFrame (Fin k → G) (exists_uniform_valuation_bound_of_is_algebraic k T) u fun (x : Fin k → X) n => c (x n) := by
  intro g
  choose r hr hc using fun n => hG (g n)
  exact ⟨fun v x n => r n v (x n), fun x => Fintype.prod_congr _ _ fun n => hr n _,
    fun x => funext fun n => hc n (x n)⟩

omit [Nonempty I] in
theorem eval_colored_extension (T : (V → X) → ℚ) (u : V) (c : X → I) (y' : Option V → double_block_equiv) (k : ℕ) :
    F.val (is_term_eval_section (colored_extension_weight (exists_uniform_valuation_bound_of_is_algebraic k T) u fun (x : Fin k → X) n => c (x n)) y') =
      k * F.val (is_term_eval_section (colored_extension_weight T u c) y') := by
  rw [← F.pow]
  refine (F.congr (rational_weight_compatibility.finite_blowup_sequence_of_relation (fun _ => Equiv.arrowProdEquivProdArrow _ _ _)
    fun x => ?_) y').symm
  simp [exists_uniform_valuation_bound_of_is_algebraic, colored_extension_weight, Finset.prod_ite_zero, funext_iff]

theorem con_101 (hG : TranslatedFrame G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p)
    (hp : p ∈ segment ℝ (y u) b) (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) :
    (F.g (prepend_point p y) - F.g (prepend_point a y)) * Real.log (Fintype.card I) ≤
      F.val (is_term_eval_section (colored_extension_weight T u c) (prepend_point b y)) -
        F.val (is_term_eval_section (colored_extension_weight T u c) (prepend_point p y)) := by
  have gp := F.g_nonneg_1 (prepend_point p y)
  suffices h : (F.g (prepend_point p y) - F.g (prepend_point a y)) * Real.log (Fintype.card I) -
      (F.val (is_term_eval_section (colored_extension_weight T u c) (prepend_point b y)) -
        F.val (is_term_eval_section (colored_extension_weight T u c) (prepend_point p y))) ≤ 0 by linarith
  refine nonpos_of_mul_le_log (C := F.g (prepend_point p y) * (Real.log 2 + 2 * Real.log (Fintype.card I)))
    (D := 2 * F.g (prepend_point p y)) fun k hk => ?_
  have : MulAction.IsPretransitive (Fin k → G) (Fin k → I) :=
    ⟨fun x z => ⟨fun n => (MulAction.exists_smul_eq G (x n) (z n)).choose,
      funext fun n => (MulAction.exists_smul_eq G (x n) (z n)).choose_spec⟩⟩
  have hR : Fintype.card (Fin k → I) < 2 ^ (Fintype.card I * k) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  have := prepend_difference_bound F (hG.exists_uniform_valuation_bound_of_is_algebraic k) (siegel_pow_ne_zero h0 k) ha hp mid hR
  rw [eval_colored_extension, eval_colored_extension, Fintype.card_fun, Fintype.card_fin] at this
  push_cast at this
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at this
  nlinarith

end Ari_102.FiniteConfigurations.ContinuousFiniteFamilies
