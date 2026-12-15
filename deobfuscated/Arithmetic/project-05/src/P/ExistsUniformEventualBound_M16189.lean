import P.UniformCardinalityBoundForPrimeResidue_M51623
import P.HeightBoundOfDegreewiseEstimate_M26213
import P.AbcAuxiliaryCondition_M79514
import P.ArithmeticEstimateCondition_M72671
import P.RealLogEstimateCondition_M97658

namespace w_arith.ArithmeticGrowth
open AbcStatement_1

theorem prime_submodule_le_sup {h h' x y : ℕ} (hh : h ≤ h') (hx : x ≤ y) : tower_1 h x ≤ tower_1 h' y := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hh
  induction i with
  | zero => exact E.finite_set_log_bound.tower_monotone h hx
  | succ i ih => exact (ih (Nat.le_add_right _ _)).trans Nat.lt_two_pow_self.le

theorem primrec_tower_1 (h : ℕ) : Primrec (tower_1 h) := by
  induction h with
  | zero => exact .id
  | succ h ih => exact (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (.const 2) ih

theorem etale_solution_mono_1 {d : ℕ} {ε A A' : ℝ} (h : EtaleSolution d ε A) (hA : A ≤ A') : EtaleSolution d ε A' := fun F _ _ hF x h0 h1 =>
  (h F hF x h0 h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hA (zero_le_one.trans (translated_modular_norm.one_le_number_field_log_bound_1 F))))

theorem tower_natural_inequality {h x : ℕ} (n : ℕ) (hh : 3 ≤ h) (hx : 12 * n + 90 ≤ x) : NaturalInequalityAt_1 (1 / (n + 1)) (tower_1 h x : ℕ) :=
  fun a b c ha hb hab e => (abc_inequality n a b c ha hb hab e).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (prime_submodule_le_sup hh hx)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem etale_solution_tower_bound {h c : ℕ} (d t : ℕ) (hh : 2 ≤ h) (hc : 2500 ≤ c) : EtaleSolution d (1 / (t + 1)) (tower_1 h (c * 2 ^ d * (t + 2)) : ℕ) :=
  etale_solution_mono_1 (rational_abc_bound_holds d t) (Nat.cast_le.2 (prime_submodule_le_sup hh (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))))

theorem abc_log_estimate_1 : real_log_estimate_condition := fun n => tower_natural_inequality n le_rfl (by omega)
theorem abc_core_bound : arithmetic_estimate_condition := fun n => tower_natural_inequality n le_rfl (by omega)
theorem real_log_estimate_6 : abc_auxiliary_condition := fun n => tower_natural_inequality n (by norm_num) (by omega)
theorem abc_uniform_condition : sum_product_condition_1 := fun n => tower_natural_inequality n (by norm_num) (by omega)
theorem abc_computable_bound : computable_natural_inequality_threshold :=
  ⟨fun n => tower_1 3 (12 * n + 90), ((primrec_tower_1 3).comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (.const 12) .id) (.const 90))).to_comp, abc_inequality⟩
theorem abc_log_estimate : log_growth_condition_1 := fun a b c ha hb hab e hc hl => by
  have h := Real.log_natCast_nonneg c
  exact (rational_abc_condition_holds a b c ha hb hab e hc (by linarith)).trans
    (div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith))

theorem abc_auxiliary_bound : uniform_arithmetic_condition_1 := fun d t => etale_solution_tower_bound d t le_rfl (by norm_num)
theorem etale_solution_tower : etale_bound_condition := fun d t => etale_solution_tower_bound d t (by norm_num) (by norm_num)
theorem abc_arithmetic_condition : additive_growth_condition := fun d t => by
  rw [pow_add, mul_comm (2 ^ d)]
  exact etale_solution_tower_bound d t (by norm_num) (by norm_num)
theorem abc_computability_holds : rational_abc_inequality_4 := by
  have pow : Primrec fun d : ℕ => 2 ^ d := primrec_tower_1 1
  have top (c : ℕ) : Primrec₂ fun d t : ℕ => tower_1 2 (c * 2 ^ d * (t + 2)) :=
    (primrec_tower_1 2).comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const c) (pow.comp .fst))
      (Primrec.nat_add.comp .snd (.const 2)))
  exact ⟨_, (top 2500).to_comp, rational_abc_bound_holds⟩
theorem abc_effective_condition : exists_computable_etale_solution_bound :=
  let ⟨A, hA, h⟩ := abc_computability_holds
  ⟨_, fun d => A d 0, hA.comp .id (.const 0), fun d => h d 0⟩
theorem exists_uniform_eventual_bound : Uniform_1 := fun ε hε d => by
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  exact ⟨_, fun F _ _ hF x h0 h1 => (rational_abc_bound_holds d t F hF x h0 h1).trans
    (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (logarithmic_radical_nonneg x)) le_rfl)⟩

end w_arith.ArithmeticGrowth
