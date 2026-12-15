module

public import P.ExistsExponentialFiniteApproximation_M84683
import P.ModularMatrixCountBound_M84849
import P.FourPointInequality_M62579
import P.TensorComparisonPermutation_M30538

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace transcendental_curve_parameter_spec
open PolynomialEliminationData

private theorem exp_neg_le_one_sub_quarter {m : ℕ} (hm : 0 < m) : Real.exp (-(2 * m)) ≤ 1 / 2 ^ (m + 1) := by
  rw [Real.exp_neg, ← one_div, one_div_le_one_div (by positivity) (by positivity),
    show (2 * m : ℝ) = ((2 * m : ℕ) : ℝ) * 1 by push_cast; ring, Real.exp_nat_mul]
  calc (2 : ℝ) ^ (m + 1) ≤ 2 ^ (2 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _

section
variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P]
  {en : P → Bool → V}

open FiniteFamilies_5 in
private theorem finite_assignment_dyadic_approximation
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    (π : Equiv.Perm V) {β l C C' n J : ℕ} (hC' : 0 < C') (hn : 0 < n) (blo_104 : J ≤ 2 ^ n)
    (h : finite_assignment_approximation (1 / 2 ^ (C' * n)) (1 / 2 ^ (C' * n + C * n + 1)) J
      (exists_uniform_valuation_bound_of_is_algebraic n (map_of_equiv_add_smul π (Fin (2 ^ β)))) (exists_uniform_valuation_bound_of_is_algebraic n (family_weight en (Fin (2 ^ l))))) :
    BoundedIntegralPolynomialData (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
      (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
      (marked_label_condition_1 en fun _ => (l + 1) * n) ((C + C' + (l * Fintype.card P + 3)) * n)
      ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n) ((l * Fintype.card P + 3) * n) := by
  obtain ⟨A, hh, Z, hA⟩ := h
  haveI : Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  let e : Fin (2 ^ (β * n)) ≃ (Fin n → Fin (2 ^ β)) := Fintype.equivOfCardEq (by simp [pow_mul])
  let r : ∀ _ : V, Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) → Fin n → Fin (2 ^ β) × Fin (2 ^ β) :=
    fun _ w i => (e w.1 i, e w.2 i)
  choose t ht ht' using fun j => exists_marked_label_transform (en := en) (A j) r
  have key : ∀ x, exists_uniform_valuation_bound_of_is_algebraic n (map_of_equiv_add_smul π (Fin (2 ^ β))) (fun v => r v (x v)) = map_of_equiv_add_smul π _ x :=
    fun x => label_transform_equiv π e x
  have noe_100 : ∀ x j, |t j x| ≤ 2 ^ (l * n * Fintype.card P) := fun x j => by
    simpa [Fintype.card_fun, ← pow_mul] using (ht j).abs_coeff_le_norm_sum x
  have hlo_168 : ∀ j, marked_label_condition_1 en (fun _ => l * n) (t j) := fun j =>
    marked_label_const_iff.2 ((ht j).marked_label_condition_of_card_eq (by simp only [Fintype.card_fin, Fintype.card_fun]; ring))
  rw [show (C + C' + (l * Fintype.card P + 3)) * n
    = (C + (l * Fintype.card P + 3)) * n + C' * n by ring]
  refine BoundedIntegralPolynomialData.bounded_integral_data_estimate (Num_100 := marked_label_condition_1 en fun _ => l * n) (fun t s ht => ?_)
    (prime_power_window_sum_bound (b := l * n * Fintype.card P + n)
      (marked_label_const_iff.2 marked_label_of_nonempty) (by positivity) t
      hlo_168
      hh (fun x => Z fun v => r v (x v)) (fun x => ⟨?_, ?_⟩) (by nlinarith) (by nlinarith) blo_104
      fun x => ?_)
  · simpa [add_one_mul] using FiniteFamilies_5.label_bound_of_connected hc le_rfl t s ht
  · split_ifs <;> simp [one_le_pow₀]
  · calc ∑ j, |t j x| ≤ ∑ _j : Fin J, (2 : ℤ) ^ (l * n * Fintype.card P) :=
          sum_le_sum fun j _ => noe_100 x j
      _ ≤ 2 ^ n * 2 ^ (l * n * Fintype.card P) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast blo_104) (by positivity)
      _ = _ := by ring
  · have hx := hA fun v => r v (x v)
    rw [key] at hx
    simp only [ht', map_of_equiv_add_smul] at hx
    split_ifs at hx ⊢ <;> simpa using hx

open FiniteFamilies_5 in
private theorem eventual_connected_assignment_bound
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    (π : Equiv.Perm V) {β l : ℕ}
    (h : tensor_growth_comparison reference_growth_scale (map_of_equiv_add_smul π (Fin (2 ^ β))) (family_weight en (Fin (2 ^ l)))) :
    ∃ n₀ : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n →
      BoundedIntegralPolynomialData (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
        (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
        (marked_label_condition_1 en fun _ => (l + 1) * n)
        ((C + C' + (l * Fintype.card P + 3)) * n) ((C + (l * Fintype.card P + 3)) * n)
        (C' * n) (C * n) ((l * Fintype.card P + 3) * n) := by
  obtain ⟨f, ⟨c, hf⟩, H⟩ := h (Real.log 2) (Real.log_pos one_lt_two)
  refine ⟨8 * ⌈c⌉₊ + 1, fun C C' n hC hC' hn => ?_⟩
  have form_nonneg_of_mem : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hK : (1 : ℝ) ≤ 2 * ((C : ℝ) + C') := by
    have : (1 : ℝ) ≤ C := by exact_mod_cast hC
    have : (0 : ℝ) ≤ C' := by positivity
    linarith
  have pairing_neg_left : f (2 * ((C : ℝ) + C')) ≤ n := by
    have h1 := Nat.le_ceil c
    have h2 : (((8 * ⌈c⌉₊ + 1) * (C + C') ^ 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : (0 : ℝ) ≤ ((C : ℝ) + C') ^ 3 := by positivity
    push_cast at h2
    nlinarith [hf _ hK, mul_le_mul_of_nonneg_right h1 h3]
  obtain ⟨J, blo_104, A, hh, Z, hA⟩ := H _ hK n pairing_neg_left (1 / 2 ^ (C' * n))
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos] at blo_104
  refine finite_assignment_dyadic_approximation hc π hC' form_nonneg_of_mem (by exact_mod_cast blo_104) ⟨A, hh, Z, fun x => (hA x).trans ?_⟩
  calc _ = Real.exp (-(2 * (((C + C') * n : ℕ) : ℝ))) := by congr 1; push_cast; ring
    _ ≤ _ := exp_neg_le_one_sub_quarter (by positivity)
    _ = _ := by rw [show (C + C') * n + 1 = C' * n + C * n + 1 by ring]

end

theorem residue_submodule_condition_of_not_growth_scale (h : ¬ growth_scale_condition reference_growth_scale) : residue_submodule_condition := by
  refine ⟨5, fun ν k₀ => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * ν + k₀ + 1 := ⟨_, rfl⟩
  obtain ⟨g, hlo_136, hg⟩ := FiniteFamilies_5.exists_generators_with_cut_bound a
  have hD : 0 < 4 ^ a := by positivity
  haveI : Nonempty (Fin (4 ^ a)) := ⟨⟨0, hD⟩⟩
  let en : (Fin (a * a) → joint_observable_filtration) × Fin (4 ^ a) → Bool → Fin (a * a) → joint_observable_filtration :=
    fun p c => cond c (p.1 + g p.2) p.1
  choose n₀ hn₀ using fun π => eventual_connected_assignment_bound (en := en)
    (fun S hS => FiniteFamilies_5.cut_bound_of_generators hD hg S fun u p => hS (u, p)) π
    (FiniteFamilies_5.expansion_permutation_bound h en (fun S _ => hg S) π)
  refine ⟨a * a, by nlinarith, 4 ^ a, g, 4 ^ a, 5, hD, ?_, le_rfl, hlo_136, le_rfl, univ.sup n₀,
    4 * Fintype.card ((Fin (a * a) → joint_observable_filtration) × Fin (4 ^ a)) + 3, fun C C' n hC hC' hn π =>
      hn₀ π C C' n hC hC' ((Nat.mul_le_mul_right _ (le_sup (mem_univ π))).trans hn)⟩
  rw [← pow_mul, show 4 = 2 ^ 2 from rfl, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end transcendental_curve_parameter_spec

end Ari_102
