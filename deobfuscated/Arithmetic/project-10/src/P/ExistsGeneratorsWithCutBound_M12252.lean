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

theorem exists_generators_with_cut_bound (a : ℕ) : ∃ g : Fin (4 ^ a) → Fin (a * a) → joint_observable_filtration, Submodule.span joint_observable_filtration (Set.range g) = ⊤ ∧
    ∀ (S : (Fin (a * a) → joint_observable_filtration) → Prop) [DecidablePred S],
      4 ^ a * min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p : (Fin (a * a) → joint_observable_filtration) × Fin (4 ^ a) | ¬ (S p.1 ↔ S (p.1 + g p.2))} :=
  FiniteFamilies_5.exists_generators_with_cut_bound a

theorem label_bound_of_connected {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P]
    {MarkedLabel : V → Type} (en : P → Bool → V)
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) {l w J : ℕ} (blo_104 : J ≤ 2 ^ w)
    (t : Fin J → (∀ v, MarkedLabel v) → ℤ) (s : Finset (Fin J)) (ht : ∀ j, marked_label_condition_1 en (fun _ => l) (t j)) :
    marked_label_condition_1 en (fun _ => l + w) (∑ j ∈ s, t j) :=
  FiniteFamilies_5.label_bound_of_connected hc blo_104 t s ht

private theorem exp_neg_le_one_sub_quarter {m : ℕ} (hm : 0 < m) : Real.exp (-(2 * m)) ≤ 1 / 2 ^ (m + 1) := by
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  calc (2 : ℝ) ^ (m + 1) ≤ 2 ^ (2 * m) := pow_le_pow_right₀ one_le_two (by omega)
    _ ≤ Real.exp 1 ^ (2 * m) := by gcongr; linarith [Real.add_one_le_exp 1]
    _ = Real.exp (2 * m) := by rw [← Real.exp_nat_mul]; simp

section
variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Nonempty P] {en : P → Bool → V}

open FiniteFamilies_5 in
private theorem finite_assignment_dyadic_approximation
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) (π : Equiv.Perm V)
    {β l C C' n J : ℕ} (hC' : 0 < C') (hn : 0 < n) (blo_104 : J ≤ 2 ^ n)
    (h : finite_assignment_approximation (1 / 2 ^ (C' * n)) (1 / 2 ^ (C' * n + C * n + 1)) J (exists_uniform_valuation_bound_of_is_algebraic n (map_of_equiv_add_smul π (Fin (2 ^ β))))
      (exists_uniform_valuation_bound_of_is_algebraic n (family_weight en (Fin (2 ^ l))))) :
    BoundedIntegralPolynomialData (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n))) (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
      (marked_label_condition_1 en fun _ => (l + 1) * n) ((C + C' + (l * Fintype.card P + 3)) * n)
      ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n) ((l * Fintype.card P + 3) * n) := by
  obtain ⟨A, e, Z, h⟩ := h
  let w : Fin (2 ^ (β * n)) ≃ (Fin n → Fin (2 ^ β)) := Fintype.equivOfCardEq (by simp [pow_mul])
  let r : Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) → Fin n → Fin (2 ^ β) × Fin (2 ^ β) := fun x i => (w x.1 i, w x.2 i)
  choose t ht hA using fun j => exists_marked_label_transform (A j) fun _ => r
  have hlo_168 : ∀ j, marked_label_condition_1 en (fun _ => l * n) (t j) := fun j =>
    marked_label_const_iff.2 ((ht j).marked_label_condition_of_card_eq (by simp [pow_mul]))
  have : Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  have house_zero_2 : marked_label_condition_1 (MarkedLabel := fun _ => Fin (2 ^ (β * n)) × Fin (2 ^ (β * n))) en (fun _ => l * n) 0 :=
    marked_label_const_iff.2 marked_label_of_nonempty
  rw [show (C + C' + (l * Fintype.card P + 3)) * n = (C + (l * Fintype.card P + 3)) * n + C' * n by ring, add_one_mul]
  refine BoundedIntegralPolynomialData.bounded_integral_data_estimate (J := 2 ^ n) (fun t s ht => label_bound_of_connected en hc le_rfl t s ht) ?_
  refine prime_power_window_sum_bound (b := l * n * Fintype.card P + n) house_zero_2 (by positivity) t hlo_168 e
    (fun x => Z fun v => r (x v)) (fun x => ⟨?_, ?_⟩) (by nlinarith) (by nlinarith) blo_104 fun x => ?_
  · exact le_trans (by split_ifs <;> simp) (one_le_pow₀ one_le_two)
  · refine (sum_le_card_nsmul _ _ _ fun j _ => (marked_label_const_iff.1 (hlo_168 j)).abs_coeff_le_norm_sum x).trans ?_
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, pow_add, mul_comm]
    gcongr
    exact_mod_cast blo_104
  · have := h fun v => r (x v)
    simp only [hA, r, label_transform_equiv] at this
    simpa [map_of_equiv_add_smul, apply_ite] using this

open FiniteFamilies_5 in
private theorem eventual_connected_assignment_bound
    (hc : ∀ S : V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) (π : Equiv.Perm V) {β l : ℕ}
    (h : tensor_growth_comparison reference_growth_scale (map_of_equiv_add_smul π (Fin (2 ^ β))) (family_weight en (Fin (2 ^ l)))) :
    ∃ n₀ : ℕ, ∀ C C' n : ℕ, 1 ≤ C → 1 ≤ C' → n₀ * (C + C') ^ 3 ≤ n →
      BoundedIntegralPolynomialData (X := V → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)))
        (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0) (marked_label_condition_1 en fun _ => (l + 1) * n)
        ((C + C' + (l * Fintype.card P + 3)) * n) ((C + (l * Fintype.card P + 3)) * n) (C' * n) (C * n)
        ((l * Fintype.card P + 3) * n) := by
  obtain ⟨f, ⟨c, hf⟩, h⟩ := h (Real.log 2) (Real.log_pos one_lt_two)
  refine ⟨8 * ⌈c⌉₊ + 1, fun C C' n hC hC' hn => ?_⟩
  have form_nonneg_of_mem : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hs : (1 : ℝ) ≤ ((2 * (C + C') : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * (C + C'))
  have h_loc_17649 : f (2 * (C + C') : ℕ) ≤ n := by
    refine (hf _ hs).trans ((mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity)).trans ?_)
    exact_mod_cast le_trans (by nlinarith [Nat.zero_le ((C + C') ^ 3)]) hn
  obtain ⟨J, blo_104, A, e, Z, hA⟩ := h _ hs n h_loc_17649 (1 / 2 ^ (C' * n))
  refine finite_assignment_dyadic_approximation hc π hC' form_nonneg_of_mem (J := J) ?_ ⟨A, e, Z, fun x => (hA x).trans ?_⟩
  · rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos] at blo_104
    exact_mod_cast blo_104
  · refine le_trans (le_of_eq ?_) (exp_neg_le_one_sub_quarter (m := C' * n + C * n) (by positivity))
    push_cast
    ring_nf

end

theorem residue_submodule_condition_of_not_growth_scale (h : ¬ growth_scale_condition reference_growth_scale) : residue_submodule_condition := by
  refine ⟨5, fun ν k₀ => ?_⟩
  set a := 2 * ν + k₀ + 1 with ha
  obtain ⟨g, hlo_136, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := exists_generators_with_cut_bound a
  have hD : 0 < 4 ^ a := by positivity
  have : Nonempty (Fin (4 ^ a)) := ⟨⟨0, hD⟩⟩
  let en : (Fin (a * a) → joint_observable_filtration) × Fin (4 ^ a) → Bool → Fin (a * a) → joint_observable_filtration := fun p c => cond c (p.1 + g p.2) p.1
  have hc : ∀ S : (Fin (a * a) → joint_observable_filtration) → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v :=
    fun S hS => FiniteFamilies_5.cut_bound_of_generators hD parabolic_lie_automorphism_exp_of_nilpotent_ad S fun u p => hS (u, p)
  choose n₀ hn₀ using fun π => eventual_connected_assignment_bound hc π (FiniteFamilies_5.expansion_permutation_bound h en parabolic_lie_automorphism_exp_of_nilpotent_ad π)
  refine ⟨a * a, by nlinarith, 4 ^ a, g, 4 ^ a, 5, hD, ?_, le_rfl, hlo_136, le_rfl, univ.sup n₀, _,
    fun C C' n hC hC' hn π => hn₀ π C C' n hC hC' (le_trans ?_ hn)⟩
  · rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  · exact Nat.mul_le_mul_right _ (le_sup (mem_univ π))

end transcendental_curve_parameter_spec

end Ari_102
