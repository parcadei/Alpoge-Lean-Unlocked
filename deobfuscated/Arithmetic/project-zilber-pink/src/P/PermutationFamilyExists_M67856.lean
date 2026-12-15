module

public import P.SubspaceDivisorData_M61141
public import Q.NormalizedInverseOfScaling_M63675
import P.ExistsDisjointIntervalPacking_M66534
import P.VanishingOfOppositeLinearForms_M13892

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open exists_permutation_family

private def finite_group_distribution_condition {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (g : G → H)
    (m c₀ : ℕ) : Prop :=
  ∀ (E : Type) [Fintype E] (loc : E → H), ∃ (pos : ℕ → E → H) (mv : ℕ → E → Option G),
    pos 0 = loc ∧ (∀ i e, pos (i + 1) e = pos i e + (mv i e).elim 0 g) ∧
    card G * ∑ u, ∑ o, (∑ i : Fin m, o097893 fun e => pos i e = u ∧ mv i e = some o) ^ 2 ≤
      2 * (1000 * ∑ u, o097893 (loc · = u) ^ 2 + c₀) ∧
    ∀ v, card H * o097893 (pos m · = v) ^ 2 ≤ 1000 * ∑ u, o097893 (loc · = u) ^ 2 + c₀

private lemma exists_modular_matrix_family {k a : ℕ} (hk : k ≤ a * a) :
    ∃ (g : Fin (2 * 4 ^ a) → modular_matrix_space k) (m c₀ : ℕ), finite_group_distribution_condition g m c₀ := by
  obtain ⟨g, m, C, hC⟩ := @ring_filtration_prime_polynomial_condition.normalized_inverse_of_scaling ⟨ZMod 2⟩ a k hk
  refine ⟨g, m, C, fun E _ loc => ?_⟩
  obtain ⟨pos, mv, h0, h1, h2, h3⟩ := hC E loc
  refine ⟨pos, mv, h0, h1, ?_, fun v => ?_⟩
  · rw [Fintype.card_fin, mul_assoc]
    exact Nat.mul_le_mul_left 2 (by simpa only [prime_index_count_eq_card] using h2)
  · simpa [prime_index_count_eq_card] using h3 v

private lemma subspace_divisor_data_of_translation {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {g : G → H} {m c₀ : ℕ} (hb : finite_group_distribution_condition g m c₀) {C d β ld : ℕ} (hβ : 0 < β)
    (hC : ld * d ≤ C * β) :
    SubspaceDivisorData (fun o => Equiv.addRight (g o)) d β ld (4000 + C ^ 2 * 4000) := by
  have hH : 0 < card H := Fintype.card_pos
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * (card H * card H) + card H * β := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 8 * m + 9 + card H * (t + 2) + 2 * c₀ +
    C ^ 2 * (2 * c₀ + 2 * (card H * t ^ 2)) := ⟨_, rfl⟩
  refine ⟨c, fun J _ a b => ?_⟩
  have h_loc_7048 : (8 * m + 9) * (card J + 1) + card H * (t + 2) * (card J + 1) ≤
      c * (card J + 1) := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have mul_le_mul_pow_add : ∀ p : J × Bool → Prop, o097893 p ≤ card J * 2 := fun p => by
    unfold o097893; exact (card_filter_le _ _).trans_eq (by simp)
  obtain ⟨pos, mv, h0, h1, h2, h3⟩ := hb (J × Bool) fun e => cond e.2 a b e.1
  beta_reduce at h2 h3
  obtain ⟨cc, hcc⟩ := exists_balanced_coloring_1 (pos m)
  obtain ⟨v₀, -, hv₀⟩ := exists_max_image univ (fun u => o097893 (pos m · = u)) univ_nonempty
  obtain ⟨r, hr1, rea_104⟩ := exists_disjoint_interval_packing (o097893 (pos m · = v₀) + 2 * (card H * card H)) hH hβ
  obtain ⟨s, inj, hs⟩ := relation_generator_set (r := r) (p := pos m) (c := fun e => cc e.1) fun u w =>
    Nat.le_of_mul_le_mul_left
      (((hcc u w).trans (by have := hv₀ u (mem_univ _); omega)).trans hr1) hH
  have hX : card H * (r * β) ≤ o097893 (pos m · = v₀) + t := by omega
  have h_le_3757 : card H * (r * β) ≤ card J * 2 + t := hX.trans (by have := mul_le_mul_pow_add (pos m · = v₀); omega)
  have hS := paired_fiber_square_bound a b
  refine ⟨r, fun p => ∑ i : Fin m, o097893 fun e => pos i e = p.1 ∧ mv i e = some p.2, ?_, fun p => ?_,
    ?_, fun 𝓦 Λ cl h_loc_25144 => ?_⟩
  · have := (Nat.le_mul_of_pos_right r hβ).trans ((Nat.le_mul_of_pos_left _ hH).trans h_le_3757)
    nlinarith [Nat.le_mul_of_pos_left t hH, Nat.zero_le (card H * (t + 2) * card J)]
  · refine (sum_le_sum fun i _ => mul_le_mul_pow_add _).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith [Nat.zero_le (m * card J), Nat.zero_le (card H * (t + 2) * (card J + 1))]
  · dsimp only
    have k := weighted_square_bound (M := o097893 (pos m · = v₀)) hC hX
    have mul_106 : C ^ 2 * (2 * (card H * o097893 (pos m · = v₀) ^ 2) + 2 * (card H * t ^ 2)) ≤
        C ^ 2 * (4000 * (∑ u, o097893 (a · = u) ^ 2 + ∑ u, o097893 (b · = u) ^ 2) +
          (2 * c₀ + 2 * (card H * t ^ 2))) :=
      Nat.mul_le_mul_left _ (by have := h3 v₀; omega)
    nlinarith [Nat.zero_le (card H * (t + 2)), Nat.zero_le m]
  · have hw := translation_bound_of_steps (𝓦 := 𝓦) g h1 m
    rw [h0] at hw
    obtain ⟨f, hf, he⟩ := paired_index_injection_bound (c := cc) hw inj hs cl h_loc_25144
    refine ⟨f, hf.mono ?_ fun _ => le_rfl, he⟩
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left (card H) h_le_3757, Nat.zero_le (card H * t * card J)]

theorem permutation_family_exists : exists_permutation_family := fun C => ⟨4000 + C ^ 2 * 4000, fun k a d β ld hk hβ hC => by
  obtain ⟨g, m, c₀, hb⟩ := exists_modular_matrix_family hk
  exact ⟨_, subspace_divisor_data_of_translation hb hβ hC⟩⟩

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
