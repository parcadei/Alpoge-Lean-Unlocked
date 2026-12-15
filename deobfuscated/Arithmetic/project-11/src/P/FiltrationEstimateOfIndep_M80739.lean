module

public import P.LogTermsLeFractionalPowers_M67552

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteModularConfigurations
open Finset FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {J PrimeAdicLiftingHypotheses Kg : Type} [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kg]

def filtration_estimate_of_indep {L : Type} (c : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) → F) (y : J × L → F) (p : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg ⊕ L)) : F :=
  p.2.elim (fun k => c (p.1, .inl k)) (Sum.elim (fun g => c (p.1, .inr g)) fun t => y (p.1, t))

lemma valuation_bound_near_unity {σ : ℕ} (blo_104 : card J ≤ 2 ^ σ) (η : ℕ) : ∃ col : (J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) → F) → J × Fin η → F,
    Mie_100 (η * (10 ^ 8 * card J * (card PrimeAdicLiftingHypotheses + card Kg + η + σ + 1) ^ 3)) col ∧ ∀ c, lifting_coefficient_condition (fun j k => c (j, .inl k)) →
      (∀ i j, compatible_rows (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
      ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
        2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
          ∀ t, col c (j, t) = m t} <
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η := by
  induction η with
  | zero => exact ⟨0, joint_weight_filtration_congr joint_weight_filtration_one fun x => by simp [funext_iff], fun c _ => ⟨by simp, by simp⟩⟩
  | succ η ih =>
    obtain ⟨col, operator_family_lipschitz_bound, hcol⟩ := ih
    obtain ⟨bit, h_arg_11919, h_mem_1210⟩ := modular_transition (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kg := Kg ⊕ Fin η) blo_104
    refine ⟨fun c p => Fin.cons (α := fun _ => F) (bit (filtration_estimate_of_indep c (col c)) p.1) (fun t => col c (p.1, t)) p.2, ?_,
      fun c hc => ?_⟩
    · refine joint_weight_filtration_congr (growth_le_of_power_bound (joint_weight_filtration_and (joint_weight_filtration_reindex operator_family_lipschitz_bound (Sum.map id fun p => (p.1, p.2.succ))) (joint_weight_filtration_reindex h_arg_11919 (Sum.elim
        (fun p => p.2.elim (fun k => .inl (p.1, .inl k)) (Sum.elim (fun g => .inl (p.1, .inr g))
          fun t => .inr (p.1, t.succ))) fun j => .inr (j, 0)))) ?_) fun x => indicator_congr ?_
      · rw [add_mul η 1, one_mul, Fintype.card_sum, Fintype.card_fin]
        exact Nat.add_le_add (by gcongr; omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))
      have e : (fun p : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg ⊕ Fin η) => x (p.2.elim (fun k => .inl (p.1, .inl k))
          (Sum.elim (fun g => .inl (p.1, .inr g)) fun t => .inr (p.1, t.succ)))) =
          filtration_estimate_of_indep (fun i => x (.inl i)) fun p => x (.inr (p.1, p.2.succ)) := by
        ext ⟨j, k | g | t⟩ <;> rfl
      simp only [Sum.map_inl, Sum.map_inr, id, Sum.elim_inl, Sum.elim_inr, e]
      refine Iff.trans ?_ (and_congr_right fun h => by rw [h])
      simp only [funext_iff, Prod.forall, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, forall_and, and_comm]
    obtain ⟨c1, c2⟩ := hcol c hc
    obtain ⟨evr_100, blm_100⟩ := h_mem_1210 (filtration_estimate_of_indep c (col c)) hc
    refine ⟨fun i j h => Fin.forall_fin_succ.2 ⟨evr_100 i j h, c1 i j h⟩, fun γ m ρ => ?_⟩
    have a := c2 γ (fun t => m t.succ) ρ
    have b := blm_100 (Sum.elim γ fun t => m t.succ) ρ (m 0)
    simp only [filtration_estimate_of_indep, Sum.forall, Sum.elim_inl, Sum.elim_inr, and_assoc, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ, and_comm (a := bit _ _ = m 0)] at a b ⊢
    have := Nat.mul_le_mul_left (2 ^ η) b
    rw [pow_succ, mul_assoc]
    rw [mul_add] at this
    omega

lemma cubic_product_le_quintic {n k σ η : ℕ} (hη : η ≤ σ) :
    η * (10 ^ 8 * n * (k + η + σ + 1) ^ 3) ≤ 10 ^ 12 * n * (k + σ + 1) ^ 5 := by
  obtain ⟨β, hβ⟩ : ∃ β, β = k + σ + 1 := ⟨_, rfl⟩
  have a : η * (10 ^ 8 * n * (k + η + σ + 1) ^ 3) ≤ β * (10 ^ 8 * n * (2 * β) ^ 3) := by gcongr <;> omega
  have b : n * β ^ 4 ≤ n * β ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  rw [← hβ]
  nlinarith [Nat.zero_le (n * β ^ 5)]

end
end Ari_102.PolynomialEliminationData.FiniteModularConfigurations
