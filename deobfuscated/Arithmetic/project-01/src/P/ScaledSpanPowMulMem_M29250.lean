module

public import P.ArithmeticAction_M92676

@[expose] public section

namespace Ari_102.PolynomialEliminationData.IndexedFunctionCompatibility
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {Q J B J' PrimeAdicLiftingHypotheses Kv : Type} {j : ℕ}

def scaled_span_pow_mul_mem (t : Fin j → F) : Equ_100 (Fin j ⊕ PrimeAdicLiftingHypotheses) Kv → F ⊕ Equ_100 PrimeAdicLiftingHypotheses Kv :=
  Sum.elim (Sum.elim (fun b => .inr (.inl (.inl b))) (Sum.elim (fun s => .inl (t s)) fun k => .inr (.inl (.inr k))))
    fun v => .inr (.inr v)

lemma coordinate_transfer_of_injective [Fintype Q] [Fintype B] (log_deriv_sum_eq_zero_of_prod_eq_one : Q → B) (tg : Q → Fin j → F) (pl : Q → J → J')
    (h1 : ∀ q q', log_deriv_sum_eq_zero_of_prod_eq_one q = log_deriv_sum_eq_zero_of_prod_eq_one q' → tg q = tg q' → q = q') (h2 : ∀ q, (pl q).Injective)
    (z : Q × J × Equ_100 PrimeAdicLiftingHypotheses Kv → F) (z' : B × J' × Equ_100 (Fin j ⊕ PrimeAdicLiftingHypotheses) Kv → F)
    (hz : ∀ q i c, z' (log_deriv_sum_eq_zero_of_prod_eq_one q, pl q i, c) = (scaled_span_pow_mul_mem (tg q) c).elim id fun c => z (q, i, c))
    (h0 : ∀ b i', z' (b, i', arithmeticAction_1) = 1 → ∃ q i, log_deriv_sum_eq_zero_of_prod_eq_one q = b ∧ pl q i = i') :
    ∏ b, IntegralFieldRealization (fun p => z' (b, p)) = ∏ q, IntegralFieldRealization fun p => z (q, p) := by
  rw [← Fintype.prod_fiberwise log_deriv_sum_eq_zero_of_prod_eq_one]
  refine prod_congr rfl fun b _ => ?_
  have hz' : ∀ (q : {q // log_deriv_sum_eq_zero_of_prod_eq_one q = b}) i c,
      z' (b, pl q i, c) = (scaled_span_pow_mul_mem (tg q) c).elim id fun c => z (q, i, c) := by
    rintro ⟨q, rfl⟩; exact hz q
  refine selected_coordinate_lift (I := fun _ => J) (fun q : {q // log_deriv_sum_eq_zero_of_prod_eq_one q = b} => fun p => z (q, p)) _ (fun q => pl q)
    (fun i' m => ?_) fun q i _ => ⟨fun _ => hz' .., fun _ => hz' .., fun q' i' m => ?_,
      fun i' _ => ⟨fun e => h2 _ e, ?_⟩⟩
  · obtain ⟨q, i, rfl, rfl⟩ := h0 b i' m
    exact ⟨⟨q, rfl⟩, i, (hz q i arithmeticAction_1).symm.trans m, rfl⟩
  · refine Subtype.ext (h1 _ _ (q.2.trans q'.2.symm) (funext fun s => ?_))
    exact (hz' q i _).symm.trans ((m.2.2 (.inl s)).trans (hz' q' i' _))
  · simp [hz', scaled_span_pow_mul_mem]

lemma exists_bounded_coordinate_family_2 [Fintype Q] [Fintype J] {κ N : ℕ} (hκ : κ ≤ j) (hN : 2 ^ (j - κ) * card J ≤ N) :
    ∃ (m : ℕ) (ρ : Fin m × Fin N × Equ_100 (Fin j ⊕ PrimeAdicLiftingHypotheses) Kv → F ⊕ Q × J × Equ_100 PrimeAdicLiftingHypotheses Kv),
      2 ^ j * m ≤ 2 ^ κ * card Q + 2 ^ j ∧
      ∀ z : Q × J × Equ_100 PrimeAdicLiftingHypotheses Kv → F, ∏ b, IntegralFieldRealization (fun p => (ρ (b, p)).elim id z) = ∏ q, IntegralFieldRealization fun p => z (q, p) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  rw [Nat.add_sub_cancel_left] at hN
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Q) (β := Fin (card Q / 2 ^ i + 1) × Fin (2 ^ i)) (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact (Nat.lt_mul_div_succ _ (Nat.two_pow_pos i)).le)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (2 ^ i) × J) (β := Fin N) (by simpa using hN)
  let E : Q × J → Fin (card Q / 2 ^ i + 1) × Fin N := fun p => ((e p.1).1, e' ((e p.1).2, p.2))
  have hE : E.Injective := fun p p' h => by
    obtain ⟨a, b⟩ := Prod.ext_iff.1 h
    obtain ⟨evr_100, blm_100⟩ := Prod.ext_iff.1 (e'.injective b)
    exact Prod.ext (e.injective (Prod.ext a evr_100)) blm_100
  let tg : Q → Fin (κ + i) → F := fun q => valuation_nat_cast_eq_one_of_ne_zero (κ + i) (e q).2
  have hlt : ∀ s : Fin (2 ^ i), integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero (κ + i) s) = s :=
    fun s => decode_encode_of_lt_two_pow (s.2.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  let ρ : Fin (card Q / 2 ^ i + 1) × Fin N → Equ_100 (Fin (κ + i) ⊕ PrimeAdicLiftingHypotheses) Kv → F ⊕ Q × J × Equ_100 PrimeAdicLiftingHypotheses Kv :=
    Function.extend E (fun p c => (scaled_span_pow_mul_mem (tg p.1) c).map id fun c => (p.1, p.2, c)) fun _ _ => .inl 0
  refine ⟨_, fun p => ρ (p.1, p.2.1) p.2.2, ?_, fun z => ?_⟩
  · have := Nat.mul_le_mul_left (2 ^ κ) (Nat.mul_div_le (card Q) (2 ^ i))
    rw [mul_add, mul_one, pow_add, mul_assoc]; omega
  refine coordinate_transfer_of_injective (fun q => (e q).1) tg (fun q i => e' ((e q).2, i))
    (fun q q' a b => e.injective (Prod.ext a (Fin.ext ?_))) (fun q i i' h => (Prod.ext_iff.1 (e'.injective h)).2) z
    (fun p => (ρ (p.1, p.2.1) p.2.2).elim id z) (fun q i c => ?_) fun b i' m => ?_
  · rw [← hlt, ← hlt (e q').2]; exact congrArg integral_field_realization_norm_of_coords b
  · show (ρ (E (q, i)) c).elim id z = _
    simp only [ρ, hE.extend_apply]
    cases scaled_span_pow_mul_mem (tg q) c <;> rfl
  · by_contra n
    have : ρ (b, i') = fun _ => .inl 0 := Function.extend_apply' _ _ _ fun ⟨p, h⟩ => n ⟨p.1, p.2, Prod.ext_iff.1 h⟩
    simp only [this] at m
    exact zero_ne_one m

end
end Ari_102.PolynomialEliminationData.IndexedFunctionCompatibility
