module

public import P.PadicComplexValuation_M36468

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace FiniteAdditiveEncoding
variable (𝓛 : FiniteAdditiveEncoding)

def value_direct_sum_ge_log_card (A B : 𝓛.Adj_101) (t : Fin (𝓛.H + 2)) : 𝓛.Adj_101 :=
  fun g p => if p.1.1.val < t.val then B g p else A g p

lemma orbit_snd_eq_iff (c : Fin (𝓛.H + 1)) (s s' : 𝓛.Adj_101) :
    (𝓛.orbit_approximation_equiv_prod c s).2 = (𝓛.orbit_approximation_equiv_prod c s').2 ↔ ∀ g p, p.1.1 ≠ c → s g p = s' g p := by
  simp only [orbit_approximation_equiv_prod, Equiv.coe_fn_mk]
  constructor
  · rintro h g ⟨⟨d, q⟩, j⟩ hd
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hd
    exact congrFun (congrFun h g) (k, q, j)
  · intro h
    funext g ⟨k, q, j⟩
    exact h g _ (Fin.succAbove_ne c k)

lemma orbit_compatibility_iff (A B : 𝓛.Adj_101) (sg : Fin (𝓛.H + 2) → 𝓛.Adj_101) :
    ((sg 0 = A ∧ sg (.last _) = B) ∧
      ∀ c : Fin (𝓛.H + 1), (𝓛.orbit_approximation_equiv_prod c (sg c.castSucc)).2 = (𝓛.orbit_approximation_equiv_prod c (sg c.succ)).2) ↔
    sg = 𝓛.value_direct_sum_ge_log_card A B := by
  constructor
  · rintro ⟨⟨h0, hl⟩, hf⟩
    have hf' := fun c => (𝓛.orbit_snd_eq_iff c _ _).1 (hf c)
    funext t g p
    have hA : ∀ t : Fin (𝓛.H + 2), t.val ≤ p.1.1.val → sg t g p = A g p := by
      intro t
      induction t using Fin.induction with
      | zero => intro _; rw [h0]
      | succ c ih =>
        intro ht
        have hc : p.1.1 ≠ c := by intro e; rw [e] at ht; simp at ht
        rw [← hf' c g p hc]; exact ih (by simp at ht ⊢; omega)
    have hB : ∀ t : Fin (𝓛.H + 2), p.1.1.val < t.val → sg t g p = B g p := by
      intro t
      induction t using Fin.reverseInduction with
      | last => intro _; rw [hl]
      | cast c ih =>
        intro ht
        have hc : p.1.1 ≠ c := by intro e; rw [e] at ht; simp at ht
        rw [hf' c g p hc]; exact ih (by simp at ht ⊢; omega)
    simp only [value_direct_sum_ge_log_card]
    split_ifs with ht
    exacts [hB t ht, hA t (not_lt.1 ht)]
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun c => (𝓛.orbit_snd_eq_iff c _ _).2 fun g p hp => ?_⟩
    · funext g p; simp [value_direct_sum_ge_log_card]
    · funext g p; exact if_pos p.1.1.isLt
    · have := Fin.val_ne_of_ne hp
      simp only [value_direct_sum_ge_log_card, Fin.coe_castSucc, Fin.val_succ]
      split_ifs <;> first | rfl | omega

lemma orbit_product_decomposition (A B : 𝓛.Adj_101) (G : Fin (𝓛.H + 1) → 𝓛.finite_family_index_2 → 𝓛.finite_family_index_2 → DifferentialHeightData) :
    ∑ sg : Fin (𝓛.H + 2) → 𝓛.Adj_101, algebraic_independent_of_adjoin_eq_top (sg 0 = A) * algebraic_independent_of_adjoin_eq_top (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.orbit_approximation_equiv_prod c (sg c.castSucc)).1 (𝓛.orbit_approximation_equiv_prod c (sg c.succ)).1 *
        algebraic_independent_of_adjoin_eq_top ((𝓛.orbit_approximation_equiv_prod c (sg c.castSucc)).2 = (𝓛.orbit_approximation_equiv_prod c (sg c.succ)).2) =
      ∏ c, G c (𝓛.orbit_approximation_equiv_prod c A).1 (𝓛.orbit_approximation_equiv_prod c B).1 := by
  conv_lhs => enter [2, sg]; rw [prod_mul_distrib, prod_indicator_eq_indicator_forall, ← mul_assoc, mul_right_comm,
    indicator_mul_indicator, indicator_mul_indicator, indicator_congr (𝓛.orbit_compatibility_iff A B sg)]
  rw [sum_indicator_eq_mul]
  refine prod_congr rfl fun c _ => congrArg₂ (G c) ?_ ?_ <;> funext g p <;> simp [orbit_approximation_equiv_prod, value_direct_sum_ge_log_card]
end FiniteAdditiveEncoding

end
end Ari_102.PolynomialEliminationData
