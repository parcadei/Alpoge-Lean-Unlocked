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

def value_direct_sum_ge_log_card (A B : 𝓛.Adj_101) (t : Fin (𝓛.H + 2)) : 𝓛.Adj_101 := fun g p => if p.1.1.val < t.val then B g p else A g p

lemma orbit_snd_eq_iff (c : Fin (𝓛.H + 1)) (s s' : 𝓛.Adj_101) :
    (𝓛.orbit_approximation_equiv_prod c s).2 = (𝓛.orbit_approximation_equiv_prod c s').2 ↔ ∀ g p, p.1.1 ≠ c → s g p = s' g p := by
  constructor
  · rintro h g ⟨⟨d, q⟩, j⟩ hd
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hd
    exact congrFun (congrFun h g) (k, q, j)
  · intro h
    funext g p
    exact h g ((c.succAbove p.1, p.2.1), p.2.2) (c.succAbove_ne p.1)

lemma orbit_compatibility_iff (A B : 𝓛.Adj_101) (sg : Fin (𝓛.H + 2) → 𝓛.Adj_101) :
    ((sg 0 = A ∧ sg (.last _) = B) ∧
      ∀ c : Fin (𝓛.H + 1), (𝓛.orbit_approximation_equiv_prod c (sg c.castSucc)).2 = (𝓛.orbit_approximation_equiv_prod c (sg c.succ)).2) ↔ sg = 𝓛.value_direct_sum_ge_log_card A B := by
  simp only [orbit_snd_eq_iff]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, h⟩
    funext t g p
    unfold value_direct_sum_ge_log_card
    split_ifs with ht
    · induction t using Fin.reverseInduction with
      | last => rfl
      | cast t ih => exact (h t g p (Fin.ne_of_lt ht)).trans (ih (Nat.lt_succ_of_lt ht))
    · induction t using Fin.induction with
      | zero => rfl
      | succ t ih =>
        exact (h t g p (Fin.ne_of_gt (not_lt.1 ht))).symm.trans (ih fun o => ht (Nat.lt_succ_of_lt o))
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, fun c g p hp => ?_⟩
    · funext g p; simp [value_direct_sum_ge_log_card]
    · funext g p; simp [value_direct_sum_ge_log_card, p.1.1.2]
    · have eva_108 := Fin.val_ne_of_ne hp
      simp only [value_direct_sum_ge_log_card, Fin.val_succ, Fin.val_castSucc]
      exact if_congr (by omega) rfl rfl

lemma orbit_product_fst_cast_succ (A B : 𝓛.Adj_101) (c : Fin (𝓛.H + 1)) :
    (𝓛.orbit_approximation_equiv_prod c (𝓛.value_direct_sum_ge_log_card A B c.castSucc)).1 = (𝓛.orbit_approximation_equiv_prod c A).1 := by
  funext g p; simp [orbit_approximation_equiv_prod, value_direct_sum_ge_log_card]

lemma orbit_product_fst_succ (A B : 𝓛.Adj_101) (c : Fin (𝓛.H + 1)) :
    (𝓛.orbit_approximation_equiv_prod c (𝓛.value_direct_sum_ge_log_card A B c.succ)).1 = (𝓛.orbit_approximation_equiv_prod c B).1 := by
  funext g p; simp [orbit_approximation_equiv_prod, value_direct_sum_ge_log_card]

lemma orbit_product_decomposition (A B : 𝓛.Adj_101) (G : Fin (𝓛.H + 1) → 𝓛.finite_family_index_2 → 𝓛.finite_family_index_2 → DifferentialHeightData) :
    ∑ sg : Fin (𝓛.H + 2) → 𝓛.Adj_101, algebraic_independent_of_adjoin_eq_top (sg 0 = A) * algebraic_independent_of_adjoin_eq_top (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.orbit_approximation_equiv_prod c (sg c.castSucc)).1 (𝓛.orbit_approximation_equiv_prod c (sg c.succ)).1 *
        algebraic_independent_of_adjoin_eq_top ((𝓛.orbit_approximation_equiv_prod c (sg c.castSucc)).2 = (𝓛.orbit_approximation_equiv_prod c (sg c.succ)).2) =
      ∏ c, G c (𝓛.orbit_approximation_equiv_prod c A).1 (𝓛.orbit_approximation_equiv_prod c B).1 := by
  have key : ∀ sg : Fin (𝓛.H + 2) → 𝓛.Adj_101, algebraic_independent_of_adjoin_eq_top (sg 0 = A) * algebraic_independent_of_adjoin_eq_top (sg (.last _) = B) *
      ∏ c : Fin (𝓛.H + 1), G c (𝓛.orbit_approximation_equiv_prod c (sg c.castSucc)).1 (𝓛.orbit_approximation_equiv_prod c (sg c.succ)).1 *
        algebraic_independent_of_adjoin_eq_top ((𝓛.orbit_approximation_equiv_prod c (sg c.castSucc)).2 = (𝓛.orbit_approximation_equiv_prod c (sg c.succ)).2) =
      algebraic_independent_of_adjoin_eq_top (sg = 𝓛.value_direct_sum_ge_log_card A B) *
        ∏ c : Fin (𝓛.H + 1), G c (𝓛.orbit_approximation_equiv_prod c (sg c.castSucc)).1 (𝓛.orbit_approximation_equiv_prod c (sg c.succ)).1 := fun sg => by
    rw [prod_mul_distrib, prod_indicator_eq_indicator_forall, indicator_mul_indicator, mul_comm (∏ c, _), ← mul_assoc, indicator_mul_indicator,
      indicator_congr (𝓛.orbit_compatibility_iff A B sg)]
  rw [sum_congr rfl fun sg _ => key sg, sum_indicator_eq_mul]
  simp only [orbit_product_fst_cast_succ, orbit_product_fst_succ]
end FiniteAdditiveEncoding

end
end Ari_102.PolynomialEliminationData
