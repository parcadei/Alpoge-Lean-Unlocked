module

public import P.EtaleSolutionProductRatio_M76094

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
variable [Val]
section
variable {J PrimeAdicLiftingHypotheses Kv : Type}
def compatible_rows (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (i j : J) : Prop :=
  c i (.inl true) = 1 ∧ c j (.inl true) = 1 ∧ ∀ k, c i (.inr k) = c j (.inr k)
def lifting_coefficient_condition (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) : Prop := ∀ i, c i (.inl true) = 1 →
  ∃ j, compatible_rows c i j ∧ c i (.inl false) ≠ c j (.inl false) ∧ ∀ k, compatible_rows c i k → k = i ∨ k = j
def IntegralFieldRealization (x : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F) : DifferentialHeightData := algebraic_independent_of_adjoin_eq_top (lifting_coefficient_condition (fun j k => x (j, .inl k)) ∧
  ∀ i j, compatible_rows (fun j k => x (j, .inl k)) i j → ∀ k, x (i, .inr k) = x (j, .inr k))
def Deduction_1 (x : J × (PrimeAdicLiftingHypotheses ⊕ Kv) → F) : DifferentialHeightData :=
  algebraic_independent_of_adjoin_eq_top (∀ i j, (∀ k, x (i, .inl k) = x (j, .inl k)) → ∀ k, x (i, .inr k) = x (j, .inr k))
end
def weighted_complex_coordinate_condition : Prop := ∃ c, ∀ (J Kv : Type) [Fintype J] [Fintype Kv] (i a k : ℕ),
  card J ≤ 2 ^ i * a → a ≤ 2 ^ k →
  ∃ (J' : Type) (_ : Fintype J') (ν : (J → F) → J → J'), card J' ≤ c * (i + 1) * a ∧
  (∀ S, wt S ≤ a → Set.InjOn (ν S) {j | S j = 1}) ∧
  joint_weight_filtration (c * (i + 1) * (2 ^ i * a) * (card Kv + k + i + 1)) fun x : J ⊕ (J ⊕ J') × Kv → F =>
    algebraic_independent_of_adjoin_eq_top (wt (fun j => x (.inl j)) ≤ a ∧ ∀ p k, x (.inr (.inr p, k)) =
      ∑ j, algebraic_independent_of_adjoin_eq_top (x (.inl j) = 1 ∧ ν (fun j => x (.inl j)) j = p) * x (.inr (.inl j, k)))
section
variable {J J' T T' V : Type}

def PositiveTraceInvolution (c : J → Bool ⊕ T → F) (π : J → J) : Prop := ∀ i, π (π i) = i ∧
  (c i (.inl true) ≠ 1 → π i = i) ∧
  (c i (.inl true) = 1 → c i (.inl false) ≠ c (π i) (.inl false) ∧
    ∀ k, compatible_rows c i k ↔ k = i ∨ k = π i)
lemma exi_104 (c : J → Bool ⊕ T → F) : ∃ π, lifting_coefficient_condition c → PositiveTraceInvolution c π := by
  by_cases wed_100 : lifting_coefficient_condition c
  swap; · exact ⟨id, wed_100.elim⟩
  choose f hf using wed_100
  refine ⟨fun i => if hi : c i (.inl true) = 1 then f i hi else i, fun _ i => ?_⟩
  by_cases hi : c i (.inl true) = 1
  · obtain ⟨hm, hr, hu⟩ := hf i hi
    have := (hf _ hm.2.1).2.2 i ⟨hm.2.1, hi, fun k => (hm.2.2 k).symm⟩
    simp only [dif_pos hi, dif_pos hm.2.1]
    refine ⟨by grind, fun h' => (h' hi).elim, fun _ => ⟨hr, fun k => ⟨hu k, ?_⟩⟩⟩
    rintro (rfl | rfl); exacts [⟨hi, hi, fun _ => rfl⟩, hm]
  · simp [hi]
lemma PositiveTraceInvolution.fg_adjoin_and_is_transcendence_basis {c : J → Bool ⊕ T → F} {π} (h : PositiveTraceInvolution c π) (c' : J → Bool ⊕ T' → F)
    (a : ∀ i, c' i (.inl true) = 1 → c i (.inl true) = 1 ∧ c' (π i) (.inl true) = 1)
    (b : ∀ i, c' i (.inl false) = c i (.inl false))
    (t : ∀ i j, (∀ k, c' i (.inr k) = c' j (.inr k)) ↔ ∀ k, c i (.inr k) = c j (.inr k)) :
    lifting_coefficient_condition c' ∧ ∀ x : J → V → F, (∀ i j, compatible_rows c' i j → ∀ k, x i k = x j k) ↔
      ∀ i, c' i (.inl true) = 1 → ∀ k, x i k = x (π i) k := by
  have key : ∀ i, c' i (.inl true) = 1 → compatible_rows c' i (π i) ∧ ∀ k, compatible_rows c' i k → k = i ∨ k = π i := by
    intro i hi
    obtain ⟨ci, encard_le_pow_of_inj_on⟩ := a i hi
    obtain ⟨-, hm⟩ := (h i).2.2 ci
    exact ⟨⟨hi, encard_le_pow_of_inj_on, (t _ _).2 ((hm _).2 (.inr rfl)).2.2⟩,
      fun k hk => (hm k).1 ⟨ci, (a k hk.2.1).1, (t i k).1 hk.2.2⟩⟩
  refine ⟨fun i hi =>
      ⟨π i, (key i hi).1, by rw [b, b]; exact ((h i).2.2 (a i hi).1).1, (key i hi).2⟩,
    fun x => ⟨fun hx i hi => hx i _ (key i hi).1, fun hx i j hm k => ?_⟩⟩
  rcases (key i hm.1).2 j hm with rfl | rfl
  exacts [rfl, hx i hm.1 k]

lemma selected_coordinate_lift {K : Type} [Fintype K] {I : K → Type} (y : ∀ κ, I κ × ((Bool ⊕ T) ⊕ V) → F)
    (y' : J × ((Bool ⊕ T') ⊕ V) → F) (ν : ∀ κ, I κ → J)
    (h0 : ∀ j, y' (j, .inl (.inl true)) = 1 → ∃ κ i, y κ (i, .inl (.inl true)) = 1 ∧ ν κ i = j)
    (h : ∀ κ i, y κ (i, .inl (.inl true)) = 1 →
      (∀ b, y' (ν κ i, .inl (.inl b)) = y κ (i, .inl (.inl b))) ∧
      (∀ k, y' (ν κ i, .inr k) = y κ (i, .inr k)) ∧
      (∀ κ' j, compatible_rows (fun j k => y' (j, .inl k)) (ν κ i) (ν κ' j) → κ = κ') ∧
      ∀ j, y κ (j, .inl (.inl true)) = 1 → (ν κ i = ν κ j → i = j) ∧
        ((∀ k, y' (ν κ i, .inl (.inr k)) = y' (ν κ j, .inl (.inr k))) ↔
          ∀ k, y κ (i, .inl (.inr k)) = y κ (j, .inl (.inr k)))) :
    IntegralFieldRealization y' = ∏ κ, IntegralFieldRealization (y κ) := by
  have shifted_commutator_sandwich_eq_zero : ∀ κ i j, compatible_rows (fun j k => y κ (j, .inl k)) i j →
      compatible_rows (fun j k => y' (j, .inl k)) (ν κ i) (ν κ j) := fun κ i j ⟨hi, hj, ht⟩ =>
    ⟨((h κ i hi).1 true).trans hi, ((h κ j hj).1 true).trans hj, ((h κ i hi).2.2.2 j hj).2.2 ht⟩
  have mul_106 : ∀ κ i m, y κ (i, .inl (.inl true)) = 1 → compatible_rows (fun j k => y' (j, .inl k)) (ν κ i) m →
      ∃ j, ν κ j = m ∧ compatible_rows (fun j k => y κ (j, .inl k)) i j := by
    intro κ i m hi hm
    obtain ⟨κ', j, hj, rfl⟩ := h0 m hm.2.1
    obtain rfl := (h κ i hi).2.2.1 κ' j hm
    exact ⟨j, rfl, hi, hj, ((h _ i hi).2.2.2 j hj).2.1 hm.2.2⟩
  simp only [IntegralFieldRealization, prod_indicator_eq_indicator_forall]
  refine indicator_congr ⟨fun ⟨wed_100, hc⟩ κ => ⟨fun i hi => ?_, fun i j hm k => ?_⟩,
    fun H => ⟨fun m hm => ?_, fun m l hm k => ?_⟩⟩
  · obtain ⟨m, hm, hr, hu⟩ := wed_100 _ (((h κ i hi).1 true).trans hi)
    obtain ⟨j, rfl, hij⟩ := mul_106 κ i m hi hm
    refine ⟨j, hij, by simpa [(h κ i hi).1, (h κ j hij.2.1).1] using hr,
      fun l hl => (hu _ (shifted_commutator_sandwich_eq_zero κ i l hl)).imp ((h κ l hl.2.1).2.2.2 i hi).1
        ((h κ l hl.2.1).2.2.2 j hij.2.1).1⟩
  · simpa [(h κ i hm.1).2.1, (h κ j hm.2.1).2.1] using hc _ _ (shifted_commutator_sandwich_eq_zero κ i j hm) k
  · obtain ⟨κ, i, hi, rfl⟩ := h0 m hm
    obtain ⟨j, hij, hr, hu⟩ := (H κ).1 i hi
    refine ⟨_, shifted_commutator_sandwich_eq_zero κ i j hij,
      by simpa [(h κ i hi).1, (h κ j hij.2.1).1] using hr, fun l hl => ?_⟩
    obtain ⟨j', rfl, hj'⟩ := mul_106 κ i l hi hl
    exact (hu j' hj').imp (congrArg (ν κ)) (congrArg (ν κ))
  · obtain ⟨κ, i, hi, rfl⟩ := h0 m hm.1
    obtain ⟨j, rfl, hij⟩ := mul_106 κ i l hi hm
    simpa [(h κ i hi).2.1, (h κ j hij.2.1).2.1] using (H κ).2 i j hij k

variable [Fintype J] {π : J → J} {R : J → Prop}
  (h : ∀ j, π (π j) = j ∧ (π j = j → R j) ∧ (π j ≠ j → (R (π j) ↔ ¬ R j)))
include h
@[to_additive] lemma prod_pair {M : Type} [CommMonoid M] (g : J → M) :
    ∏ j, g j = ∏ j : {j // R j}, (g j * if π j = j then 1 else g (π j)) := by
  rw [← prod_subtype _ mem_filter_univ fun j => g j * if π j = j then 1 else g (π j),
    prod_mul_distrib,
    ← prod_filter_mul_prod_filter_not univ R]
  congr 1
  rw [prod_ite, prod_const_one, one_mul, filter_filter]
  refine prod_nbij' π π ?_ ?_ ?_ ?_ ?_ <;> intro a <;> simp only [mem_filter_univ] <;> grind
lemma factorial_mem_prime_of_log_norm_bound [Fintype V] (f : J → V → DifferentialHeightData) : ∑ u : J → V, algebraic_independent_of_adjoin_eq_top (∀ j, u j = u (π j)) * ∏ j, f j (u j) =
    ∏ j : {j // R j}, ∑ v, f j v * if π j = j then 1 else f (π j) v := by
  have hρ : ∀ j, R (if R j then j else π j) := fun j => by have := h j; grind
  rw [Fintype.prod_sum]
  simp only [algebraic_independent_of_adjoin_eq_top, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  refine sum_nbij' (fun u j => u j) (fun w j => w ⟨_, hρ j⟩) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro w _
    simp only [mem_filter_univ]
    intro j
    congr 2
    grind
  · intro u hu
    simp only [mem_filter_univ] at hu
    funext j
    split_ifs <;> grind
  · intro w _
    funext j
    simp [j.2]
  · intro u hu
    simp only [mem_filter_univ] at hu
    rw [prod_pair h]
    simp only [← hu]

end

end
end Ari_102.PolynomialEliminationData
