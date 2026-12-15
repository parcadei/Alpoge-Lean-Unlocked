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
def weighted_complex_coordinate_condition : Prop := ∃ c, ∀ (J Kv : Type) [Fintype J] [Fintype Kv] (i a k : ℕ), card J ≤ 2 ^ i * a → a ≤ 2 ^ k →
  ∃ (J' : Type) (_ : Fintype J') (ν : (J → F) → J → J'), card J' ≤ c * (i + 1) * a ∧
  (∀ S, wt S ≤ a → Set.InjOn (ν S) {j | S j = 1}) ∧
  joint_weight_filtration (c * (i + 1) * (2 ^ i * a) * (card Kv + k + i + 1)) fun x : J ⊕ (J ⊕ J') × Kv → F =>
    algebraic_independent_of_adjoin_eq_top (wt (fun j => x (.inl j)) ≤ a ∧ ∀ p k, x (.inr (.inr p, k)) =
      ∑ j, algebraic_independent_of_adjoin_eq_top (x (.inl j) = 1 ∧ ν (fun j => x (.inl j)) j = p) * x (.inr (.inl j, k)))
section
variable {J J' T T' V : Type}

def PositiveTraceInvolution (c : J → Bool ⊕ T → F) (π : J → J) : Prop := ∀ i, π (π i) = i ∧ (c i (.inl true) ≠ 1 → π i = i) ∧
  (c i (.inl true) = 1 → c i (.inl false) ≠ c (π i) (.inl false) ∧ ∀ k, compatible_rows c i k ↔ k = i ∨ k = π i)
lemma exi_104 (c : J → Bool ⊕ T → F) : ∃ π, lifting_coefficient_condition c → PositiveTraceInvolution c π := by
  by_cases h : lifting_coefficient_condition c
  swap; · exact ⟨id, (absurd · h)⟩
  choose π a b e using h
  refine ⟨fun i => if h : _ then π i h else i, fun _ i => ?_⟩
  by_cases h : c i (.inl true) = 1
  swap; · simp [h]
  have m := a i h
  simp only [dif_pos h, dif_pos m.2.1]
  refine ⟨((e _ m.2.1 i ⟨m.2.1, h, fun k => (m.2.2 k).symm⟩).resolve_left fun o => b i h (by rw [← o])).symm,
    (absurd h ·), fun _ => ⟨b i h, fun k => ⟨e i h k, ?_⟩⟩⟩
  rintro (rfl | rfl); exacts [⟨h, h, fun _ => rfl⟩, m]
lemma PositiveTraceInvolution.fg_adjoin_and_is_transcendence_basis {c : J → Bool ⊕ T → F} {π} (h : PositiveTraceInvolution c π) (c' : J → Bool ⊕ T' → F)
    (a : ∀ i, c' i (.inl true) = 1 → c i (.inl true) = 1 ∧ c' (π i) (.inl true) = 1)
    (b : ∀ i, c' i (.inl false) = c i (.inl false))
    (t : ∀ i j, (∀ k, c' i (.inr k) = c' j (.inr k)) ↔ ∀ k, c i (.inr k) = c j (.inr k)) : lifting_coefficient_condition c' ∧ ∀ x : J → V → F,
    (∀ i j, compatible_rows c' i j → ∀ k, x i k = x j k) ↔ ∀ i, c' i (.inl true) = 1 → ∀ k, x i k = x (π i) k := by
  have shifted_commutator_sandwich_eq_zero : ∀ i, c' i (.inl true) = 1 → compatible_rows c' i (π i) := fun i m =>
    ⟨m, (a i m).2, (t ..).2 ((((h i).2.2 (a i m).1).2 _).2 (.inr rfl)).2.2⟩
  have mul_106 : ∀ i k, compatible_rows c' i k → k = i ∨ k = π i := fun i k m =>
    (((h i).2.2 (a i m.1).1).2 _).1 ⟨(a i m.1).1, (a k m.2.1).1, (t ..).1 m.2.2⟩
  refine ⟨fun i m => ⟨_, shifted_commutator_sandwich_eq_zero i m, by rw [b, b]; exact ((h i).2.2 (a i m).1).1, mul_106 i⟩,
    fun x => ⟨fun e i m => e _ _ (shifted_commutator_sandwich_eq_zero i m), fun e i j m => ?_⟩⟩
  rcases mul_106 i j m with rfl | rfl; exacts [fun _ => rfl, e i m.1]

lemma selected_coordinate_lift {K : Type} [Fintype K] {I : K → Type} (y : ∀ κ, I κ × ((Bool ⊕ T) ⊕ V) → F) (y' : J × ((Bool ⊕ T') ⊕ V) → F)
    (ν : ∀ κ, I κ → J) (h0 : ∀ j, y' (j, .inl (.inl true)) = 1 → ∃ κ i, y κ (i, .inl (.inl true)) = 1 ∧ ν κ i = j)
    (h : ∀ κ i, y κ (i, .inl (.inl true)) = 1 → (∀ b, y' (ν κ i, .inl (.inl b)) = y κ (i, .inl (.inl b))) ∧
      (∀ k, y' (ν κ i, .inr k) = y κ (i, .inr k)) ∧ (∀ κ' j, compatible_rows (fun j k => y' (j, .inl k)) (ν κ i) (ν κ' j) → κ = κ') ∧
      ∀ j, y κ (j, .inl (.inl true)) = 1 → (ν κ i = ν κ j → i = j) ∧ ((∀ k, y' (ν κ i, .inl (.inr k)) =
        y' (ν κ j, .inl (.inr k))) ↔ ∀ k, y κ (i, .inl (.inr k)) = y κ (j, .inl (.inr k)))) : IntegralFieldRealization y' = ∏ κ, IntegralFieldRealization (y κ) := by
  have shifted_commutator_sandwich_eq_zero : ∀ κ i j, compatible_rows (fun j k => y κ (j, .inl k)) i j → compatible_rows (fun j k => y' (j, .inl k)) (ν κ i) (ν κ j) :=
    fun κ i j m => ⟨((h κ i m.1).1 _).trans m.1, ((h κ j m.2.1).1 _).trans m.2.1, ((h κ i m.1).2.2.2 j m.2.1).2.2 m.2.2⟩
  have mul_106 : ∀ κ i j, y κ (i, .inl (.inl true)) = 1 → compatible_rows (fun j k => y' (j, .inl k)) (ν κ i) j →
      ∃ k, ν κ k = j ∧ compatible_rows (fun j k => y κ (j, .inl k)) i k := fun κ i j a m => by
    obtain ⟨κ', k, b, rfl⟩ := h0 j m.2.1
    obtain rfl := (h κ i a).2.2.1 _ _ m
    exact ⟨k, rfl, a, b, ((h κ i a).2.2.2 k b).2.1 m.2.2⟩
  simp only [IntegralFieldRealization, prod_indicator_eq_indicator_forall]
  refine indicator_congr ⟨fun H κ => ⟨fun i a => ?_, fun i j m k => ?_⟩, fun H => ⟨fun i b => ?_, fun i j n k => ?_⟩⟩
  · obtain ⟨j, n, r, u⟩ := H.1 (ν κ i) (((h κ i a).1 _).trans a)
    obtain ⟨j, rfl, m⟩ := mul_106 κ i j a n
    exact ⟨j, m, by simpa only [(h κ i a).1, (h κ j m.2.1).1] using r, fun k e => (u _ (shifted_commutator_sandwich_eq_zero κ i k e)).imp
      ((h κ k e.2.1).2.2.2 i a).1 ((h κ k e.2.1).2.2.2 j m.2.1).1⟩
  · simpa only [(h κ i m.1).2.1, (h κ j m.2.1).2.1] using H.2 _ _ (shifted_commutator_sandwich_eq_zero κ i j m) k
  · obtain ⟨κ, i, a, rfl⟩ := h0 i b
    obtain ⟨j, m, r, u⟩ := (H κ).1 i a
    refine ⟨_, shifted_commutator_sandwich_eq_zero κ i j m, by simpa only [(h κ i a).1, (h κ j m.2.1).1] using r, fun k n => ?_⟩
    obtain ⟨k, rfl, e⟩ := mul_106 κ i k a n
    exact (u k e).imp (congrArg _) (congrArg _)
  · obtain ⟨κ, i, a, rfl⟩ := h0 i n.1
    obtain ⟨j, rfl, m⟩ := mul_106 κ i j a n
    simpa only [(h κ i m.1).2.1, (h κ j m.2.1).2.1] using (H κ).2 _ _ m k

variable [Fintype J] {π : J → J} {R : J → Prop} (h : ∀ j, π (π j) = j ∧ (π j = j → R j) ∧ (π j ≠ j → (R (π j) ↔ ¬ R j)))
include h
@[to_additive] lemma prod_pair {M : Type} [CommMonoid M] (g : J → M) :
    ∏ j, g j = ∏ j : {j // R j}, (g j * if π j = j then 1 else g (π j)) := by
  rw [← prod_subtype (univ.filter R) (by simp) fun j => g j * if π j = j then 1 else g (π j), prod_mul_distrib,
    ← prod_filter_mul_prod_filter_not univ R, prod_ite, prod_const_one, one_mul]
  exact congrArg _ (prod_nbij' π π (by simp; grind) (by simp; grind) (by grind) (by grind) (by grind))
lemma factorial_mem_prime_of_log_norm_bound [Fintype V] (f : J → V → DifferentialHeightData) : ∑ u : J → V, algebraic_independent_of_adjoin_eq_top (∀ j, u j = u (π j)) * ∏ j, f j (u j) =
    ∏ j : {j // R j}, ∑ v, f j v * if π j = j then 1 else f (π j) v := by
  rw [← sum_pi_prod_eq_prod_sum]
  refine (sum_of_injOn (fun (v : {j // R j} → V) j => if c : R j then v ⟨j, c⟩ else v ⟨π j, by grind⟩)
    (fun v _ v' _ e => funext fun j => by simpa [j.2] using congrFun e j) (by simp) (fun u _ n => ?_) fun v _ => ?_).symm
  · exact mul_eq_zero_of_left (indicator_eq_zero_of_not fun e => n ⟨fun j => u j, by simp, funext fun j => by grind⟩) _
  · rw [prod_pair h, indicator_congr (iff_true_intro (by grind)), indicator_true, one_mul]
    exact prod_congr rfl fun j _ => by grind

end

end
end Ari_102.PolynomialEliminationData
