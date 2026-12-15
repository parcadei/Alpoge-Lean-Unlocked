module

public import P.ExistsUniformTraceBound_M88266
public import P.ExistsCombinedThetaData_M77173
public import Mathlib.Data.Fintype.Sort

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteFamilies_6
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {I I' PrimeAdicLiftingHypotheses Kv : Type} {n : ℕ}

def CompatibleRealComplexCoordinates (X : I → PrimeAdicLiftingHypotheses ⊕ Option Kv → F) : Prop :=
  ∀ p q, X p (.inr none) = 1 → X q (.inr none) = 1 → (∀ t, X p (.inl t) = X q (.inl t)) →
    ∀ k, X p (.inr k) = X q (.inr k)

def SplitLieQuotient [LT I] (T : PrimeAdicLiftingHypotheses → Prop) (X : I → PrimeAdicLiftingHypotheses ⊕ Option Kv → F) : Prop :=
  ∀ p q u, p < q → q < u → X p (.inr none) = 1 → X q (.inr none) = 1 → X u (.inr none) = 1 →
  (∀ t, T t → X p (.inl t) = X u (.inl t)) → ∀ t, T t → X p (.inl t) = X q (.inl t)

def valuation_specialization (X : Fin (n + 1) → PrimeAdicLiftingHypotheses ⊕ Option Kv → F) : Fin (n + 1) → Fin (n + 1) :=
  Fin.induction 0 fun p l => if X p.succ (.inr none) = 1 then p.succ else l

section
variable (X : Fin (n + 1) → PrimeAdicLiftingHypotheses ⊕ Option Kv → F)

lemma valuation_specialization_zero : valuation_specialization X 0 = 0 := rfl
lemma valuation_specialization_succ (p : Fin n) :
    valuation_specialization X p.succ = if X p.succ (.inr none) = 1 then p.succ else valuation_specialization X p.castSucc := rfl

lemma valuation_specialization_spec (q : Fin (n + 1)) :
    valuation_specialization X q ≤ q ∧ ∀ p ≤ q, X p (.inr none) = 1 → p ≤ valuation_specialization X q ∧ X (valuation_specialization X q) (.inr none) = 1 := by
  induction q using Fin.induction with
  | zero => simp [valuation_specialization_zero, Fin.le_zero_iff]
  | succ q ih =>
    rw [valuation_specialization_succ]
    split_ifs with hq
    · exact ⟨le_rfl, fun p hp _ => ⟨hp, hq⟩⟩
    · exact ⟨ih.1.trans Fin.castSucc_lt_succ.le, fun p hp h =>
        ih.2 p (Fin.le_castSucc_iff.2 (hp.lt_of_ne fun e => hq (e ▸ h))) h⟩

def SquareCornerBounds : Prop := ∀ p : Fin n, CompatibleRealComplexCoordinates fun c : Bool => X (cond c p.succ (valuation_specialization X p.castSucc))

lemma generator_bound_iff_product_le (c : SplitLieQuotient (fun _ => True) X) : SquareCornerBounds X ↔ CompatibleRealComplexCoordinates X := by
  refine ⟨fun h => ?_, fun h p a b => h _ _⟩
  suffices key : ∀ q p, p ≤ q → X p (.inr none) = 1 → X q (.inr none) = 1 →
      (∀ t, X p (.inl t) = X q (.inl t)) → ∀ k, X p (.inr k) = X q (.inr k) from
    fun p q hp hq ht k => (le_total p q).elim (key q p · hp hq ht k)
      fun e => (key p q e hq hp (fun t => (ht t).symm) k).symm
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    intro p hpq hp hq ht k
    obtain rfl | hlt := hpq.eq_or_lt
    · rfl
    obtain rfl | ⟨q, rfl⟩ := Fin.eq_zero_or_eq_succ q
    · simp at hlt
    obtain ⟨mat_106, hl⟩ := (valuation_specialization_spec X q.castSucc).2 p (Fin.le_castSucc_iff.2 hlt) hp
    have hlq := (valuation_specialization_spec X q.castSucc).1.trans_lt Fin.castSucc_lt_succ
    have hk t : X p (.inl t) = X (valuation_specialization X q.castSucc) (.inl t) :=
      mat_106.eq_or_lt.elim (· ▸ rfl) fun e => c p _ _ e hlq hp hl hq (fun t _ => ht t) t trivial
    exact (ih _ hlq p mat_106 hp hl hk k).trans
      (h q false true hl hq (fun t => (hk t).symm.trans (ht t)) k)

lemma exists_conditional_update (U : Fin (n + 1) → PrimeAdicLiftingHypotheses ⊕ Option Kv → F) :
    (∀ p, U p = X (valuation_specialization X p)) ↔ U 0 = X 0 ∧ ∀ (p : Fin n) i,
    (X p.succ (.inr none) = 1 → U p.succ i = X p.succ i) ∧
      (X p.succ (.inr none) ≠ 1 → U p.succ i = U p.castSucc i) := by
  refine ⟨fun h => by simp +contextual [h, valuation_specialization_succ, valuation_specialization_zero], fun ⟨h0, hs⟩ p => ?_⟩
  induction p using Fin.induction with
  | zero => exact h0
  | succ p ih =>
    funext i
    rw [valuation_specialization_succ]
    split_ifs with hp <;> simp [hs, hp, ih]
end

variable [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv]

lemma exists_finite_indicator_representation {ι : Type} (u : Bool → PrimeAdicLiftingHypotheses ⊕ Option Kv → ι) :
    differential_data_joint_weight_filtration (10 ^ 6 * (card PrimeAdicLiftingHypotheses + card Kv + 2)) fun x => algebraic_independent_of_adjoin_eq_top (CompatibleRealComplexCoordinates fun c i => x (u c i)) := by
  refine growth_le_of_power_bound (joint_weight_filtration_congr (finite_configuration_condition_holds_2 _ _ _ _ (depends_on_one_coordinate.exists_complex_lattice_realization (u true (.inr none))) <|
    finite_configuration_condition_holds_2 _ _ _ _ (depends_on_one_coordinate.exists_complex_lattice_realization (u false (.inr none))) <|
    joint_weight_filtration_reindex (joint_filtration_of_card_le (σ := 1) (by simp)) fun p => u p.1 p.2) fun x => ?_) (by simp; omega)
  split_ifs <;> simp_all [CompatibleRealComplexCoordinates, Deduction_1]

lemma residual_independence_height_bound : differential_data_joint_weight_filtration (10 ^ 7 * ((n + 1) * (card PrimeAdicLiftingHypotheses + card Kv + 1)))
    fun x : Fin (n + 1) × (PrimeAdicLiftingHypotheses ⊕ Option Kv) → F => algebraic_independent_of_adjoin_eq_top (SquareCornerBounds x.curry) := by
  refine growth_le_of_power_bound (joint_weight_of_graph (B := Fin (n + 1) × (PrimeAdicLiftingHypotheses ⊕ Option Kv))
    (joint_weight_filtration_and (joint_weight_filtration_and (joint_weight_eq_indicator (f := fun y i => y (.inr (0, i))) (g := fun y i => y (.inl (0, i)))
      (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (joint_weight_filtration_forall fun p : Fin n => joint_weight_filtration_forall fun i =>
        joint_weight_filtration_and (joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (.inl (p.succ, .inr none))) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr (p.succ, i)))
          (depends_on_one_coordinate.exists_complex_lattice_realization (.inl (p.succ, i))) fun a b c => a = 1 → b = c)
        (joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (.inl (p.succ, .inr none))) (depends_on_one_coordinate.exists_complex_lattice_realization (.inr (p.succ, i)))
          (depends_on_one_coordinate.exists_complex_lattice_realization (.inr (p.castSucc, i))) fun a b c => a ≠ 1 → b = c)))
      (joint_weight_filtration_forall fun p : Fin n => exists_finite_indicator_representation fun c i => cond c (.inl (p.succ, i)) (.inr (p.castSucc, i))))
    (fun x pi => x (valuation_specialization x.curry pi.1, pi.2)) fun x b => ?_) ?_
  · have e := exists_conditional_update x.curry b.curry
    constructor
    · rintro ⟨h1, h2⟩
      obtain rfl : b = _ := funext fun pi => congrFun (e.2 h1 pi.1) pi.2
      exact ⟨rfl, fun p => by simpa [CompatibleRealComplexCoordinates] using h2 p⟩
    · rintro ⟨rfl, h⟩
      exact ⟨e.1 fun p => rfl, fun p => by simpa [CompatibleRealComplexCoordinates] using h p⟩
  · simp
    nlinarith

lemma exists_admissible_scalar_map [Fintype I] [LinearOrder I] [Nonempty I] : ∃ Φ : (I × (PrimeAdicLiftingHypotheses ⊕ Option Kv) → F) → DifferentialHeightData,
    differential_data_joint_weight_filtration (10 ^ 7 * (card I * (card PrimeAdicLiftingHypotheses + card Kv + 1))) Φ ∧ (∀ x, is_admissible_scalar (Φ x)) ∧
    ∀ x, SplitLieQuotient (fun _ => True) x.curry → Φ x = algebraic_independent_of_adjoin_eq_top (CompatibleRealComplexCoordinates x.curry) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := I))
  let o := monoEquivOfFin I hn
  rw [hn]
  refine ⟨_, joint_weight_filtration_reindex residual_independence_height_bound (Prod.map o id), fun _ => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _,
    fun x hx => indicator_congr ?_⟩
  exact (generator_bound_iff_product_le (fun p k => x (o p, k)) fun p q u h h' =>
    hx _ _ _ (o.lt_iff_lt.2 h) (o.lt_iff_lt.2 h')).trans
    ⟨fun H p q => by simpa using H (o.symm p) (o.symm q), fun H p q => H (o p) (o q)⟩

end
end Ari_102.PolynomialEliminationData.FiniteFamilies_6
