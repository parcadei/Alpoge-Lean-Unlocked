module

public import P.AevalPreservesCongruence_M87538
public import P.ExistsCombinedThetaData_M77173

@[expose] public section

namespace Ari_102.PolynomialEliminationData.complex_pair_condition
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {ι I J S N T V R coordinate_bilinear_form PrimeAdicLiftingHypotheses coordinate_lattice_pair : Type}

def combined_coordinate (fa transformed_chart_value : N → F) (tg : N → T → F) (eigenvalue_valuation_eq_of_integral_left_mul : N → V → F) (p : N × ((Bool ⊕ T) ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => cond b (fa p.1) (transformed_chart_value p.1)) (tg p.1)) (eigenvalue_valuation_eq_of_integral_left_mul p.1)
lemma tagged_family_compatibility_1 (fa transformed_chart_value : N → F) (tg : N → T → F) (eigenvalue_valuation_eq_of_integral_left_mul : N → V → F) :
    IntegralFieldRealization (combined_coordinate fa transformed_chart_value tg eigenvalue_valuation_eq_of_integral_left_mul) = algebraic_independent_of_adjoin_eq_top (tagged_family_compatible (fun n => fa n = 1) transformed_chart_value tg eigenvalue_valuation_eq_of_integral_left_mul) := field_realization_eq_coordinates _
lemma coordinate_dependency_compatibility {fa transformed_chart_value : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {eigenvalue_valuation_eq_of_integral_left_mul : (ι → F) → N → V → F}
    (h1 : ∀ n, depends_on_one_coordinate (fa · n)) (h2 : ∀ n, depends_on_one_coordinate (transformed_chart_value · n)) (h3 : ∀ n k, depends_on_one_coordinate (tg · n k)) (h4 : ∀ n k, depends_on_one_coordinate (eigenvalue_valuation_eq_of_integral_left_mul · n k)) (p) :
    depends_on_one_coordinate fun x => combined_coordinate (fa x) (transformed_chart_value x) (tg x) (eigenvalue_valuation_eq_of_integral_left_mul x) p := by
  rcases p with ⟨n, ((_ | _) | k) | k⟩
  exacts [h2 n, h1 n, h3 n k, h4 n k]

variable [Fintype I] [Fintype J] [Fintype S] [Fintype N] [Fintype T] [Fintype V] [Fintype R] [Fintype coordinate_bilinear_form] [Fintype PrimeAdicLiftingHypotheses]
  [Fintype coordinate_lattice_pair] {M k b : ℕ}

lemma coordinate_dependence_of_transform {fa transformed_chart_value : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {eigenvalue_valuation_eq_of_integral_left_mul : (ι → F) → N → V → F}
    (h1 : ∀ n, depends_on_one_coordinate (fa · n)) (h2 : ∀ n, depends_on_one_coordinate (transformed_chart_value · n)) (h3 : ∀ n k, depends_on_one_coordinate (tg · n k)) (h4 : ∀ n k, depends_on_one_coordinate (eigenvalue_valuation_eq_of_integral_left_mul · n k))
    (hN : card N ≤ M) (hM : M ≤ 2 ^ k) (hb : card T + card V + 2 * k + 4 ≤ b) :
    joint_weight_filtration (1002 * (M * b ^ 3)) fun x => algebraic_independent_of_adjoin_eq_top (tagged_family_compatible (fun n => fa x n = 1) (transformed_chart_value x) (tg x) (eigenvalue_valuation_eq_of_integral_left_mul x)) := by
  refine ((joint_weight_bound hN hM hb).comp (coordinate_dependency_compatibility h1 h2 h3 h4)).mono ?_ fun x => tagged_family_compatibility_1 ..
  have : (k + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 1002 * (M * b * (k + 1) ^ 2) ≤ 1002 * (M * b * b ^ 2) := by gcongr
    _ = _ := by ring

lemma card_mul_le_mul_cube (h1 : card N ≤ M) {a : ℕ} (h : a ≤ b) : card N * a ≤ M * b ^ 3 :=
  Nat.mul_le_mul h1 (h.trans (Nat.le_self_pow (by omega) b))

def option_value (v : R → F) (o : Option R) : F := o.elim 1 v

def coordinate_evaluation_condition_1 (act : I → F) (ν : I → S) (val : I → R → F) (nm : S → coordinate_bilinear_form → F) (out : S → Option R → F) : Prop :=
  tagged_family_compatible (fun n => Sum.elim act (fun s => out s none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
    (Sum.elim (fun i => nm (ν i)) nm) (Sum.elim val fun s r => out s (some r)) ∧
  ∀ s r, out s none ≠ 1 → out s (some r) = 0

lemma output_condition_iff {act : I → F} {ν : I → S} {val : I → R → F} {nm : S → coordinate_bilinear_form → F} {out : S → Option R → F}
    (hn : nm.Injective) (hν : ∀ i j, act i = 1 → act j = 1 → ν i = ν j → i = j) :
    coordinate_evaluation_condition_1 act ν val nm out ↔ out = aeval_preserves_congruence (act · = 1) ν fun i => option_value (val i) := by
  have pri_108 := fun hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s =>
    fiber_indicator_sum_comparison (G := Unit) (ac := (act · = 1)) (fun _ => ()) id ν (fa := fun _ => act) (fb := fun _ s => out s none)
      (ta := fun _ i => nm (ν i)) (tb := fun _ => nm) (va := fun _ => val) (vb := fun _ s r => out s (some r))
      (by simp) (by simpa using hb) (fun _ _ => rfl) fun i j a b _ e => hν i j a b (hn e)
  constructor
  · rintro ⟨H, Z⟩
    have hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s := fun s => by
      constructor
      · intro a
        obtain ⟨i | s', b, e, r, -⟩ := H (.inr s) a
        exacts [⟨i, b, hn e.symm⟩, absurd rfl r]
      · rintro ⟨i, a, rfl⟩
        obtain ⟨i' | s', b, e, r, -⟩ := H (.inl i) a
        exacts [absurd rfl r, hn e ▸ b]
    refine (masked_extension_iff hν).2 ⟨fun i a => funext ?_, fun s a => funext ?_⟩
    · rintro (_ | r)
      exacts [(hb _).2 ⟨i, a, rfl⟩, (congrFun ((pri_108 hb).1 (fun _ => H) i a) r).symm]
    · rintro (_ | r)
      exacts [(eq_zero_or_one_2 _).resolve_right (a ∘ (hb s).1), Z s r (a ∘ (hb s).1)]
  · intro e
    have hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s := fun s => e ▸ congruence_indicator_eq_one_iff (r := none) (fun _ => rfl) s
    obtain ⟨e1, e2⟩ := (masked_extension_iff hν).1 e
    exact ⟨(pri_108 hb).2 (fun i a => funext fun r => (congrFun (e1 i a) (some r)).symm) (),
      fun s r a => congrFun (e2 s (a ∘ (hb s).2)) _⟩

lemma coordinate_dependence_of_action [Nonempty ι] {act : (ι → F) → I → F} {ν : (ι → F) → I → S} {val : (ι → F) → I → R → F}
    (nm : S → coordinate_bilinear_form → F) {out : (ι → F) → S → Option R → F} (h1 : ∀ i, depends_on_one_coordinate (act · i))
    (h2 : ∀ i t, depends_on_one_coordinate fun x => nm (ν x i) t) (h3 : ∀ i r, depends_on_one_coordinate (val · i r)) (h4 : ∀ s o, depends_on_one_coordinate (out · s o))
    (hN : card I + card S ≤ M) (hM : M ≤ 2 ^ k) (hb : card coordinate_bilinear_form + card R + 2 * k + 4 ≤ b) :
    joint_weight_filtration (1003 * (M * b ^ 3)) fun x => algebraic_independent_of_adjoin_eq_top (coordinate_evaluation_condition_1 (act x) (ν x) (val x) nm (out x)) := by
  refine growth_le_of_power_bound (joint_weight_filtration_and (coordinate_dependence_of_transform (fa := fun x => Sum.elim (act x) fun s => out x s none) ?_ ?_ ?_ ?_ (by simpa) hM hb)
    (joint_weight_filtration_forall fun s => joint_weight_filtration_forall fun r => joint_weight_filtration_ternary (h4 s none) (h4 s (some r)) (h4 s none) fun a b _ => a ≠ 1 → b = 0)) ?_
  · rintro (i | s)
    exacts [h1 i, h4 s none]
  · rintro (i | s) <;> exact .const _
  · rintro (i | s) t
    exacts [h2 i t, .const _]
  · rintro (i | s) r
    exacts [h3 i r, h4 s _]
  · have := card_mul_le_mul_cube (N := S) (M := M) (b := b) (a := card R * 1) (by omega) (by omega)
    omega

def polynomial_variable_condition_1 (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (scaled_pair_sum w : J → coordinate_lattice_pair → F) : Prop :=
  tagged_family_compatible (AdmissibleSubobjectAction c) (coeff_inl_false c) (fun j k => c j (.inr k)) w ∧
    ∀ j t, (¬ AdmissibleSubobjectAction c j → w j t = 0) ∧ (AdmissibleSubobjectAction c j → (coeff_inl_false c j = 0 → w j t = scaled_pair_sum j t))

lemma leading_coordinate_iff_repr {c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F} {scaled_pair_sum w : J → coordinate_lattice_pair → F} : polynomial_variable_condition_1 c scaled_pair_sum w ↔ w = lead c scaled_pair_sum ∧ lifting_coefficient_condition c := by
  rw [polynomial_variable_condition_1, tagged_family_compatibility_iff]
  constructor
  · rintro ⟨⟨h, H⟩, Z⟩
    refine ⟨funext₂ fun j t => ?_, h⟩
    by_cases a : AdmissibleSubobjectAction c j
    · rw [lead, ite_eq_left a, ← (Z _ t).2 (admissible_action_shift h a) (indexed_coeff_shift_eq_zero h a)]
      rcases tower_index_alternative (c := c) j with e | e <;> rw [e]
      exact congrFun (H j a) t
    · rw [lead, ite_eq_right a]
      exact (Z j t).1 a
  · rintro ⟨rfl, h⟩
    refine ⟨⟨h, fun i a => ?_⟩, fun j t => ⟨fun a => ?_, fun a r => ?_⟩⟩
    · simp only [lead, ite_eq_left a, ite_eq_left (admissible_action_weighted_submodule h a), tower_invariant_of_admissible_action h a]
    · simp only [lead, ite_eq_right a, Pi.zero_apply]
    · simp only [lead, ite_eq_left a, algebraic_dependence_over_tower, ite_eq_left r]

lemma tagged_family_size_bound {c : (ι → F) → J → Bool ⊕ PrimeAdicLiftingHypotheses → F} {scaled_pair_sum w : (ι → F) → J → coordinate_lattice_pair → F} (h1 : ∀ j t, depends_on_one_coordinate (c · j t))
    (h2 : ∀ j t, depends_on_one_coordinate (scaled_pair_sum · j t)) (h3 : ∀ j t, depends_on_one_coordinate (w · j t)) (hN : card J ≤ M) (hM : M ≤ 2 ^ k)
    (hb : card PrimeAdicLiftingHypotheses + card coordinate_lattice_pair + 2 * k + 4 ≤ b) :
    joint_weight_filtration (1131 * (M * b ^ 3)) fun x => algebraic_independent_of_adjoin_eq_top (polynomial_variable_condition_1 (c x) (scaled_pair_sum x) (w x)) := by
  refine growth_le_of_power_bound (joint_weight_filtration_and (coordinate_dependence_of_transform (fun j => h1 j _) (fun j => h1 j _) (fun j t => h1 j _) h3 hN hM hb)
    (joint_weight_filtration_forall fun j => joint_weight_filtration_forall fun t => joint_weight_filtration_and
      (joint_weight_filtration_ternary (h1 j (.inl true)) (h3 j t) (h3 j t) fun a b _ => ¬ a = 1 → b = 0)
      (joint_filtration_four_inputs (h1 j (.inl true)) (h1 j (.inl false)) (h3 j t) (h2 j t) fun a r p q => a = 1 → (r = 0 → p = q)))) ?_
  have := card_mul_le_mul_cube (N := J) (M := M) (b := b) (a := card coordinate_lattice_pair) hN (by omega)
  rw [← mul_assoc (card J)]
  omega

def finite_family_condition_3 : Prop := ∀ (J PrimeAdicLiftingHypotheses Kg : Type) [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kg] (σ η : ℕ), card J ≤ 2 ^ σ → η ≤ σ →
    ∃ col : (J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) → F) → J × Fin η → F,
      Mie_100 (10 ^ 12 * card J * (card PrimeAdicLiftingHypotheses + card Kg + σ + 1) ^ 5) col ∧ ∀ c, lifting_coefficient_condition (fun j k => c (j, .inl k)) →
        (∀ i j, compatible_rows (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
          2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η

def IndexedClassPresentation {A B : Type} (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (γ : J → A) (nm : J → B) : Prop :=
  ∀ i j, AdmissibleSubobjectAction c i → AdmissibleSubobjectAction c j → γ i = γ j → coeff_inl_false c i = coeff_inl_false c j → nm i = nm j → i = j

lemma eq_of_injective_labels {η : ℕ} {A B : Finset J} (nm : J → modular_matrix_space η) (h : 2 ^ η * #A < #B + 2 ^ η)
    (hn : ∀ i ∈ B, ∀ j ∈ B, nm i = nm j → i = j) {i j : J} (hi : i ∈ A) (hj : j ∈ A) : i = j := by
  have k : #B ≤ 2 ^ η := (card_le_card_of_injOn nm (fun _ _ => mem_univ _) hn).trans (by simp)
  have := Nat.lt_of_mul_lt_mul_left (h.trans_le (show _ ≤ 2 ^ η * 2 by omega))
  exact card_le_one.1 (Nat.le_of_lt_succ this) i hi j hj

lemma exists_modular_matrix_encoding (hc : finite_family_condition_3) (J PrimeAdicLiftingHypotheses Kg : Type) [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kg] {σ η : ℕ}
    (blo_104 : card J ≤ 2 ^ σ) (hη : η ≤ σ) : ∃ col : (J → Bool ⊕ PrimeAdicLiftingHypotheses → F) → (J → Kg → F) → J → modular_matrix_space η,
      (∀ (ι : Type) (c : (ι → F) → J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (γ : (ι → F) → J → Kg → F) (o : (ι → F) → J → modular_matrix_space η),
        (∀ j t, depends_on_one_coordinate (c · j t)) → (∀ j t, depends_on_one_coordinate (γ · j t)) → (∀ j t, depends_on_one_coordinate (o · j t)) →
        joint_weight_filtration (10 ^ 12 * card J * (card PrimeAdicLiftingHypotheses + card Kg + σ + 1) ^ 5) fun x => algebraic_independent_of_adjoin_eq_top (o x = col (c x) (γ x))) ∧
      ∀ c γ, lifting_coefficient_condition c → (∀ i, AdmissibleSubobjectAction c i → col c γ (subobject_of_weighted_submodule c i) = col c γ i) ∧
        ∀ nm : J → modular_matrix_space η, IndexedClassPresentation c γ nm → IndexedClassPresentation c γ (col c γ) := by
  obtain ⟨col, h1, h2⟩ := hc J PrimeAdicLiftingHypotheses Kg σ η blo_104 hη
  refine ⟨fun c γ j t => col (fun p => p.2.elim (c p.1) (γ p.1)) (j, t), fun ι c γ o l1 exists_square_decomposition_of_quartic exi_119 => ?_, fun c γ h => ?_⟩
  · refine (joint_weight_filtration.comp h1 (g := fun x => Sum.elim (fun p => p.2.elim (c x p.1) (γ x p.1)) fun p => o x p.1 p.2) ?_).mono
      le_rfl fun x => indicator_congr ?_
    · rintro (⟨j, t | t⟩ | ⟨j, t⟩)
      exacts [l1 j t, exists_square_decomposition_of_quartic j t, exi_119 j t]
    · simp only [Sum.elim_inl, Sum.elim_inr, funext_iff, Prod.forall]
  · obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := h2 (fun p => p.2.elim (c p.1) (γ p.1)) h
    refine ⟨fun i a => funext fun t => (shifted_commutator_sandwich_eq_zero i _ (compatible_rows_of_admissible_action h a) t).symm, fun nm hn i j a b e r m => ?_⟩
    refine eq_of_injective_labels nm (mul_106 (γ i) (fun t => col (fun p => p.2.elim (c p.1) (γ p.1)) (i, t)) (coeff_inl_false c i))
      (fun p hp q hq e => ?_) (mem_filter.2 ⟨mem_univ _, ⟨a, rfl, fun _ => rfl⟩, fun _ => rfl⟩)
      (mem_filter.2 ⟨mem_univ _, ⟨b, r.symm, fun t => (congrFun e t).symm⟩, fun t => (congrFun m t).symm⟩)
    obtain ⟨-, p1, p2, projection_eq_of_bracket_eq_zero⟩ := mem_filter.1 hp
    obtain ⟨-, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := mem_filter.1 hq
    exact hn p q p1 bracket_quadratic_form_le (funext fun t => (projection_eq_of_bracket_eq_zero t).trans (eva_104 t).symm) (p2.trans definable_formula_exists_arrays.symm) e

def flatten_block_vector {a η : ℕ} (s : modular_matrix_space a × F × modular_matrix_space η) : Fin a ⊕ Unit ⊕ Fin η → F :=
  Sum.elim s.1 (Sum.elim (fun _ => s.2.1) s.2.2)
lemma flatten_block_vector_injective {a η : ℕ} : Function.Injective (flatten_block_vector (a := a) (η := η)) := fun s s' e =>
  Prod.ext (funext fun t => congrFun e (.inl t))
    (Prod.ext (congrFun e (.inr (.inl ()))) (funext fun t => congrFun e (.inr (.inr t))))
lemma depends_on_one_coordinate_combination {a η : ℕ} {g : (ι → F) → modular_matrix_space a} {r : (ι → F) → F} {m : (ι → F) → modular_matrix_space η} (hg : ∀ t, depends_on_one_coordinate (g · t))
    (hr : depends_on_one_coordinate r) (hm : ∀ t, depends_on_one_coordinate (m · t)) (t) : depends_on_one_coordinate fun x => flatten_block_vector (g x, r x, m x) t := by
  rcases t with t | t | t
  exacts [hg t, hr, hm t]

def correspondence_growth_conditions {η : ℕ} (nm w : modular_matrix_space η) (r : Bool × Fin η) : F := cond r.1 (w r.2) (nm r.2)
lemma depends_on_one_coordinate_pair {η : ℕ} {nm w : (ι → F) → modular_matrix_space η} (hn : ∀ t, depends_on_one_coordinate (nm · t)) (hw : ∀ t, depends_on_one_coordinate (w · t)) (r) :
    depends_on_one_coordinate fun x => correspondence_growth_conditions (nm x) (w x) r := by
  rcases r with ⟨_ | _, t⟩
  exacts [hn t, hw t]

end
end Ari_102.PolynomialEliminationData.complex_pair_condition
