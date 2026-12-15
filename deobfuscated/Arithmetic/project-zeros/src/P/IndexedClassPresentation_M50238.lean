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
    IntegralFieldRealization (combined_coordinate fa transformed_chart_value tg eigenvalue_valuation_eq_of_integral_left_mul) = algebraic_independent_of_adjoin_eq_top (tagged_family_compatible (fun n => fa n = 1) transformed_chart_value tg eigenvalue_valuation_eq_of_integral_left_mul) := by
  exact field_realization_eq_coordinates _
lemma coordinate_dependency_compatibility {fa transformed_chart_value : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {eigenvalue_valuation_eq_of_integral_left_mul : (ι → F) → N → V → F}
    (h1 : ∀ n, depends_on_one_coordinate (fa · n)) (h2 : ∀ n, depends_on_one_coordinate (transformed_chart_value · n)) (h3 : ∀ n k, depends_on_one_coordinate (tg · n k)) (h4 : ∀ n k, depends_on_one_coordinate (eigenvalue_valuation_eq_of_integral_left_mul · n k)) (p) :
    depends_on_one_coordinate fun x => combined_coordinate (fa x) (transformed_chart_value x) (tg x) (eigenvalue_valuation_eq_of_integral_left_mul x) p := by
  obtain ⟨n, ((_ | _) | k) | k⟩ := p
  exacts [h2 n, h1 n, h3 n k, h4 n k]

variable [Fintype I] [Fintype J] [Fintype S] [Fintype N] [Fintype T] [Fintype V] [Fintype R] [Fintype coordinate_bilinear_form] [Fintype PrimeAdicLiftingHypotheses]
  [Fintype coordinate_lattice_pair] {M k b : ℕ}

lemma coordinate_dependence_of_transform {fa transformed_chart_value : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {eigenvalue_valuation_eq_of_integral_left_mul : (ι → F) → N → V → F}
    (h1 : ∀ n, depends_on_one_coordinate (fa · n)) (h2 : ∀ n, depends_on_one_coordinate (transformed_chart_value · n)) (h3 : ∀ n k, depends_on_one_coordinate (tg · n k)) (h4 : ∀ n k, depends_on_one_coordinate (eigenvalue_valuation_eq_of_integral_left_mul · n k))
    (hN : card N ≤ M) (hM : M ≤ 2 ^ k) (hb : card T + card V + 2 * k + 4 ≤ b) :
    joint_weight_filtration (1002 * (M * b ^ 3)) fun x => algebraic_independent_of_adjoin_eq_top (tagged_family_compatible (fun n => fa x n = 1) (transformed_chart_value x) (tg x) (eigenvalue_valuation_eq_of_integral_left_mul x)) := by
  have hk : (k + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hs : M * b * (k + 1) ^ 2 ≤ M * b ^ 3 :=
    calc M * b * (k + 1) ^ 2 ≤ M * b * b ^ 2 := Nat.mul_le_mul_left _ hk
      _ = M * b ^ 3 := by ring
  exact ((joint_weight_bound (J := N) (PrimeAdicLiftingHypotheses := T) (Kv := V) hN hM hb).comp (g := fun x => combined_coordinate (fa x) (transformed_chart_value x) (tg x) (eigenvalue_valuation_eq_of_integral_left_mul x))
    (coordinate_dependency_compatibility h1 h2 h3 h4)).mono (Nat.mul_le_mul_left 1002 hs) fun x => tagged_family_compatibility_1 _ _ _ _

lemma card_mul_le_mul_cube (h1 : card N ≤ M) {a : ℕ} (h : a ≤ b) : card N * a ≤ M * b ^ 3 := by
  exact Nat.mul_le_mul h1 (h.trans (Nat.le_self_pow (by norm_num) b))

private lemma constant_depends_on_one_coordinate [Nonempty ι] (a : F) : depends_on_one_coordinate fun _ : ι → F => a :=
  ⟨Classical.arbitrary ι, fun _ => a, fun _ => rfl⟩

def option_value (v : R → F) (o : Option R) : F := o.elim 1 v

def coordinate_evaluation_condition_1 (act : I → F) (ν : I → S) (val : I → R → F) (nm : S → coordinate_bilinear_form → F) (out : S → Option R → F) : Prop :=
  tagged_family_compatible (fun n => Sum.elim act (fun s => out s none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
    (Sum.elim (fun i => nm (ν i)) nm) (Sum.elim val fun s r => out s (some r)) ∧
  ∀ s r, out s none ≠ 1 → out s (some r) = 0

lemma output_condition_iff {act : I → F} {ν : I → S} {val : I → R → F} {nm : S → coordinate_bilinear_form → F} {out : S → Option R → F}
    (hn : nm.Injective) (hν : ∀ i j, act i = 1 → act j = 1 → ν i = ν j → i = j) :
    coordinate_evaluation_condition_1 act ν val nm out ↔ out = aeval_preserves_congruence (act · = 1) ν fun i => option_value (val i) := by
  have key : (∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s) →
      (coordinate_evaluation_condition_1 act ν val nm out ↔ out = aeval_preserves_congruence (act · = 1) ν fun i => option_value (val i)) := by
    intro hb
    have hp := fiber_indicator_sum_comparison (ac := fun i => act i = 1) (G := Unit) (fun _ => ()) id ν (fa := fun _ => act)
      (fb := fun _ s => out s none) (ta := fun _ i => nm (ν i)) (tb := fun _ => nm) (va := fun _ => val)
      (vb := fun _ s r => out s (some r)) (fun _ n => by simp) (fun _ s => by simpa using hb s) (fun _ _ => rfl)
      (fun i j hi hj _ e => hν i j hi hj (hn e))
    rw [masked_extension_iff hν]
    constructor
    · rintro ⟨hP, int_109⟩
      have h := hp.1 fun _ => hP
      refine ⟨fun i hi => funext fun o => ?_, fun s hs => funext fun o => ?_⟩
      · cases o with
        | none => exact (hb _).2 ⟨i, hi, rfl⟩
        | some r => exact (congrFun (h i hi) r).symm
      · have h1 : out s none ≠ 1 := fun e => hs ((hb s).1 e)
        cases o with
        | none => exact (eq_zero_or_one_2 _).resolve_right h1
        | some r => exact int_109 s r h1
    · rintro ⟨h1, h2⟩
      refine ⟨hp.2 (fun i hi => funext fun r => (congrFun (h1 i hi) (some r)).symm) (), fun s r hs => ?_⟩
      exact congrFun (h2 s fun ⟨i, hi, e⟩ => hs ((hb s).2 ⟨i, hi, e⟩)) (some r)
  constructor
  · intro h
    refine (key fun s => ?_).1 h
    obtain ⟨hP, -⟩ := h
    constructor
    · intro hs
      obtain ⟨j, hj, ht, hr, -, -⟩ := hP (.inr s) hs
      rcases j with i | s'
      · exact ⟨i, hj, hn ht.symm⟩
      · exact absurd rfl hr
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj, ht, hr, -, -⟩ := hP (.inl i) hi
      rcases j with i' | s'
      · exact absurd rfl hr
      · obtain rfl : s' = ν i := hn ht.symm
        exact hj
  · intro h
    refine (key fun s => ?_).2 h
    rw [h]
    exact congruence_indicator_eq_one_iff (ac := fun i => act i = 1) (v := fun i => option_value (val i)) (fun _ => rfl) s

lemma coordinate_dependence_of_action [Nonempty ι] {act : (ι → F) → I → F} {ν : (ι → F) → I → S} {val : (ι → F) → I → R → F}
    (nm : S → coordinate_bilinear_form → F) {out : (ι → F) → S → Option R → F} (h1 : ∀ i, depends_on_one_coordinate (act · i))
    (h2 : ∀ i t, depends_on_one_coordinate fun x => nm (ν x i) t) (h3 : ∀ i r, depends_on_one_coordinate (val · i r)) (h4 : ∀ s o, depends_on_one_coordinate (out · s o))
    (hN : card I + card S ≤ M) (hM : M ≤ 2 ^ k) (hb : card coordinate_bilinear_form + card R + 2 * k + 4 ≤ b) :
    joint_weight_filtration (1003 * (M * b ^ 3)) fun x => algebraic_independent_of_adjoin_eq_top (coordinate_evaluation_condition_1 (act x) (ν x) (val x) nm (out x)) := by
  have hP := coordinate_dependence_of_transform (N := I ⊕ S) (T := coordinate_bilinear_form) (V := R) (M := M) (k := k) (b := b)
    (fa := fun x => Sum.elim (act x) fun s => out x s none) (transformed_chart_value := fun _ => Sum.elim (fun _ => 0) fun _ => 1)
    (tg := fun x => Sum.elim (fun i => nm (ν x i)) nm) (eigenvalue_valuation_eq_of_integral_left_mul := fun x => Sum.elim (val x) fun s r => out x s (some r))
    (by rintro (i | s); exacts [h1 i, h4 s none]) (by rintro (i | s); exacts [constant_depends_on_one_coordinate _, constant_depends_on_one_coordinate _])
    (by rintro (i | s) t; exacts [h2 i t, constant_depends_on_one_coordinate _]) (by rintro (i | s) r; exacts [h3 i r, h4 s (some r)])
    (by rw [Fintype.card_sum]; exact hN) hM hb
  have int_109 : joint_weight_filtration (card S * (card R * 1)) fun x => algebraic_independent_of_adjoin_eq_top (∀ s r, out x s none ≠ 1 → out x s (some r) = 0) :=
    joint_weight_filtration_forall fun s => joint_weight_filtration_forall fun r => joint_weight_filtration_ternary (h4 s none) (h4 s (some r)) (h4 s none) fun a v _ => a ≠ 1 → v = 0
  have hc := card_mul_le_mul_cube (N := S) (M := M) (b := b) (a := card R) (by omega) (by omega)
  exact (joint_weight_filtration_and hP int_109).mono (by nlinarith) fun x => rfl

def polynomial_variable_condition_1 (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (scaled_pair_sum w : J → coordinate_lattice_pair → F) : Prop :=
  tagged_family_compatible (AdmissibleSubobjectAction c) (coeff_inl_false c) (fun j k => c j (.inr k)) w ∧
    ∀ j t, (¬ AdmissibleSubobjectAction c j → w j t = 0) ∧ (AdmissibleSubobjectAction c j → (coeff_inl_false c j = 0 → w j t = scaled_pair_sum j t))

lemma leading_coordinate_iff_repr {c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F} {scaled_pair_sum w : J → coordinate_lattice_pair → F} : polynomial_variable_condition_1 c scaled_pair_sum w ↔ w = lead c scaled_pair_sum ∧ lifting_coefficient_condition c := by
  rw [polynomial_variable_condition_1, tagged_family_compatibility_iff]
  constructor
  · rintro ⟨⟨wed_100, hm⟩, h⟩
    refine ⟨funext fun j => funext fun t => ?_, wed_100⟩
    by_cases a : AdmissibleSubobjectAction c j
    · rw [lead, ite_eq_left a]
      have e : w j = w (algebraic_dependence_over_tower c j) := by
        rcases tower_index_alternative (c := c) j with e | e <;> rw [e]
        exact hm j a
      rw [e]
      exact (h _ t).2 (admissible_action_shift wed_100 a) (indexed_coeff_shift_eq_zero wed_100 a)
    · rw [lead, ite_eq_right a]
      exact (h j t).1 a
  · rintro ⟨rfl, wed_100⟩
    refine ⟨⟨wed_100, fun i a => ?_⟩, fun j t => ⟨fun a => ?_, fun a r => ?_⟩⟩
    · rw [lead, lead, ite_eq_left a, ite_eq_left (admissible_action_weighted_submodule wed_100 a), tower_invariant_of_admissible_action wed_100 a]
    · rw [lead, ite_eq_right a]
      rfl
    · rw [lead, ite_eq_left a, algebraic_dependence_over_tower, ite_eq_left r]

lemma tagged_family_size_bound {c : (ι → F) → J → Bool ⊕ PrimeAdicLiftingHypotheses → F} {scaled_pair_sum w : (ι → F) → J → coordinate_lattice_pair → F} (h1 : ∀ j t, depends_on_one_coordinate (c · j t))
    (h2 : ∀ j t, depends_on_one_coordinate (scaled_pair_sum · j t)) (h3 : ∀ j t, depends_on_one_coordinate (w · j t)) (hN : card J ≤ M) (hM : M ≤ 2 ^ k)
    (hb : card PrimeAdicLiftingHypotheses + card coordinate_lattice_pair + 2 * k + 4 ≤ b) :
    joint_weight_filtration (1131 * (M * b ^ 3)) fun x => algebraic_independent_of_adjoin_eq_top (polynomial_variable_condition_1 (c x) (scaled_pair_sum x) (w x)) := by
  have hP := coordinate_dependence_of_transform (N := J) (T := PrimeAdicLiftingHypotheses) (V := coordinate_lattice_pair) (M := M) (k := k) (b := b) (fa := fun x j => c x j (.inl true))
    (transformed_chart_value := fun x j => c x j (.inl false)) (tg := fun x j t => c x j (.inr t)) (eigenvalue_valuation_eq_of_integral_left_mul := w) (fun j => h1 j _)
    (fun j => h1 j _) (fun j t => h1 j _) (fun j t => h3 j t) hN hM hb
  have int_109 : joint_weight_filtration (card J * (card coordinate_lattice_pair * 128)) fun x => algebraic_independent_of_adjoin_eq_top (∀ j t, (¬AdmissibleSubobjectAction (c x) j → w x j t = 0) ∧
      (AdmissibleSubobjectAction (c x) j → (coeff_inl_false (c x) j = 0 → w x j t = scaled_pair_sum x j t))) :=
    joint_weight_filtration_forall fun j => joint_weight_filtration_forall fun t => joint_filtration_four_inputs (h1 j (.inl true)) (h1 j (.inl false)) (h3 j t) (h2 j t)
      fun a r v l => (¬a = 1 → v = 0) ∧ (a = 1 → (r = 0 → v = l))
  have hc := card_mul_le_mul_cube (N := J) (M := M) (b := b) (a := card coordinate_lattice_pair) hN (by omega)
  exact (joint_weight_filtration_and hP int_109).mono (by nlinarith) fun x => rfl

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
  have hB : #B ≤ 2 ^ η := by
    have h' := Finset.card_le_card_of_injOn nm (t := Finset.univ) (by intro a _; simp)
      fun a ha b hb e => hn a ha b hb e
    simpa [Fintype.card_fun, ZMod.card] using h'
  have hA : #A ≤ 1 := by
    by_contra hc
    have : 2 ^ η * 2 ≤ 2 ^ η * #A := Nat.mul_le_mul_left _ (by omega)
    linarith
  exact Finset.card_le_one.1 hA i hi j hj

private def symplectic_similitude_restriction {Kg : Type} (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (γ : J → Kg → F) (p : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg)) : F :=
  Sum.elim (c p.1) (γ p.1) p.2

lemma exists_modular_matrix_encoding (hc : finite_family_condition_3) (J PrimeAdicLiftingHypotheses Kg : Type) [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kg] {σ η : ℕ}
    (blo_104 : card J ≤ 2 ^ σ) (hη : η ≤ σ) : ∃ col : (J → Bool ⊕ PrimeAdicLiftingHypotheses → F) → (J → Kg → F) → J → modular_matrix_space η,
      (∀ (ι : Type) (c : (ι → F) → J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (γ : (ι → F) → J → Kg → F) (o : (ι → F) → J → modular_matrix_space η),
        (∀ j t, depends_on_one_coordinate (c · j t)) → (∀ j t, depends_on_one_coordinate (γ · j t)) → (∀ j t, depends_on_one_coordinate (o · j t)) →
        joint_weight_filtration (10 ^ 12 * card J * (card PrimeAdicLiftingHypotheses + card Kg + σ + 1) ^ 5) fun x => algebraic_independent_of_adjoin_eq_top (o x = col (c x) (γ x))) ∧
      ∀ c γ, lifting_coefficient_condition c → (∀ i, AdmissibleSubobjectAction c i → col c γ (subobject_of_weighted_submodule c i) = col c γ i) ∧
        ∀ nm : J → modular_matrix_space η, IndexedClassPresentation c γ nm → IndexedClassPresentation c γ (col c γ) := by
  obtain ⟨C, hF, hC⟩ := hc J PrimeAdicLiftingHypotheses Kg σ η blo_104 hη
  refine ⟨fun c γ j t => C (symplectic_similitude_restriction c γ) (j, t), ?_, ?_⟩
  · intro ι c γ o h1 h2 h3
    unfold Mie_100 at hF
    refine (joint_weight_filtration.comp hF (g := fun x => Sum.elim (symplectic_similitude_restriction (c x) (γ x)) fun p => o x p.1 p.2) ?_).mono le_rfl fun x =>
      congrArg algebraic_independent_of_adjoin_eq_top (propext ⟨fun h => funext fun j => funext fun t => congrFun h (j, t),
        fun h => funext fun p => congrFun (congrFun h p.1) p.2⟩)
    rintro (⟨j, k | k⟩ | ⟨j, t⟩)
    exacts [h1 j k, h2 j k, h3 j t]
  · intro c γ wed_100
    obtain ⟨hm, hk⟩ := hC (symplectic_similitude_restriction c γ) wed_100
    refine ⟨fun i a => funext fun t => (hm i (subobject_of_weighted_submodule c i) (compatible_rows_of_admissible_action wed_100 a) t).symm, fun nm hn i j definable_formula_forall_of_reindex eval_tensor_polynomial hg hr hcol => ?_⟩
    refine eq_of_injective_labels nm (hk (γ i) (fun t => C (symplectic_similitude_restriction c γ) (i, t)) (coeff_inl_false c i)) ?_
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨definable_formula_forall_of_reindex, rfl, fun t => rfl⟩, fun t => rfl⟩)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨eval_tensor_polynomial, hr.symm, fun t => congrFun hg.symm t⟩, fun t => congrFun hcol.symm t⟩)
    intro a ha b hb e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hn a b ha.1 hb.1 (funext fun t => (ha.2.2 t).trans (hb.2.2 t).symm) (ha.2.1.trans hb.2.1.symm) e

def flatten_block_vector {a η : ℕ} (s : modular_matrix_space a × F × modular_matrix_space η) : Fin a ⊕ Unit ⊕ Fin η → F :=
  Sum.elim s.1 (Sum.elim (fun _ => s.2.1) s.2.2)
lemma flatten_block_vector_injective {a η : ℕ} : Function.Injective (flatten_block_vector (a := a) (η := η)) := by
  rintro ⟨g, r, m⟩ ⟨g', r', m'⟩ e
  have h1 : g = g' := funext fun t => congrFun e (.inl t)
  have h2 : r = r' := congrFun e (.inr (.inl ()))
  have h3 : m = m' := funext fun t => congrFun e (.inr (.inr t))
  subst h1 h2 h3
  rfl
lemma depends_on_one_coordinate_combination {a η : ℕ} {g : (ι → F) → modular_matrix_space a} {r : (ι → F) → F} {m : (ι → F) → modular_matrix_space η} (hg : ∀ t, depends_on_one_coordinate (g · t))
    (hr : depends_on_one_coordinate r) (hm : ∀ t, depends_on_one_coordinate (m · t)) (t) : depends_on_one_coordinate fun x => flatten_block_vector (g x, r x, m x) t := by
  rcases t with t | u | t
  exacts [hg t, hr, hm t]

def correspondence_growth_conditions {η : ℕ} (nm w : modular_matrix_space η) (r : Bool × Fin η) : F := cond r.1 (w r.2) (nm r.2)
lemma depends_on_one_coordinate_pair {η : ℕ} {nm w : (ι → F) → modular_matrix_space η} (hn : ∀ t, depends_on_one_coordinate (nm · t)) (hw : ∀ t, depends_on_one_coordinate (w · t)) (r) :
    depends_on_one_coordinate fun x => correspondence_growth_conditions (nm x) (w x) r := by
  obtain ⟨_ | _, t⟩ := r
  exacts [hn t, hw t]

end
end Ari_102.PolynomialEliminationData.complex_pair_condition
