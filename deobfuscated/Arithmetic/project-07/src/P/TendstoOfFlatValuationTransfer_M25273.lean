module

public import P.AffineRelationSystem_M77116
import P.FgAdjoinAndIsTranscendenceBasis_M14130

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
variable [V₀ : Val]
lemma indicator_and_1 (p q : Prop) : (algebraic_independent_of_adjoin_eq_top (p ∧ q) : DifferentialHeightData) = algebraic_independent_of_adjoin_eq_top p * algebraic_independent_of_adjoin_eq_top q := (indicator_mul_indicator ..).symm
lemma residual_independence_product_formula {J : Type} [Fintype J] (p : J → Prop) : (algebraic_independent_of_adjoin_eq_top (∀ j, p j) : DifferentialHeightData) = ∏ j, algebraic_independent_of_adjoin_eq_top (p j) := (prod_indicator_eq_indicator_forall ..).symm
lemma h_arg_4220.sum_indicator_unique {A} [Fintype A] {p : A → Prop} {q : Prop} (a : A) (h : ∀ b, p b ↔ b = a ∧ q) :
    ∑ b, (algebraic_independent_of_adjoin_eq_top (p b) : DifferentialHeightData) = algebraic_independent_of_adjoin_eq_top q := by
  simp only [h, indicator_and_1]
  rw [sum_eq_single a (fun b _ hb => by simp [algebraic_independent_of_adjoin_eq_top, hb]) (by simp)]; simp [algebraic_independent_of_adjoin_eq_top]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → DifferentialHeightData}
lemma h_arg_4220.sum_function_sum_type {A B : Type} [Fintype A] [Fintype B] (f : (A ⊕ B → F) → DifferentialHeightData) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun u => by
    congr 1; funext i; cases i <;> rfl

namespace joint_weight_filtration
lemma mono (h : joint_weight_filtration s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : joint_weight_filtration s' Ψ :=
  let ⟨A, C, a, c, d, f, g, i, j⟩ := h
  ⟨A, C, a, c, d, f, g.trans hs, i.trans hs, fun x => e x ▸ j x⟩
lemma comp (h : joint_weight_filtration s Φ) {g : (κ → F) → ι → F} (hg : ∀ i, depends_on_one_coordinate fun x => g x i) : joint_weight_filtration s fun x => Φ (g x) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ e using hg
  refine ⟨A, C, _, _, fun c t => (arg c t).map r id,
    fun c => (rel c).fg_adjoin_and_is_transcendence_basis fun t => Sum.elim φ (fun _ => id) (arg c t), h1, h2, fun x => (h3 _).trans ?_⟩
  simp only [padic_presentation_condition.eval_aeval_sum_option]
  refine sum_congr rfl fun a _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  cases arg c t
  exacts [e _ _, rfl]
lemma val {f g k : (ι → F) → F} (hf : depends_on_one_coordinate f) (hg : depends_on_one_coordinate g) (hk : depends_on_one_coordinate k) (p : F → F → F → DifferentialHeightData)
    (hp : ∀ a b c, is_admissible_scalar (p a b c) := by h_arg_5272) : joint_weight_filtration 1 fun x => p (f x) (g x) (k x) := by
  choose q hq using hp
  refine comp (Φ := fun v : Fin 3 → F => p (v 0) (v 1) (v 2)) (g := fun x => ![f x, g x, k x])
    ⟨Empty, Unit, inferInstance, inferInstance, fun _ => Sum.elim .inl fun _ => .inl 0,
      fun _ => .inl fun v => q (v 0) (v 1) (v 2), by simp, by simp, fun x => ?_⟩
    fun i => by fin_cases i <;> assumption
  simp [padic_presentation_condition.ev, hq]
lemma exists_integral_matrix_of_real_roots [Nonempty ι] {i : ℕ} {ψ : (κ → F) → SignType × ℤ} (h : V₀.BaseChangeCompatibility i ψ) {g : (ι → F) → κ → F}
    (hg : ∀ k, depends_on_one_coordinate (g · k)) : joint_weight_filtration 1 fun x => PolynomialEliminationData.mono i (ψ (g x)) := by
  obtain ⟨t, e, h_loc_8305, hφ⟩ := h
  choose r φ hr using hg
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨Empty, Unit, inferInstance, inferInstance,
    fun _ => Sum.elim (fun _ => .inl i₀) fun k => .inl (Function.extend e r (fun _ => i₀) k),
    fun _ => .inr (t, fun _ => 1, Function.extend e φ fun _ => id), by simp, by simp, fun x => ?_⟩
  simp [padic_presentation_condition.ev, h_loc_8305, hφ, e.injective.extend_apply, ← hr]
omit V₀ in
lemma lift' {V V' : Val} (h : V.Le V') (H : @joint_weight_filtration V _ s Φ) : @joint_weight_filtration V' _ s Φ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose weighted_assignment_term r e using fun c => padic_presentation_condition.exists_common_number_field h (rel c)
  refine ⟨A, C, _, _, fun c t => arg c (r c t), weighted_assignment_term, h1, h2, fun x => (h3 x).trans ?_⟩
  exact sum_congr rfl fun a _ => prod_congr rfl fun c _ => (e c _).symm
lemma lift (H : differential_data_joint_weight_filtration s Φ) : joint_weight_filtration s Φ := lift' (Val.abs_block_entry_le V₀) H
lemma tendsto_of_flat_valuation_transfer {f g k : (ι → F) → F} (hf : depends_on_one_coordinate f) (hg : depends_on_one_coordinate g) (hk : depends_on_one_coordinate k) (p : F → F → F → Prop) :
    joint_weight_filtration 1 fun x => algebraic_independent_of_adjoin_eq_top (p (f x) (g x) (k x)) := val hf hg hk fun a b c => algebraic_independent_of_adjoin_eq_top (p a b c)
lemma valuation_bound_finset_prod {J : Type} [Fintype J] {s : J → ℕ} {Φ : J → (ι → F) → DifferentialHeightData} (h : ∀ j, joint_weight_filtration (s j) (Φ j)) :
    joint_weight_filtration (∑ j, s j) fun x => ∏ j, Φ j x := by
  choose A C ist_101 ite_102 arg rel h1 h2 h3 using h
  refine ⟨Σ j, A j, Σ j, C j, inferInstance, inferInstance,
    fun c t => (arg c.1 c.2 t).map id (Sigma.mk c.1), fun c => rel c.1 c.2,
    by simpa using sum_le_sum fun j _ => h1 j, by simpa using sum_le_sum fun j _ => h2 j, fun x => ?_⟩
  simp only [h3, Fintype.prod_sum, Fintype.prod_sigma]
  refine Fintype.sum_equiv (Equiv.piCurry fun j (_ : A j) => F).symm _ _ fun a =>
    prod_congr rfl fun j _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  cases arg j c t <;> rfl
lemma mul (h : joint_weight_filtration s Φ) (h' : joint_weight_filtration s' Ψ) : joint_weight_filtration (s + s') fun x => Φ x * Ψ x :=
  (valuation_bound_finset_prod (J := Bool) (s := fun b => cond b s s') (Φ := fun b => cond b Φ Ψ) fun b => by cases b <;> assumption).mono
    (by simp) fun x => by simp
lemma eve_100 {p q : (ι → F) → Prop} (h : joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (p x)) (h' : joint_weight_filtration s' fun x => algebraic_independent_of_adjoin_eq_top (q x)) :
    joint_weight_filtration (s + s') fun x => algebraic_independent_of_adjoin_eq_top (p x ∧ q x) := (h.mul h').mono le_rfl fun _ => (indicator_and_1 _ _).symm
lemma all {J : Type} [Fintype J] {p : J → (ι → F) → Prop} (h : ∀ j, joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (p j x)) :
    joint_weight_filtration (Fintype.card J * s) fun x => algebraic_independent_of_adjoin_eq_top (∀ j, p j x) := (valuation_bound_finset_prod h).mono (by simp) fun _ => (residual_independence_product_formula _).symm
lemma pol_100 {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → DifferentialHeightData} (h : joint_weight_filtration s Φ) :
    joint_weight_filtration (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => Equiv.sumAssoc _ _ _ (arg c t), rel,
    by simpa using h1, by omega, fun x => ?_⟩
  simp only [h3, h_arg_4220.sum_function_sum_type]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases arg c t with (_ | _) | _ <;> rfl
lemma elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (p x)) (f : (ι → F) → B → F) (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) :
    joint_weight_filtration (Fintype.card B + s) fun x => algebraic_independent_of_adjoin_eq_top (q x) := h.pol_100.mono le_rfl fun x => h_arg_4220.sum_indicator_unique _ (e x)
end joint_weight_filtration

lemma h_arg_4220.carry_predicate_weight_bound (n : ℕ) : ∀ {ι : Type} {a b : (ι → F) → Fin n → F} {ci co : (ι → F) → F}, (∀ i, depends_on_one_coordinate fun x => a x i) →
    (∀ i, depends_on_one_coordinate fun x => b x i) → depends_on_one_coordinate ci → depends_on_one_coordinate co →
    joint_weight_filtration (5 * n + 1) fun x => algebraic_independent_of_adjoin_eq_top (co x = 1 ↔ integral_field_realization_norm_of_coords (a x) < integral_field_realization_norm_of_coords (b x) ∨ integral_field_realization_norm_of_coords (a x) = integral_field_realization_norm_of_coords (b x) ∧ ci x = 1) := by
  induction n with
  | zero => exact fun _ _ hi ho => (joint_weight_filtration.tendsto_of_flat_valuation_transfer ho hi hi fun o i _ => o = 1 ↔ i = 1).mono le_rfl fun x => by simp [binary_encoding_eq_sum]
  | succ n ih =>
    intro ι a b ci co ha hb hi ho
    have v : ∀ t, depends_on_one_coordinate fun x : ι ⊕ Bool → F => x (.inr t) := fun t => depends_on_one_coordinate.exists_complex_lattice_realization _
    refine (((joint_weight_filtration.tendsto_of_flat_valuation_transfer (v false) ((ha 0).exists_polynomial_lift_with_support Sum.inl) ((hb 0).exists_polynomial_lift_with_support Sum.inl) fun e p q => e = p + q).eve_100
      (((joint_weight_filtration.tendsto_of_flat_valuation_transfer (v false) (v true) (hi.exists_polynomial_lift_with_support Sum.inl) fun e c i => e = 0 → c = i).eve_100
        (joint_weight_filtration.tendsto_of_flat_valuation_transfer (v false) (v true) ((hb 0).exists_polynomial_lift_with_support Sum.inl) fun e c q => e = 1 → c = q)).eve_100
      (ih (a := fun x i => a (fun j => x (.inl j)) i.succ) (b := fun x i => b (fun j => x (.inl j)) i.succ)
        (fun i => (ha _).exists_polynomial_lift_with_support Sum.inl) (fun i => (hb _).exists_polynomial_lift_with_support Sum.inl) (v true) (ho.exists_polynomial_lift_with_support Sum.inl)))).elim
      (fun x t => cond t (if a x 0 = b x 0 then ci x else b x 0) (a x 0 + b x 0)) fun x u => ?_).mono
      (by simp; omega) fun _ => rfl
    have e : ∀ c : Fin (n + 1) → F, integral_field_realization_norm_of_coords c = (c 0).val + 2 * integral_field_realization_norm_of_coords fun i => c i.succ := fun c => by
      simp only [binary_encoding_eq_sum, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
      congr 1; exact sum_congr rfl fun i _ => by ring
    simp only [Sum.elim_inl, Sum.elim_inr, e (a x), e (b x), funext_iff, Bool.forall_bool, cond]
    generalize (integral_field_realization_norm_of_coords fun i => a x i.succ) = A, (integral_field_realization_norm_of_coords fun i => b x i.succ) = B, a x 0 = p, b x 0 = q, ci x = i,
      u false = y, u true = z
    have k : ∀ p q i y z : F, y = p + q ∧ (y = 0 → z = i) ∧ (y = 1 → z = q) ↔
      y = p + q ∧ z = if p = q then i else q := by decide
    have mul_106 : ∀ p q i : F, (if p = q then i else q) = 1 ↔ p.val < q.val ∨ p.val = q.val ∧ i = 1 := by decide
    rw [← and_assoc, k]
    refine and_congr_right fun h => iff_congr Iff.rfl ?_
    have := ZMod.val_lt p; have := ZMod.val_lt q
    rw [h.2, mul_106]
    by_cases hi : i = 1 <;> simp only [hi, and_true, and_false, or_false] <;> omega

lemma joint_weight_filtration.coordinatewise_dependence_pair [Nonempty ι] {n n'} {a b : (ι → F) → Fin n → F} {a' b' : (ι → F) → Fin n' → F}
    (ha : ∀ i, depends_on_one_coordinate fun x => a x i) (hb : ∀ i, depends_on_one_coordinate fun x => b x i) (ha' : ∀ i, depends_on_one_coordinate fun x => a' x i)
    (hb' : ∀ i, depends_on_one_coordinate fun x => b' x i) : joint_weight_filtration (5 * (n + n') + 3) fun x =>
      algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (a x) * 2 ^ n' + integral_field_realization_norm_of_coords (a' x) < integral_field_realization_norm_of_coords (b x) * 2 ^ n' + integral_field_realization_norm_of_coords (b' x)) := by
  refine (((h_arg_4220.carry_predicate_weight_bound n' (fun i => (ha' i).exists_polynomial_lift_with_support Sum.inl) (fun i => (hb' i).exists_polynomial_lift_with_support Sum.inl) (depends_on_one_coordinate.const 0)
    (depends_on_one_coordinate.exists_complex_lattice_realization (.inr ()))).eve_100 (h_arg_4220.carry_predicate_weight_bound n (fun i => (ha i).exists_polynomial_lift_with_support Sum.inl) (fun i => (hb i).exists_polynomial_lift_with_support Sum.inl)
    (depends_on_one_coordinate.exists_complex_lattice_realization (.inr ())) (depends_on_one_coordinate.const 1))).elim (fun x _ => Comp.algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (a' x) < integral_field_realization_norm_of_coords (b' x))) fun x u => ?_).mono
    (by simp; omega) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, true_iff, funext_iff, Unique.forall_iff]
  have k : (u () = 1 ↔ integral_field_realization_norm_of_coords (a' x) < integral_field_realization_norm_of_coords (b' x)) ↔ u () = Comp.algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (a' x) < integral_field_realization_norm_of_coords (b' x)) :=
    ⟨fun h => by rw [← h, Comp.indep_congr_1], fun h => by rw [h]; simp [Comp.algebraic_independent_of_adjoin_eq_top]⟩
  rw [← k]
  refine and_congr_right fun h => ?_
  have := binary_encoding_lt_two_pow (a' x); have := binary_encoding_lt_two_pow (b' x)
  rw [h]
  show integral_field_realization_norm_of_coords (a x) < integral_field_realization_norm_of_coords (b x) ∨ integral_field_realization_norm_of_coords (a x) = integral_field_realization_norm_of_coords (b x) ∧ integral_field_realization_norm_of_coords (a' x) < integral_field_realization_norm_of_coords (b' x) ↔ _
  rcases lt_trichotomy (integral_field_realization_norm_of_coords (a x)) (integral_field_realization_norm_of_coords (b x)) with l | l | l
  · have := Nat.mul_le_mul_right (2 ^ n') (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega
  · rw [l]; omega
  · have := Nat.mul_le_mul_right (2 ^ n') (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega

lemma indicator_eq_one_eq_self (a : F) : algebraic_independent_of_adjoin_eq_top (a = 1) = a := Comp.indep_congr_1 a
lemma exists_bounded_sum_product_representation : joint_weight_filtration s Φ ↔ ∃ (A PeriodGrowthBounds : Type) (_ : Fintype A) (_ : Fintype PeriodGrowthBounds) (arg : PeriodGrowthBounds → ConjugateIntegralOrder → ι ⊕ A)
    (rel : PeriodGrowthBounds → padic_presentation_condition), card A ≤ s ∧ card PeriodGrowthBounds ≤ s ∧
    ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t) := Iff.rfl
lemma growth_le_of_power_bound (h : joint_weight_filtration s Φ) (hs : s ≤ s') : joint_weight_filtration s' Φ := h.mono hs fun _ => rfl
lemma joint_weight_filtration_congr (h : joint_weight_filtration s Φ) (e : ∀ x, Ψ x = Φ x) : joint_weight_filtration s Ψ := h.mono le_rfl fun x => (e x).symm
lemma joint_weight_filtration_reindex (h : joint_weight_filtration s Φ) (r : ι → κ) : joint_weight_filtration s fun x => Φ fun i => x (r i) := h.comp fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _
lemma joint_weight_filtration_ternary {f g k : (ι → F) → F} (hf : depends_on_one_coordinate f) (hg : depends_on_one_coordinate g) (hk : depends_on_one_coordinate k) (p : F → F → F → Prop) :
    joint_weight_filtration 1 fun x => algebraic_independent_of_adjoin_eq_top (p (f x) (g x) (k x)) := joint_weight_filtration.tendsto_of_flat_valuation_transfer hf hg hk p
lemma joint_weight_filtration_prod {J : Type} [Fintype J] {Φ : J → (ι → F) → DifferentialHeightData} (h : ∀ j, joint_weight_filtration s (Φ j)) :
    joint_weight_filtration (Fintype.card J * s) fun x => ∏ j, Φ j x := growth_le_of_power_bound (joint_weight_filtration.valuation_bound_finset_prod h) (by simp)
lemma joint_weight_filtration_and {p q : (ι → F) → Prop} (h : joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (p x)) (h' : joint_weight_filtration s' fun x => algebraic_independent_of_adjoin_eq_top (q x)) :
    joint_weight_filtration (s + s') fun x => algebraic_independent_of_adjoin_eq_top (p x ∧ q x) := joint_weight_filtration.eve_100 h h'
lemma joint_weight_filtration_forall {J : Type} [Fintype J] {p : J → (ι → F) → Prop} (h : ∀ j, joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (p j x)) :
    joint_weight_filtration (Fintype.card J * s) fun x => algebraic_independent_of_adjoin_eq_top (∀ j, p j x) := joint_weight_filtration.all h
lemma joint_weight_sum {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → DifferentialHeightData} (h : joint_weight_filtration s Φ) :
    joint_weight_filtration (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := h.pol_100
lemma joint_weight_of_graph {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) : joint_weight_filtration (Fintype.card B + s) fun x => algebraic_independent_of_adjoin_eq_top (q x) :=
  joint_weight_filtration.elim h f e

lemma Mie_100.use [Fintype κ] {g : (ι → F) → κ → F} (h : Mie_100 s g) {Φ : (ι ⊕ κ → F) → DifferentialHeightData} (h' : joint_weight_filtration s' Φ) :
    joint_weight_filtration (Fintype.card κ + (s + s')) fun x => Φ (Sum.elim x (g x)) :=
  joint_weight_filtration_congr (joint_weight_sum ((joint_weight_filtration.lift h).mul h')) fun x => (sum_indicator_eq_mul (g x) fun b => Φ (Sum.elim x b)).symm

def exi_111 {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
def lie_word_functional_of_card_bound {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i : ℕ) : V :=
  if h : ∃ j, S j ∧ exi_111 S j = i then v h.choose else 0
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma submodule_indices_lt (h : S j) : exi_111 S j < #{j | S j} :=
  card_lt_card ⟨fun i hi => by simp at hi ⊢; exact hi.1, fun hh => by simpa [h] using @hh j⟩
lemma index_eq_of_minor_eq (h : S i) (h' : S j) (e : exi_111 S i = exi_111 S j) : i = j := by
  have k : ∀ i j, S i → Fintype.equivFin J i < Fintype.equivFin J j → exi_111 S i < exi_111 S j := fun i j h l =>
    card_lt_card ⟨fun a ha => by simp at ha ⊢; exact ⟨ha.1, ha.2.trans l⟩,
      fun hh => by simpa [h, l] using @hh i⟩
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with l | l | l
  exacts [absurd e (k _ _ h l).ne, (Equiv.injective _) l, absurd e (k _ _ h' l).ne']
lemma exists_index_of_rank_lt_card {n : ℕ} (h : n < #{j | S j}) : ∃ j, S j ∧ exi_111 S j = n := by
  have := surj_on_of_inj_on_of_card_le (s := {j | S j}) (t := range #{j | S j}) (fun j _ => exi_111 S j)
    (fun a ha => mem_range.2 (submodule_indices_lt (by simpa using ha)))
    (fun a b ha hb => index_eq_of_minor_eq (by simpa using ha) (by simpa using hb)) (by simp) n (mem_range.2 h)
  simpa [eq_comm] using this
lemma functional_apply_of_mem (h : S j) : lie_word_functional_of_card_bound S v (exi_111 S j) = v j := by
  have : ∃ i, S i ∧ exi_111 S i = exi_111 S j := ⟨j, h, rfl⟩
  rw [lie_word_functional_of_card_bound, dif_pos this, index_eq_of_minor_eq this.choose_spec.1 h this.choose_spec.2]
lemma lie_functional_eq_zero_of_card_le {n : ℕ} (h : #{j | S j} ≤ n) : lie_word_functional_of_card_bound S v n = 0 :=
  dif_neg fun ⟨_, a, b⟩ => by have := submodule_indices_lt a; omega
end

end
end Ari_102.PolynomialEliminationData
