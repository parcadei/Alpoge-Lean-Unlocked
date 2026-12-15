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
lemma indicator_and_1 (p q : Prop) : (algebraic_independent_of_adjoin_eq_top (p ∧ q) : DifferentialHeightData) = algebraic_independent_of_adjoin_eq_top p * algebraic_independent_of_adjoin_eq_top q := (indicator_mul_indicator p q).symm
lemma residual_independence_product_formula {J : Type} [Fintype J] (p : J → Prop) : (algebraic_independent_of_adjoin_eq_top (∀ j, p j) : DifferentialHeightData) = ∏ j, algebraic_independent_of_adjoin_eq_top (p j) :=
  (prod_indicator_eq_indicator_forall p).symm
lemma h_arg_4220.sum_indicator_unique {A} [Fintype A] {p : A → Prop} {q : Prop} (a : A) (h : ∀ b, p b ↔ b = a ∧ q) :
    ∑ b, (algebraic_independent_of_adjoin_eq_top (p b) : DifferentialHeightData) = algebraic_independent_of_adjoin_eq_top q := by
  simp only [h, ← indicator_mul_indicator]
  simp [indep_congr_1]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → DifferentialHeightData}

namespace joint_weight_filtration
lemma mono (h : joint_weight_filtration s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : joint_weight_filtration s' Ψ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  exact ⟨A, C, _, _, arg, rel, h1.trans hs, h2.trans hs, fun x => (e x).symm.trans (h3 x)⟩
lemma comp (h : joint_weight_filtration s Φ) {g : (κ → F) → ι → F} (hg : ∀ i, depends_on_one_coordinate fun x => g x i) :
    joint_weight_filtration s fun x => Φ (g x) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ hφ using hg
  refine ⟨A, C, _, _, fun c t => (arg c t).map r id,
    fun c => (rel c).fg_adjoin_and_is_transcendence_basis fun t => Sum.elim φ (fun _ => id) (arg c t), h1, h2, fun x => ?_⟩
  refine (h3 (g x)).trans (Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun c _ => ?_)
  rw [padic_presentation_condition.eval_aeval_sum_option]
  congr 1
  funext t
  dsimp only
  rcases arg c t with i | b
  exacts [hφ i x, rfl]
lemma val {f g k : (ι → F) → F} (hf : depends_on_one_coordinate f) (hg : depends_on_one_coordinate g) (hk : depends_on_one_coordinate k) (p : F → F → F → DifferentialHeightData)
    (hp : ∀ a b c, is_admissible_scalar (p a b c) := by h_arg_5272) : joint_weight_filtration 1 fun x => p (f x) (g x) (k x) := by
  obtain ⟨i, φ, hf⟩ := hf
  obtain ⟨j, ψ, hg⟩ := hg
  obtain ⟨l, χ, hk⟩ := hk
  choose q hq using hp
  exact ⟨Empty, Unit, inferInstance, inferInstance, fun _ => Sum.elim (fun t => .inl (![i, j, l] t))
    fun _ => .inl i, fun _ => .inl fun v => q (φ (v 0)) (ψ (v 1)) (χ (v 2)), by simp, by simp,
    fun x => by
      rw [Fintype.sum_unique, Fintype.prod_unique]; simp only [hf, hg, hk]; exact hq _ _ _⟩
lemma exists_integral_matrix_of_real_roots [Nonempty ι] {i : ℕ} {ψ : (κ → F) → SignType × ℤ} (h : V₀.BaseChangeCompatibility i ψ) {g : (ι → F) → κ → F}
    (hg : ∀ k, depends_on_one_coordinate (g · k)) : joint_weight_filtration 1 fun x => PolynomialEliminationData.mono i (ψ (g x)) := by
  obtain ⟨t, e, ht, hψ⟩ := h
  choose r φ hr using hg
  refine ⟨Empty, Unit, inferInstance, inferInstance,
      fun _ => Sum.elim (fun _ => .inl (Classical.arbitrary ι))
      fun j => .inl (Function.extend e r (fun _ => Classical.arbitrary ι) j),
    fun _ => .inr (t, fun _ => 1, Function.extend e φ fun _ => id), by simp, by simp, fun x => ?_⟩
  have hx : g x = fun k => φ k (x (r k)) := funext fun k => hr k x
  simp [padic_presentation_condition.ev, ht, hψ, e.injective.extend_apply, hx]
omit V₀ in
lemma lift' {V V' : Val} (h : V.Le V') (H : @joint_weight_filtration V _ s Φ) : @joint_weight_filtration V' _ s Φ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose f r hf using fun c => padic_presentation_condition.exists_common_number_field h (rel c)
  exact ⟨A, C, _, _, fun c t => arg c (r c t), f, h1, h2, fun x => (h3 x).trans
    (Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun c _ => (hf c _).symm)⟩
lemma lift (H : differential_data_joint_weight_filtration s Φ) : joint_weight_filtration s Φ := lift' (Val.abs_block_entry_le _) H
lemma tendsto_of_flat_valuation_transfer {f g k : (ι → F) → F} (hf : depends_on_one_coordinate f) (hg : depends_on_one_coordinate g) (hk : depends_on_one_coordinate k) (p : F → F → F → Prop) :
    joint_weight_filtration 1 fun x => algebraic_independent_of_adjoin_eq_top (p (f x) (g x) (k x)) := val hf hg hk fun a b c => algebraic_independent_of_adjoin_eq_top (p a b c)
lemma valuation_bound_finset_prod {J : Type} [Fintype J] {s : J → ℕ} {Φ : J → (ι → F) → DifferentialHeightData} (h : ∀ j, joint_weight_filtration (s j) (Φ j)) :
    joint_weight_filtration (∑ j, s j) fun x => ∏ j, Φ j x := by
  choose A C iA iC arg rel h1 h2 h3 using h
  refine ⟨Σ j, A j, Σ j, C j, inferInstance, inferInstance,
    fun c t => (arg c.1 c.2 t).map id fun a => ⟨c.1, a⟩,
    fun c => rel c.1 c.2, by simpa using Finset.sum_le_sum fun j _ => h1 j,
    by simpa using Finset.sum_le_sum fun j _ => h2 j, fun x => ?_⟩
  refine ((Finset.prod_congr rfl fun j _ => h3 j x).trans (sum_sigma_functions_prod_eq_prod_sum _).symm).trans
    (Finset.sum_congr rfl fun u _ => ?_)
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun c _ => ?_
  congr 1
  funext t
  dsimp only
  rcases arg j c t with i | a <;> rfl
lemma mul (h : joint_weight_filtration s Φ) (h' : joint_weight_filtration s' Ψ) : joint_weight_filtration (s + s') fun x => Φ x * Ψ x :=
  (valuation_bound_finset_prod (J := Bool) (s := fun b => cond b s s') (Φ := fun b => cond b Φ Ψ) fun b => by
    cases b
    exacts [h', h]).mono (by simp [Fintype.sum_bool]) fun x => by simp [Fintype.prod_bool]
lemma eve_100 {p q : (ι → F) → Prop} (h : joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (p x)) (h' : joint_weight_filtration s' fun x => algebraic_independent_of_adjoin_eq_top (q x)) :
    joint_weight_filtration (s + s') fun x => algebraic_independent_of_adjoin_eq_top (p x ∧ q x) := (h.mul h').mono le_rfl fun x => indicator_mul_indicator _ _
lemma pol_100 {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → DifferentialHeightData} (h : joint_weight_filtration s Φ) :
    joint_weight_filtration (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, inferInstance, fun c t => Equiv.sumAssoc _ _ _ (arg c t), rel,
    by simp; omega, by omega, fun x => ?_⟩
  refine Eq.trans ?_ (sum_pi_sum_type_mul _).symm
  refine Finset.sum_congr rfl fun b _ => (h3 _).trans
    (Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun c _ => ?_)
  congr 1
  funext t
  dsimp only
  rcases arg c t with (i | b') | a' <;> rfl
lemma elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) :
    joint_weight_filtration (Fintype.card B + s) fun x => algebraic_independent_of_adjoin_eq_top (q x) :=
  h.pol_100.mono le_rfl fun x => h_arg_4220.sum_indicator_unique (p := fun b => p (Sum.elim x b)) (f x) (e x)
end joint_weight_filtration

private lemma eq_zero_or_one_1 (a : F) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma binary_comparison_spec (a b c E C o : F) (A B : ℕ) :
    (((E = a + b ∧ (E = 0 → C = c)) ∧ (E = 1 → C = b)) ∧ (o = 1 ↔ A < B ∨ A = B ∧ C = 1)) ↔
      (E = a + b ∧ C = if a = b then c else b) ∧
        (o = 1 ↔ a.val + 2 * A < b.val + 2 * B ∨ a.val + 2 * A = b.val + 2 * B ∧ c = 1) := by
  refine (and_congr_left' ?_).trans (and_congr_right fun hE => iff_congr Iff.rfl ?_)
  · revert a b c E C
    decide
  · obtain ⟨-, rfl⟩ := hE
    rcases eq_zero_or_one_1 a with rfl | rfl <;> rcases eq_zero_or_one_1 b with rfl | rfl <;> rcases eq_zero_or_one_1 c with rfl | rfl <;>
      simp +decide [ZMod.val_one] <;> first | omega | (constructor <;> intro <;> omega)

lemma h_arg_4220.carry_predicate_weight_bound (n : ℕ) : ∀ {ι : Type} {a b : (ι → F) → Fin n → F} {ci co : (ι → F) → F},
    (∀ i, depends_on_one_coordinate fun x => a x i) →
    (∀ i, depends_on_one_coordinate fun x => b x i) → depends_on_one_coordinate ci → depends_on_one_coordinate co →
    joint_weight_filtration (5 * n + 1) fun x =>
      algebraic_independent_of_adjoin_eq_top (co x = 1 ↔ integral_field_realization_norm_of_coords (a x) < integral_field_realization_norm_of_coords (b x) ∨ integral_field_realization_norm_of_coords (a x) = integral_field_realization_norm_of_coords (b x) ∧ ci x = 1) := by
  induction n with
  | zero =>
    intro ι a b ci co ha hb hci co_mul_vec_eq_map_of_real_mul_vec
    exact joint_weight_filtration.mono (joint_weight_filtration.tendsto_of_flat_valuation_transfer co_mul_vec_eq_map_of_real_mul_vec hci hci fun o c _ => (o = 1 ↔ c = 1)) le_rfl fun x => by simp [binary_encoding_eq_sum]
  | succ n ih =>
    intro ι a b ci co ha hb hci co_mul_vec_eq_map_of_real_mul_vec
    have E := depends_on_one_coordinate.exists_complex_lattice_realization (ι := ι ⊕ Bool) (.inr false)
    have C := depends_on_one_coordinate.exists_complex_lattice_realization (ι := ι ⊕ Bool) (.inr true)
    have hn : ∀ v : Fin (n + 1) → F, integral_field_realization_norm_of_coords v = (v 0).val + 2 * integral_field_realization_norm_of_coords fun i => v i.succ := fun v => by
      simp only [binary_encoding_eq_sum, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    refine joint_weight_filtration.mono (joint_weight_filtration.elim (joint_weight_filtration.eve_100 (joint_weight_filtration.eve_100 (joint_weight_filtration.eve_100
      (joint_weight_filtration.tendsto_of_flat_valuation_transfer E ((ha 0).exists_polynomial_lift_with_support Sum.inl) ((hb 0).exists_polynomial_lift_with_support Sum.inl) fun e u v => e = u + v)
      (joint_weight_filtration.tendsto_of_flat_valuation_transfer E C (hci.exists_polynomial_lift_with_support Sum.inl) fun e c d => e = 0 → c = d))
      (joint_weight_filtration.tendsto_of_flat_valuation_transfer E C ((hb 0).exists_polynomial_lift_with_support Sum.inl) fun e c v => e = 1 → c = v))
      (ih (fun i => (ha i.succ).exists_polynomial_lift_with_support Sum.inl) (fun i => (hb i.succ).exists_polynomial_lift_with_support Sum.inl) C
        (co_mul_vec_eq_map_of_real_mul_vec.exists_polynomial_lift_with_support Sum.inl)))
      (fun x t => if t then (if a x 0 = b x 0 then ci x else b x 0) else a x 0 + b x 0)
      fun x t => ?_) (by simp only [Fintype.card_bool]; omega) fun _ => rfl
    rw [hn (a x), hn (b x), funext_iff, Bool.forall_bool]
    exact binary_comparison_spec ..

private lemma lex_order_iff_scaled_lt (t : Unit → F) (A B A' B' N : ℕ) (hA : A' < N) (hB : B' < N) :
    ((t () = 1 ↔ A' < B' ∨ A' = B' ∧ (0 : F) = 1) ∧ ((1 : F) = 1 ↔ A < B ∨ A = B ∧ t () = 1)) ↔
      t = (fun _ => Comp.algebraic_independent_of_adjoin_eq_top (A' < B')) ∧ A * N + A' < B * N + B' := by
  rw [show t = (fun _ => Comp.algebraic_independent_of_adjoin_eq_top (A' < B')) ↔ t () = Comp.algebraic_independent_of_adjoin_eq_top (A' < B') from
    ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩]
  generalize t () = u
  have key : A < B ∨ A = B ∧ A' < B' ↔ A * N + A' < B * N + B' := by
    rcases lt_trichotomy A B with h1 | rfl | h1
    · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
    · omega
    · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this
      omega
  rcases eq_zero_or_one_1 u with rfl | rfl <;> by_cases hx : A' < B' <;> simp +decide [hx, Comp.algebraic_independent_of_adjoin_eq_top, ← key]

lemma joint_weight_filtration.coordinatewise_dependence_pair [Nonempty ι] {n n'} {a b : (ι → F) → Fin n → F} {a' b' : (ι → F) → Fin n' → F}
    (ha : ∀ i, depends_on_one_coordinate fun x => a x i) (hb : ∀ i, depends_on_one_coordinate fun x => b x i) (ha' : ∀ i, depends_on_one_coordinate fun x => a' x i)
    (hb' : ∀ i, depends_on_one_coordinate fun x => b' x i) : joint_weight_filtration (5 * (n + n') + 3) fun x =>
      algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (a x) * 2 ^ n' + integral_field_realization_norm_of_coords (a' x) < integral_field_realization_norm_of_coords (b x) * 2 ^ n' + integral_field_realization_norm_of_coords (b' x)) := by
  have u := depends_on_one_coordinate.exists_complex_lattice_realization (ι := ι ⊕ Unit) (.inr ())
  exact joint_weight_filtration.mono (joint_weight_filtration.elim (joint_weight_filtration.eve_100 (h_arg_4220.carry_predicate_weight_bound n' (fun i => (ha' i).exists_polynomial_lift_with_support Sum.inl)
    (fun i => (hb' i).exists_polynomial_lift_with_support Sum.inl) (depends_on_one_coordinate.const 0) u)
    (h_arg_4220.carry_predicate_weight_bound n (fun i => (ha i).exists_polynomial_lift_with_support Sum.inl) (fun i => (hb i).exists_polynomial_lift_with_support Sum.inl) u (depends_on_one_coordinate.const 1)))
    (fun x _ => Comp.algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (a' x) < integral_field_realization_norm_of_coords (b' x))) fun x t =>
      lex_order_iff_scaled_lt t (integral_field_realization_norm_of_coords (a x)) (integral_field_realization_norm_of_coords (b x)) (integral_field_realization_norm_of_coords (a' x)) (integral_field_realization_norm_of_coords (b' x)) _ (binary_encoding_lt_two_pow _) (binary_encoding_lt_two_pow _))
    (by simp only [Fintype.card_unit]; omega) fun _ => rfl

lemma indicator_eq_one_eq_self (a : F) : algebraic_independent_of_adjoin_eq_top (a = 1) = a := Comp.indep_congr_1 a
lemma exists_bounded_sum_product_representation : joint_weight_filtration s Φ ↔ ∃ (A PeriodGrowthBounds : Type) (_ : Fintype A) (_ : Fintype PeriodGrowthBounds) (arg : PeriodGrowthBounds → ConjugateIntegralOrder → ι ⊕ A)
    (rel : PeriodGrowthBounds → padic_presentation_condition), card A ≤ s ∧ card PeriodGrowthBounds ≤ s ∧
    ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t) := Iff.rfl
lemma growth_le_of_power_bound (h : joint_weight_filtration s Φ) (hs : s ≤ s') : joint_weight_filtration s' Φ := h.mono hs fun _ => rfl
lemma joint_weight_filtration_congr (h : joint_weight_filtration s Φ) (e : ∀ x, Ψ x = Φ x) : joint_weight_filtration s Ψ := h.mono le_rfl fun x => (e x).symm
lemma joint_weight_filtration_reindex (h : joint_weight_filtration s Φ) (r : ι → κ) : joint_weight_filtration s fun x => Φ fun i => x (r i) :=
  h.comp fun i => depends_on_one_coordinate.exists_complex_lattice_realization (r i)
lemma joint_weight_filtration_ternary {f g k : (ι → F) → F} (hf : depends_on_one_coordinate f) (hg : depends_on_one_coordinate g) (hk : depends_on_one_coordinate k) (p : F → F → F → Prop) :
    joint_weight_filtration 1 fun x => algebraic_independent_of_adjoin_eq_top (p (f x) (g x) (k x)) := joint_weight_filtration.tendsto_of_flat_valuation_transfer hf hg hk p
lemma joint_weight_filtration_prod {J : Type} [Fintype J] {Φ : J → (ι → F) → DifferentialHeightData} (h : ∀ j, joint_weight_filtration s (Φ j)) :
    joint_weight_filtration (Fintype.card J * s) fun x => ∏ j, Φ j x := (joint_weight_filtration.valuation_bound_finset_prod h).mono (by simp) fun _ => rfl
lemma joint_weight_filtration_and {p q : (ι → F) → Prop} (h : joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (p x))
    (h' : joint_weight_filtration s' fun x => algebraic_independent_of_adjoin_eq_top (q x)) : joint_weight_filtration (s + s') fun x => algebraic_independent_of_adjoin_eq_top (p x ∧ q x) := h.eve_100 h'
lemma joint_weight_filtration_forall {J : Type} [Fintype J] {p : J → (ι → F) → Prop}
    (h : ∀ j, joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (p j x)) : joint_weight_filtration (Fintype.card J * s) fun x => algebraic_independent_of_adjoin_eq_top (∀ j, p j x) :=
  (joint_weight_filtration_prod h).mono le_rfl fun x => prod_indicator_eq_indicator_forall fun j => p j x
lemma joint_weight_sum {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → DifferentialHeightData} (h : joint_weight_filtration s Φ) :
    joint_weight_filtration (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := h.pol_100
lemma joint_weight_of_graph {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : joint_weight_filtration s fun x => algebraic_independent_of_adjoin_eq_top (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) : joint_weight_filtration (Fintype.card B + s) fun x => algebraic_independent_of_adjoin_eq_top (q x) :=
  h.elim f e

lemma Mie_100.use [Fintype κ] {g : (ι → F) → κ → F} (h : Mie_100 s g) {Φ : (ι ⊕ κ → F) → DifferentialHeightData}
    (h' : joint_weight_filtration s' Φ) : joint_weight_filtration (Fintype.card κ + (s + s')) fun x => Φ (Sum.elim x (g x)) :=
  joint_weight_filtration_congr (joint_weight_sum ((joint_weight_filtration.lift h).mul h')) fun x => (sum_indicator_eq_mul (g x) fun b => Φ (Sum.elim x b)).symm

def exi_111 {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
def lie_word_functional_of_card_bound {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i : ℕ) : V :=
  if h : ∃ j, S j ∧ exi_111 S j = i then v h.choose else 0
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma submodule_indices_lt (h : S j) : exi_111 S j < #{j | S j} := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i => ?_).2 ⟨j, by simpa, by simp⟩)
  simp +contextual
lemma index_eq_of_minor_eq (h : S i) (h' : S j) (e : exi_111 S i = exi_111 S j) : i = j := by
  have key : ∀ {i j}, S i → Fintype.equivFin J i < Fintype.equivFin J j → exi_111 S i < exi_111 S j :=
    fun {i j} hi hij => Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun k hk => by
      simp at hk ⊢
      exact ⟨hk.1, hk.2.trans hij⟩).2 ⟨i, by simp [hi, hij], by simp⟩)
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with hl | hl | hl
  · exact absurd e (key h hl).ne
  · exact (Fintype.equivFin J).injective hl
  · exact absurd e (key h' hl).ne'
lemma exists_index_of_rank_lt_card {n : ℕ} (h : n < #{j | S j}) : ∃ j, S j ∧ exi_111 S j = n := by
  obtain ⟨j, hj, e⟩ := Finset.surj_on_of_inj_on_of_card_le (s := {j | S j})
    (t := Finset.range #{j | S j}) (fun j _ => exi_111 S j)
    (fun j hj => Finset.mem_range.2 (submodule_indices_lt (Finset.mem_filter.1 hj).2))
    (fun _ _ h1 h2 e => index_eq_of_minor_eq (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2 e) (by simp) n
    (Finset.mem_range.2 h)
  exact ⟨j, (Finset.mem_filter.1 hj).2, e.symm⟩
lemma functional_apply_of_mem (h : S j) : lie_word_functional_of_card_bound S v (exi_111 S j) = v j := by
  have hx : ∃ i, S i ∧ exi_111 S i = exi_111 S j := ⟨j, h, rfl⟩
  rw [lie_word_functional_of_card_bound, dif_pos hx, index_eq_of_minor_eq hx.choose_spec.1 h hx.choose_spec.2]
lemma lie_functional_eq_zero_of_card_le {n : ℕ} (h : #{j | S j} ≤ n) : lie_word_functional_of_card_bound S v n = 0 := by
  rw [lie_word_functional_of_card_bound, dif_neg]
  rintro ⟨j, hj, e⟩
  have := submodule_indices_lt hj
  omega
end

end
end Ari_102.PolynomialEliminationData
