import P.FgAdjoinAndIsTranscendenceBasis_M67032
import P.Bounded_M51105

noncomputable section

namespace w_arith.SearchHeights_1

open MvPolynomial V.SchemeSetting_1 V.EffectiveForm_1

variable {α β : Type} [Primcodable α] [Primcodable β]

def is_admissible_polynomial_family (p : α → MvPolynomial ℕ ℤ) : Prop := ∃ c : α → Sea_100, Computable c ∧ ∀ a, (c a).val X = p a

def exists_iterate_close_to_constant (x y : ℕ → ℂ) (i : ℕ) : ℂ := if i % 2 = 0 then x (i / 2) else y (i / 2)

def siegel_scale_estimate (E : List Sea_100) (x : ℕ → ℂ) : Prop := ∃ y, ∀ c ∈ E, c.val (exists_iterate_close_to_constant x y) = 0

def uniform_padic_predicate (R : α → (ℕ → ℂ) → Prop) : Prop := ∃ E : α → List Sea_100, Computable E ∧ ∀ a x, R a x ↔ siegel_scale_estimate (E a) x

def sequence_relation_property (R : α → (ℕ → ℂ) → Prop) : Prop := uniform_padic_predicate R ∧ uniform_padic_predicate fun a x => ¬ R a x

def RingExpr (φ : α → (ℕ → ℂ) → ℂ) : Prop := uniform_padic_predicate fun a x => x 0 = φ a fun i => x (i + 1)

def filtration_pair_bound {ι : α → Type} [∀ a, Fintype (ι a)] (enc : ∀ a, ι a → β) : Prop :=
  ∃ l : α → List β, Computable l ∧ ∀ a, (l a : Multiset β) = Finset.univ.val.map (enc a)

def size (c : Sea_100) : ℕ := (c.map fun m => m.2.length + 1).sum

def bound_of_adjoint_spectral_condition {R : Type} (a : R) (x : ℕ → R) (i : ℕ) : R := i.casesOn a x

def exists_independent_subfamily_span_eq {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) (l : ℕ) : R := (T.map x).getD l 0

def DifferentialCoordinateSystem (T : List ℕ) (x : ℕ → ℂ) : Prop := AlgebraicIndependent ℚ fun l : Fin T.length => x (T.get l)

structure ComputablePredicateClosure : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {p : β → _} {f : α → β} : is_admissible_polynomial_family p → Computable f → is_admissible_polynomial_family fun a => p (f a)
  var {α : Type} [Primcodable α] {f : α → ℕ} : Computable f → is_admissible_polynomial_family fun a => X (f a)
  int {α : Type} [Primcodable α] {f : α → ℤ} : Computable f → is_admissible_polynomial_family fun a => (f a : MvPolynomial ℕ ℤ)
  add {α : Type} [Primcodable α] {p q : α → _} : is_admissible_polynomial_family p → is_admissible_polynomial_family q → is_admissible_polynomial_family fun a => p a + q a
  sub {α : Type} [Primcodable α] {p q : α → _} : is_admissible_polynomial_family p → is_admissible_polynomial_family q → is_admissible_polynomial_family fun a => p a - q a
  mul {α : Type} [Primcodable α] {p q : α → _} : is_admissible_polynomial_family p → is_admissible_polynomial_family q → is_admissible_polynomial_family fun a => p a * q a
  ite {α : Type} [Primcodable α] {p q : α → _} {b : α → Prop} [DecidablePred b] : ComputablePred b → is_admissible_polynomial_family p → is_admissible_polynomial_family q →
    is_admissible_polynomial_family fun a => if b a then p a else q a
  sum {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ → _} : Computable n → is_admissible_polynomial_family p →
    is_admissible_polynomial_family fun a => ∑ i ∈ Finset.range (n a), p (a, i)
  prod {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ → _} : Computable n → is_admissible_polynomial_family p →
    is_admissible_polynomial_family fun a => ∏ i ∈ Finset.range (n a), p (a, i)
  subst {α : Type} [Primcodable α] {p : α → _} {q : α × ℕ → _} : is_admissible_polynomial_family p → is_admissible_polynomial_family q →
    is_admissible_polynomial_family fun a => aeval (fun i => q (a, i)) (p a)
  det {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ × ℕ → _} : Computable n → is_admissible_polynomial_family p →
    is_admissible_polynomial_family fun a => (Matrix.of fun i j : Fin (n a) => p (a, i, j)).det
  isZero {α : Type} [Primcodable α] {p : α → _} : is_admissible_polynomial_family p → ComputablePred fun a => p a = 0
  deriv : Computable₂ Sea_100.derivation_complexity_bound
  size : Computable size
  bounded {τ : Type} (c : Sea_100) (v : ℕ → MvPolynomial τ ℤ) : (∀ i, v i = 0 ∨ ∃ t, v i = X t) → Bounded_1 (SearchHeights_1.size c) (c.val v)
  enumerate : ∃ l : ℕ → List Sea_100, Computable l ∧ ∀ s, ∀ n ≤ s, ∀ H : MvPolynomial (Fin n) ℤ, Bounded_1 s H →
    ∃ c ∈ l s, c.val X = rename Fin.val H

structure REPredClosure : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {P : β → Prop} {f : α → β} : REPred P → Computable f →
    REPred fun a => P (f a)
  and {α : Type} [Primcodable α] {P Q : α → Prop} : REPred P → REPred Q → REPred fun a => P a ∧ Q a
  or {α : Type} [Primcodable α] {P Q : α → Prop} : REPred P → REPred Q → REPred fun a => P a ∨ Q a
  ex {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} : REPred P → REPred fun a => ∃ b, P (a, b)
  all {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} {l : α → List β} : REPred P → Computable l →
    REPred fun a => ∀ b ∈ l a, P (a, b)
  primitive_recursive_bound_eq {α : Type} [Primcodable α] {P : α × ℕ → Prop} {n : α → ℕ} : REPred P → Computable n →
    REPred fun a => ∀ i < n a, P (a, i)
  choice {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} : REPred P → ∃ f : α →. β, Partrec f ∧
    ∀ a, (∀ b ∈ f a, P (a, b)) ∧ ((∃ b, P (a, b)) → (f a).Dom)
  computable_witness_eq {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} : REPred P → (∀ a, ∃ b, P (a, b)) →
    ∃ f : α → β, Computable f ∧ ∀ a, P (a, f a)
  lists_of_length_1 {β : Type} [Primcodable β] : ∃ t : List β × ℕ → List (List β), Computable t ∧
    ∀ l n w, w ∈ t (l, n) ↔ w.length = n ∧ ∀ b ∈ w, b ∈ l

structure ComputableFiniteFamilies : Prop where
  fin {α : Type} [Primcodable α] {n : α → ℕ} : Computable n → filtration_pair_bound fun a (i : Fin (n a)) => (i : ℕ)
  prod {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] {ι κ : α → Type} [∀ a, Fintype (ι a)]
    [∀ a, Fintype (κ a)] {e : ∀ a, ι a → β} {e' : ∀ a, κ a → γ} : filtration_pair_bound e → filtration_pair_bound e' →
      filtration_pair_bound fun a (p : ι a × κ a) => (e a p.1, e' a p.2)
  pi {α β : Type} [Primcodable α] [Primcodable β] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β} {n : α → ℕ} :
    Computable n → filtration_pair_bound e → filtration_pair_bound fun a (f : Fin (n a) → ι a) => List.ofFn fun i => e a (f i)
  comp {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β}
    {f : γ → α} : filtration_pair_bound e → Computable f → filtration_pair_bound fun c => e (f c)

structure ComputablePredicateRules : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {R : β → _} {f : α → β} {v : α × ℕ → ℕ} : uniform_padic_predicate R → Computable f →
    Computable v → uniform_padic_predicate fun a x => R (f a) fun i => x (v (a, i))
  pure {α : Type} [Primcodable α] {P : α → Prop} : ComputablePred P → uniform_padic_predicate fun a _ => P a
  zero {α : Type} [Primcodable α] {p : α → _} : is_admissible_polynomial_family p → sequence_relation_property fun a x => aeval x (p a) = 0
  and {α : Type} [Primcodable α] {R S : α → _} : uniform_padic_predicate R → uniform_padic_predicate S → uniform_padic_predicate fun a x => R a x ∧ S a x
  or {α : Type} [Primcodable α] {R S : α → _} : uniform_padic_predicate R → uniform_padic_predicate S → uniform_padic_predicate fun a x => R a x ∨ S a x
  all {α β : Type} [Primcodable α] [Primcodable β] {R : α × β → _} {l : α → List β} : uniform_padic_predicate R → Computable l →
    uniform_padic_predicate fun a x => ∀ b ∈ l a, R (a, b) x
  any {α β : Type} [Primcodable α] [Primcodable β] {R : α × β → _} {l : α → List β} : uniform_padic_predicate R → Computable l →
    uniform_padic_predicate fun a x => ∃ b ∈ l a, R (a, b) x
  ex {α : Type} [Primcodable α] {R : α → (ℕ → ℂ) → (ℕ → ℂ) → Prop} :
    (uniform_padic_predicate fun a z => R a (fun i => z (2 * i)) fun i => z (2 * i + 1)) → uniform_padic_predicate fun a x => ∃ y, R a x y
  map {α : Type} [Primcodable α] {R : α → _} : uniform_padic_predicate R → ∀ a x (σ : ℂ →+* ℂ), R a x → R a (σ ∘ x)

structure ComputableRingExprRules : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {φ : β → _} {f : α → β} {v : α × ℕ → ℕ} : RingExpr φ → Computable f →
    Computable v → RingExpr fun a x => φ (f a) fun i => x (v (a, i))
  var {α : Type} [Primcodable α] {f : α → ℕ} : Computable f → RingExpr fun a x => x (f a)
  int {α : Type} [Primcodable α] {f : α → ℤ} : Computable f → RingExpr fun a _ => f a
  val {α : Type} [Primcodable α] {c : α → Sea_100} {φ : α × ℕ → _} : Computable c → RingExpr φ →
    RingExpr fun a x => (c a).val fun i => φ (a, i) x
  add {α : Type} [Primcodable α] {φ ψ : α → _} : RingExpr φ → RingExpr ψ → RingExpr fun a x => φ a x + ψ a x
  sub {α : Type} [Primcodable α] {φ ψ : α → _} : RingExpr φ → RingExpr ψ → RingExpr fun a x => φ a x - ψ a x
  mul {α : Type} [Primcodable α] {φ ψ : α → _} : RingExpr φ → RingExpr ψ → RingExpr fun a x => φ a x * ψ a x
  div {α : Type} [Primcodable α] {φ ψ : α → _} : RingExpr φ → RingExpr ψ → RingExpr fun a x => φ a x / ψ a x
  pow {α : Type} [Primcodable α] {φ : α → _} {n : α → ℕ} : RingExpr φ → Computable n → RingExpr fun a x => φ a x ^ n a
  ite {α : Type} [Primcodable α] {φ ψ : α → _} {b : α → Prop} [DecidablePred b] : ComputablePred b → RingExpr φ → RingExpr ψ →
    RingExpr fun a x => if b a then φ a x else ψ a x
  cons {α : Type} [Primcodable α] {φ : α → _} {ψ : α × ℕ → _} : RingExpr φ → RingExpr ψ →
    RingExpr fun (p : α × ℕ) x => bound_of_adjoint_spectral_condition (φ p.1 x) (fun i => ψ (p.1, i) x) p.2
  pick {α : Type} [Primcodable α] {T : α → List ℕ} {ψ : α × ℕ → _} : Computable T → RingExpr ψ →
    RingExpr fun (p : α × ℕ) x => exists_independent_subfamily_span_eq (T p.1) (fun i => ψ (p.1, i) x) p.2
  sum {α β : Type} [Primcodable α] [Primcodable β] {φ : α × β → _} {l : α → List β} : RingExpr φ → Computable l →
    RingExpr fun a x => ((l a).map fun b => φ (a, b) x).sum
  prod {α β : Type} [Primcodable α] [Primcodable β] {φ : α × β → _} {l : α → List β} : RingExpr φ → Computable l →
    RingExpr fun a x => ((l a).map fun b => φ (a, b) x).prod
  det {α : Type} [Primcodable α] {n : α → ℕ} {φ : α × ℕ × ℕ → _} : Computable n → RingExpr φ →
    RingExpr fun a x => (Matrix.of fun i j : Fin (n a) => φ (a, i, j) x).det
  presentation_polynomials {α β : Type} [Primcodable α] [Primcodable β] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β}
    {φ : α × β → _} : filtration_pair_bound e → RingExpr φ →
      (RingExpr fun a x => ∑ i, φ (a, e a i) x) ∧ RingExpr fun a x => ∏ i, φ (a, e a i) x
  eq {α : Type} [Primcodable α] {φ ψ : α → _} : RingExpr φ → RingExpr ψ → sequence_relation_property fun a x => φ a x = ψ a x
  not {α : Type} [Primcodable α] {R : α → _} : sequence_relation_property R → sequence_relation_property fun a x => ¬ R a x
  and {α : Type} [Primcodable α] {R S : α → _} : sequence_relation_property R → sequence_relation_property S → sequence_relation_property fun a x => R a x ∧ S a x
  or {α : Type} [Primcodable α] {R S : α → _} : sequence_relation_property R → sequence_relation_property S → sequence_relation_property fun a x => R a x ∨ S a x
  list_witness_eq {α β : Type} [Primcodable α] [Primcodable β] {R : α × β → _} {l : α → List β} : sequence_relation_property R → Computable l →
    (sequence_relation_property fun a x => ∀ b ∈ l a, R (a, b) x) ∧ sequence_relation_property fun a x => ∃ b ∈ l a, R (a, b) x
  below {α : Type} [Primcodable α] {R : α × ℕ → _} {n : α → ℕ} : sequence_relation_property R → Computable n →
    (sequence_relation_property fun a x => ∀ i < n a, R (a, i) x) ∧ sequence_relation_property fun a x => ∃ i < n a, R (a, i) x
  finite_type_witness_eq {α β : Type} [Primcodable α] [Primcodable β] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β}
    {R : α × β → _} : filtration_pair_bound e → uniform_padic_predicate R →
      (uniform_padic_predicate fun a x => ∀ i, R (a, e a i) x) ∧ uniform_padic_predicate fun a x => ∃ i, R (a, e a i) x

def chart_good_locus : Prop := ∀ (E : List Sea_100) (T : List ℕ), (∀ x, siegel_scale_estimate E x → ¬ DifferentialCoordinateSystem T x) →
  ∃ D : Sea_100, D.val (exists_independent_subfamily_span_eq (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0 ∧ ∀ x, siegel_scale_estimate E x → D.val (exists_independent_subfamily_span_eq T x) = 0

def polynomial_lifting_condition_4 : Prop := ∀ (α : Type) [Primcodable α] (R : α → (ℕ → ℂ) → Prop), uniform_padic_predicate R →
  (REPred fun a => ∀ x, ¬ R a x) ∧ ∀ T : α → List ℕ, Computable T → REPred fun a => ∀ x, R a x → ¬ DifferentialCoordinateSystem (T a) x

def variable_degree_bound : Prop := bombieri_lang_height_bound_2 → REPredClosure → ComputablePredicateClosure

def mv_polynomial_specialization_1 : Prop := bombieri_lang_height_bound_2 → ComputablePredicateClosure → ComputablePredicateRules

def computable_polynomial_predicate_2 : Prop := bombieri_lang_height_bound_2 → ComputablePredicateClosure → ComputablePredicateRules → ComputableRingExprRules

def mv_polynomial_restriction : Prop := bombieri_lang_height_bound_2 → chart_good_locus

def polynomial_lifting_of_computable_rules : Prop := bombieri_lang_height_bound_2 → ComputablePredicateClosure → REPredClosure → ComputablePredicateRules → ComputableRingExprRules → chart_good_locus → polynomial_lifting_condition_4

end w_arith.SearchHeights_1
