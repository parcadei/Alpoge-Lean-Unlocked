module

public import P.UpZero_M04920

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1
open Flat (half_support_integral)

structure FinitelyIndexedTypes : Type 1 where
  L : Type
  X : L → Type
  [h_arg_12038 : Fintype L]
  [h_arg_10539 : DecidableEq L]
  [sum_index_eq : ∀ l, Fintype (X l)]
  d : L → double_block_equiv
  wt : ∀ l, X l → ℝ
  blank : ∀ l, X l
  weight_blank : ∀ l, wt l (blank l) = 0

attribute [instance] FinitelyIndexedTypes.h_arg_12038 FinitelyIndexedTypes.h_arg_10539 FinitelyIndexedTypes.sum_index_eq

inductive MarkedLabel (L : Type) : Type
  | o | z | t
  | local_valuation_transfer_of_variable_family (l : L)
  deriving DecidableEq

namespace MarkedLabel
variable {L : Type}

def option_equiv_marked_label (L : Type) : Option (Option (Option L)) ≃ MarkedLabel L where
  toFun | none => o | some none => z | some (some none) => t | some (some (some l)) => local_valuation_transfer_of_variable_family l
  invFun | o => none | z => some none | t => some (some none) | local_valuation_transfer_of_variable_family l => some (some (some l))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

instance [Fintype L] : Fintype (MarkedLabel L) := Fintype.ofEquiv _ (option_equiv_marked_label L)

@[to_additive]
theorem prod_eq [Fintype L] {M : Type} [CommMonoid M] (f : MarkedLabel L → M) :
    ∏ v, f v = f o * f z * f t * ∏ l, f (local_valuation_transfer_of_variable_family l) := by
  rw [← (option_equiv_marked_label L).prod_comp]
  simp [Fintype.prod_option, option_equiv_marked_label, mul_assoc]

@[reducible] def pro_100 (O Z K : Type) (X : L → Type) : MarkedLabel L → Type := MarkedLabel.rec O Z K X

def assemble_indexed_family {O Z K : Type} {X : L → Type} (a : O) (b : Z) (k : K) (x : ∀ l, X l) :
    ∀ v, pro_100 O Z K X v :=
  MarkedLabel.rec a b k x

def derivation_minor_term (O Z K : Type) (X : L → Type) : O × Z × K × (∀ l, X l) ≃ ∀ v, pro_100 O Z K X v where
  toFun p := assemble_indexed_family p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun x := (x o, x z, x t, fun l => x (local_valuation_transfer_of_variable_family l))
  left_inv _ := rfl
  right_inv x := by funext v; cases v <;> rfl

theorem derivation_embedding_induction {O Z K : Type} {X : L → Type} (x : ∀ v, pro_100 O Z K X v) :
    ∃ a b k y, x = assemble_indexed_family a b k y :=
  ⟨_, _, _, _, ((derivation_minor_term O Z K X).right_inv x).symm⟩

end MarkedLabel

def FinitelyIndexedTypes.exists_alg_closed_valuation_extension (H : FinitelyIndexedTypes) (h s : ℝ) : MarkedLabel H.L → double_block_equiv := MarkedLabel.rec 0 !₂[0, h] !₂[0, s] H.d

structure WeightedIrreducibilityBounds (H : FinitelyIndexedTypes) (K : Type) : Type 1 where
  O : Type
  Z : Type
  [h_arg_1071 : Fintype O]
  [fin_equiv_zmod : Fintype Z]
  T : O → Z → K → (∀ l, H.X l) → ℚ
  w : O → ℝ

attribute [instance] WeightedIrreducibilityBounds.h_arg_1071 WeightedIrreducibilityBounds.fin_equiv_zmod

namespace WeightedIrreducibilityBounds
variable {H : FinitelyIndexedTypes} {K : Type} [Fintype K]

@[reducible] def finite_variable_family_of_weighted_bounds (A : WeightedIrreducibilityBounds H K) (h s : ℝ) : FiniteVariableFamily where
  V := MarkedLabel H.L
  X := MarkedLabel.pro_100 A.O A.Z K H.X
  sum_index_eq := MarkedLabel.rec A.h_arg_1071 A.fin_equiv_zmod inferInstance H.sum_index_eq
  T x := A.T (x .o) (x .z) (x .t) fun l => x (.local_valuation_transfer_of_variable_family l)
  y := H.exists_alg_closed_valuation_extension h s
  wt := MarkedLabel.rec A.w (fun _ => 0) (fun _ => 0) H.wt
  wei_121 := 0

variable {A B C : WeightedIrreducibilityBounds H K} {h s G : ℝ}

theorem marked_label_weight (A : WeightedIrreducibilityBounds H K) (h s : ℝ) (a b k x) :
    (A.finite_variable_family_of_weighted_bounds h s).norm_sum_le_homogeneous_card (MarkedLabel.assemble_indexed_family a b k x) = A.w a + ∑ l, H.wt l (x l) := by
  simp [FiniteVariableFamily.norm_sum_le_homogeneous_card, MarkedLabel.sum_eq, MarkedLabel.assemble_indexed_family]

theorem assembled_label_weight (A : WeightedIrreducibilityBounds H K) (h s : ℝ) (a b k) :
    (A.finite_variable_family_of_weighted_bounds h s).norm_sum_le_homogeneous_card (MarkedLabel.assemble_indexed_family a b k H.blank) = A.w a := by
  simp [marked_label_weight, H.weight_blank]

def BasedComparisonFamily (A B : WeightedIrreducibilityBounds H K) : Prop :=
  ∃ (P : A.O → B.O → ℚ) (Q : A.Z → B.Z → ℚ),
    (∀ a b k x, A.T a b k x = ∑ a', ∑ b', P a a' * Q b b' * B.T a' b' k x) ∧
      ∀ a a', P a a' ≠ 0 → A.w a ≤ B.w a'

theorem BasedComparisonFamily.prime_degree_bounds_map_cast_int_matrix (hr : A.BasedComparisonFamily B) (h s : ℝ) : (A.finite_variable_family_of_weighted_bounds h s).labelled_configuration_relation (B.finite_variable_family_of_weighted_bounds h s) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  let M (j : MarkedLabel H.L) (x : ∀ v, MarkedLabel.pro_100 A.O A.Z K H.X v) (x' : ∀ v, MarkedLabel.pro_100 B.O B.Z K H.X v) : ℚ :=
    match j with
    | .o => P (x .o) (x' .o)
    | .z => Q (x .z) (x' .z)
    | .t => if x .t = x' .t then 1 else 0
    | .local_valuation_transfer_of_variable_family l => if x (.local_valuation_transfer_of_variable_family l) = x' (.local_valuation_transfer_of_variable_family l) then 1 else 0
  have hM : ∀ a b k y a' b' k' y', ∏ j, M j (MarkedLabel.assemble_indexed_family a b k y) (MarkedLabel.assemble_indexed_family a' b' k' y') =
      if k = k' ∧ y = y' then P a a' * Q b b' else 0 := by
    intro a b k y a' b' k' y'
    rw [MarkedLabel.prod_eq]
    show P a a' * Q b b' * (if k = k' then 1 else 0) * ∏ l, (if y l = y' l then 1 else 0) = _
    by_cases hy : y = y'
    · subst hy
      split_ifs <;> simp_all
    · obtain ⟨l, hl⟩ := Function.ne_iff.1 hy
      rw [Finset.prod_eq_zero (mem_univ l) (by simp [hl])]
      simp [hy]
  refine .single (finite_configuration_locality (H.exists_alg_closed_valuation_extension h s) M ?_ ?_ ?_)
  · intro j x₁ x₂ x₁' x₂' e e'
    have e₁ := e j rfl
    have e₂ := e' j rfl
    cases j <;> simp only [M, e₁, e₂]
  · intro x
    obtain ⟨a, b, k, y, rfl⟩ := MarkedLabel.derivation_embedding_induction x
    let _ : ∀ v, Fintype (MarkedLabel.pro_100 B.O B.Z K H.X v) := (B.finite_variable_family_of_weighted_bounds h s).sum_index_eq
    have hl : ∀ p, MarkedLabel.derivation_minor_term B.O B.Z K H.X p = MarkedLabel.assemble_indexed_family p.1 p.2.1 p.2.2.1 p.2.2.2 := fun _ => rfl
    rw [← (MarkedLabel.derivation_minor_term B.O B.Z K H.X).sum_comp]
    simp only [hl, hM]
    simp [Fintype.sum_prod_type, hT, ite_and, ite_mul, MarkedLabel.assemble_indexed_family]
  · intro x x' _ eva_108
    obtain ⟨a, b, k, y, rfl⟩ := MarkedLabel.derivation_embedding_induction x
    obtain ⟨a', b', k', y', rfl⟩ := MarkedLabel.derivation_embedding_induction x'
    rw [hM] at eva_108
    obtain ⟨⟨rfl, rfl⟩, hPQ⟩ : (k = k' ∧ y = y') ∧ P a a' * Q b b' ≠ 0 := by
      split_ifs at eva_108 with hk
      exacts [⟨hk, eva_108⟩, absurd rfl eva_108]
    rw [marked_label_weight, marked_label_weight]
    linarith [hw a a' (left_ne_zero_of_mul hPQ)]

omit [Fintype K] in
theorem BasedComparisonFamily.based_comparison_of_weight_le (f : A.O → B.O) (g : A.Z → B.Z) (hT : ∀ a b, A.T a b = B.T (f a) (g b))
    (hw : ∀ a, A.w a ≤ B.w (f a)) : A.BasedComparisonFamily B := by
  classical
  refine ⟨fun a a' => if f a = a' then 1 else 0, fun b b' => if g b = b' then 1 else 0,
    fun a b k x => by simp [hT, ite_mul], fun a a' eva_108 => ?_⟩
  obtain rfl : f a = a' := by simpa using eva_108
  exact hw a

@[reducible] def add (A B : WeightedIrreducibilityBounds H K) : WeightedIrreducibilityBounds H K where
  O := A.O ⊕ B.O
  Z := A.Z ⊕ B.Z
  T | .inl a, .inl b => A.T a b
    | .inr a, .inr b => B.T a b
    | _, _ => 0
  w := Sum.elim A.w B.w

@[inherit_doc] scoped infixr:65 " ⊞ " => WeightedIrreducibilityBounds.add

omit [Fintype K] in
theorem BasedComparisonFamily.leading_term_add_of_vanish (hr : A.BasedComparisonFamily B) (C : WeightedIrreducibilityBounds H K) : (A ⊞ C).BasedComparisonFamily (B ⊞ C) := by
  classical
  obtain ⟨P, Q, hT, hw⟩ := hr
  let I {X Y : Type} (c : X) : Y ⊕ X → ℚ := Sum.elim 0 fun c' => if c = c' then 1 else 0
  refine ⟨Sum.elim (fun a => Sum.elim (P a) 0) I, Sum.elim (fun b => Sum.elim (Q b) 0) I, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp [I, Fintype.sum_sum_type, hT, ite_mul]
  · rintro (a | a) (a' | a') eva_108 <;> simp [I] at eva_108 ⊢
    · exact hw a a' eva_108
    · simp [eva_108]

omit [Fintype K] in
theorem weighted_sum_commutes_up_to_comparison (A B : WeightedIrreducibilityBounds H K) : (A ⊞ B).BasedComparisonFamily (B ⊞ A) :=
  BasedComparisonFamily.based_comparison_of_weight_le Sum.swap Sum.swap (by rintro (a | a) (b | b) <;> rfl)
    (by rintro (a | a) <;> exact le_rfl)

omit [Fintype K] in
theorem sum_assoc_comparison (A B C : WeightedIrreducibilityBounds H K) : ((A ⊞ B) ⊞ C).BasedComparisonFamily (A ⊞ B ⊞ C) :=
  BasedComparisonFamily.based_comparison_of_weight_le (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _)
    (by rintro ((a | a) | a) ((b | b) | b) <;> rfl) (by rintro ((a | a) | a) <;> exact le_rfl)

omit [Fintype K] in
theorem comparison_add_assoc (A B C : WeightedIrreducibilityBounds H K) : (A ⊞ B ⊞ C).BasedComparisonFamily ((A ⊞ B) ⊞ C) :=
  BasedComparisonFamily.based_comparison_of_weight_le (Equiv.sumAssoc _ _ _).symm (Equiv.sumAssoc _ _ _).symm
    (by rintro (a | a | a) (b | b | b) <;> rfl) (by rintro (a | a | a) <;> exact le_rfl)

omit [Fintype K] in
theorem transfer_of_based_comparison (A B : WeightedIrreducibilityBounds H K) : A.BasedComparisonFamily (A ⊞ B) :=
  BasedComparisonFamily.based_comparison_of_weight_le Sum.inl Sum.inl (fun _ _ => rfl) fun _ => le_rfl

end WeightedIrreducibilityBounds
end Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1
