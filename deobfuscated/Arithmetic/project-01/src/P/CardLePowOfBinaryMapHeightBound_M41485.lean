import P.BoundedFieldList_M18848
import P.FrobeniusDerivativeCriterion_M15881

namespace NumberFieldEmbeddings_1

open Eff_100

section
variable {X : Type} (T : X → X → Bool)

def card_le_pow_of_binary_map_height_bound (l : List X) : List X := l.foldr (fun x k => bif k.any (T x) then k else x :: k) []

theorem pairwise_and_cover_of_selection (l : List X) : (card_le_pow_of_binary_map_height_bound T l).Sublist l ∧ ((card_le_pow_of_binary_map_height_bound T l).Pairwise fun x y => T x y = false) ∧
    ∀ x ∈ l, x ∈ card_le_pow_of_binary_map_height_bound T l ∨ ∃ y ∈ card_le_pow_of_binary_map_height_bound T l, T x y = true := by
  induction l with
  | nil => simp [card_le_pow_of_binary_map_height_bound]
  | cons a l ih =>
    have e : card_le_pow_of_binary_map_height_bound T (a :: l) = bif (card_le_pow_of_binary_map_height_bound T l).any (T a) then card_le_pow_of_binary_map_height_bound T l else a :: card_le_pow_of_binary_map_height_bound T l := rfl
    cases h : (card_le_pow_of_binary_map_height_bound T l).any (T a)
    · rw [e, h, Bool.cond_false]
      refine ⟨ih.1.cons_cons a, .cons (by simpa using h) ih.2.1, List.forall_mem_cons.2 ⟨.inl (.head _), fun x m => ?_⟩⟩
      exact (ih.2.2 x m).imp (.tail _) fun ⟨y, p, q⟩ => ⟨y, .tail _ p, q⟩
    · rw [e, h, Bool.cond_true]
      exact ⟨ih.1.cons a, ih.2.1, List.forall_mem_cons.2 ⟨.inr (by simpa using h), ih.2.2⟩⟩

private theorem computable_list_any {α : Type} [Primcodable α] [Primcodable X] {t : α → X → Bool} {l : α → List X}
    (ht : Computable fun x : α × X => t x.1 x.2) (hl : Computable l) : Computable fun a => (l a).any (t a) := by
  have c : Computable fun x : α × X × Bool => t x.1 x.2.1 :=
    ht.comp (g := fun x : α × X × Bool => (x.1, x.2.1)) (Computable.fst.pair (ind_102.val_166.exists_level_three_translate .snd))
  refine (ind_102.val_166.foldr hl (h := fun a y b => bif t a y then true else b) (s := fun _ => false)
    (ind_102.val_166.cond_1 c (.const true) (ind_102.val_166.snd .snd)) (.const false)).of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons y k ih => rw [List.foldr_cons, ih, List.any_cons]; cases t a y <;> rfl

theorem computable_pairwise_selection {α : Type} [Primcodable α] [Primcodable X] {T : α → X → X → Bool} {l : α → List X}
    (hT : Computable fun x : α × X × X => T x.1 x.2.1 x.2.2) (hl : Computable l) :
    Computable fun a => card_le_pow_of_binary_map_height_bound (T a) (l a) := by
  have k : Computable fun x : α × X × List X => x.2.2 := ind_102.val_166.snd .snd
  have g : Computable fun x : (α × X × List X) × X => (x.1.1, x.1.2.1, x.2) :=
    (ind_102.val_166.exists_level_three_translate .fst).pair ((ind_102.val_166.exists_level_three_translate (ind_102.val_166.snd .fst)).pair .snd)
  have d := computable_list_any (t := fun (x : α × X × List X) y => T x.1 x.2.1 y) ((hT.comp g).of_eq fun _ => rfl) k
  have c : Computable fun x : α × X × List X => x.2.1 :: x.2.2 := Computable.list_cons.comp (ind_102.val_166.exists_level_three_translate .snd) k
  exact (ind_102.val_166.foldr hl (h := fun a x k => bif k.any (T a x) then k else x :: k) (s := fun _ => [])
    (ind_102.val_166.cond_1 d k c) (.const [])).of_eq fun _ => rfl

end

open private AffineRatioCover.exi_108 AffineRatioCover.pullback_point_condition_iff from P.ExistsBoundAfterMatrixMap_M10231 in
open CategoryTheory in
theorem CompatiblePolynomialPresentation.the_101 {K : Equ_100} {x : intermediate_field_type} {A B : Abe_100 K} (h : CompatiblePolynomialPresentation x B) (i : Isomorphic_1 A B) :
    CompatiblePolynomialPresentation x A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨p, q, c, origin, points⟩ := h
  have mor : ∀ P : TranslatedThresholdFamily A, (φ P).derivation_compatibility_of_realizations = P.derivation_compatibility_of_realizations ≫ f.hom.left := fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨p, q, AffineRatioCover.exi_108 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [AffineRatioCover.pullback_point_condition_iff c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (AffineRatioCover.pullback_point_condition_iff c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (AffineRatioCover.pullback_point_condition_iff c f _ y).2 ?_⟩
    have : P.derivation_compatibility_of_realizations = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

end NumberFieldEmbeddings_1
