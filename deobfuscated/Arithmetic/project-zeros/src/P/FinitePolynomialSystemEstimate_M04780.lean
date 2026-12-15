module

public import P.CombineResidueFamilies_M10520

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open Ari_102.PrimeLocalAnalysis

abbrev Box {σ : Type} (q : σ → ℕ) : Type := ∀ α, ZMod (q α)

abbrev endpoint_order_condition (Pl h_arg_11590 σ : Type) : Type := (Pl × Fin 2) ⊕ h_arg_11590 ≃ σ

namespace endpoint_order_condition

variable {Pl h_arg_11590 σ : Type} (e : endpoint_order_condition Pl h_arg_11590 σ)

def up (π : Pl) : σ := e (Sum.inl (π, 0))

def lo (π : Pl) : σ := e (Sum.inl (π, 1))

def residue_index_condition_1 (α : σ) : Prop := ∃ π, e.lo π = α

def torus_realization_condition (α : σ) : Prop := ∃ π, e.up π = α

variable {q : σ → ℕ}

def translate_box (v : ℤ) (X : Box q) : Box q := fun α =>
  match e.symm α with
  | Sum.inl (π, i) =>
      if i = 0 then X α + (((v * ((X (e.lo π)).val : ℤ) : ℤ)) : ZMod (q α)) else X α
  | Sum.inr _ => X α

theorem translate_box_up (v : ℤ) (X : Box q) (π : Pl) :
    e.translate_box v X (e.up π) = X (e.up π) + (((v * ((X (e.lo π)).val : ℤ) : ℤ)) : ZMod (q (e.up π))) := by
  simp [translate_box, up]

theorem translate_box_lower (v : ℤ) (X : Box q) (π : Pl) : e.translate_box v X (e.lo π) = X (e.lo π) := by
  simp [translate_box, lo]

theorem translate_box_right (v : ℤ) (X : Box q) (j : h_arg_11590) : e.translate_box v X (e (Sum.inr j)) = X (e (Sum.inr j)) := by
  simp [translate_box]

theorem translate_box_neg_cancel_1 (v : ℤ) (X : Box q) : e.translate_box (-v) (e.translate_box v X) = X := by
  funext α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · fin_cases i
    · show e.translate_box (-v) (e.translate_box v X) (e.up π) = X (e.up π)
      rw [translate_box_up, translate_box_up, translate_box_lower]
      push_cast
      ring
    · show e.translate_box (-v) (e.translate_box v X) (e.lo π) = X (e.lo π)
      rw [translate_box_lower, translate_box_lower]
  · rw [translate_box_right, translate_box_right]

theorem translate_box_neg_cancel (v : ℤ) (X : Box q) : e.translate_box v (e.translate_box (-v) X) = X := by
  have h := e.translate_box_neg_cancel_1 (-v) X
  rwa [neg_neg] at h

def finite_polynomial_system_estimate (v : ℤ) : Box q ≃ Box q where
  toFun := e.translate_box v
  invFun := e.translate_box (-v)
  left_inv := e.translate_box_neg_cancel_1 v
  right_inv := e.translate_box_neg_cancel v

theorem box_update_apply_of_inactive (v : ℤ) (X : Box q) (α : σ) (hα : ¬ e.torus_realization_condition α) : e.finite_polynomial_system_estimate v X α = X α := by
  show e.translate_box v X α = X α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · fin_cases i
    · exact absurd ⟨π, rfl⟩ hα
    · exact e.translate_box_lower v X π
  · exact e.translate_box_right v X j

theorem system_estimate_up (v : ℤ) (X : Box q) (π : Pl) :
    e.finite_polynomial_system_estimate v X (e.up π) = X (e.up π) + (((v * ((X (e.lo π)).val : ℤ) : ℤ)) : ZMod (q (e.up π))) :=
  e.translate_box_up v X π

theorem prime_system_estimate [Fintype σ] [DecidableEq σ] [∀ α, NeZero (q α)] (v : ℤ) :
    padic_coefficient_condition (e.finite_polynomial_system_estimate (q := q) v) :=
  uniform_fibers_of_equiv _

end endpoint_order_condition

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
