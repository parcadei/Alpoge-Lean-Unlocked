import P.ExistsPolynomialLiftWithSupport_M06234

noncomputable section

namespace w_arith.EffectiveForm_1

open MvPolynomial Module DynamicalSetting_1 ValuedFieldExtensions_5 FieldArithmetic_2
open scoped Classical

theorem valuation_norm_bound_holds : valuation_norm_bound := by
  intro hP blo_104 D T hR hH P _ V κ _ a R h_arg_13017 hypersurface_presentation_inr thin I _ S hS
  have d : uniform_complex_relation (fun p : Σ π, I π => V p.1 ⊕ Unit) fun p y => R p.1 (y ∘ .inl) ∧
      y (.inr ()) = S p.1 ⟨ℂ, y ∘ .inl, .trivial⟩ p.2 :=
    D.and (uniform_padic_predicate_reindex (V' := fun p : Σ π, I π => V p.1 ⊕ Unit) hypersurface_presentation_inr (.finsum_sigma_of_finite_support .id') fun _ => Sum.inl)
      (evaluation_relation_of_pullback D T (V' := fun p : Σ π, I π => V p.1 ⊕ Unit) hS.2 (fun _ => Sum.inl) fun _ => Sum.inr ())
  obtain ⟨c₀, h_arg_1068, hc₀⟩ := hR (Σ π, I π) _ (fun p => κ p.1) (fun p j => Sum.inl (a p.1 j)) _ (h_arg_13017.comp (.finsum_sigma_of_finite_support .id')) d
  obtain ⟨c, scaled_matrix_product_expansion, hc⟩ := h_arg_1068.exists_uniform_eventual_bound
  have combined_coordinate_index := hS.1.2
  refine ⟨fun π => Nat.card (I π) * (c π + 1) ^ 2 + c π, by fun_prop, fun π σ y v hy => ?_⟩
  have h0 : 0 ≤ ht (y ∘ a π) := (hP.part.1 _ _ (y ∘ a π) _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  let s : I π → base_field := S π ⟨base_field, y, v⟩
  have key : ∀ i, ht ![s i] ≤ (c π + 1) ^ 2 * (ht (y ∘ a π) + 1) ∧ valued_extension_condition.number_field_descent fun F _ _ _ =>
      (∀ j, GeneratedFunctionAlgebra F (y (a π j))) → ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ c π ∧ Polynomial.aeval (s i) q = 0 := by
    intro i
    obtain ⟨p, hp, hz, t, ht⟩ := hc₀ ⟨π, i⟩ (Sum.elim (σ ∘ y) fun _ => σ (s i)) (.inr ())
      ⟨hy, (FieldArithmetic_2.map hS π σ y v _ i).symm⟩ (by
        refine ((thin π (σ ∘ y ∘ a π)).image fun x => (S π ⟨ℂ, x, .trivial⟩ i : ℂ)).mono ?_
        rintro _ ⟨y', ⟨h1, h2⟩, h3, rfl⟩
        exact ⟨y' ∘ .inl, ⟨h1, h3⟩, h2.symm⟩)
    have hp' : primrec_homogeneous_vanishing_bound p ≤ c π := hp.trans (hc π i)
    have hz' : aeval (fun o : Option (κ π) => o.elim (s i) (y ∘ a π)) p = 0 := by
      apply σ.injective
      rw [map_zero, ← hz]
      refine (comp_aeval_apply (φ := σ.toIntAlgHom) _ p).trans ?_
      congr 2
      funext o
      cases o <;> rfl
    obtain ⟨h1, h2⟩ := hH (κ π) p σ (y ∘ a π) (s i) t hz' ht
    refine ⟨h1.trans (by gcongr), fun F _ _ _ hF => ?_⟩
    obtain ⟨q, q0, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := h2 F hF
    exact ⟨q, q0, bracket_quadratic_form_le.trans hp', definable_formula_exists_arrays⟩
  have := Fintype.ofFinite (I π)
  refine ⟨(blo_104 (I π) s _ fun i => (key i).1).trans ?_, fun F _ _ _ hF i => ?_⟩
  · rw [← mul_assoc, ← Nat.card_eq_fintype_card]
    gcongr
    push_cast
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · obtain ⟨q, q0, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (key i).2 F hF
    exact ⟨q, q0, bracket_quadratic_form_le.trans (Nat.le_add_left _ _), definable_formula_exists_arrays⟩

end w_arith.EffectiveForm_1
