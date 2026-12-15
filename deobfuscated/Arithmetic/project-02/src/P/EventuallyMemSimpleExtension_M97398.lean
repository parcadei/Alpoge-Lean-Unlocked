import P.EquivariantRadialContraction_M86133

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds.IntermediateFieldSubmodule

open IntermediateFieldIndependence_2 IntermediateField Filter
open scoped Classical

variable {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] {φ : I → k₀ → k}
  {Φ : ∀ i, F₀ → F i}

theorem eventually_mem_simple_extension (hL : TwoPointTestFunction U φ Φ) (x : F₀) {a : F₀} (ha : a ∈ k₀⟮x⟯) :
    ∀ᶠ i in U, Φ i a ∈ k⟮Φ i x⟯ := by
  let T : IntermediateField k₀ F₀ :=
    (hL.hom.subfield_preimage_family fun i => (k⟮Φ i x⟯).toSubfield).toIntermediateField fun c => by
      show ∀ᶠ i in (U : Filter I), Φ i (algebraMap k₀ F₀ c) ∈ (k⟮Φ i x⟯).toSubfield
      filter_upwards [hL.comm c] with i hi
      rw [hi]
      exact IntermediateField.algebraMap_mem _ _
  have hx : x ∈ T := Eventually.of_forall fun i => IntermediateField.mem_adjoin_simple_self k (Φ i x)
  exact adjoin_simple_le_iff.mpr hx ha

end w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds.IntermediateFieldSubmodule

namespace w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds

open IntermediateFieldIndependence_2 IntermediateField Filter IntermediateFieldSubmodule
open scoped Classical

theorem intermediate_polynomial_submodule_criterion : intermediate_relation_condition := by
  intro hC hD hS hU I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL X₀ X sp hX commuting_matrix_polynomial_relation
  have hK : ∀ P, ∀ᶠ i in U, (X i).K (sp i P) = X₀.K P := by
    intro P
    obtain ⟨z, hz⟩ := hC.algebraic_extension_condition_3 k₀ F₀ P
    filter_upwards [commuting_matrix_polynomial_relation.ord P z, commuting_matrix_polynomial_relation.ord P (X₀.D z),
      hD I U k₀ F₀ k F φ Φ hL X₀ (fun i => (X i).D) z, hX] with i h1 h2 h3 h4
    rw [hz] at h1
    rw [hC.field_extension_condition_11 k (F i) (X i) (sp i P) (Φ i z) h1, hC.field_extension_condition_11 k₀ F₀ X₀ P z hz, h3, ← h4, (X i).hD,
      mul_one, h2]
  have hme_109 : ∀ Q : ∀ i, Place_1 k (F i), IndependentTriple U Φ Q → ∀ᶠ i in U, (X i).K (Q i) = 0 := by
    intro Q hQ
    have hx₀ : ∀ c, X₀.x ≠ algebraMap k₀ F₀ c := fun c h => by
      have h1 := X₀.hD
      rw [h, Derivation.map_algebraMap] at h1
      exact zero_ne_one h1
    have := (hC.divisor_degree_1 k₀ F₀ X₀.x hx₀).1
    let e := Module.finBasis k₀⟮X₀.x⟯ F₀
    have hlo_136 : Submodule.span k₀⟮X₀.x⟯ (Set.range e) = ⊤ := e.span_eq
    choose a ha using fun j => (Submodule.mem_span_range_iff_exists_fun k₀⟮X₀.x⟯).mp
      (hlo_136 ▸ Submodule.mem_top : X₀.D (e j) ∈ Submodule.span k₀⟮X₀.x⟯ (Set.range e))
    filter_upwards [hS I U k₀ F₀ k F φ Φ hL X₀.x _ e hlo_136, hX, hQ X₀.x,
      eventually_all.2 fun j => eventually_all.2 fun l => eventually_mem_simple_extension hL X₀.x (a j l).2,
      eventually_all.2 fun j => hQ (e j),
      eventually_all.2 fun j => eventually_all.2 fun l => hQ (a j l),
      eventually_all.2 fun j => hD I U k₀ F₀ k F φ Φ hL X₀ (fun i => (X i).D) (e j),
      eventually_all.2 fun j => hL.hom.weighted_laurent_linear_combination Finset.univ (fun l => (a j l : F₀)) e]
      with i hsi hxi h_loc_6467 hm he hqa hde hsum
    have hm' : ∀ j l, Φ i (a j l) ∈ k⟮(X i).x⟯ := fun j l => hxi ▸ hm j l
    refine hU k (F i) (X i) (Q i) _ (fun j => Φ i (e j)) (fun j l => ⟨Φ i (a j l), hm' j l⟩)
      ((hC.field_algebra_condition_4 k (F i) (Q i) _).mp (hxi ▸ h_loc_6467)) (hxi ▸ hsi) fun j => ⟨(hC.field_algebra_condition_4 _ _ _ _).mp (he j),
        ?_, fun l => (hC.field_algebra_condition_4 _ _ _ _).mp (hqa j l)⟩
    rw [hde j, ← hxi, (X i).hD, mul_one, ← ha j]
    simp only [IntermediateField.smul_def, smul_eq_mul] at hsum ⊢
    exact hsum j
  have hb : ∀ᶠ i in U, ∀ Q, (X i).K Q ≠ 0 → ∃ P, X₀.K P ≠ 0 ∧ Q = sp i P := by
    have : ∀ i, Nonempty (Place_1 k (F i)) := fun i =>
      haveI := hC.algebraic_field_condition_1 k (F i)
      inferInstance
    refine eventually_forall_of_forall_eventually_1 U (fun i Q => (X i).K Q ≠ 0 → ∃ P, X₀.K P ≠ 0 ∧ Q = sp i P) fun Q => ?_
    rcases commuting_matrix_polynomial_relation.all Q with hQ | ⟨P, hP⟩
    · filter_upwards [hme_109 Q hQ] with i hi h
      exact absurd hi h
    · by_cases h0 : X₀.K P = 0
      · filter_upwards [hP, hK P] with i h1 h2 h
        rw [h1, h2] at h
        exact absurd h0 h
      · filter_upwards [hP] with i h1 _
        exact ⟨P, h0, h1⟩
  refine ⟨hK, hb, ?_⟩
  have hinj : ∀ᶠ i in U, ∀ P ∈ X₀.K.support, ∀ P' ∈ X₀.K.support, P ≠ P' → sp i P ≠ sp i P' := by
    refine eventually_all_finset _ |>.2 fun P _ => eventually_all_finset _ |>.2 fun P' _ => ?_
    by_cases h : P = P'
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · filter_upwards [commuting_matrix_polynomial_relation.inj P P' h] with i hi _
      exact hi
  filter_upwards [hb, hinj, eventually_all_finset _ |>.2 fun P _ => hK P] with i pri_105 hi hk
  have hsub : (X i).K.support ⊆ X₀.K.support.image (sp i) := fun Q hQ => by
    obtain ⟨P, hP, rfl⟩ := pri_105 Q (Finsupp.mem_support_iff.mp hQ)
    exact Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hP)
  have exists_weighted_homogeneous_monic_relation : (X i).K.finrank_adjoin_le_card_of_galois_labels = X₀.K.finrank_adjoin_le_card_of_galois_labels := by
    unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
    rw [Finsupp.sum_of_support_subset _ hsub _ fun _ _ => rfl, Finset.sum_image, Finsupp.sum]
    · exact Finset.sum_congr rfl fun P hP => hk P hP
    · intro P hP P' hP' h
      by_contra eva_108
      exact hi P hP P' hP' eva_108 h
  have h1 := hC.algebraic_extension_condition_2 k (F i) (X i)
  have h2 := hC.algebraic_extension_condition_2 k₀ F₀ X₀
  omega

end w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds
