import P.FieldPolynomialGeneration_M11862

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1

def finite_projective_prime_coordinate_fields_locus : Prop := ∀ (F : Type) [Field F] [CharZero F] (X : HomogeneousPrimeIdeal F), (⊤ : IntermediateField ℚ F).FG →
  {x : Projectivization F (Fin (X.M + 1) → F) | X.DifferentialGenericPoint x.rep ∧ ¬ ∃ (I : Ideal (MvPolynomial (Fin (X.M + 1)) F))
    (_ : I.IsPrime) (hI : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I) (hr : ∃ b, MvPolynomial.X b ∉ I) (n : ℕ),
      X.ideal ≤ I ∧ (∀ p ∈ I, aeval x.rep p = 0) ∧ 0 < n ∧ HasTrdeg_1 F (HomogeneousPrimeIdeal.mk X.M I hI hr).coordinate_field_of_two_families n ∧
        dyadic_derivation_condition.bombieri_lang_bound_1 F (HomogeneousPrimeIdeal.mk X.M I hI hr).coordinate_field_of_two_families}.Finite

theorem interfield_relation_of_dense_components (dense : dyadic_derivation_condition.bombieri_lang_bound_of_not_bombieri_field) (component : bombieri_lang_condition) : finite_projective_prime_coordinate_fields_locus := by
  intro F _ _ X hF
  by_contra hinf
  obtain ⟨V, hM, n, Q, hn, trace_bound_of_entry_bounds, hQ, hg⟩ := component F X.M _ hinf
  obtain ⟨M, I, hI, hr⟩ := V
  obtain rfl : M = X.M := hM
  have hiff : ∀ (g : MvPolynomial (Fin (X.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ I) := by
    intro g e he
    simpa using (hg g e he).1
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ x ∈ Q, ∀ p ∈ I, aeval x.rep p = 0 := by
    intro x hx p hp
    rw [← sum_homogeneousComponent p, map_sum]
    exact Finset.sum_eq_zero fun d _ =>
      (hiff _ d (homogeneousComponent_isHomogeneous d p)).2 (hI p hp d) x hx
  have hle : X.ideal ≤ I := by
    intro p hp
    rw [← sum_homogeneousComponent p]
    exact Ideal.sum_mem _ fun d _ => (hiff _ d (homogeneousComponent_isHomogeneous d p)).1
      fun x hx => (hQ hx).1.2 _ (X.homogeneous p hp d)
  obtain ⟨x, hx⟩ := (hg 0 0 (isHomogeneous_zero _ _ _)).2.2.nonempty
  refine (hQ hx).2 ⟨I, inferInstance, hI, hr, n, hle, exists_ad_nilpotent_eigenvector_of_row_pairings x hx, hn, trace_bound_of_entry_bounds, dense F _ F hF ?_⟩
  rintro ⟨G, e, he, hG, hz⟩
  exact hG ((hiff G e he).1 fun y hy => hz y.rep ⟨y.rep_nonzero, exists_ad_nilpotent_eigenvector_of_row_pairings y hy⟩)

end w_arith.Hyperbolic_1
