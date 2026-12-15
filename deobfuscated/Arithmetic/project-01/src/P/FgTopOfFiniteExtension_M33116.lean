import P.FieldPolynomialGeneration_M11862
import P.GenericPointOfHomogeneousVanishing_M10751

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1

namespace PolynomialFieldExtension

theorem fg_top_of_finite_extension (k F : Type) [Field k] [CharZero k] [Field F] [CharZero F]
    [Algebra k F] [FiniteDimensional k F] (hk : (⊤ : IntermediateField ℚ k).FG) :
    (⊤ : IntermediateField ℚ F).FG := by
  rw [IntermediateField.fg_top_iff] at hk ⊢
  exact Algebra.EssFiniteType.comp ℚ k F

theorem ProjectiveKobayashiChain.mono {N : ℕ} {S T : Set (Space_1 N)} (hST : S ⊆ T) {L : ℝ} {p q : Space_1 N}
    (h : ProjectiveKobayashiChain S L p q) : ProjectiveKobayashiChain T L p q := by
  induction h with
  | refl p c hc => exact ProjectiveKobayashiChain.refl p c hc
  | step L p X a c hX h_loc_9068 ha hc _ ih =>
    exact ProjectiveKobayashiChain.step L p X a c hX (fun z hz => hST (h_loc_9068 z hz)) ha hc ih

end PolynomialFieldExtension

open PolynomialSubstitution_1 PolynomialFieldExtension

theorem intermediate_field_polynomial_relation_2 : intermediate_field_relation_condition_1 := by
  intro h_loc_12207 hC hHG k _ _ _ N G hk h_loc_23757 hG F _ _ _
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨V, hM, n, Q, hn, trace_bound_of_entry_bounds, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ V.ideal) := by
    intro g e hg
    have h := (hQ g e hg).1
    rwa [rename_fin_cast_self] at h
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have h_mem_389 : ∀ g ∈ G, map (algebraMap k F) g ∈ V.ideal := by
    intro g hg
    obtain ⟨e, he⟩ := h_loc_23757 g hg
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact hQP hx g hg
  have h_loc_24907 : NoEntireCurve_1 {y : Space_1 (V.M + 1) | V.DifferentialGenericPoint y} := by
    intro f hf h_ne_zero_128
    refine hG f hf fun z => ⟨(h_ne_zero_128 z).1, fun g hg => ?_⟩
    have h := (h_ne_zero_128 z).2 _ (h_mem_389 g hg)
    rwa [aeval_map_algebraMap] at h
  have h_loc_5913 := hHG F V n hn trace_bound_of_entry_bounds h_loc_24907
  have hF : (⊤ : IntermediateField ℚ F).FG := fg_top_of_finite_extension k F hk
  obtain ⟨G', e, h_loc_3896, h_arg_6593, hfin⟩ := h_loc_12207 F V n hn hF h_loc_5913
  have h_loc_13710 := hfin F (IntermediateField.fg_top F F)
  have house_zero_2 : {x ∈ Q | aeval x.rep G' = 0}.Infinite := by
    intro hfz
    refine (hQ G' e h_loc_3896).2.2 ((hfz.union h_loc_13710).subset fun x hx => ?_)
    by_cases h : aeval x.rep G' = 0
    · exact Or.inl ⟨hx, h⟩
    · refine Or.inr ⟨generic_point_of_homogeneous_vanishing V x.rep_nonzero fun g e' hg hgV => ?_, h⟩
      exact (key g e' hg).2 hgV x hx
  exact h_arg_6593 ((key G' e h_loc_3896).1 ((hQ G' e h_loc_3896).2.1 house_zero_2))

theorem intermediate_field_polynomial_descent : intermediate_field_degree_condition_25 := by
  intro h_loc_12207 hC h_loc_5358 k _ _ _ N G H hk h_loc_23757 hG F _ _ _
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨V, hM, n, Q, hn, trace_bound_of_entry_bounds, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ V.ideal) := by
    intro g e hg
    have h := (hQ g e hg).1
    rwa [rename_fin_cast_self] at h
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have h_mem_389 : ∀ g ∈ G, map (algebraMap k F) g ∈ V.ideal := by
    intro g hg
    obtain ⟨e, he⟩ := h_loc_23757 g (Or.inl hg)
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact (hQP hx).1 g hg
  obtain ⟨x₀, hx₀⟩ := (hQ 0 0 (isHomogeneous_zero _ _ _)).2.2.nonempty
  obtain ⟨h, hH, h_arg_11347⟩ := (hQP hx₀).2
  obtain ⟨e, he⟩ := h_loc_23757 h (Or.inr hH)
  have h_loc_5717 : map (algebraMap k F) h ∉ V.ideal := fun hm => h_arg_11347 (by
    rw [← aeval_map_algebraMap F]
    exact (key _ e (he.map _)).2 hm x₀ hx₀)
  have hsub : {y : Space_1 (V.M + 1) | V.DifferentialGenericPoint y} ⊆ {y | y ≠ 0 ∧ ∀ g ∈ G, aeval y g = 0} := by
    intro y hy
    refine ⟨hy.1, fun g hg => ?_⟩
    have h := hy.2 _ (h_mem_389 g hg)
    rwa [aeval_map_algebraMap] at h
  have orbit_height : height_exceptional_set_condition {y : Space_1 (V.M + 1) | V.DifferentialGenericPoint y}
      {y | aeval y (map (algebraMap k F) h) = 0} := by
    intro p hp q hq hch
    rcases hG p (hsub hp) q (hsub hq) fun ε hε => (hch ε hε).imp fun L hL =>
        ⟨hL.1, PolynomialFieldExtension.ProjectiveKobayashiChain.mono hsub hL.2⟩ with hc | ⟨h_loc_1467, h_ne_zero_1121⟩
    · exact Or.inl hc
    · refine Or.inr ⟨?_, ?_⟩
      · change aeval p (map (algebraMap k F) h) = 0
        rw [aeval_map_algebraMap]
        exact h_loc_1467 h hH
      · change aeval q (map (algebraMap k F) h) = 0
        rw [aeval_map_algebraMap]
        exact h_ne_zero_1121 h hH
  have h_loc_5913 := h_loc_5358 F V n e _ hn trace_bound_of_entry_bounds (he.map _) h_loc_5717 orbit_height
  have hF : (⊤ : IntermediateField ℚ F).FG := fg_top_of_finite_extension k F hk
  obtain ⟨G', e, h_loc_3896, h_arg_6593, hfin⟩ := h_loc_12207 F V n hn hF h_loc_5913
  have h_loc_13710 := hfin F (IntermediateField.fg_top F F)
  have house_zero_2 : {x ∈ Q | aeval x.rep G' = 0}.Infinite := by
    intro hfz
    refine (hQ G' e h_loc_3896).2.2 ((hfz.union h_loc_13710).subset fun x hx => ?_)
    by_cases h : aeval x.rep G' = 0
    · exact Or.inl ⟨hx, h⟩
    · refine Or.inr ⟨generic_point_of_homogeneous_vanishing V x.rep_nonzero fun g e' hg hgV => ?_, h⟩
      exact (key g e' hg).2 hgV x hx
  exact h_arg_6593 ((key G' e h_loc_3896).1 ((hQ G' e h_loc_3896).2.1 house_zero_2))

end w_arith.Hyperbolic_1
