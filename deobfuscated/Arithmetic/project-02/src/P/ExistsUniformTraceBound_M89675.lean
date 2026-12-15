import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace valuation_ideal_field

theorem finite_unramified_of_subsingleton {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Subsingleton S] :
    Module.Finite R S ∧ Algebra.FormallyUnramified R S :=
  ⟨⟨⟨∅, Subsingleton.elim _ _⟩⟩, ⟨Module.subsingleton S _⟩⟩

abbrev exi_114 {F : Type} [Field F] (C : SmoothCurve_1 F) (x : C.FieldValuedPoint) : Pair F :=
  ⟨C, x, ∅, by simp, by simp⟩

theorem integral_iff_local_conditions {F : Type} [Field F] (C : SmoothCurve_1 F) (x : C.FieldValuedPoint) (O : ValuationSubring F) :
    (exi_114 C x).prime_field_compatibility O ↔ C.curve_reduction_condition_1 {x.exists_balanced_affine_rescaling} O := by
  simp [Pair.prime_field_compatibility]

end valuation_ideal_field

open valuation_ideal_field in
theorem valuation_ideal_field : field_isomorphism_condition_2 := by
  intro b map_of_equiv_add_smul h_arg_6692 sharp_mordell_hypothesis_holds F _ _ C x w O hO
  have first : C.frobenius_lift_condition O ↔ C.curve_reduction_condition_1 {x.exists_balanced_affine_rescaling} O := by
    constructor
    · intro h
      obtain ⟨V, κ, L, _, _, _, ρ, φ, hk⟩ := (b.number_field_valuation_condition_75 F C w O hO).1 h
      obtain ⟨j, hj⟩ := (b.valuation_field_data F C).1 x
      have hg := (b.words' F C).2.2.1
      obtain ⟨μ, Φ, -, -, hn⟩ :=
        map_of_equiv_add_smul F C.field C.prime_matrix_condition_of_siegel_geometry w O j hO hg hj.1 V φ ⟨κ, L, _, _, _, ρ, hk⟩
      obtain ⟨f, -, -, -, hf⟩ := hn (2 * C.prime_matrix_condition_of_siegel_geometry + 1) (by omega)
      have hw : laurent_place_condition C.prime_matrix_condition_of_siegel_geometry w.1 O j (valuations_centered_on ((exi_114 C x).Δ : Set C.X)) := by
        have : Subsingleton (exists_seq_lift_with_algebraic_extension O f.1 ⧸ (⊤ : Ideal (exists_seq_lift_with_algebraic_extension O f.1))) :=
          Ideal.Quotient.subsingleton_iff.2 rfl
        refine ⟨V, f, hf (by omega), ⊤, fun _ => ?_, finite_unramified_of_subsingleton.1, finite_unramified_of_subsingleton.2⟩
        simp [valuations_centered_on]
      exact (integral_iff_local_conditions C x O).1 (h_arg_6692 F (exi_114 C x) w O j hO hj hw)
    · rintro ⟨𝒳, Z, t, i, z, hs, hp, hpb, -, -, -⟩
      exact ⟨𝒳, t, i, hs, hp, hpb⟩
  refine ⟨first, fun j hg hj => ?_⟩
  have hI : (exi_114 C x).regular_ideal_condition j ⊤ := by
    intro f a _
    simp
  rw [first, ← integral_iff_local_conditions, (sharp_mordell_hypothesis_holds F (exi_114 C x) w O hO).1 j ⊤ hg hj hI]
  constructor
  · rintro ⟨ι, μ, O', B, h1, h2, h3, h4, h5, -, -⟩
    exact ⟨ι, μ, O', B, h1, h2, h3, h4, h5⟩
  · rintro ⟨ι, μ, O', B, h1, h2, h3, h4, h5⟩
    have : Subsingleton (B ⧸ (⊤ : Ideal (regular_away_from_pole_algebra j)).comap B.val) :=
      Ideal.Quotient.subsingleton_iff.2 (Ideal.comap_top)
    exact ⟨ι, μ, O', B, h1, h2, h3, h4, h5, finite_unramified_of_subsingleton.1, finite_unramified_of_subsingleton.2⟩

end w_arith.SmoothCurve_1
