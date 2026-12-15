module
public import P.DifferentialExpression_M29544
public import P.ExistsChartForParameterFiber_M04861

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

namespace is_finite_subextension

def nonzero_of_avoids_subgroup {F : Type} [Field F] [NumberField F] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) F}
    (hρ : Homogeneous_1 ρ) (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws) (hs : ω.IntegralSubsetMonomials) (hc : ω.Closed_1) (E : Type) [Field E]
    [Algebra F E] [IsAlgClosure F E] : SmoothHomogeneousPresentation where
  k := F
  r := r
  ι := ι
  ρ := ρ
  homogeneous := hρ
  ω := ω
  G := G
  spanning := hs
  closed := hc
  E := E

theorem integral_monomials_base_change {F : Type} [Field F] [NumberField F] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) F}
    (hρ : Homogeneous_1 ρ) (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws) (hs : ω.IntegralSubsetMonomials) (hc : ω.Closed_1) (E : Type) [Field E]
    [Algebra F E] [IsAlgClosure F E] (σ : ι' → MvPolynomial (Fin (r + 1)) F) :
    (nonzero_of_avoids_subgroup hρ ω G hs hc E).homogeneous_presentation_relations (Sum.elim ρ σ) ω.c := by
  let S := nonzero_of_avoids_subgroup hρ ω G hs hc E
  refine ⟨fun (a i : Fin S.ω.g) => if a = i then (1 : S.E) else 0, fun L _ _ _ _ o x ho hx h_loc_17434 => ?_⟩
  have combine_arithmetic_bounds : S.ω.projective_chart_condition_1 o x := ⟨ho, hx, fun i => h_loc_17434 (Sum.inl i)⟩
  refine ⟨combine_arithmetic_bounds, fun D => ⟨fun a => ?_, fun i b hb => ?_⟩⟩
  · symm
    refine (Fintype.sum_eq_single a fun b hb => ?_).trans ?_
    · have h : ¬ a = b := fun h => hb h.symm
      simp only [h, if_false, zero_smul]
    · simp only [if_true, one_smul]
      rfl
  · exact HomogeneousCoefficientSystem.value_eq_affine_derivative_sum S.homogeneous combine_arithmetic_bounds hb i (D.restrictScalars S.k)

end is_finite_subextension

open is_finite_subextension in
theorem finite_subextension_condition : is_finite_subextension := by
  intro G hG g F _ _ r ι ι' _ _ ρ hρ ω GradedFractionGenerators hs hc σ hσ hcard h_loc_11599 h_loc_6959 E _ _ _ z P hP h_loc_9292
  have hσ' : Homogeneous_1 (Sum.elim ρ σ) := by
    rintro (i | i)
    exacts [hρ i, hσ i]
  have h_loc_11165 : Fintype.card (ι ⊕ ι') + r + ω.g ≤ g := by
    rw [Fintype.card_sum]; omega
  have hd : ∀ i, (Sum.elim ρ σ i).totalDegree ≤ g := by
    rintro (i | i)
    exacts [h_loc_11599 i, h_loc_6959 i]
  have hcd : ∀ a b l, (ω.c a b l).totalDegree ≤ g := fun a b l =>
    ((ω.homogeneous a b l).totalDegree_le).trans (by omega)
  have hon : P.power_series_evaluation_condition (Sum.elim ρ σ) := by
    rintro (i | i)
    exacts [P.2.1 i, h_loc_9292 i]
  rcases hG (nonzero_of_avoids_subgroup hρ ω GradedFractionGenerators hs hc E) g ω.g (ι ⊕ ι') (Sum.elim ρ σ) ω.c hσ' (integral_monomials_base_change hρ ω GradedFractionGenerators hs hc E σ) h_loc_11165
    hd hcd z P hP hon with ⟨H, hH, h_le_6846⟩ | h
  · exact Or.inl ⟨H, hH, fun b hb i => h_le_6846 b hb (Sum.inr i)⟩
  · refine Or.inr (h.trans (le_of_eq ?_))
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, faltings_coset_bound, add_assoc]
    rfl

end Corollaries_1.LogCotangent_1
