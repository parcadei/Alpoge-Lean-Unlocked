module
public import P.NonarchimedeanPlaceBound_M37235
public import P.AlgOfSizeMapOfInjective_M50432
public import P.AlgebraicIndependentIffRat_M57073
public import P.ExistsAnalyticInverseAdd_M16151
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.has_normalized_valuation
open w_arith.V.EffectiveForm_1

theorem point_growth_bound {G : ℕ → ℕ} (hG : Num_100 G) (hT : GrowthDualityHypotheses G) {S : SmoothHomogeneousPresentation} {g : ℕ} {θ : S.k}
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hbasis : IsTranscendenceBasis S.E fun t : T => ξ t)
    {C : IntermediateField S.E Ω} (Γ : S.FieldPointCoordinateData (G g) θ P o ξ C) {x : C} (hx : Alg_102 (G (G g)) Γ.u x) :
    Alg_102 (G^[3] g) (fun t : T => ξ t) (algebraMap C Ω x) := by
  have hL : Pol_100.EquivariantRadialContraction G := hT.1
  let E : FinitelyIndexedField :=
    { K := Ω
      τ := Fin Γ.a ⊕ Γ.T
      y := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) (fun t : Γ.T => ξ t)
      indep := Γ.basis.1 }
  have hcard := Γ.card
  have pol_110 : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_card (Finset.subset_univ Γ.T)
  have polynomial_relation_iff : T.card ≤ S.r + 1 := by simpa using Finset.card_le_card (Finset.subset_univ T)
  have h_le_5658 : G g + 1 ≤ G (G g) := hG.add_le_iterate_succ_of_le_iterate_2 1 (G g)
  have extended_function_family : E.Inv_100 (G (G g)) fun o : Option T => o.elim (algebraMap C Ω x) fun t : T => ξ t := by
    refine ⟨?_, ?_, fun o => ?_⟩
    · simp only [E, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      omega
    · simp only [Fintype.card_option, Fintype.card_coe]
      omega
    · rcases o with _ | t
      · exact local_valuation_of_growth_duality.alg_108 (fun t : Γ.T => ξ t) hx
      · exact (Γ.size t).mono (by omega)
  have h_linIndep_45 : ¬ AlgebraicIndependent ℚ fun o : Option T => o.elim (algebraMap C Ω x) fun t : T => ξ t := by
    intro hind
    have hE := (AlgebraicIndependent.option_iff.1 ((S.algebraic_independent_iff_rat _).2 hind)).2
    exact hE (hbasis.isAlgebraic.isAlgebraic _)
  exact hL.dependent E (G (G g)) (Option T) _ extended_function_family h_linIndep_45

end Corollaries_1.LogCotangent_1.has_normalized_valuation
