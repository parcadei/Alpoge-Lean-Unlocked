module
public import P.FlatBoundOfSurjectiveTests_M05418

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

theorem polynomial_derivation_rank : polynomial_derivation_rank_condition := by
  intro hF hC hL k _ r ι ρ hρ T hT
  obtain ⟨o, e, h0⟩ := T.cover (0 : T.WittCoordinateLift k)
  obtain ⟨ht, M, c, hhom, h_loc_1568, h_loc_6271⟩ := hF k r ι ρ T o e h0
  obtain ⟨n, law, h_loc_11455⟩ := hL k r ι ρ T
  let ω : HomogeneousCoefficientSystem ρ :=
    { M := M, g := r + 1, c := c, Λ := fun _ => ∅, homogeneous := hhom
      unit := fun L _ _ x _ _ b _ l hl => absurd hl (Finset.notMem_empty l)
      split_coordinate_poly := fun L _ _ x _ _ a b hb => by
        have h1 : ∑ l, aeval x (c a b l) * x l = 0 := by simpa using congrArg (aeval x) (h_loc_1568 a b)
        simp [logValue_1, h1]
      glue := fun L _ _ x y hxy _ a b b' hb hb' => by
        rw [← polynomial_derivation_rank_condition.normalized_coordinate_sum (hhom a b) (h_loc_1568 a b) hb,
          ← polynomial_derivation_rank_condition.normalized_coordinate_sum (hhom a b') (h_loc_1568 a b') hb']
        exact polynomial_derivation_rank_condition.flat_bound_of_surjective_tests T hρ hT h_loc_6271 hxy hb hb' a }
  have hΛ : ∀ b, ω.Λ b = ∅ := fun _ => rfl
  let E : ∀ (L : Type) [Field L] [Algebra k L], T.WittCoordinateLift L ≃ ω.FieldValuedPoint L := fun L _ _ =>
    polynomial_derivation_rank_condition.field_valued_point_equiv T hρ hΛ hT
  have hE : ∀ (L : Type) [Field L] [Algebra k L] (P : T.WittCoordinateLift L) x, (E L P).BaseChangeCompatibility x ↔ T.BaseChangeCompatibility P x := fun L _ _ P x =>
    polynomial_derivation_rank_condition.valued_point_base_change_iff T hρ hΛ hT P x
  have hle_121 : ∀ (L : Type) [Field L] [Algebra k L] (P : ω.FieldValuedPoint L) x, P.BaseChangeCompatibility x → T.BaseChangeCompatibility ((E L).symm P) x :=
    fun L _ _ P x h => (hE L _ x).mp (by rwa [Equiv.apply_symm_apply])
  have hat : ∀ (L : Type) [Field L] [Algebra k L] (P : T.WittCoordinateLift L) (b : Fin (r + 1)) x, T.BaseChangeCompatibility P x → ω.projective_chart_condition_1 b x →
      T.EtaleSolution P b x := fun L _ _ P b x h hb => by
    simpa [hb.2.1] using polynomial_identity_condition_6.normalized_point_etale_solution T h (hT b) (by simp [hb.2.1])
  let grp : ∀ (L : Type) [Field L] [Algebra k L], AddCommGroup (ω.FieldValuedPoint L) := fun L _ _ => (E L).symm.addCommGroup
  have hsub : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.FieldValuedPoint L),
      (grp L).sub P Q = E L ((E L).symm P - (E L).symm Q) := fun _ _ _ _ _ => rfl
  let G : ω.CompleteProjectiveAdditionLaws :=
    { group := grp, n := n, law := law
      complete := fun L _ _ P Q x y hP hQ => (h_loc_11455 L _ _ x y (hle_121 L P x hP) (hle_121 L Q y hQ)).1
      sound := fun L _ _ P Q x y hP hQ j l h => by
        rw [hsub]
        exact (hE L _ _).mpr ((h_loc_11455 L _ _ x y (hle_121 L P x hP) (hle_121 L Q y hQ)).2 j l h)
      invariant := fun L _ _ P Q x y z o₁ o₂ residue_measure_scale hP hQ hz h₁ h₂ h₃ a D => by
        rw [hsub] at hz
        exact polynomial_derivation_rank_condition.etale_solution_composition T h0 ht h_loc_6271 (hat L _ o₁ x (hle_121 L P x hP) h₁) (hat L _ o₂ y (hle_121 L Q y hQ) h₂)
          (hat L _ residue_measure_scale z ((hE L _ z).mp hz) h₃) a D }
  refine ⟨ω, G, fun L _ _ b x hx D hD l => ?_, fun L _ _ b x hx a D D' => ?_, hΛ, fun L _ _ => ?_⟩
  · obtain ⟨P, hP⟩ := T.exists_etale_solution (hT b) hx.2.1 hx.2.2
    exact polynomial_derivation_rank_condition.derivation_constraint_of_etale T h0 h_loc_6271 hP D hD l
  · exact hC k r ι ρ T o e c h0 ht h_loc_6271 L b x (hT b) hx.2.1 hx.2.2 a D D'
  · refine ⟨{ E L with map_add' := fun P Q => ?_ }, fun P x => hE L P x⟩
    show E L (P + Q) = E L ((E L).symm (E L P) + (E L).symm (E L Q))
    simp

end Corollaries_1.LogCotangent_1
