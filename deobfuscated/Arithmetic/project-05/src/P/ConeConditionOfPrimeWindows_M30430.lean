module
public import P.PolynomialDerivationRank_M47112
public import P.AdditiveGroupFunctorLift_M24910

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

namespace multivariate_condition_of_elimination
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : PolynomialGroupFunctor ρ)
  {L : Type} [Field L] [Algebra k L] {ω : HomogeneousCoefficientSystem ρ}

theorem cone_condition_of_prime_windows (hρ : Homogeneous_1 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.AnalyticGroupCoordinatesAtOne b) (P : T.WittCoordinateLift L) :
    ∃ (P' : ω.FieldValuedPoint L) (x : Fin (r + 1) → L), P'.BaseChangeCompatibility x ∧ T.BaseChangeCompatibility P x := by
  obtain ⟨j, x, hx⟩ := T.cover P
  have h1 := T.etale_solution_reindex_iff hx
  obtain ⟨P', hP'⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ h1.2 ⟨j, (hΛ j).mpr (T.smooth_coordinates_of_affine_open hx), by simp [h1.1]⟩
  exact ⟨P', x, hP', polynomial_derivation_rank_condition.base_change_of_etale_solution T hx⟩

def toFieldValuedPoint (hρ : Homogeneous_1 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.AnalyticGroupCoordinatesAtOne b) (P : T.WittCoordinateLift L) : ω.FieldValuedPoint L :=
  (cone_condition_of_prime_windows T hρ hΛ P).choose

theorem base_change_compatibility_iff (hρ : Homogeneous_1 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.AnalyticGroupCoordinatesAtOne b) (P : T.WittCoordinateLift L)
    (x : Fin (r + 1) → L) : (toFieldValuedPoint T hρ hΛ P).BaseChangeCompatibility x ↔ T.BaseChangeCompatibility P x := by
  obtain ⟨x₀, h1, h2⟩ := (cone_condition_of_prime_windows T hρ hΛ P).choose_spec
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image h1 h
    exact polynomial_derivation_rank_condition.base_change_compatibility_smul T h2 hu
  · obtain ⟨u, hu, rfl⟩ := polynomial_derivation_rank_condition.exists_nonzero_smul_eq T h2 h
    exact h1.smul hu

theorem bijective_of_empty_smooth_coordinates (hρ : Homogeneous_1 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.AnalyticGroupCoordinatesAtOne b) :
    Function.Bijective (toFieldValuedPoint (L := L) T hρ hΛ) := by
  refine ⟨fun P Q hPQ => ?_, fun P' => ?_⟩
  · obtain ⟨x, h1, h2⟩ := (cone_condition_of_prime_windows T hρ hΛ P).choose_spec
    have h3 : (toFieldValuedPoint T hρ hΛ Q).BaseChangeCompatibility x := hPQ ▸ h1
    exact polynomial_derivation_rank_condition.compatible_projective_coordinates T h2 ((base_change_compatibility_iff T hρ hΛ Q x).mp h3)
  · have hrep := HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep P'
    obtain ⟨j, hj, hj'⟩ := P'.2.2
    have wed_100 := hrep.smul (inv_ne_zero hj')
    obtain ⟨P, hP⟩ := T.exists_etale_solution ((hΛ j).mp hj) (by simp [hj']) (wed_100.polynomial_window_estimate hρ)
    exact ⟨P, HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext ((base_change_compatibility_iff T hρ hΛ P _).mpr (polynomial_derivation_rank_condition.base_change_of_etale_solution T hP)) wed_100⟩

def field_valued_point_equiv (hρ : Homogeneous_1 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.AnalyticGroupCoordinatesAtOne b) : T.WittCoordinateLift L ≃ ω.FieldValuedPoint L :=
  Equiv.ofBijective _ (bijective_of_empty_smooth_coordinates T hρ hΛ)

end multivariate_condition_of_elimination

theorem polynomial_expansion_theorem : multivariate_condition_of_elimination := by
  intro hF hC hL k _ r ι ρ hρ T o e h0 ω h hΛ h_loc_6271
  set c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k := fun a => ω.c (a.cast h.symm)
  have hc : ∀ (L : Type) [Field L] [Algebra k L] a b (x : Fin (r + 1) → L) (D : L → L),
      ω.value_1 a b x D = ∑ l, aeval x (c (a.cast h) b l) * D (x l) := fun _ _ _ _ _ _ _ => by
    simp [c, HomogeneousCoefficientSystem.value_1]
  have h_loc_20888 := hΛ
  have ht := (hF k r ι ρ T o e h0).1
  obtain ⟨n, law, h_loc_11455⟩ := hL k r ι ρ T
  let E : ∀ (L : Type) [Field L] [Algebra k L], T.WittCoordinateLift L ≃ ω.FieldValuedPoint L := fun L _ _ =>
    multivariate_condition_of_elimination.field_valued_point_equiv T hρ h_loc_20888
  have hE : ∀ (L : Type) [Field L] [Algebra k L] (P : T.WittCoordinateLift L) x, (E L P).BaseChangeCompatibility x ↔ T.BaseChangeCompatibility P x := fun L _ _ P x =>
    multivariate_condition_of_elimination.base_change_compatibility_iff T hρ h_loc_20888 P x
  have hle_121 : ∀ (L : Type) [Field L] [Algebra k L] (P : ω.FieldValuedPoint L) x, P.BaseChangeCompatibility x → T.BaseChangeCompatibility ((E L).symm P) x :=
    fun L _ _ P x h => (hE L _ x).mp (by rwa [Equiv.apply_symm_apply])
  have hat : ∀ (L : Type) [Field L] [Algebra k L] (P : T.WittCoordinateLift L) (b : Fin (r + 1)) x, T.BaseChangeCompatibility P x → ω.projective_chart_condition_1 b x →
      T.EtaleSolution P b x := fun L _ _ P b x h hb => by
    simpa [hb.2.1] using polynomial_identity_condition_6.normalized_point_etale_solution T h ((h_loc_20888 b).mp hb.1) (by simp [hb.2.1])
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
        simp only [hc]
        exact polynomial_derivation_rank_condition.etale_solution_composition T h0 ht h_loc_6271 (hat L _ o₁ x (hle_121 L P x hP) h₁) (hat L _ o₂ y (hle_121 L Q y hQ) h₂)
          (hat L _ residue_measure_scale z ((hE L _ z).mp hz) h₃) _ D }
  refine ⟨G, fun L _ _ b x hx D hD l => ?_, fun L _ _ b x hx a D D' => ?_, fun L _ _ => ?_⟩
  · obtain ⟨P, hP⟩ := T.exists_etale_solution ((h_loc_20888 b).mp hx.1) hx.2.1 hx.2.2
    refine polynomial_derivation_rank_condition.derivation_constraint_of_etale T h0 h_loc_6271 hP D (fun a => ?_) l
    simpa [hc] using hD (a.cast h.symm)
  · simp only [hc]
    exact hC k r ι ρ T o e c h0 ht h_loc_6271 L b x ((h_loc_20888 b).mp hx.1) hx.2.1 hx.2.2 _ D D'
  · refine ⟨{ E L with map_add' := fun P Q => ?_ }, fun P x => hE L P x⟩
    show E L (P + Q) = E L ((E L).symm (E L P) + (E L).symm (E L Q))
    simp

end Corollaries_1.LogCotangent_1
