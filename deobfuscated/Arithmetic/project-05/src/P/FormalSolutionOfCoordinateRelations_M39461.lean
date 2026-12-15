module
public import P.FormalSeriesRelationSumMul_M50894
public import P.DerivationMemAdjoin_M41847
public import P.ExistsFractionRingDerivation_M31777

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {coordinate_polynomials_1 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}

theorem formal_solution_of_coordinate_relations (hx : w_arith.V.EffectiveForm_1.polynomial_coordinate_family_condition T coordinate_polynomials_1 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_mem_1890 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (coordinate_polynomials_1 i) = 0) (definable_exists_of_reindexing : Fin (r + 1) → ι) (h_loc_11205 : Fin d → T → MvPowerSeries T F)
    (hcU : ∀ j t, formal_series_relation x w (h_loc_11205 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (h_mem_943 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, h_loc_11205 j t * MvPowerSeries.pderiv t f))
    (ψ : series_subalgebra x w →ₐ[F] field_of_selected_series Φ w definable_exists_of_reindexing)
    (hψ : ∀ f, (ψ f : field_tuple F d) = algebraMap _ (field_tuple F d) (Φ f)) :
    ∃ Θ : Fin d → Derivation (AlgebraicClosure F) (field_of_selected_series Φ w definable_exists_of_reindexing) (field_of_selected_series Φ w definable_exists_of_reindexing), ∀ j f,
      Θ j (ψ f) = ψ ⟨∑ t, h_loc_11205 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
        formal_series_relation_sum_mul (hcU j) fun t =>
          (mem_series_subalgebra_iff.mp f.2).bounded_of_pderiv_relations hx hw0 h_mem_1890 hw t⟩ := by
  classical
  choose D hD using fun j : Fin d =>
    exists_fraction_ring_derivation (MvPowerSeries.pderiv (R := AlgebraicClosure F) j)
  have hgen : ∀ j (f : series_subalgebra x w),
      D j (algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (field_tuple F d) (Φ f)) =
        (ψ ⟨∑ t, h_loc_11205 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
          formal_series_relation_sum_mul (hcU j) fun t =>
            (mem_series_subalgebra_iff.mp f.2).bounded_of_pderiv_relations hx hw0 h_mem_1890 hw t⟩ : field_tuple F d) := by
    intro j f
    rw [hD, h_mem_943, hψ]
  have hS : ∀ j, ∀ s ∈ Set.range fun l => algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F))
      (field_tuple F d) (Φ (w (definable_exists_of_reindexing l))), D j s ∈ field_of_selected_series Φ w definable_exists_of_reindexing := by
    rintro j _ ⟨l, rfl⟩
    rw [hgen j ⟨w (definable_exists_of_reindexing l), formal_series_relation_apply _⟩]
    exact (ψ _).2
  choose Θ hΘ using fun j => exists_derivation_adjoin (D j) (hS j)
  refine ⟨Θ, fun j f => Subtype.ext ?_⟩
  rw [hΘ, hψ]
  exact hgen j f

end Corollaries_1.GeneratedCotangent_1
