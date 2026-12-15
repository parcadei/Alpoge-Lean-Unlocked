module
public import P.CoordinateSeriesRelation_M34349
public import P.FormalSolutionOfCoordinateRelations_M39461

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {coordinate_polynomials_1 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}
variable {k : Type} [Field k] [Algebra k F] {h_arg_4678 : Type} {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k}

omit [Fintype ι] in
private theorem aeval_reindexed_power_series (definable_exists_of_reindexing : Fin (r + 1) → ι)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : series_subalgebra x w →ₐ[F] field_of_selected_series Φ w definable_exists_of_reindexing) (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (fun l => ψ ⟨w (definable_exists_of_reindexing l), formal_series_relation_apply (definable_exists_of_reindexing l)⟩)
        (map (algebraMap k (AlgebraicClosure F)) p) =
      ψ ⟨aeval (fun l => w (definable_exists_of_reindexing l)) p, formal_series_relation_aeval_1 definable_exists_of_reindexing p⟩ := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : (⟨aeval (fun l => w (definable_exists_of_reindexing l)) (C c), formal_series_relation_aeval_1 definable_exists_of_reindexing (C c)⟩ :
        series_subalgebra x w) = algebraMap F (series_subalgebra x w) (algebraMap k F c) := by
      apply Subtype.ext
      simp [IsScalarTower.algebraMap_apply k F (MvPowerSeries T F)]
    rw [hc, AlgHom.commutes, map_C, aeval_C,
      IsScalarTower.algebraMap_apply k F (AlgebraicClosure F),
      ← IsScalarTower.algebraMap_apply F (AlgebraicClosure F) (field_of_selected_series Φ w definable_exists_of_reindexing)]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← map_add]
    congr 1
    exact Subtype.ext (map_add _ _ _).symm
  | mul_X p n hp =>
    rw [map_mul, map_mul, hp, map_X, aeval_X, ← map_mul]
    congr 1
    apply Subtype.ext
    simp

theorem homogeneous_relations_of_formal_coordinates (ω : HomogeneousMatrixFamily ρ) (o : Fin (r + 1))
    (hx : w_arith.V.EffectiveForm_1.polynomial_coordinate_family_condition T coordinate_polynomials_1 x) (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_mem_1890 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (coordinate_polynomials_1 i) = 0) (definable_exists_of_reindexing : Fin (r + 1) → ι)
    (h_loc_11205 : Fin d → T → MvPowerSeries T F) (hcU : ∀ j t, formal_series_relation x w (h_loc_11205 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : series_subalgebra x w →ₐ[F] field_of_selected_series Φ w definable_exists_of_reindexing)
    (Θ : Fin d → Derivation (AlgebraicClosure F) (field_of_selected_series Φ w definable_exists_of_reindexing) (field_of_selected_series Φ w definable_exists_of_reindexing))
    (hΘ : ∀ j f, Θ j (ψ f) = ψ ⟨∑ t, h_loc_11205 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
      formal_series_relation_sum_mul (hcU j) fun t =>
        (mem_series_subalgebra_iff.mp f.2).bounded_of_pderiv_relations hx hw0 h_mem_1890 hw t⟩)
    (j : Fin d) (a : Fin ω.g) :
    (Θ j).liftKaehlerDifferential (∑ l, aeval (fun l => ψ ⟨w (definable_exists_of_reindexing l), formal_series_relation_apply (definable_exists_of_reindexing l)⟩)
      (map (algebraMap k (AlgebraicClosure F)) (ω.c a o l)) •
        KaehlerDifferential.D (AlgebraicClosure F) (field_of_selected_series Φ w definable_exists_of_reindexing)
          (ψ ⟨w (definable_exists_of_reindexing l), formal_series_relation_apply (definable_exists_of_reindexing l)⟩)) =
      ψ ⟨∑ t, h_loc_11205 j t * coordinate_power_series ω o w definable_exists_of_reindexing a t,
        formal_series_relation_sum_mul (hcU j) fun t => coordinate_series_relation ω o hx hw0 h_mem_1890 hw definable_exists_of_reindexing a t⟩ := by
  simp_rw [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, aeval_reindexed_power_series definable_exists_of_reindexing Φ ψ,
    hΘ, smul_eq_mul, ← map_mul, ← map_sum]
  congr 1
  apply Subtype.ext
  simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, coordinate_power_series, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end Corollaries_1.GeneratedCotangent_1
