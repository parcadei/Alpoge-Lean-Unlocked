import P.RiemannRochOfLargeDegree_M31811
import P.ExistsNonzeroSmulOfCommonImage_M50148

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field
open Genus_1 Genus_1.OppositeUnipotentFactorization

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

theorem ResidueFieldSpecialization.weighted_moment_condition.residue_specialization_of_core {D : ResidueFieldSpecialization F K g} {j : K →ₐ[F] F⸨X⸩} {μ : Fˣ} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩}
    {τ : D.O →+* D.κ} {j' : D.L →ₐ[D.κ] D.κ⸨X⸩} (hE : D.weighted_moment_condition j Φ τ j') (c : CoreHypotheses) (pl : AbsoluteValueExtensionLaws) (gp : regular_away_from_pole_integral_closure)
    (weierstrass_invariants_and_torsion_mem : Regular_1) (mollify_support_and_fderiv : exists_image_submodule_same_finrank) (hΦ : has_unit_multiplier μ Φ) (hτ : Function.Surjective τ) (hj : ∃ t, (j t).order = 1)
    (hj' : ∃ t, (j' t).order = 1) {d : ℕ} (hd : 2 * g ≤ d) : ∃ y ∈ (regular_away_from_pole_algebra j).map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩),
      laurent_series_condition d y ∧ BoundedFiltration (algebraMap D.O F).range y := by
  have := (weierstrass_invariants_and_torsion_mem F K g D).1
  have hP := (pl F K g j D.prime_matrix_condition_of_siegel_geometry.1 hj).1
  obtain ⟨hf, e, -⟩ := riemann_roch_of_large_degree c j hP (gp F K g j D.prime_matrix_condition_of_siegel_geometry.1 hj).1 hd
  obtain ⟨_, e', z, hz, hm⟩ :=
    riemann_roch_of_large_degree c j' (pl _ _ g j' D.prime_matrix_condition_of_siegel_geometry.2 hj').1 (gp _ _ g j' D.prime_matrix_condition_of_siegel_geometry.2 hj').1 hd
  obtain ⟨W, hW, hdim⟩ := mollify_support_and_fderiv F K g D _ hf
  have low : ∀ {f : D.V} {y : D.O⸨X⸩}, f.1 ∈ laurent_pole_submodule j d → y.map D.O.subtype = Φ (j f.1) →
      ∀ n < -(d : ℤ), y.coeff n = 0 := fun hf hy n hn =>
    Subtype.ext ((congrArg (HahnSeries.coeff · n) hy).trans ((hΦ _ _ hf.2).1 n hn))
  have key : W = laurent_pole_submodule j' d := by
    refine Submodule.eq_of_le_of_finrank_eq (fun z hz => ?_) (by omega)
    obtain ⟨f, hf, rfl⟩ := hW.le hz
    obtain ⟨h, y, hy, hy'⟩ := hE f hf.1
    exact ⟨h, fun n hn => by rw [← hy', HahnSeries.map_coeff, low hf hy n hn, map_zero]⟩
  obtain ⟨f, hf, rfl⟩ := hW.le (key.ge hz)
  obtain ⟨-, y, hy, hy'⟩ := hE f hf.1
  obtain ⟨b, hb⟩ := ((map_ne_zero_iff_is_unit hτ (y.coeff (-(d : ℤ)))).1 (by
    rw [← HahnSeries.map_coeff, hy', hm.1]; exact one_ne_zero)).exists_left_inv
  have co : ∀ n, (algebraMap F F⸨X⸩ b * Φ (j f.1)).coeff n = (b * y.coeff n : D.O) := fun n => by
    simp [← hy, LaurentSeries.algebraMap_apply]
  exact ⟨algebraMap F F⸨X⸩ b * Φ (j f.1), mul_mem (Subalgebra.algebraMap_mem _ _)
    ⟨_, (hP _).2 ⟨f, hf.1, rfl⟩, rfl⟩, ⟨by rw [co, hb]; rfl,
    fun n hn => by rw [co, low hf hy n hn, mul_zero]; rfl⟩, fun n => ⟨b * y.coeff n, (co n).symm⟩⟩

end w_arith.PolynomialLinearAlgebra_1.Field
