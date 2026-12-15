import P.LaurentConditionMap_M85305
import P.PerfectFieldSpecialization_M36480
import P.ResidueSpecializationOfCore_M22519

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Field
open Genus_1 Genus_1.OppositeUnipotentFactorization

theorem dedekind_place_condition_holds_1 : dedekind_place_condition_1 := by
  intro c pl gp ge weierstrass_invariants_and_torsion_mem mollify_support_and_fderiv ex F K _ _ _ _ g D j hg hj
  obtain ⟨μ, Φ, τ, j', hΦ, hτ, hj', hE⟩ := ex F K g D j hj
  replace hE : D.weighted_moment_condition j Φ τ j' := hE
  have := (weierstrass_invariants_and_torsion_mem F K g D).1
  obtain ⟨h1, h2, -⟩ := gp F K g j D.prime_matrix_condition_of_siegel_geometry.1 hj.1
  obtain ⟨h_loc_21736, h2', -⟩ := gp _ _ g j' D.prime_matrix_condition_of_siegel_geometry.2 hj'
  have hA := laurent_condition_map hΦ h1
  obtain ⟨C, hC, -, e⟩ := (c.specializes_to_endomorphism_polynomial.polynomial_linear_independence F g _).1 hA.1 hA.2
  have off : ∀ y ∈ C.ring, ∃ f, regular_at_laurent_place j f ∧ y = Φ (j f) := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := e ▸ hy
    obtain ⟨f, hf, rfl⟩ := ((pl F K g j D.prime_matrix_condition_of_siegel_geometry.1 hj.1).1 x).1 hx
    exact ⟨f, hf, rfl⟩
  obtain ⟨C₀, h₀, e₀, -⟩ := c.model D.O F g C hg hC
    (fun d hd => e ▸ hE.residue_specialization_of_core c pl gp weierstrass_invariants_and_torsion_mem mollify_support_and_fderiv hΦ hτ hj.1 hj' hd.1) fun h _ => by
      obtain ⟨f, hf, e⟩ := off _ (Algebra.subset_adjoin ⟨h, rfl⟩)
      exact e ▸ hE.exists_nonzero_smul_of_common_image weierstrass_invariants_and_torsion_mem hf
  refine ⟨C₀, μ, Φ, h₀, perfect_field_specialization (F := F) c ge τ hτ C₀ h₀ ?_ ?_, hΦ, (e₀.trans e).symm⟩
  · rw [e₀, e]
    exact IsIntegrallyClosed.of_equiv (Φ.subalgebraMap (regular_away_from_pole_algebra j)).toRingEquiv
  · have wed_100 := ((c.specializes_to_endomorphism_polynomial.core_identity_2 _ g C₀ h₀).2.2.2.2.2.1 _ τ).1
    have hB := (c.specializes_to_endomorphism_polynomial.polynomial_linear_independence D.κ g _).2 _ wed_100 rfl
    rwa [laurent_subalgebra_unique (A := (C₀.map τ).ring) (Algebra.adjoin_le ?_) ⟨hB.1, hB.2.1⟩ h_loc_21736]
    rintro _ ⟨i, rfl⟩
    obtain ⟨f, hf, e⟩ := off _ (e₀.le (Algebra.subset_adjoin ⟨i, rfl⟩))
    exact hE.tensor_map_of_pure_tensor_formula weierstrass_invariants_and_torsion_mem hτ hf e

end w_arith.PolynomialLinearAlgebra_1.Field
