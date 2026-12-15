import P.DifferentialGeneratingSystem_M97374
import P.EmbeddingConjugationApply_M48643

set_option autoImplicit false

theorem TorsionPoints_1.P.exists_residue_specialization : TorsionPoints_1.analytic_map_differential_bound := fun _ e _ hK => ⟨TorsionPoints_1.P.BasedComparisonFamily.r e hK, TorsionPoints_1.P.BasedComparisonFamily.embedding_restriction_apply e hK⟩
