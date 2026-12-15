import P.BihomogeneousAtlasHypotheses_M32477
import P.FilteredSpanBound_M78914

set_option autoImplicit false
theorem ProjectiveVarieties_1.D.atlas_system_label : ProjectiveVarieties_1.D.BihomogeneousAtlasHypotheses → ProjectiveVarieties_1.D.system_label_condition := fun _ _ _ _ _ _ _ φ _ n => (ProjectiveVarieties_1.D.uniform_lie_comparison.spec φ n).elim fun _ h => ⟨_, _, h⟩
