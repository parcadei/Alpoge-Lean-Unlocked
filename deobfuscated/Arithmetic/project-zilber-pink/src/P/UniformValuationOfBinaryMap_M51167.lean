import Mathlib
import P.EventuallyAndOfFieldExtensions_M17692
import P.SignedLevelActionGrowthBounds_M80857
set_option autoImplicit false

theorem SiegelGeometry.DifferentialMatrices.uniform_valuation_of_binary_map : SiegelGeometry.binary_lie_comparison_property → SiegelGeometry.uniform_valuative_condition := by
  intro hA2 g M 𝒯 hL
  obtain ⟨-, -, -, eva_108, -⟩ := hA2 g M 𝒯 hL
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL
  exact ⟨eva_108, hB.exists_bounded_eliminant_of_invariant_family, fun x _ hT hP => hB.image x hT hP⟩
