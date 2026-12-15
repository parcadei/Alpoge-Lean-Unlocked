module
public import P.TorsionPeriodValue_M87500
public import P.PeriodSubgroupGTwoEqEisenstein_M37687

@[expose] public section

namespace Corollaries_1

open Real UpperHalfPlane

theorem elliptic_arithmetic_criterion : period_invariants_eq_scaled_eisenstein := by
  intro τ μ L hμ h₁ h₂
  have hL : L = dedekind_weierstrass_condition_14.submodule_fg_of_finite_dimensional_containment.period_subgroup τ μ hμ := by
    obtain ⟨ω₁, ω₂, h⟩ := L
    simp only at h₁ h₂
    subst h₁ h₂
    simp only [dedekind_weierstrass_condition_14.submodule_fg_of_finite_dimensional_containment.period_subgroup, PeriodPair.mk.injEq, and_true]
    ring
  subst hL
  exact ⟨dedekind_weierstrass_condition_14.submodule_fg_of_finite_dimensional_containment.period_subgroup_g_two_eq_eisenstein τ μ hμ,
    dedekind_weierstrass_condition_14.submodule_fg_of_finite_dimensional_containment.period_subgroup_g_three_eq_eisenstein τ μ hμ⟩

end Corollaries_1
