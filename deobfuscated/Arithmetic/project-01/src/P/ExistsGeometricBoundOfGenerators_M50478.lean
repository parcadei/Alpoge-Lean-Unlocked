import P.AnalyticAtMatrixOf_M60607
import P.ExplicitInequalities_M86570
import P.DifferentialMembershipIff_M04459
import P.TorsionLatticeCriterion_M37848
import P.RingMapCompCompatible_M29906
import P.ExistsAffineRatioCover_M64154

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.height_representation_and_dense_point_condition

open ComplexArithmetic.K is_dependent_over_set Matrix Eff_100 NumberField Height Module CategoryTheory AlgebraicGeometry ComplexTorusAction Filter MonObj
open AbelianSetting_1 (Ground_1 AbelianVariety_1)
open AbelianSetting_1.AbelianVariety_1

variable {K : Ground_1} {A : AbelianVariety_1 K} {m : ℕ}

theorem exists_affine_ratio_cover [NumberField K] (A : AbelianVariety_1 K) : ∃ m, Nonempty (A.AffineRatioCover m) := by
  have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ε⟩ : Nonempty (Alg_100 →+* ℂ) := ⟨(IsAlgClosed.lift : Alg_100 →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨k, h⟩ := number_field_property_holds.2 K A.underlying_abelian_variety.to_abelian_variety_2 ε
  obtain ⟨m, ⟨X⟩⟩ := h 16 (by decide) dvd_rfl
  exact ⟨m, ⟨⟨X.exists_curve_derivation_bound.1, X.exists_curve_derivation_bound.2, X.exists_curve_derivation_bound.3, X.exists_curve_derivation_bound.4, X.exists_curve_derivation_bound.5, X.exists_curve_derivation_bound.6, X.exists_curve_derivation_bound.7, X.exists_curve_derivation_bound.8⟩⟩⟩

theorem subset_homogeneous_submodule (P : A.is_adapted_family) : local_differential_module P ⊆ hom_polynomial_submodule P := by
  rintro _ ⟨j, rfl⟩
  have := A.proper
  have := A.integral
  have : IsCommMonObj A.toGrp.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  refine ⟨(𝟙 A.toGrp) ^ j, ?_⟩
  show P ≫ ((𝟙 A.toGrp) ^ j).hom.hom = P ^ j
  rw [Grp.Hom.hom_hom_zpow, GrpObj.comp_zpow]
  rfl

def exists_geometric_bound_of_generators (X : A.AffineRatioCover m) : SmoothCoordinateFrame A.X (Fin m) := ⟨X.1, X.2, X.3, X.4, X.5, X.6, X.7, X.8⟩

theorem projective_representatives_proportional {X : A.AffineRatioCover m} {P : A.is_adapted_family} {y y' : Fin m → K}
    (hy : X.adapted_ratio_condition P y) (hy' : X.adapted_ratio_condition P y') : ∃ c : K, c ≠ 0 ∧ y = c • y' := by
  obtain ⟨j, h₁, h₂, h₃⟩ := hy'
  obtain ⟨i, g₁, g₂, g₃⟩ := hy
  have reweight_variable_family : (exists_geometric_bound_of_generators X).EtaleSolution P.left y := ⟨i, g₁, g₂.isUnit, g₃⟩
  obtain ⟨u, e⟩ := SmoothCoordinateFrame.EtaleSolution.exists_chart_for_parameter_fiber (exists_geometric_bound_of_generators X) reweight_variable_family j
  have unit := u.1 h₁
  refine ⟨y j / y' j, div_ne_zero unit.ne_zero h₂, funext fun l => ?_⟩
  rw [e unit l, Pi.smul_apply, smul_eq_mul, h₃ l, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ h₂]
  rfl

theorem exists_affine_ratio_coordinates (X : A.AffineRatioCover m) (P : A.is_adapted_family) : ∃ y, X.adapted_ratio_condition P y := by
  obtain ⟨y, j, h₁, h₂, h₃⟩ := (exists_geometric_bound_of_generators X).exists_etale_solution P.left
  exact ⟨y, j, h₁, h₂.ne_zero, h₃⟩

theorem height_eq_normalized_log_height [NumberField K] (X : A.AffineRatioCover m) {P : A.is_adapted_family} {y : Fin m → K}
    (hy : X.adapted_ratio_condition P y) : X.height_1 P = logHeight y / finrank ℚ K := by
  have : {t | ∃ y', X.adapted_ratio_condition P y' ∧ t = logHeight y' / finrank ℚ K} = {logHeight y / finrank ℚ K} := by
    ext t
    constructor
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨c, c₀, rfl⟩ := projective_representatives_proportional hy' hy
      rw [Set.mem_singleton_iff, logHeight_smul_eq_logHeight _ c₀]
    · rintro rfl
      exact ⟨y, hy, rfl⟩
  rw [AffineRatioCover.height_1, this, csInf_singleton]

theorem theta_index_pattern_dense_adapted_family : AbelianSetting_1.ThetaIndexPattern 1 fun A => ∃ P : A.is_adapted_family, IsDense (local_differential_module P) := by
  obtain ⟨K, _, A, σ, m, X, P, hP⟩ := arithmetic_variety_condition_holds_1 16 (by decide) dvd_rfl
  refine ⟨K, ‹_›, ⟨Grp.mk A.X, A.proper, A.integral⟩, X.dim_eq, P.hom, fun O hO => ?_⟩
  obtain ⟨j, hj⟩ := hP O hO
  refine ⟨_, ⟨(j : ℤ), rfl⟩, ?_⟩
  show ⊤ ≤ (P.hom ^ (j : ℤ)).left ⁻¹ᵁ O
  rw [zpow_natCast]
  exact hj

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.height_representation_and_dense_point_condition
