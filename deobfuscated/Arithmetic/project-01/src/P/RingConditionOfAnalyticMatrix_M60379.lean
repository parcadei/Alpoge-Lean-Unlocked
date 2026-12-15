import P.WedgeDerivativePullbackSmul_M39739
import P.PolynomialExpressionBoundMapOfMonomial_M47408
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
theorem ring_condition_of_analytic_matrix : AnalyticContinuityHypotheses → analytic_differential_condition_38 → transformed_local_section_compatibility := by
  intro o t1 σ J J' G G' P Z ε hP pj g symmetric_shear_conjugation
  have cl := o.PolynomialReduction_3 σ.N' J' G'
  have h_loc_25144 := o.PolynomialReduction_3 σ.N J G
  have k := fun x (m : x ∈ con_100 G') => hP.homogeneous_system_of_integral_extension ℂ (RingHom.id ℂ) x ((cl _).1.2 m)
  refine ⟨?_, fun e he => ?_⟩
  · choose x m hx using fun z : Z.M => pj.lines.2.le ⟨z, rfl⟩
    choose B hB using fun z => (k _ (m z)).1
    refine ⟨fun i z => proj_comp_smul_add (g *ᵥ P.field_range_le_of_ratios_generate (RingHom.id ℂ) (B z) (x z) i), fun x' m' β z i h0 e => ?_⟩
    obtain ⟨a, a0, e1⟩ := (((cl _).2.2.2.1 m'.1).2.2 _ (m z).1).1 (e.symm.trans (hx z).symm)
    have h1 := (rational_matrix_subspace_power_bounds.hom hP h0 a0).1
    have e2 : P.field_range_le_of_ratios_generate (RingHom.id ℂ) β (a • x') i = P.field_range_le_of_ratios_generate (RingHom.id ℂ) β x' i :=
      funext fun j => rational_matrix_subspace_power_bounds.scaled_from_cols_weight_le (((hP.hom β).2.2 i).2 j) (hP.hom β).1 a0 x'
    rw [← e1] at h1 e2
    obtain ⟨t, ht⟩ := (((k _ (m z)).2 β h1).2 _ (hB z)).1 i
    have t0 : t ≠ 0 := fun t0 => (((k _ (m z)).2 _ (hB z)).1 i).1 (by rw [ht, t0, zero_smul])
    dsimp only
    rw [ht, mulVec_smul, (h_loc_25144 _).2.2.1 t t0, e2]
  have key : ∀ (c : AnalyticLocalSection (σ.r * σ.n) Z.M) p x β i, differentiable_chart_transitions c → HomogeneousEliminationData G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
      local_section_compatibility (e i) c (fun y => g *ᵥ P.field_range_le_of_ratios_generate (RingHom.id ℂ) β (p y) i) x := fun c p x β i hc hp h0 => by
    refine ⟨hc, hp.1, ?_⟩
    filter_upwards [hp.2, (AnalyticAt.comp (g := fun z => eval z (P.h β)) (rational_matrix_subspace_power_bounds.polynomial_intertwine_of_linear _ _)
      hp.2.self_of_nhds.1.1).continuousAt.eventually_ne h0] with y u n1
    refine ⟨((LinearMap.toContinuousLinearMap g.mulVecLin).analyticAt _).comp
      (((t1 σ J J' G G' P Z ε hP pj).2.2 p y β u.1.1 n1).1 i), fun z => (((k _ u.2.1).2 β n1).1 i).1 ?_,
      (he _ u.2.1 β _ i n1 u.2.2.1.symm).symm⟩
    exact Matrix.eq_zero_of_mulVec_eq_zero symmetric_shear_conjugation z
  refine ⟨fun i x => ?_, key⟩
  obtain ⟨p, hp⟩ := (pj.integral_of_derivation_valuation_bounds _).1 (Z.integral_of_derivation_valuation_bounds x) x (mem_chart_source _ x)
  obtain ⟨β, h0⟩ := (k _ hp.2.self_of_nhds.2.1).1
  exact ⟨_, _, key _ p x β i (Z.integral_of_derivation_valuation_bounds x) hp h0⟩

end ProjectiveVarieties_1.centralizes_rational_vector
