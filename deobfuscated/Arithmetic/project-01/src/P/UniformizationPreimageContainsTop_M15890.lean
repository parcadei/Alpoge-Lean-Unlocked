import P.ExistsValuationAdaptedCoordinates_M57733
import P.BranchedFiberData_M63081
import P.LocalCongruenceOfIntertwining_M76826

namespace DualLieFrames.T

open CategoryTheory AlgebraicGeometry Matrix int_106 ComplexArithmetic.K is_dependent_over_set Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : Equ_100} {e : Alg_100 →+* ℂ} {B : Abe_100 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ PairedCoreHypotheses.WittCoordinateLift B (e.comp (algebraMap M Alg_100))} {σ : RingAut ℂ}
section
open Filter Topology PairedCoreHypotheses is_dependent_over_set.DifferentialLieComparison
variable {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
  (hu : PairedCoreHypotheses.AbelianUniformizationCondition (σ := i) t u)
include hu

theorem uniformization_preimage_contains_top {O : B.X.left.Opens} (hO : (O : Set B.X.left).Nonempty) (z : Fin g → ℂ) :
    ∃ᶠ w in 𝓝 z, ⊤ ≤ (u w).derivation_compatibility_of_realizations ⁻¹ᵁ O := by
  by_contra k
  have op : IsOpen {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).derivation_compatibility_of_realizations ⁻¹ᵁ O} := isOpen_setOfPred_eventually_nhds
  have cl : IsClosed {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).derivation_compatibility_of_realizations ⁻¹ᵁ O} := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨W, hW, tez_100, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
      (x := (u x).derivation_compatibility_of_realizations default) trivial
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (hu.integral_of_derivation_valuation_bounds W 0).1 x (valuation_le_iff_inv_mul_mem_comap.2 tez_100)
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := mem_closure_iff.1 hx _ Metric.isOpen_ball (Metric.mem_ball_self ε0)
    refine Eventually.mono (Metric.ball_mem_nhds x ε0) fun v wed_100 c => ?_
    obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le ⟨_, valuation_le_iff_inv_mul_mem_comap.1 c⟩ (valuation_le_iff_inv_mul_mem_comap.1 (hε wed_100))
    refine (eventually_ne_of_injective_fderiv (hε wed_100) s).1 (valuation_le_iff_inv_mul_mem_comap.2 s2) ((AnalyticAsymptotics.analytic_comp_along_curve Metric.isOpen_ball
      ((hu.integral_of_derivation_valuation_bounds W s).2.mono hε)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected mixed_anticommutator_eq_scaled_delta ?_ wed_100)
    filter_upwards [y2, Metric.isOpen_ball.mem_nhds mixed_anticommutator_eq_scaled_delta] with w a b
    exact by_contra fun e => a fun q hq => s1 ((eventually_ne_of_injective_fderiv (hε b) s).2 e hq)
  have := (IsClopen.eq_univ ⟨cl, op⟩ ⟨z, not_frequently.1 k⟩).ge
  obtain ⟨_, ⟨P, rfl⟩, p⟩ := homogeneous_mem_span_of_degree_gt i B.X Set.univ O isClosed_univ O.2 (by simpa using hO)
  obtain ⟨w, hw⟩ := hu.surj (Additive.ofMul P)
  refine Eventually.self_of_nhds (this (Set.mem_univ w)) (valuation_le_iff_inv_mul_mem_comap.2 ?_)
  rw [hw]
  exact (p ⟨_, rfl⟩).2

theorem exists_local_nonvanishing_denominator (x : Fin g → ℂ) : ∃ (V : Set (Fin g → ℂ)) (b : (Fin g → ℂ) → ℂ)
    (p : (Fin g → ℂ) → Fin g → ℂ), IsOpen V ∧ x ∈ V ∧
    DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → ⊤ ≤ (u z).derivation_compatibility_of_realizations ⁻¹ᵁ U ∧ p z = b z • fun k => PairedCoreHypotheses.ev (u z).derivation_compatibility_of_realizations U (t k) := by
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  obtain ⟨W, hW, tez_100, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
    (x := (u x).derivation_compatibility_of_realizations default) trivial
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := nonempty_preirreducible_inter W.2 U.2 ⟨_, tez_100⟩ ⟨_, valuation_le_iff_inv_mul_mem_comap.1 hu.mem⟩
  obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le (V := U) ⟨q, definable_formula_exists_arrays⟩ bracket_quadratic_form_le
  have := hW.isLocalization_basicOpen s
  choose n p hp using fun k => IsLocalization.Away.surj s
    (B.X.left.presheaf.map (homOfLE s1).op (t k))
  have o := (hu.integral_of_derivation_valuation_bounds W 0).1
  refine ⟨_, fun z => PairedCoreHypotheses.ev (u z).derivation_compatibility_of_realizations W s ^ (∑ k, n k + 1), fun z k => PairedCoreHypotheses.ev (u z).derivation_compatibility_of_realizations W (p k) *
    PairedCoreHypotheses.ev (u z).derivation_compatibility_of_realizations W s ^ (∑ k, n k + 1 - n k), o, valuation_le_iff_inv_mul_mem_comap.2 tez_100, (hu.integral_of_derivation_valuation_bounds W s).2.pow _,
    differentiableOn_pi.2 fun k => (hu.integral_of_derivation_valuation_bounds W _).2.mul ((hu.integral_of_derivation_valuation_bounds W s).2.pow _), fun z hz =>
      (uniformization_preimage_contains_top hu ⟨q, s2⟩ z).mono fun w hw => pow_ne_zero _
        ((eventually_ne_of_injective_fderiv (fun a ha => B.X.left.basicOpen_le s (hw ha)) s).1 hw), fun z hz h0 => ?_⟩
  have h1 := (eventually_ne_of_injective_fderiv hz s).2 (ne_zero_pow (Nat.succ_ne_zero _) h0)
  refine ⟨fun a ha => s1 (h1 ha), funext fun k => ?_⟩
  have := congrArg (sections_to_point_ring _ h1) (hp k)
  rw [map_mul, map_pow, ← eval_eq_quadratic_remainder, ← eval_eq_quadratic_remainder, ← eval_eq_quadratic_remainder, integer_witt_lift_compatible s1 h1] at this
  erw [integer_witt_lift_compatible (B.X.left.basicOpen_le s) h1, integer_witt_lift_compatible (B.X.left.basicOpen_le s) h1] at this
  beta_reduce
  rw [← this, mul_assoc, ← pow_add, Nat.add_sub_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)).trans (Nat.le_succ _)), mul_comm]
  rfl

end

theorem abelian_uniformization_compatibility {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
    (hu : PairedCoreHypotheses.AbelianUniformizationCondition (σ := i) t u) (k : PeriodPairCorrespondence Λ) (h₁ : Λ ≤ u.ker) {y : (Fin g → ℂ) → Fin 2 → ℂ}
    (hy : Differentiable ℂ y) (h₂ : ∀ l ∈ Λ, ∃ c : (Fin g → ℂ) → ℂ, Continuous c ∧
      ∀ z, y (z + l) = c z • y z) : ∃ Q : MvPolynomial (Option (Fin g)) ℂ, Q ≠ 0 ∧ ∀ z,
      ⊤ ≤ (u z).derivation_compatibility_of_realizations ⁻¹ᵁ U → y z 0 ≠ 0 → MvPolynomial.eval
        (fun o => o.elim (y z 1 / y z 0) fun i => PairedCoreHypotheses.ev (u z).derivation_compatibility_of_realizations U (t i)) Q = 0 := by
  have : DiscreteTopology Λ.toIntSubmodule := k.1
  have : IsZLattice ℝ Λ.toIntSubmodule := ⟨k.2⟩
  let b := Module.Free.chooseBasis ℤ Λ.toIntSubmodule
  refine DifferentiableExtension.HolomorphicCoordinatePair.exists_polynomial_relation_of_finrank_lt (A := {z | ⊤ ≤ (u z).derivation_compatibility_of_realizations ⁻¹ᵁ U})
    (D := closure (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ _))) (Λ := Λ)
    (τ := fun z k => PairedCoreHypotheses.ev (u z).derivation_compatibility_of_realizations U (t k))
    ⟨(hu.integral_of_derivation_valuation_bounds U 0).1, (ZSpan.fundamentalDomain_isBounded _).isCompact_closure,
      differentiableOn_pi.2 fun k => (hu.integral_of_derivation_valuation_bounds U _).2, hy, fun z => ?_, fun l hl => ?_, exists_local_nonvanishing_denominator hu⟩
    (by simp)
  · refine ⟨_, ?_, subset_closure (ZSpan.fract_mem_fundamentalDomain (b.ofZLatticeBasis ℝ _) z)⟩
    exact (b.ofZLatticeBasis_span ℝ).le (ZSpan.floor (b.ofZLatticeBasis ℝ _) z).2
  · obtain ⟨c, c1, c2⟩ := h₂ l hl
    refine ⟨c, c1, fun z => ?_⟩
    have e : u (z + l) = u z := by rw [map_add, h₁ hl, add_zero]
    exact ⟨by simp only [Set.mem_ofPred_eq, e], by simp only [e], c2 z⟩

end DualLieFrames.T
