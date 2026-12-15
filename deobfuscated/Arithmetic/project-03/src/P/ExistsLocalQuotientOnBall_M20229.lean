import P.Core_M06462
import P.CommutingLefschetzData_M97962
import P.IndependentSumOfProductMap_M97660
import P.NonemptyComplexEmbedding_M79121
import P.ExistsCommonClosedExtension_M74934
import P.DedekindArithmeticCondition_M12958
import P.FiniteGeometricResult_M18569
import P.ExistsRingMapsWithNilpotentImages_M29018
import P.LinearMapOfSpanningKernel_M13168
import P.PrimeQuotientSubstitutionRelations_M39144
import P.NoetherianSetSystem_M81982
import P.AnalyticOnNhdOfDifferentiableOn_M11525

namespace complex_coordinate_families_condition.B.G

open int_106 PairedCoreHypotheses Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : Equ_100} {A : Abe_100 K} {σ : K →+* ℂ} {V : A.X.left.Opens}

open EffectiveFaltings_1 AnalyticGeometry in
theorem exists_local_quotient_on_ball {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I → ℂ) →+ WittCoordinateLift A σ} (k : AbelianUniformizationCondition t u)
    (s : Γ(A.X.left, V)) (a : I → ℂ) : ∃ r > 0, ∀ b ∈ Metric.ball a r, ⊤ ≤ (u b).derivation_compatibility_of_realizations ⁻¹ᵁ V →
      ∃ p q : (I → ℂ) → ℂ, ∀ z ∈ Metric.ball a r, AnalyticAt ℂ p z ∧ AnalyticAt ℂ q z ∧
        (∃ᶠ w in 𝓝 z, q w ≠ 0) ∧ (q z ≠ 0 → ⊤ ≤ (u z).derivation_compatibility_of_realizations ⁻¹ᵁ V ∧ p z = q z * ev (u z).derivation_compatibility_of_realizations V s) := by
  obtain ⟨R, θ, _, y, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := (u a).derivation_compatibility_of_realizations (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨U, h₁, h₂, h₃⟩ := exists_open_cover_with_surjective_evaluation (S := R) θ
  obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := Metric.isOpen_iff.1 (k.integral_of_derivation_valuation_bounds U 0).1 a fun x _ => by
    obtain ⟨y, e⟩ := y
    have := h₁ (Set.mem_univ y)
    rw [show x = IsLocalRing.closedPoint ℂ from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]
    exact show _ ∈ U from e ▸ this
  have : Nonempty (R →+* ℂ) := ⟨(differential_cover_transform (R := R) θ (u a).derivation_compatibility_of_realizations (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr (Metric.mem_ball_self tendsto_inv_pow_at_top_zero) (Set.mem_univ x)))).choose⟩
  choose! Z int_109 using fun z (m : z ∈ Metric.ball a r) => differential_cover_transform (R := R) θ (u z).derivation_compatibility_of_realizations (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr m (Set.mem_univ x)))
  have ana_103 : ∀ x, AnalyticOnNhd ℂ (Z · x) (Metric.ball a r) := fun x => by
    obtain ⟨s', rfl⟩ := h₂ x
    exact ((ComplexArithmetic.K.analytic_on_nhd_of_differentiable_on_1 (k.integral_of_derivation_valuation_bounds U s').1 (k.integral_of_derivation_valuation_bounds U s').2).mono hr).congr
      Metric.isOpen_ball fun z m => by
        rw [int_109 z m]
        exact (map_witt_eval_1 h₁ _).2 s'
  refine ⟨r, tendsto_inv_pow_at_top_zero, fun b m v => ?_⟩
  obtain ⟨f, g, pair_eq_code_of_equality, e⟩ := exists_open_evaluation_neighborhood (S := R) θ (z₀ := Z b) (int_109 b m ▸ v) s
  refine ⟨(Z · g), (Z · f), fun z n => ⟨ana_103 g z n, ana_103 f z n, fun q => pair_eq_code_of_equality
    ((ana_103 f).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball a r).isPreconnected n
      (q.mono fun w => not_not.1) m), fun q => ?_⟩⟩
  rw [int_109 z n, (e ℂ _ q).2]
  exact ⟨(e ℂ _ q).1, (mul_div_cancel₀ _ q).symm⟩

theorem noetherian_section_evaluation {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I → ℂ) →+ WittCoordinateLift A σ} (k : AbelianUniformizationCondition t u)
    (s : Γ(A.X.left, V)) : NoetherianSetSystem fun z => ev (u z).derivation_compatibility_of_realizations V s := by
  choose r tendsto_inv_pow_at_top_zero h using exists_local_quotient_on_ball k s
  have n : ∀ a ∈ closure {z | ⊤ ≤ (u z).derivation_compatibility_of_realizations ⁻¹ᵁ V}, ∃ b ∈ Metric.ball a (r a), ⊤ ≤ (u b).derivation_compatibility_of_realizations ⁻¹ᵁ V :=
    fun a m => mem_closure_iff_nhds.1 m _ (Metric.ball_mem_nhds a (tendsto_inv_pow_at_top_zero a))
  have c : closure {z | ⊤ ≤ (u z).derivation_compatibility_of_realizations ⁻¹ᵁ V} = Set.univ := IsClopen.eq_univ ⟨isClosed_closure,
    Metric.isOpen_iff.2 fun a m => ⟨r a, tendsto_inv_pow_at_top_zero a, fun z q => by
      obtain ⟨b, evr_100, blm_100⟩ := n a m
      obtain ⟨f, g, e⟩ := h a b evr_100 blm_100
      refine mem_closure_iff_frequently.2 (((e z q).2.2.1.and_eventually
        (Metric.isOpen_ball.mem_nhds q)).mono fun w v => ((e w v.2).2.2.2 v.1).1)⟩⟩
    ⟨0, subset_closure k.mem⟩
  intro a
  obtain ⟨b, evr_100, blm_100⟩ := n a (c.ge trivial)
  obtain ⟨f, g, e⟩ := h a b evr_100 blm_100
  have := e a (Metric.mem_ball_self (tendsto_inv_pow_at_top_zero a))
  exact ⟨f, g, this.1, this.2.1, this.2.2.1, mem_of_superset (Metric.ball_mem_nhds a (tendsto_inv_pow_at_top_zero a))
    fun w v q => ((e w v).2.2.2 q).2⟩

theorem exists_compact_cover_of_span_eq_top {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : AddSubgroup E} (s : Submodule.span ℝ (Λ : Set E) = ⊤) :
    ∃ C, IsCompact C ∧ ∀ z, ∃ l ∈ Λ, z + l ∈ C := by
  let b := Module.Basis.ofSpan s.ge
  have : Finite _ := Module.Finite.finite_basis b
  refine ⟨_, (ZSpan.fundamentalDomain_isBounded b).isCompact_closure, fun z => ?_⟩
  obtain ⟨l, e, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b z
  exact ⟨l, (Submodule.span_le (p := Λ.toIntSubmodule)).2 (Module.Basis.ofSpan_subset s.ge) l.2,
    subset_closure (add_comm l.1 z ▸ e)⟩

end complex_coordinate_families_condition.B.G
