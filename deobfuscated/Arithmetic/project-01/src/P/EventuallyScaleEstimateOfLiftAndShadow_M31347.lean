import P.ExistsComputableThetaLevel_M73620
import P.ExistsAdditiveBaseChange_M12365

set_option autoImplicit false

theorem TorsionPoints_1.P.eve_101 : TorsionPoints_1.analytic_derivative_condition_10 := by
  intro K _ A _ σ
  refine ⟨?_, ?_, ?_⟩
  · let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic K AbelianSetting_1.Algebraic_1 :=
      ⟨fun x => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).tower_top K⟩
    exact ⟨(IsAlgClosed.lift : AbelianSetting_1.Algebraic_1 →ₐ[K] ℂ), AlgHom.comp_algebraMap _⟩
  · obtain ⟨U, t, u, h⟩ := NumberFieldEmbeddings_1.exists_additive_base_change (TorsionPoints_1.measure_estimate_of_continuous_graph A) σ
    exact ⟨u.ker, u, U, t, rfl, h.1, h.2, h.3, h.4⟩
  · rintro e g Φ Λ ⟨F, hj, -, -⟩ ⟨u, U, t, rfl, h1, h2, h3, h4⟩
    have d := F.dim_eq
    subst d
    obtain ⟨P, b, -⟩ := TorsionPoints_1.P.ResidueCoordinates_2.valuation_comparison_of_linear_forms F (U := U) (t := t) (u := u) ⟨h1, h2, h3, h4⟩
    exact ⟨P, by rw [hj]; exact b⟩
