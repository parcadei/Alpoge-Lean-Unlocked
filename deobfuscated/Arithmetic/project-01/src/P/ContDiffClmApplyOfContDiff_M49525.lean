import P.GaloisEquivariantPlaneData_M89221
set_option autoImplicit false

noncomputable section

open IntermediateField Cardinal

namespace SmoothHypersurfaces_1

namespace IntegralExtension

theorem exists_theta_mem_mul_with_smul_identity (up : degree_filtration_condition) {A B : Type} [Field A] [CharZero A] [Field B] (e : A →+* B) (s : Function.Surjective e)
    (h : ArithmeticChartSizeBound A) : ArithmeticChartSizeBound B := by
  let _ := e.toAlgebra
  have : Module.Finite A B := Module.Finite.of_surjective (Algebra.linearMap A B) s
  exact up A B h

def ControlledMovingFrame (K : Type) [Field K] : Prop := ArithmeticChartSizeBound K ∧ Countable K ∧ Nonempty (K →+* ℂ)

theorem con_101 (up : degree_filtration_condition) (st : equivariant_valuation_extension_condition) (k E : Type) [Field k] [Field E] [Algebra k E] (x : E) (h : ControlledMovingFrame k) :
    ControlledMovingFrame k⟮x⟯ := by
  obtain ⟨cont_diff_at_smul_fderiv_apply, co, ⟨φ⟩⟩ := h
  let _ := φ.toAlgebra
  have : CharZero k := φ.charZero
  have c : Countable k⟮x⟯ := by
    rw [← mk_le_aleph0_iff]
    refine (cardinalMk_adjoin_le k {x}).trans (sup_le (sup_le (mk_le_aleph0_iff.2 co) ?_) le_rfl)
    exact mk_le_aleph0_iff.2 (Set.countable_singleton x)
  by_cases a : IsAlgebraic k x
  · have := adjoin.finiteDimensional a.isIntegral
    exact ⟨up k k⟮x⟯ cont_diff_at_smul_fderiv_apply, c, ⟨(IsAlgClosed.lift : k⟮x⟯ →ₐ[k] ℂ).toRingHom⟩⟩
  · obtain ⟨z, hz⟩ : ∃ z : ℂ, Transcendental k z := by
      by_contra n
      refine not_countable_complex ((Algebraic.countable k ℂ).mono fun z _ => ?_)
      by_contra m
      exact n ⟨z, m⟩
    let e := RatFunc.algEquivOfTranscendental x a
    let f := RatFunc.algEquivOfTranscendental z hz
    exact ⟨exists_theta_mem_mul_with_smul_identity up e.toAlgHom.toRingHom e.surjective (st k cont_diff_at_smul_fderiv_apply), c,
      ⟨(k⟮z⟯.val.comp (f.toAlgHom.comp e.symm.toAlgHom)).toRingHom⟩⟩

end IntegralExtension

theorem integer_condition_of_rational_condition : rational_arithmetic_chart_size_bound → degree_filtration_condition → equivariant_valuation_extension_condition → period_valuation_condition := by
  intro q up st K _ _ fg
  have h : IntegralExtension.ControlledMovingFrame (⊤ : IntermediateField ℚ K) := by
    refine induction_on_adjoin_fg (fun L : IntermediateField ℚ K => IntegralExtension.ControlledMovingFrame L) ?_ (fun L x h => IntegralExtension.con_101 up st L K x h) ⊤ fg
    let e := (botEquiv ℚ K).symm
    exact ⟨IntegralExtension.exists_theta_mem_mul_with_smul_identity up e.toAlgHom.toRingHom e.surjective q, e.surjective.countable,
      ⟨(algebraMap ℚ ℂ).comp e.symm.toAlgHom.toRingHom⟩⟩
  exact IntegralExtension.exists_theta_mem_mul_with_smul_identity up (⊤ : IntermediateField ℚ K).val.toRingHom (fun x => ⟨⟨x, trivial⟩, rfl⟩) h.1

end SmoothHypersurfaces_1
