import P.LiftOfValuationAndNonresonance_M38405
import P.IntegralIntegerConditionHolds_M28082
import P.BasicOpenAlgebraMapCompatible_M96284
import P.SubIsRelativeDerivationIff_M83381
import P.SubmoduleTopologyProperty_M42673

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open NumberField IsDedekindDomain

namespace projective_point_field_condition

theorem dimension_zero_matrix_condition (K : IntermediateField ℚ base_field) (A : AbelianVariety_1 K)
    (hd : A.dim = 0) : A.admits_siegel_period_matrix := by
  obtain ⟨c⟩ := PairedCoreHypotheses.dedekind_field_geometry K ⟨A.toOver, A.grp, A.proper, A.integral⟩
  have : Algebra.IsAlgebraic ℚ base_field := AlgebraicClosure.isAlgebraic ℚ
  let σ : K →+* ℂ := (IsAlgClosed.lift : base_field →ₐ[ℚ] ℂ).toRingHom.comp (algebraMap K base_field)
  obtain ⟨u, hu⟩ := c.exp σ
  have h0 : ∀ v : Fin A.dim → ℂ, v = 0 := fun v ↦ funext fun i ↦ absurd i.2 (by omega)
  have has_fderiv_at_im_of_has_deriv_at : (Complex.I • (1 : Matrix (Fin A.dim) (Fin A.dim) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  refine ⟨σ, Complex.I • 1, ⟨Matrix.isSymm_one.smul _, has_fderiv_at_im_of_has_deriv_at ▸ Matrix.PosDef.one⟩, c.U, c.t, u, 1,
    ⟨hu.1, hu.2, hu.3, hu.4⟩, by simp, fun v ↦ ⟨fun _ ↦ ⟨0, (h0 _).trans (h0 _).symm⟩, fun _ ↦ ?_⟩⟩
  rw [h0 v, Matrix.mulVec_zero]
  exact u.map_zero

theorem coordinate_map_surjective_of_dim_zero {F : Type} [Field F] (A : AbelianVariety_1 F)
    (hd : A.dim = 0) : Function.Surjective (algebraMap F A.coordinate_field_of_two_families) := by
  have h := scheme_field_condition_3 F A
  rw [hd, Nat.cast_zero, nonpos_iff_eq_zero, trdeg_eq_zero_iff] at h
  exact fun x ↦ integral_integer_condition_holds F A x (h.isAlgebraic x).isIntegral

theorem local_reduction_outside_finite (K : IntermediateField ℚ base_field) [NumberField K] (A : AbelianVariety_1 K) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.local_reduction_condition_2 w := by
  obtain ⟨-, S, good⟩ := NumberFieldEmbeddings_1.number_field_ideal_finset K ⟨A.toOver, A.grp, A.proper, A.integral⟩
  exact ⟨S, fun w hw γ hγ ⟨p, _, e, above, inertia⟩ m P hm hP ↦
    good w hw ⟨γ.toRingEquiv, fun z hz ↦ hγ ⟨z, hz⟩⟩ ⟨⟨p, e, above⟩, fun z hz ↦ by simpa using inertia z hz⟩ m P
      (by simpa [Eff_100.Isr_100] using hm) hP⟩

end projective_point_field_condition

theorem valuation_representation_condition_holds : valuation_representation_condition := by
  intro K _ A
  exact ⟨fun hd ↦ ⟨projective_point_field_condition.dimension_zero_matrix_condition K A hd,
    projective_point_field_condition.coordinate_map_surjective_of_dim_zero A hd⟩, projective_point_field_condition.local_reduction_outside_finite K A⟩

end w_arith.AbelianHeights_1.Dual
