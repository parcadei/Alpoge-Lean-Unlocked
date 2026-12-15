import P.ExistsUniformBoundOfSmallSqIntegral_M83250
import P.MatrixCorrespondenceIffIntertwining_M49118
import P.ExistsThetaMemMulWithSmulIdentity_M07928
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry int_106 DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap Matrix Additive

theorem FiniteMatrices.polynomial_expression_bound_map_of_monomials {K : Equ_100} {A : Abe_100 K} {e : Alg_100 →+* ℂ} {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {j : V (Fin g) →+ BoundedCoefficientFamily A e} (h : PeriodUniformization A Ω j)
    {φ : PairedCoreHypotheses.TranslatedThresholdFamily A →+ PairedCoreHypotheses.TranslatedThresholdFamily A} (hφ : PairedCoreHypotheses.CommutingLefschetzData φ) : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a a' P, eve_101 Ω a' = N *ᵥ eve_101 Ω a →
      j a = PairedCoreHypotheses.WittCoordinateLift.map A e rfl P → j a' = PairedCoreHypotheses.WittCoordinateLift.map A e rfl (φ P) := by
  obtain ⟨rfl, -, -, U, t, u, N, x, n0, hj⟩ := h
  obtain ⟨T, hT⟩ := NumberFieldEmbeddings_1.lefschetz_map_apply hφ x x
  refine ⟨N⁻¹ * T * N, fun a a' P ha hP => ?_⟩
  have e1 : N *ᵥ eve_101 Ω a' = T *ᵥ (N *ᵥ eve_101 Ω a) := by
    rw [ha, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (Ne.isUnit n0), Matrix.one_mul]
  rw [hj, e1, ← hT, ← hj, hP]
  exact PairedCoreHypotheses.maximal_valuation_difference.ext_map_witt_lift hφ rfl rfl P

theorem FiniteMatrices.witt_lift_map_comp_1 {K : Equ_100} (A : Abe_100 K) {R R' : Type} [Field R] [Field R'] {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i')
    (P : PairedCoreHypotheses.WittCoordinateLift A i) (f : A.X ⟶ A.X) : (PairedCoreHypotheses.WittCoordinateLift.map A ψ h P).hom ≫ f = (PairedCoreHypotheses.WittCoordinateLift.map A ψ h (ofMul (P.hom ≫ f))).hom :=
  Category.assoc (PairedCoreHypotheses.induced_scheme_morphism_1 ψ h) P.hom f

theorem FiniteMatrices.hypersurface_bound_of_jacobian {K : Equ_100} {A : Abe_100 K} (f : A.X ⟶ A.X) (φ : PairedCoreHypotheses.TranslatedThresholdFamily A →+ PairedCoreHypotheses.TranslatedThresholdFamily A) (h : ∀ P, (φ P).derivation_compatibility_of_realizations = P.derivation_compatibility_of_realizations ≫ f.left) : PairedCoreHypotheses.CommutingLefschetzData φ :=
  ⟨pullback.fst _ _ ≫ f.left, ((Category.assoc _ _ _).trans (congrArg _ (Over.w f))).trans pullback.condition,
    fun P s q _ => (h P).trans ((congrArg (· ≫ f.left) q.symm).trans (Category.assoc _ _ _))⟩

theorem binary_quadratic_form : CanonicalHeights_1.linear_lift_of_pushforward := by
  intro K _ A m c s f hf
  have add : ∀ P P' : TranslatedThresholdFamily A, push f (P + P') = push f P + push f P' := fun P P' => MonObj.mul_comp (M := A.toOver) (N := A.toOver) P.hom P'.hom f
  refine ⟨add, fun γ P => FiniteMatrices.witt_lift_map_comp_1 (measure_estimate_of_continuous_graph A) (γ.1 : Alg_100 →+* Alg_100) (RingHom.ext fun z => γ.2 z z.2) P f,
    fun P => (FiniteMatrices.witt_lift_map_comp_1 (measure_estimate_of_continuous_graph A) (i := RingHom.id K) (algebraMap K Alg_100) (RingHom.comp_id _) P f).symm, ?_⟩
  obtain ⟨N, hN⟩ := FiniteMatrices.polynomial_expression_bound_map_of_monomials s.emb.tr (FiniteMatrices.hypersurface_bound_of_jacobian (A := measure_estimate_of_continuous_graph A) f (AddMonoidHom.mk' (push f) add) fun _ => rfl)
  have on : ∀ z, ∃ a, eve_101 s.X.Ω a = z := fun z => by
    obtain ⟨a, b, h⟩ := FiniteMatrices.exists_theta_mem_mul_with_smul_identity s.X.Ω s.emb.tr.sg.2 z
    exact ⟨(a, b), h⟩
  refine ⟨N, fun z P h => ?_⟩
  obtain ⟨a, rfl⟩ := on z
  obtain ⟨a', h'⟩ := on (N *ᵥ eve_101 s.X.Ω a)
  rw [← h']
  exact (s.emb.transfer_invariant_valuation_predicate.2 a' _).2 (hN a a' P h' ((s.emb.transfer_invariant_valuation_predicate.2 a P).1 h))
end CanonicalHeights_1.P
