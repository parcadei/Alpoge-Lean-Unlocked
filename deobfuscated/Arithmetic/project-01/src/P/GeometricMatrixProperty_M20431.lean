import P.ExplicitInequalities_M86570
import P.AnalyticAtMatrixOf_M60607
import P.MatrixCorrespondenceIffIntertwining_M49118

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K is_dependent_over_set Matrix Eff_100 CategoryTheory AlgebraicGeometry MonObj finite_place_sum.ControlledFiberMap

namespace endomorphism_embedding_condition

variable {K : Equ_100} {A : Abe_100 K} {R : Type} [CommRing R] {i : K →+* R}

noncomputable def witt_lift_endomorphism (f : A.X ⟶ A.X) [IsMonHom f] : WittCoordinateLift A i →+ WittCoordinateLift A i where
  toFun P := Additive.ofMul (P.hom ≫ f)
  map_zero' := one_comp f
  map_add' P Q := mul_comp P.hom Q.hom f

theorem commuting_lefschetz_data_of_monoid_hom (f : A.X ⟶ A.X) [IsMonHom f] :
    PairedCoreHypotheses.CommutingLefschetzData (A := commuting_span_involution_bound A) (B := commuting_span_involution_bound A) (witt_lift_endomorphism f : TranslatedThresholdFamily A →+ TranslatedThresholdFamily A) :=
  ⟨Limits.pullback.fst _ _ ≫ f.left, by rw [Category.assoc, Over.w, Limits.pullback.condition],
    fun P s h₁ _ => by
      rw [← Category.assoc, h₁]
      rfl⟩

theorem lefschetz_consequence_of_commuting_data (f : A.X ⟶ A.X) [IsMonHom f]
    (h : PairedCoreHypotheses.CommutingLefschetzData (A := commuting_span_involution_bound A) (B := commuting_span_involution_bound A) (witt_lift_endomorphism f : TranslatedThresholdFamily A →+ TranslatedThresholdFamily A))
    (e : Alg_100 →+* ℂ) (P : PairedCoreHypotheses.WittCoordinateLift (commuting_span_involution_bound A) (e.comp (algebraMap K Alg_100))) :
    (PairedCoreHypotheses.maximal_valuation_difference.ext h e rfl rfl P).derivation_compatibility_of_realizations = P.derivation_compatibility_of_realizations ≫ f.left := by
  have hm : PairedCoreHypotheses.maximal_valuation_difference.derivation_compatibility_of_realizations h = Limits.pullback.fst _ _ ≫ f.left := PairedCoreHypotheses.maximal_valuation_difference.algebraic_over_generated_field_1
    ((PairedCoreHypotheses.maximal_valuation_difference.lefschetz_map_comp_structure h).trans (by
      rw [Category.assoc, Over.w]
      exact Limits.pullback.condition.symm))
    (fun P => (PairedCoreHypotheses.maximal_valuation_difference.derivation_compatibility_natural h P).trans (by rw [PairedCoreHypotheses.maximal_valuation_difference.pullback_lift_fst_assoc]; rfl))
  change PairedCoreHypotheses.maximal_valuation_difference.valuation_bound_of_derivation_stability e rfl P ≫ PairedCoreHypotheses.maximal_valuation_difference.derivation_compatibility_of_realizations h = _
  rw [hm, PairedCoreHypotheses.maximal_valuation_difference.pullback_lift_fst_assoc]

end endomorphism_embedding_condition

open endomorphism_embedding_condition in
theorem geometric_matrix_property : endomorphism_embedding_condition := by
  intro K _ A e m c U t u x k Z X f law
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin (dim A)) (Fin (dim A)) ℂ, ∀ z,
      (u (T *ᵥ z)).derivation_compatibility_of_realizations = (u z).derivation_compatibility_of_realizations ≫ f.hom.hom.left := by
    have h := commuting_lefschetz_data_of_monoid_hom (A := A) f.hom.hom
    obtain ⟨T, hT⟩ := lefschetz_map_apply (A := commuting_span_involution_bound A) (B := commuting_span_involution_bound A) (e := e) (t := t) (t' := t)
      (u := u) (u' := u) h ⟨x.1, x.2, x.3, x.4⟩ ⟨x.1, x.2, x.3, x.4⟩
    exact ⟨T, fun z =>
      (congrArg PairedCoreHypotheses.WittCoordinateLift.derivation_compatibility_of_realizations (hT z)).symm.trans (lefschetz_consequence_of_commuting_data f.hom.hom h e (u z))⟩
  obtain ⟨E, hE⟩ := Z.exi_130.exists_continuous_linear_equiv_uniformization
  set M := Z.linear⁻¹ * T * Z.linear with hM
  let real : V (Fin (dim A)) →ₗ[ℝ] V (Fin (dim A)) :=
    E.symm.toLinearMap ∘ₗ (M.mulVecLin.restrictScalars ℝ) ∘ₗ E.toLinearMap
  have h_loc_9126 (a) : eve_101 Z.Ω (real a) = M *ᵥ eve_101 Z.Ω a := by
    simp [real, ← hE]
  have h_loc_13633 (a) : (Z.cover (real a)).derivation_compatibility_of_realizations = (Z.cover a).derivation_compatibility_of_realizations ≫ f.hom.hom.left := by
    rw [Z.coordinate_pow_eq_sum, Z.coordinate_pow_eq_sum, h_loc_9126, mulVec_mulVec, hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ Z.det_ne_zero.isUnit, Matrix.one_mul, ← mulVec_mulVec, hT]
  have hcov (a) : Z.cover (real a) = witt_lift_endomorphism f.hom.hom (Z.cover a) := WittCoordinateLift.ext (h_loc_13633 a)
  have rat (l) : IsRat (real (exists_kernel_vector_or_bounded_multiplier l)) := by
    obtain ⟨l', hl'⟩ := Z.kernel (real (k • exists_kernel_vector_or_bounded_multiplier l)) (by rw [hcov, Z.exponent, map_zero])
    exact ⟨k, l', Z.ne_zero, by rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, hl']⟩
  obtain ⟨p, hp⟩ := exists_outside_lattice_span rat
  refine ⟨⟨p, real, fun a => (hp a).symm, ⟨M, fun a => by rw [law.period, h_loc_9126]⟩,
    fun a ha => ?_, fun σ a a' ha => ?_⟩, fun a => ?_⟩
  · obtain ⟨b, hb, hb'⟩ := ComplexTorusAction.mem_period_lattice_iff.1 ((law.periods (chain_of_injective_reindexing (p a))).2 (by
      rw [hp, hcov, (law.periods (chain_of_injective_reindexing a)).1 (ComplexTorusAction.mem_period_lattice_iff.2 ⟨a, ha, rfl⟩), map_zero]))
    rwa [← IntegralPolynomials_4.chain_reindex_injective hb']
  · refine (law.action σ _ _).2 ?_
    have hm := (law.action σ a a').1 ha
    unfold PeriodCoverData.TranslatedFrame at hm ⊢
    rw [hp, hp, h_loc_13633, h_loc_13633, hm, Category.assoc]
  · change (Z.cover (real a)).hom = _
    rw [hcov]
    rfl

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
