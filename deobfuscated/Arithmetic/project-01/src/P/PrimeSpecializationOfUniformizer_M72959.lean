import P.TrdegOfIndependentCoordinatePolynomial_M64572
import P.AnalyticAtEvalTwoWittPeriod_M82644
import P.EvaluationChartLocalEstimate_M32830

namespace int_106.GeometricLimits

open CategoryTheory AlgebraicGeometry MonObj EffectiveFaltings_1 Filter Topology TensorProduct
open Algebra.TensorProduct (productMap)
variable {F : Type} [Field F] [Algebra F ℂ]

theorem exists_standard_etale_chart (A : Abe_100 F) : ∃ (S : Type) (_ : CommRing S) (_ : Algebra F S) (n : ℕ)
    (_ : Algebra (MvPolynomial (Fin n) F) S) (_ : IsScalarTower F (MvPolynomial (Fin n) F) S)
    (_ : Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S) (θ : scheme_over_field F S ⟶ A.X)
    (_ : IsOpenImmersion (affine_lie_morphism_of_torsion_fixed θ)) (o : S →ₐ[F] ℂ), 1 = trdeg_of_independent_coordinate_polynomials o ≫ θ := by
  obtain ⟨R, _, _, θ, _, w, hw⟩ := exists_valuation_factorization (1 : scheme_over_field F ℂ ⟶ A.X)
  let _ : GrpObj (Over.mk A.X.hom) := A.grp
  have := smooth_of_grpObj A.X.hom
  have h0 : affine_lie_morphism_of_torsion_fixed θ ≫ A.X.hom = map_aeval_eq_zero_of_ker_le (algebraMap F R) := Over.w θ
  have h1 : Smooth (map_aeval_eq_zero_of_ker_le (algebraMap F R)) := h0 ▸ inferInstance
  have : Algebra.Smooth F R :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 h1)
  have := RingHom.ker_isPrime w
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := F) (p := RingHom.ker w)
  refine ⟨Localization.Away f, _, _, n, _, ‹_›, ‹_›, trdeg_of_independent_coordinate_polynomials (IsScalarTower.toAlgHom F R _) ≫ θ,
    inferInstanceAs (IsOpenImmersion (map_aeval_eq_zero_of_ker_le (algebraMap R (Localization.Away f)) ≫ affine_lie_morphism_of_torsion_fixed θ)),
    IsLocalization.Away.liftAlgHom f (f := w) (Ne.isUnit hf), ?_⟩
  rw [hw, ← Category.assoc, ← computable_valuation_bound]
  congr 2
  ext a
  simp

theorem prime_specialization_of_uniformizer (A : Abe_100 F) : ∃ (g : ℕ) (e : OpenPartialHomeomorph (scheme_over_field F ℂ ⟶ A.X) (Fin g → ℂ)),
    AnalyticGroupCoordinatesAtOne e ∧ (∀ N : ℕ, N ≠ 0 → Function.Surjective fun x : scheme_over_field F ℂ ⟶ A.X => x ^ N) ∧
    (∀ φ : A.X ⟶ A.X, IsMonHom φ → DifferentiableAt ℂ (fun x => e (e.symm x ≫ φ)) 0) ∧
    ∀ c : (scheme_over_field F ℂ ⟶ A.X) → (scheme_over_field F ℂ ⟶ A.X), (∀ P, map_aeval_eq_zero_of_ker_le (starRingEnd ℂ) ≫ affine_lie_morphism_of_torsion_fixed P = affine_lie_morphism_of_torsion_fixed (c P)) →
      Continuous c ∧ DifferentiableAt ℂ (fun x => star (e (c (e.symm x)))) 0 := by
  obtain ⟨S, _, _, n, _, _, _, θ, _, o, ho⟩ := exists_standard_etale_chart A
  obtain ⟨t, e₀, a1, a2, a3, le_one_sub_inv_mul⟩ := exists_analytic_coordinate_chart (n := n) o
  have exi_122 : e₀ o = 0 := funext fun l => by simp [a2]
  have evr_100 : e₀.symm 0 = o := by rw [← exi_122, e₀.left_inv a1]
  obtain ⟨e, e1, e2, spe_100⟩ : ∃ e : OpenPartialHomeomorph (scheme_over_field F ℂ ⟶ A.X) (Fin n → ℂ), 1 ∈ e.source ∧
      (∀ w, e (trdeg_of_independent_coordinate_polynomials w ≫ θ) = e₀ w) ∧ ∀ x, e.symm x = trdeg_of_independent_coordinate_polynomials (e₀.symm x) ≫ θ :=
    ⟨e₀.lift_openEmbedding (open_embedding_of_complex_points θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (open_embedding_of_complex_points θ), fun _ => rfl⟩
  have ana_103 : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : scheme_over_field F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      trdeg_of_independent_coordinate_polynomials (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (trdeg_of_independent_coordinate_polynomials (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z int_109 h1
    obtain ⟨f, g, k, h0, -, h2⟩ := exists_column_choice_for_det_product θ h (congrArg affine_lie_morphism_of_torsion_fixed (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((int_109 (g (t l))).div ((int_109 f).pow (k (t l)))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (t l)))).congr ?_
    filter_upwards [(int_109 f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : AnalyticGroupCoordinatesAtOne e := ⟨e1, by rw [ho, e2, exi_122], by
    simp only [spe_100, tensor_product_point_formula]
    refine ana_103 _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by rw [← tensor_product_point_formula, Prod.fst_zero, Prod.snd_zero, evr_100, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  refine ⟨n, e, hc, fun N hN P => ?_, fun φ _ => ?_, fun c hc => ?_⟩
  · obtain ⟨φ, hφ⟩ : ∃ φ : A.X ⟶ A.X, ∀ Q : scheme_over_field F ℂ ⟶ A.X, Q ≫ φ = Q ^ N :=
      ⟨𝟙 A.X ^ N, fun Q => by rw [comp_pow, Category.comp_id]⟩
    have : IsProper (φ.left ≫ A.X.hom) := by rw [Over.w φ]; infer_instance
    have := IsProper.of_comp φ.left A.X.hom
    have := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
    have : Nonempty (Spec (.of S)) := ⟨map_aeval_eq_zero_of_ker_le o.toRingHom (IsLocalRing.closedPoint ℂ)⟩
    have hS : IsDomain S :=
      (affine_isIntegral_iff (.of S)).1 (isIntegral_of_isOpenImmersion (affine_lie_morphism_of_torsion_fixed θ))
    have : Surjective φ.left := ⟨by
      by_contra h1
      have h2 := φ.left.isClosedMap.isClosed_range.isOpen_compl
      obtain ⟨_, h3, q, rfl⟩ := nonempty_preirreducible_inter h2 (affine_lie_morphism_of_torsion_fixed θ).isOpenEmbedding.isOpen_range
        (Set.nonempty_compl.2 (mt Set.range_eq_univ.1 h1)) (Set.range_nonempty _)
      obtain ⟨f, h4, h5⟩ := exists_basic_open_subset_2 (h2.preimage (affine_lie_morphism_of_torsion_fixed θ).continuous) h3
      refine h4 (le_one_sub_inv_mul hS f ?_ ▸ Ideal.zero_mem _)
      filter_upwards [(continuous_scheme_point_map θ).continuousAt.preimage_mem_nhds (ho ▸ power_range_mem_nhds_one_1 hc hN)] with w hw
      obtain ⟨Q, hQ⟩ := hw
      by_contra abv_100
      exact h5 (PrimeSpectrum.comap w.toRingHom (IsLocalRing.closedPoint ℂ))
        (fun h => (IsLocalRing.mem_maximalIdeal _).1 h (Ne.isUnit abv_100))
        ⟨affine_lie_morphism_of_torsion_fixed Q (IsLocalRing.closedPoint ℂ),
          congrArg (fun P => affine_lie_morphism_of_torsion_fixed P (IsLocalRing.closedPoint ℂ)) ((hφ Q).trans hQ)⟩⟩
    obtain ⟨Q, hQ⟩ := evaluation_chart_local_estimate φ.left (affine_lie_morphism_of_torsion_fixed P)
    refine ⟨Over.homMk Q ?_, (hφ _).symm.trans (Over.OverMorphism.ext hQ)⟩
    rw [← Over.w φ, ← Over.w P]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.X.hom) hQ)
  · simp only [spe_100, Category.assoc]
    exact (ana_103 _ _ a3 (by rw [evr_100, ← Category.assoc, ← ho, one_comp])).differentiableAt
  · have h0 : ∀ P : scheme_over_field F ℂ ⟶ A.X, affine_lie_morphism_of_torsion_fixed P ≫ A.X.hom = map_aeval_eq_zero_of_ker_le (algebraMap F ℂ) := fun P => Over.w P
    have h1 : map_aeval_eq_zero_of_ker_le ((starRingEnd ℂ).comp (algebraMap F ℂ)) = map_aeval_eq_zero_of_ker_le (algebraMap F ℂ) := by
      rw [chart_comp, ← h0 1, ← Category.assoc, hc, h0, h0]
    let s : ℂ →ₐ[F] ℂ := ⟨starRingEnd ℂ, RingHom.congr_fun (linearized_chart_injective h1)⟩
    have h2 : ∀ P, c P = trdeg_of_independent_coordinate_polynomials s ≫ P := fun P => Over.OverMorphism.ext (hc P).symm
    have h3 : s.comp o = o := (open_embedding_of_complex_points θ).injective (by
      simp only [computable_valuation_bound, Category.assoc, ← ho, comp_one])
    constructor
    · refine continuous_of_continuous_comap fun R _ _ h => ?_
      simp only [h2, ← Category.assoc, ← computable_valuation_bound]
      exact (continuous_scheme_point_map h).comp (exists_map_of_aeval_eq_zero_iff.continuous_iff.2 (continuous_pi fun a => (continuous_algebra_hom_eval a).star))
    · refine differentiableAt_id.congr_of_eventuallyEq ?_
      filter_upwards [exi_122 ▸ e₀.eventually_right_inverse' a1] with x hx
      funext l
      rw [spe_100, h2, ← Category.assoc, ← computable_valuation_bound, e2, Pi.star_apply, a2, id, ← congrFun hx l, a2,
        star_sub]
      exact congrArg₂ (· - ·) (star_star _) (DFunLike.congr_fun h3 _)

end int_106.GeometricLimits
