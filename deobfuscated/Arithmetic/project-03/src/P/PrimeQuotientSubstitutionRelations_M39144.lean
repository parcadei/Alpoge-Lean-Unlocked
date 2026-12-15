import P.TrdegOfIndependentCoordinatePolynomial_M64572
import P.IsRelativeDerivation_M19034
import P.AbelianUniformizationCondition_M17225

namespace PairedCoreHypotheses.AnalyticGeometry

open int_106 Filter Topology CategoryTheory AlgebraicGeometry EffectiveFaltings_1 GeometricLimits MonObj
section
variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme.{0}} {V : Y.Opens}

theorem map_witt_eval_1 {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ V) (w : R →+* S) :
    ⊤ ≤ (map_aeval_eq_zero_of_ker_le w ≫ P) ⁻¹ᵁ V ∧ ∀ s, ev (map_aeval_eq_zero_of_ker_le w ≫ P) V s = w (ev P V s) := by
  have h' : ⊤ ≤ (map_aeval_eq_zero_of_ker_le w ≫ P) ⁻¹ᵁ V := fun x _ => h (Set.mem_univ (map_aeval_eq_zero_of_ker_le w x))
  refine ⟨h', fun s => ?_⟩
  rw [ev, ev, dif_pos h, dif_pos h', ← Scheme.Hom.appLE_comp_appLE (map_aeval_eq_zero_of_ker_le w) P V ⊤ ⊤ h le_rfl]
  exact congrArg (fun f => f.hom (P.appLE V ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom w))

theorem exists_open_cover_with_surjective_evaluation (j₀ : Spec (.of S) ⟶ Y) [IsOpenImmersion j₀] : ∃ U : Y.Opens, ⊤ ≤ j₀ ⁻¹ᵁ U ∧
    (∀ a, ∃ s, ev j₀ U s = a) ∧ ∀ x ∈ U, x ∈ Set.range j₀ := by
  have h : ⊤ ≤ j₀ ⁻¹ᵁ (j₀ ''ᵁ ⊤) := (j₀.preimage_image_eq ⊤).ge
  refine ⟨j₀ ''ᵁ ⊤, h, fun a => ⟨(j₀.appIso ⊤).inv ((Scheme.ΓSpecIso (.of S)).inv a), ?_⟩,
    fun _ ⟨y, _, e⟩ => ⟨y, e⟩⟩
  rw [ev, dif_pos h, ← Scheme.Hom.appIso_hom']
  simp

theorem exists_open_evaluation_neighborhood (h : Spec (.of S) ⟶ Y) {Ω : Type} [Field Ω] {z₀ : S →+* Ω}
    (h0 : ⊤ ≤ (map_aeval_eq_zero_of_ker_le z₀ ≫ h) ⁻¹ᵁ V) (s : Γ(Y, V)) : ∃ f g : S, z₀ f ≠ 0 ∧
      ∀ (Ω' : Type) [Field Ω'] (z : S →+* Ω'), z f ≠ 0 →
        ⊤ ≤ (map_aeval_eq_zero_of_ker_le z ≫ h) ⁻¹ᵁ V ∧ ev (map_aeval_eq_zero_of_ker_le z ≫ h) V s = z g / z f := by
  obtain ⟨f, h1, h2⟩ := exists_basic_open_subset_2 (V.2.preimage h.continuous)
    (q := PrimeSpectrum.comap z₀ (IsLocalRing.closedPoint Ω)) (h0 (Set.mem_univ _))
  have h3 : ⊤ ≤ (map_aeval_eq_zero_of_ker_le (algebraMap S (Localization.Away f)) ≫ h) ⁻¹ᵁ V := fun x _ => h2 _ fun e =>
    x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ e (IsLocalization.Away.algebraMap_isUnit f))
  obtain ⟨⟨g, _, k, rfl⟩, e⟩ := IsLocalization.surj (Submonoid.powers f)
    (ev (map_aeval_eq_zero_of_ker_le (algebraMap S (Localization.Away f)) ≫ h) V s)
  refine ⟨f ^ (k + 1), g * f, ?_, fun Ω' _ z hz => ?_⟩
  · rw [map_pow]
    exact pow_ne_zero _ fun e => h1 (Ideal.mem_comap.2 (e ▸ Ideal.zero_mem _))
  · replace hz : z f ≠ 0 := fun e => hz (by simp [e])
    have c := IsLocalization.Away.lift_comp (S := Localization.Away f) f (g := z) hz.isUnit
    obtain ⟨h4, h5⟩ := map_witt_eval_1 h3 (IsLocalization.Away.lift f hz.isUnit)
    rw [← Category.assoc, ← chart_comp, c] at h4 h5
    refine ⟨h4, ?_⟩
    have := congrArg (IsLocalization.Away.lift f hz.isUnit) e
    simp only [map_mul, IsLocalization.Away.lift_eq, map_pow] at this
    rw [h5, map_mul, map_pow, ← this, _root_.mul_assoc, ← pow_succ, mul_div_cancel_right₀ _ (pow_ne_zero _ hz)]

variable {F E : Type} [Field F] [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

theorem differentiable_at_div_zero {a b : E → ℂ} (ha : DifferentiableAt ℂ a 0) (hb : DifferentiableAt ℂ b 0)
    (h : b 0 ≠ 0) : DifferentiableAt ℂ (fun x => a x / b x) 0 := by
  simpa only [div_eq_mul_inv] using ha.fun_mul (hb.fun_inv h)

theorem exists_differentiable_local_chart (h : Spec (.of S) ⟶ Y) {Z : E → S →+* ℂ}
    (int_109 : ∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) (h0 : ⊤ ≤ (map_aeval_eq_zero_of_ker_le (Z 0) ≫ h) ⁻¹ᵁ V)
    (s : Γ(Y, V)) : (∀ᶠ x in 𝓝 0, ⊤ ≤ (map_aeval_eq_zero_of_ker_le (Z x) ≫ h) ⁻¹ᵁ V) ∧
      DifferentiableAt ℂ (fun x => ev (map_aeval_eq_zero_of_ker_le (Z x) ≫ h) V s) 0 := by
  obtain ⟨f, g, h1, h2⟩ := exists_open_evaluation_neighborhood h h0 s
  have := (int_109 f).continuousAt.eventually_ne h1
  exact ⟨this.mono fun x hx => (h2 ℂ _ hx).1, (differentiable_at_div_zero (int_109 g) (int_109 f) h1).congr_of_eventuallyEq
    (this.mono fun x hx => (h2 ℂ _ hx).2)⟩

theorem exists_uniform_section_coefficients {o : S →+* F} {i : F →+* S} {t : Fin n → S} (H : ∀ a, IndependentSum o i t a 0 0)
    (h : Spec (.of S) ⟶ Y) (h0 : ⊤ ≤ (map_aeval_eq_zero_of_ker_le o ≫ h) ⁻¹ᵁ V) (s : Γ(Y, V)) :
    ∃ c : Fin n → F, ∀ (e : F →+* ℂ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
      (Z : E → S →+* ℂ), Z 0 = e.comp o → (∀ x q, Z x (i q) = e q) →
      (∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) →
      fderiv ℂ (fun x => ev (map_aeval_eq_zero_of_ker_le (Z x) ≫ h) V s) 0 =
        ∑ l, e (c l) • fderiv ℂ (fun x => Z x (t l)) 0 := by
  obtain ⟨f, g, h1, h2⟩ := exists_open_evaluation_neighborhood h h0 s
  obtain ⟨c, hc⟩ := H f
  obtain ⟨c', hc'⟩ := H g
  refine ⟨(o f)⁻¹ • (c' - (o g / o f) • c), fun e E _ _ Z z0 map_zeta_ratio_inv_action determinant_product_equations_of_fintype => ?_⟩
  have n0 : Z 0 f ≠ 0 := by rw [z0]; exact (map_ne_zero e).2 h1
  have ne := (determinant_product_equations_of_fintype f).continuousAt.eventually_ne n0
  obtain ⟨D, d1, d2⟩ := exists_relative_derivation_fderiv map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  have d := differentiable_at_div_zero (determinant_product_equations_of_fintype g) (determinant_product_equations_of_fintype f) n0
  have k : fderiv ℂ (fun x => Z x g) 0 = fderiv ℂ (fun x => Z x g / Z x f * Z x f) 0 :=
    EventuallyEq.fderiv_eq (ne.mono fun x hx => (div_mul_cancel₀ _ hx).symm)
  rw [z0] at d1
  rw [fderiv_fun_mul d (determinant_product_equations_of_fintype f), ← d2, ← d2, hc e _ D d1, hc' e _ D d1, ← sub_eq_iff_eq_add',
    ← inv_smul_eq_iff₀ n0] at k
  rw [EventuallyEq.fderiv_eq (ne.mono fun x hx => (h2 ℂ _ hx).2), ← k, z0]
  simp only [← d2, map_zero, zero_add, smul_zero, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    map_mul, map_inv₀, map_sub, map_div₀, mul_smul, sub_smul, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum, RingHom.comp_apply]

end

variable {F : Type} [Field F] {n : ℕ}

structure SplitInvariantFrame (A : Abe_100 F) (n : ℕ) where
  S : Type
  [ring : CommRing S]
  [alg : Algebra F S]
  [algebraic_of_separating_polynomial : Algebra (MvPolynomial (Fin n) F) S]
  [tower_1 : IsScalarTower F (MvPolynomial (Fin n) F) S]
  [exists_unique_adic_variable_lift : Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S]
  θ : scheme_over_field F S ⟶ A.X
  [scalar_eq_zero_of_tangent_relation : IsOpenImmersion (affine_lie_morphism_of_torsion_fixed θ)]
  o : S →ₐ[F] F
  one : 1 = trdeg_of_independent_coordinate_polynomials o ≫ θ
  U : A.X.left.Opens
  le : ⊤ ≤ affine_lie_morphism_of_torsion_fixed θ ⁻¹ᵁ U
  sec : ∀ a, ∃ s, ev (affine_lie_morphism_of_torsion_fixed θ) U s = a
  mem : ∀ x ∈ U, x ∈ Set.range (affine_lie_morphism_of_torsion_fixed θ)

attribute [instance] SplitInvariantFrame.ring SplitInvariantFrame.alg SplitInvariantFrame.algebraic_of_separating_polynomial SplitInvariantFrame.tower_1 SplitInvariantFrame.exists_unique_adic_variable_lift SplitInvariantFrame.scalar_eq_zero_of_tangent_relation

theorem exists_split_invariant_frame (A : Abe_100 F) : ∃ n, Nonempty (SplitInvariantFrame A n) := by
  obtain ⟨R, _, _, θ, _, w, hw⟩ := exists_valuation_factorization (1 : scheme_over_field F F ⟶ A.X)
  let _ : GrpObj (Over.mk A.X.hom) := A.grp
  have := smooth_of_grpObj A.X.hom
  have h0 : affine_lie_morphism_of_torsion_fixed θ ≫ A.X.hom = map_aeval_eq_zero_of_ker_le (algebraMap F R) := Over.w θ
  have h1 : Smooth (map_aeval_eq_zero_of_ker_le (algebraMap F R)) := h0 ▸ inferInstance
  have : Algebra.Smooth F R :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 h1)
  have := RingHom.ker_isPrime w
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := F) (p := RingHom.ker w)
  have : IsOpenImmersion (affine_lie_morphism_of_torsion_fixed (trdeg_of_independent_coordinate_polynomials (IsScalarTower.toAlgHom F R (Localization.Away f)) ≫ θ)) :=
    inferInstanceAs (IsOpenImmersion (map_aeval_eq_zero_of_ker_le (algebraMap R (Localization.Away f)) ≫ affine_lie_morphism_of_torsion_fixed θ))
  obtain ⟨U, h2, h3, h4⟩ :=
    exists_open_cover_with_surjective_evaluation (affine_lie_morphism_of_torsion_fixed (trdeg_of_independent_coordinate_polynomials (IsScalarTower.toAlgHom F R (Localization.Away f)) ≫ θ))
  refine ⟨n, ⟨⟨Localization.Away f, trdeg_of_independent_coordinate_polynomials (IsScalarTower.toAlgHom F R _) ≫ θ,
    IsLocalization.Away.liftAlgHom f (f := w) (Ne.isUnit hf), ?_, U, h2, h3, h4⟩⟩⟩
  rw [hw, ← Category.assoc, ← computable_valuation_bound]
  congr 2
  ext a
  simp

theorem prime_quotient_substitution_relations (A : Abe_100 F) {R : Type} [CommRing R] (θ : Spec (.of R) ⟶ A.X.left)
    [IsOpenImmersion θ] (x : Spec (.of R)) : IsDomain R :=
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : Nonempty (Spec (.of R)) := ⟨x⟩
  (affine_isIntegral_iff _).1 (isIntegral_of_isOpenImmersion θ)

section
variable {S : Type} [CommRing S] [Algebra F S] [Algebra (MvPolynomial (Fin n) F) S]
  [IsScalarTower F (MvPolynomial (Fin n) F) S] [Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S]

theorem trdeg_localization_away_1 [IsDomain S] {f : S} (h : f ≠ 0) :
    Algebra.trdeg F (Localization.Away f) = n := by
  have : FaithfulSMul (MvPolynomial (Fin n) F) S := inferInstance
  have alg : Algebra.IsAlgebraic (MvPolynomial (Fin n) F) S := ⟨fun a => by
    obtain ⟨P⟩ : Nonempty (StandardEtalePresentation (MvPolynomial (Fin n) F) S) := inferInstance
    have hi : ∀ q : Polynomial (MvPolynomial (Fin n) F),
        IsAlgebraic (MvPolynomial (Fin n) F) (Polynomial.aeval P.x q) := fun q =>
      IsIntegral.isAlgebraic (adjoin_le_integralClosure ⟨P.f, P.monic_f, P.hasMap.1⟩
        (Polynomial.aeval_mem_adjoin_singleton _ _))
    obtain ⟨p, k, hp⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x a
    rw [← map_pow, mul_comm] at hp
    exact .of_mul (mem_nonZeroDivisors_of_ne_zero (by
      rw [map_pow]; exact (P.hasMap.2.pow k).ne_zero)) (hi _) (hp ▸ hi p)⟩
  have pair_eq_code_of_equality : Submonoid.powers f ≤ nonZeroDivisors _ := powers_le_nonZeroDivisors_of_noZeroDivisors h
  have := IsLocalization.isDomain_localization pair_eq_code_of_equality
  have : FaithfulSMul S (Localization.Away f) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (IsLocalization.injective _ pair_eq_code_of_equality)
  have := IsLocalization.isAlgebraic (Localization.Away f) (Submonoid.powers f)
  rw [← trdeg_add_eq F S, trdeg_eq_zero (R := S), add_zero,
    ← trdeg_add_eq F (MvPolynomial (Fin n) F), trdeg_eq_zero (R := MvPolynomial _ _), add_zero,
    MvPolynomial.trdeg_of_isDomain]
  simp

theorem krull_dimension_lower_bound (o : S →ₐ[F] F) : (n : WithBot ℕ∞) ≤ ringKrullDim S := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin n) F) S
  have := RingHom.ker_isPrime o
  have : ((RingHom.ker o).under (MvPolynomial (Fin n) F)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (o.comp (IsScalarTower.toAlgHom F _ _)).toRingHom
      fun r => ⟨_, (o.comp (IsScalarTower.toAlgHom F _ _)).commutes r⟩
  refine le_trans ?_ (Ideal.height_le_ringKrullDim_of_ne_top (RingHom.ker_ne_top o))
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    ((RingHom.ker o).under (MvPolynomial (Fin n) F)), height_maximal_mv_polynomial_1]
  exact_mod_cast le_self_add

end

theorem SplitInvariantFrame.indicator_transform_mono {A : Abe_100 F} (C : SplitInvariantFrame A n) {R : Type} [CommRing R]
    (θ : Spec (.of R) ⟶ A.X.left) [IsOpenImmersion θ] (y : Spec (.of R)) :
    ringKrullDim R ≤ n := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have x : Spec (.of C.S) := map_aeval_eq_zero_of_ker_le C.o.toRingHom (IsLocalRing.closedPoint F)
  have := prime_quotient_substitution_relations A (affine_lie_morphism_of_torsion_fixed C.θ) x
  obtain ⟨a, ha⟩ := exists_bounded_germ_functional (θ ≫ A.X.hom)
  let _ := a.toAlgebra
  have := prime_quotient_substitution_relations A θ y
  have h1 : LocallyOfFiniteType (map_aeval_eq_zero_of_ker_le a) := ha ▸ inferInstance
  have : Algebra.FiniteType F R := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h1
  obtain ⟨_, ⟨q, rfl⟩, h3⟩ := nonempty_preirreducible_inter
    (affine_lie_morphism_of_torsion_fixed C.θ).isOpenEmbedding.isOpen_range θ.isOpenEmbedding.isOpen_range ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
  obtain ⟨f, h4, h5⟩ := exists_basic_open_subset_2 (S := C.S)
    (θ.isOpenEmbedding.isOpen_range.preimage (affine_lie_morphism_of_torsion_fixed C.θ).continuous) h3
  have pair_eq_code_of_equality : f ≠ 0 := fun e => h4 (e ▸ zero_mem _)
  have := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors pair_eq_code_of_equality)
  obtain ⟨w, hw⟩ := differential_cover_transform θ (map_aeval_eq_zero_of_ker_le (algebraMap C.S (Localization.Away f)) ≫ affine_lie_morphism_of_torsion_fixed C.θ) (by
    rintro _ ⟨x, rfl⟩
    exact h5 _ fun e => x.2.ne_top
      (Ideal.eq_top_of_isUnit_mem _ e (IsLocalization.Away.algebraMap_isUnit f)))
  obtain ⟨u, -, hu⟩ := exists_residue_field_algebra (X := A.X) (Over.homMk θ ha : scheme_over_field F R ⟶ A.X)
    (P := trdeg_of_independent_coordinate_polynomials (IsScalarTower.toAlgHom F C.S (Localization.Away f)) ≫ C.θ) hw
  have im : IsOpenImmersion (map_aeval_eq_zero_of_ker_le w ≫ θ) := hw ▸ inferInstance
  have : IsOpenImmersion (map_aeval_eq_zero_of_ker_le w) := IsOpenImmersion.of_comp _ θ
  have inj : Function.Injective w := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff, ← Ideal.zero_eq_bot, ← nilradical_eq_zero R,
      ← PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
    exact (map_aeval_eq_zero_of_ker_le w).isOpenEmbedding.isOpen_range.dense ⟨_, ⟨⊥, Ideal.isPrime_bot⟩, rfl⟩
  exact independent_germ_family_bound (K := F) ((trdeg_le_of_injective u (funext hu ▸ inj)).trans_eq (trdeg_localization_away_1 pair_eq_code_of_equality))

theorem SplitInvariantFrame.trdeg_quotient_of_ker_aeval {A : Abe_100 F} (C : SplitInvariantFrame A n) : dim A = n := by
  have e : topologicalKrullDim A.X.left = n := by
    refine le_antisymm ?_ ((krull_dimension_lower_bound C.o).trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim C.S).symm.trans_le
        (affine_lie_morphism_of_torsion_fixed C.θ).isOpenEmbedding.isInducing.topologicalKrullDim_le))
    rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
    refine iSup_le fun Z => ?_
    obtain ⟨x, hx⟩ := Z.2.nonempty
    obtain ⟨R, θ, _, ⟨y, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (U := ⊤) (x := x) trivial
    obtain ⟨Z', int_109⟩ := (TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding θ
      θ.isOpenEmbedding).surjective ⟨Z, y, hx⟩
    rw [← show TopologicalSpace.IrreducibleCloseds.map θ θ.continuous Z' = Z from
      congrArg Subtype.val int_109, θ.isOpenEmbedding.coheight_map]
    exact (Order.coheight_le_krullDim Z').trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans_le (C.indicator_transform_mono θ y))
  rw [dim, e]
  rfl

theorem nonempty_split_invariant_frame (A : Abe_100 F) : Nonempty (SplitInvariantFrame A (dim A)) := by
  obtain ⟨n, ⟨C⟩⟩ := exists_split_invariant_frame A
  exact C.trdeg_quotient_of_ker_aeval ▸ ⟨C⟩

end PairedCoreHypotheses.AnalyticGeometry
