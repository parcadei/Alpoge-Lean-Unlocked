import P.AlgebraMapRestrict_M47555
import P.ExistsTorsionScalarTranslate_M79049
import P.AnalyticQuotientCoordinates_M81985
import P.QuadraticFormValueTransposeMulMul_M59502

section
open ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

open Filter Topology Matrix CategoryTheory AlgebraicGeometry

theorem ring_hom_comp_compatibility {K : padic_galois_group} {A : ProperIntegralVariety K} {R R' R'' : Type} [CommRing R]
    [CommRing R'] [CommRing R'']
    {i : K →+* R} {i' : K →+* R'} {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''}
    (w : ψ'.comp ψ = χ) (h : ψ.comp i = i') (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'')
      (P : variety_base_change A i) :
    variety_base_change.map_abelian_variety_points A ψ' h' (variety_base_change.map_abelian_variety_points A ψ h P) = variety_base_change.map_abelian_variety_points A χ h'' P := by
  subst w
  apply variety_base_change.ext
  show CategoryTheory.CategoryStruct.comp (spec_map_2 ψ')
    (CategoryTheory.CategoryStruct.comp (spec_map_2 ψ) P.point_morphism) = _
  rw [← CategoryTheory.Category.assoc, spec_map_comp_1]
  rfl

variable {K : padic_galois_group} {A : ProperIntegralVariety K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits ExplicitBounds_1.AbelianVariety_1.Complex TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem exists_equivariant_algebraic_lift {F : padic_galois_group} {B : ProperIntegralVariety F}
    {φ : weierstrass_representation_space A →+ weierstrass_representation_space B} (h : variety_map_condition φ) (a : LocalExpansionCoordinates A)
    (b : LocalExpansionCoordinates B) :
    ∃ J : Matrix (Fin (variety_complexity B)) (Fin (variety_complexity A)) rational_alg_closure,
      ∀ (e : rational_alg_closure →+* ℂ) σ σ' (p : e.comp (algebraMap K rational_alg_closure) = σ)
      (p' : e.comp (algebraMap F rational_alg_closure) = σ') (u : _ →+ variety_base_change A σ)
        (v : _ →+ variety_base_change B σ'), AbelianExponentialMap a.t u → AbelianExponentialMap b.t v →
        ∀ z, variety_base_change_add_hom h e p p' (u z) = v (J.map e *ᵥ z) := by
  obtain ⟨C⟩ := exists_etale_chart_of_complexity A
  have : Algebra.IsAlgebraic ℚ rational_alg_closure := AlgebraicClosure.isAlgebraic ℚ
  let e₀ : rational_alg_closure →+* ℂ := (IsAlgClosed.lift : rational_alg_closure →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨u₀, h_mem_1062⟩ := a.exp (e₀.comp (algebraMap K rational_alg_closure))
  obtain ⟨v₀, hv₀⟩ := b.exp (e₀.comp (algebraMap F rational_alg_closure))
  obtain ⟨c, hc⟩ := C.det_fderiv_quotient (C.zero_point_preimage_top_iff.1 (u₀.map_zero ▸ h_mem_1062.mem)) a.t
  let j : Spec (.of (C.S ⊗[K] rational_alg_closure)) ⟶ underlying_scheme A := pullback.lift
    (Affine.spec_map_1 (includeLeft (R := K) (S := K) (B := rational_alg_closure)).toRingHom ≫
      Complex.underlying_spec_morphism C.θ)
    (Affine.spec_map_1 (includeRight (R := K) (A := C.S)).toRingHom) (by
      rw [Category.assoc, show Complex.underlying_spec_morphism C.θ ≫ A.X.hom = Affine.spec_map_1
        (algebraMap K C.S) from Over.w C.θ,
        ← Affine.spec_map_comp_3, ← Affine.spec_map_comp_3]
      exact congrArg Affine.spec_map_1 (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap))
  have key : ∀ {Ω : Type} [CommRing Ω] (e : rational_alg_closure →+* Ω)
    (P : variety_base_change A (e.comp (algebraMap K rational_alg_closure)))
      (w : C.S ⊗[K] rational_alg_closure →+* Ω) (z : C.S →+* Ω), (∀ r, w (r ⊗ₜ 1) = z r) →
        (∀ q, w (1 ⊗ₜ q) = e q) →
      P.point_morphism = Affine.spec_map_1 z ≫ Complex.underlying_spec_morphism C.θ →
        (variety_base_change_add_hom h e rfl rfl P).point_morphism = Affine.spec_map_1 w ≫ j ≫ induced_scheme_morphism h := by
    intro Ω _ e P w z h1 h2 h3
    rw [← Category.assoc]
    refine congrArg (· ≫ induced_scheme_morphism h) (pullback.hom_ext ?_ ?_)
    · rw [lift_of_relations_fst, Category.assoc, pullback.lift_fst, ← Category.assoc,
        ← Affine.spec_map_comp_3, h3]
      exact congrArg (Affine.spec_map_1 · ≫ _) (RingHom.ext h1).symm
    · rw [lift_of_relations_snd, Category.assoc, pullback.lift_snd, ← Affine.spec_map_comp_3]
      exact congrArg Affine.spec_map_1 (RingHom.ext h2).symm
  have h0 : ⊤ ≤ (Affine.spec_map_1 (productMap ((Algebra.ofId K rational_alg_closure).comp C.o)
    (AlgHom.id K rational_alg_closure)).toRingHom ≫
      j ≫ induced_scheme_morphism h) ⁻¹ᵁ b.U := by
    rw [← key (RingHom.id rational_alg_closure) 0 _ ((Algebra.ofId K rational_alg_closure).comp C.o).toRingHom (by
      simp) (by simp)
      (congrArg Complex.underlying_spec_morphism C.gauge_eq_exp_sq_dist), map_zero]
    have := hv₀.mem
    rw [map_zero, ← (variety_base_change.map_abelian_variety_points B e₀ rfl).map_zero] at this
    intro x _
    rw [Subsingleton.elim x (Affine.spec_map_1 e₀ (IsLocalRing.closedPoint ℂ))]
    exact this (Set.mem_univ _)
  choose c' hc' using fun i =>
    exists_uniform_section_coefficients_1 (product_map_valuation_condition C.o fun a =>
      section_specialization_algebra_map (n := variety_complexity A) C.o.toRingHom a 0) _ h0
        (b.t i)
  refine ⟨of c' * c⁻¹.map (algebraMap K rational_alg_closure), ?_⟩
  rintro e _ _ rfl rfl u v hu wed_100 z
  obtain ⟨L, M, l1, exists_square_decomposition_of_quartic, exi_119⟩ := hc _ _ u (pointed_section_of_abelian_exponential hu)
  obtain rfl := hu.deriv.unique exists_square_decomposition_of_quartic
  obtain ⟨-, c2⟩ := is_unit_det_and_inverse_mul_vec exi_119
  obtain ⟨Z, z0, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := C.exists_common_number_field (pointed_section_of_abelian_exponential hu)
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2⟩ : ∃ Y : _ → C.S ⊗[K] rational_alg_closure →+* ℂ, (∀ x r, Y x (r ⊗ₜ 1) = Z x r) ∧
      ∀ x q, Y x (1 ⊗ₜ q) = e q :=
    letI := (e.comp (algebraMap K rational_alg_closure)).toAlgebra
    ⟨fun x => (productMap ⟨Z x, map_zeta_ratio_inv_action x⟩ ⟨e, fun _ => rfl⟩).toRingHom, by simp, by simp⟩
  have h_le_4472 : ∀ x r q, Y x (r ⊗ₜ q) = Z x r * e q := fun x r q => by
    rw [← mixed_anticommutator_eq_scaled_delta, ← y2 x, ← map_mul]
    simp
  have distinguished_value_2 : ∀ a, DifferentiableAt ℂ (fun x => Y x a) 0 := fun a => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simpa only [h_le_4472] using (determinant_product_equations_of_fintype a).mul_const _
    | add a b h k => simpa only [map_add] using h.fun_add k
  have frame_residual : Y 0 = e.comp (productMap ((Algebra.ofId K rational_alg_closure).comp C.o)
    (AlgHom.id K rational_alg_closure)).toRingHom :=
    RingHom.ext fun a => by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [h_le_4472, z0]
      | add a b h k => simp only [map_add, h, k]
  have h_loc_9460 : ∀ᶠ x in 𝓝 0, (((variety_base_change_add_hom h e rfl rfl).comp u) x).point_morphism = Affine.spec_map_1
    (Y x) ≫ j ≫ induced_scheme_morphism h :=
    unit_equation_ratio_height_le.mono fun x hx => key e _ _ _ (mixed_anticommutator_eq_scaled_delta x) (y2 x) hx
  have hw : PointedSectionMap ((variety_base_change_add_hom h e rfl rfl).comp u) := ⟨map_zero _, fun W s hs => by
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := differentiable_section_value_near_zero _ distinguished_value_2 (h_loc_9460.self_of_nhds ▸ hs) s
    exact ⟨(shifted_commutator_sandwich_eq_zero.and h_loc_9460).mono fun x hx => hx.2 ▸ hx.1,
      mul_106.congr_of_eventuallyEq (h_loc_9460.mono fun x hx => congrArg (sectionValue_1 · W s) hx)⟩⟩
  have d := hasFDerivAt_pi.2 fun i => (hw.integral_of_derivation_valuation_bounds _ (b.t i) (by
    rw [map_zero, ← v.map_zero]; exact wed_100.mem)).2.hasFDerivAt
  refine ((exponential_kernel_span wed_100).2.2 _ _ _ hw d z).trans (congrArg v (funext fun i =>
    ?_))
  have k : ∀ l, fderiv ℂ (fun x => Z x (C.exists_torsion_scalar_translate l)) 0 z = L z l := fun l => by
    rw [((hasFDerivAt_pi'.1 l1 l).congr_of_eventuallyEq
      (unit_equation_ratio_height_le.mono fun x hx => by simp only [hx, C.section_value_chart_coordinate_spec_map])).fderiv]
    rfl
  rw [ContinuousLinearMap.pi_apply, EventuallyEq.fderiv_eq
    (h_loc_9460.mono fun x hx => congrArg (sectionValue_1 · b.U (b.t i)) hx), hc' i e _ Y frame_residual y2 distinguished_value_2,
      Matrix.map_mul,
    ← mulVec_mulVec, Matrix.map_map, ← RingHom.coe_comp, ← c2]
  simp [mulVec, dotProduct, mixed_anticommutator_eq_scaled_delta, ← k, EtaleCoordinateChart.exists_torsion_scalar_translate]

theorem projective_cover_linear_compatibility {I I' H H' : Type} [Fintype I] [Fintype I'] [AddCommGroup H]
    [AddCommGroup H']
    {u : (I → ℂ) →+ H} {u' : (I' → ℂ) →+ H'} (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤)
      (d : ProjectiveCoordinateCover.additive_period_condition u')
    {L : (I → ℂ) →ₗ[ℂ] I' → ℂ} (h : ∀ x, IsOfFinAddOrder (u x) → u' (L x) = 0) : L = 0 := by
  have k : ∀ l ∈ u.ker, L l = 0 := fun l m => by
    by_contra c
    have t : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹ • L l) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const (L l),
        .of_forall fun n => smul_ne_zero (inv_ne_zero (Nat.cast_add_one_ne_zero n)) c⟩
    obtain ⟨n, hn⟩ := (t.eventually d).exists
    rw [← map_smul] at hn
    refine hn (h _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n + 1, n.succ_pos, ?_⟩))
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_succ,
      smul_inv_smul₀ (Nat.cast_add_one_ne_zero n)]
    exact m
  have : Submodule.span ℝ (u.ker : Set (I → ℂ)) ≤ (LinearMap.ker L).restrictScalars ℝ :=
    Submodule.span_le.2 k
  exact LinearMap.ext fun x => this (s.ge Submodule.mem_top)

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

section
open ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.AnalyticDifferentials_1
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

open Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : padic_galois_group} {A : ProperIntegralVariety K} {σ : K →+* ℂ} {V : A.X.left.Opens}

theorem exists_local_section_quotient {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I →
    ℂ) →+ variety_base_change A σ} (k : AbelianExponentialMap t u)
    (s : Γ(A.X.left, V)) (a : I → ℂ) : ∃ r > 0, ∀ b ∈ Metric.ball a r, ⊤ ≤ (u b).point_morphism ⁻¹ᵁ V →
      ∃ p q : (I → ℂ) → ℂ, ∀ z ∈ Metric.ball a r, AnalyticAt ℂ p z ∧ AnalyticAt ℂ q z ∧
        (∃ᶠ w in 𝓝 z, q w ≠ 0) ∧ (q z ≠ 0 → ⊤ ≤ (u z).point_morphism ⁻¹ᵁ V ∧
          p z = q z * sectionValue_1 (u z).point_morphism V s) := by
  obtain ⟨R, θ, _, y, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := (u a).point_morphism (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨U, h₁, h₂, h₃⟩ := exists_open_section_surjective (S := R) θ
  obtain ⟨r, tendsto_inv_pow_at_top_zero, hr⟩ := Metric.isOpen_iff.1 (k.integral_of_derivation_valuation_bounds U 0).1 a fun x _ => by
    obtain ⟨y, e⟩ := y
    have := h₁ (Set.mem_univ y)
    rw [show x = IsLocalRing.closedPoint ℂ from Subsingleton.elim (α := PrimeSpectrum ℂ) _ _]
    exact show _ ∈ U from e ▸ this
  have : Nonempty (R →+* ℂ) :=
    ⟨(Affine.exists_spec_map_factorization (R := R) θ (u a).point_morphism (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr (Metric.mem_ball_self tendsto_inv_pow_at_top_zero) (Set.mem_univ x)))).choose⟩
  choose! Z int_109 using fun z (m : z ∈ Metric.ball a r) =>
    Affine.exists_spec_map_factorization (R := R) θ (u z).point_morphism (by
    rintro _ ⟨x, rfl⟩
    exact h₃ _ (hr m (Set.mem_univ x)))
  have ana_103 : ∀ x, AnalyticOnNhd ℂ (Z · x) (Metric.ball a r) := fun x => by
    obtain ⟨s', rfl⟩ := h₂ x
    exact ((analytic_on_nhd_of_differentiable_on (k.integral_of_derivation_valuation_bounds U s').1 (k.integral_of_derivation_valuation_bounds U s').2).mono hr).congr
      Metric.isOpen_ball fun z m => by
        rw [int_109 z m]
        exact (section_value_base_change_1 h₁ _).2 s'
  refine ⟨r, tendsto_inv_pow_at_top_zero, fun b m v => ?_⟩
  obtain ⟨f, g, pair_eq_code_of_equality, e⟩ := exists_principal_open_neighborhood (S := R) θ (z₀ := Z b) (int_109 b m ▸ v) s
  refine ⟨(Z · g), (Z · f), fun z n => ⟨ana_103 g z n, ana_103 f z n, fun q => pair_eq_code_of_equality
    ((ana_103 f).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball a r).isPreconnected n
      (q.mono fun w => not_not.1) m), fun q => ?_⟩⟩
  rw [int_109 z n, (e ℂ _ q).2]
  exact ⟨(e ℂ _ q).1, (mul_div_cancel₀ _ q).symm⟩

theorem analytic_section_value {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I →
    ℂ) →+ variety_base_change A σ} (k : AbelianExponentialMap t u)
    (s : Γ(A.X.left, V)) :
      ArithmeticLinearAlgebra.AnalyticPolynomial.analytic_function_condition fun z => sectionValue_1 (u z).point_morphism V s := by
  choose r tendsto_inv_pow_at_top_zero h using exists_local_section_quotient k s
  have n : ∀ a ∈ closure {z | ⊤ ≤ (u z).point_morphism ⁻¹ᵁ V}, ∃ b ∈ Metric.ball a (r a),
    ⊤ ≤ (u b).point_morphism ⁻¹ᵁ V :=
    fun a m => mem_closure_iff_nhds.1 m _ (Metric.ball_mem_nhds a (tendsto_inv_pow_at_top_zero a))
  have c : closure {z | ⊤ ≤ (u z).point_morphism ⁻¹ᵁ V} = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_closure,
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

theorem exists_compact_translates_of_span_top {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {Λ : AddSubgroup E} (s : Submodule.span ℝ (Λ : Set E) = ⊤) :
    ∃ C, IsCompact C ∧ ∀ z, ∃ l ∈ Λ, z + l ∈ C := by
  let b := Module.Basis.ofSpan s.ge
  have : Finite _ := Module.Finite.finite_basis b
  refine ⟨_, (ZSpan.fundamentalDomain_isBounded b).isCompact_closure, fun z => ?_⟩
  obtain ⟨l, e, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b z
  exact ⟨l, (Submodule.span_le (p := Λ.toIntSubmodule)).2 (Module.Basis.ofSpan_subset s.ge) l.2,
    subset_closure (add_comm l.1 z ▸ e)⟩

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

section
open ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.AnalyticDifferentials_1 ExplicitBounds_1.ArithmeticLinearAlgebra
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

open Filter Topology Matrix CategoryTheory AlgebraicGeometry

variable {K : padic_galois_group} {A : ProperIntegralVariety K} {σ : K →+* ℂ} {V : A.X.left.Opens} {I ν ι H H' : Type}
    [Fintype I]
  [Fintype ν] [Fintype ι] [AddCommGroup H] [AddCommGroup H'] {t : I → Γ(A.X.left, V)}
  {u : (I → ℂ) →+ variety_base_change A σ} {π : (ν → ℂ) →+ H} {π' : (ν → ℂ) →+ H'} {f f' : (ν → ℂ) → ι → ℂ}
  {κ : variety_base_change A σ →+ H} {M : Matrix ν I ℂ}

omit [Fintype ι] in
theorem div_eq_of_projective_equiv {x y : ι → ℂ} (h : ProjectiveCoordinateCover.complex_vector_relation x y) (i j : ι) :
    x i / x j = y i / y j := by
  obtain ⟨c, c0, rfl⟩ := h
  exact mul_div_mul_left _ _ c0

omit [Fintype ι] in
theorem projective_coord_ne_zero_iff {x y : ι → ℂ} (h : ProjectiveCoordinateCover.complex_vector_relation x y) (j : ι) :
    x j ≠ 0 ↔ y j ≠ 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  simp [c0]

theorem exists_polynomial_relation_for_section (k : AbelianExponentialMap t u) (s : Submodule.span ℝ
    (u.ker : Set (I → ℂ)) = ⊤) (e : ProjectiveCoordinateCover.AnalyticQuotientCoordinates π f)
    (l : ∀ x, κ (u x) = π (M *ᵥ x)) : ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧
      ∀ Q : variety_base_change A σ, ⊤ ≤ Q.point_morphism ⁻¹ᵁ V → ∀ w i j, π w = κ Q → f w j ≠ 0 →
        MvPolynomial.eval (fun o => o.elim (f w i / f w j) fun r =>
          sectionValue_1 Q.point_morphism V (t r)) P = 0 := by
  classical
  have mollify_support_and_fderiv : Differentiable ℂ fun z : I → ℂ => M *ᵥ z :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).differentiable
  have transfer_definable_iff_from_distinguished_model : ∀ i, Differentiable ℂ fun z : I → ℂ => f (M *ᵥ z) i := fun i =>
    differentiable_pi.1 (e.diff.comp mollify_support_and_fderiv) i
  have ana_103 : ∀ i a, AnalyticAt ℂ (fun z : I → ℂ => f (M *ᵥ z) i) a := fun i a =>
    analytic_on_nhd_of_differentiable_on isOpen_univ (transfer_definable_iff_from_distinguished_model i).differentiableOn a trivial
  obtain ⟨C, hC, eve_101⟩ := exists_compact_translates_of_span_top s
  have key : ∀ p : ι × ι, ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧ ∀ z,
      ContinuousAt (fun (z : I → ℂ) (o : Option I) =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r =>
          sectionValue_1 (u z).point_morphism V (t r)) z →
      MvPolynomial.eval (fun o : Option I =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r =>
          sectionValue_1 (u z).point_morphism V (t r)) P = 0 := fun p => by
    refine ArithmeticLinearAlgebra.AnalyticPolynomial.exists_polynomial_relation_of_periodic_1 (by simp) (fun o => ?_) hC fun z => ?_
    · cases o with
      | none => exact ArithmeticLinearAlgebra.AnalyticPolynomial.meromorphic_of_analytic_quotient (ana_103 p.1) (ana_103 p.2)
      | some r => exact analytic_section_value k (t r)
    · obtain ⟨y, hy, m⟩ := eve_101 z
      refine ⟨y, m, fun w => ?_⟩
      have a : u (w + y) = u w := by rw [map_add, (u.mem_ker).1 hy, add_zero]
      have b := (e.inj (M *ᵥ (w + y)) (M *ᵥ w)).2 (by rw [← l, ← l, a])
      simp only [a, div_eq_of_projective_equiv b]
  choose P P0 hP using key
  refine ⟨∏ p, P p, Finset.prod_ne_zero_iff.2 fun p _ => P0 p, fun Q hQ w i j hw n => ?_⟩
  obtain ⟨z, rfl⟩ := k.surj Q
  have b := (e.inj w (M *ᵥ z)).2 (hw.trans (l z))
  rw [map_prod, div_eq_of_projective_equiv b]
  refine Finset.prod_eq_zero (Finset.mem_univ (i, j)) (hP (i, j) z (continuousAt_pi.2 fun o => ?_))
  cases o with
  | none =>
    exact (ana_103 i z).continuousAt.div (ana_103 j z).continuousAt ((projective_coord_ne_zero_iff b j).1 n)
  | some r =>
    exact ((k.integral_of_derivation_valuation_bounds V (t r)).2.differentiableAt ((k.integral_of_derivation_valuation_bounds V (t r)).1.mem_nhds hQ)).continuousAt

theorem exponential_map_automorphism_compatibility (k : AbelianExponentialMap t u) (s : Submodule.span ℝ
    (u.ker : Set (I → ℂ)) = ⊤) (e : ProjectiveCoordinateCover.AnalyticQuotientCoordinates π f)
    (e' : ProjectiveCoordinateCover.AnalyticQuotientCoordinates π' f') (l : ∀ x, κ (u x) = π (M *ᵥ x)) {τ : RingAut ℂ}
      (c : (τ : ℂ →+* ℂ).comp σ = σ)
    {m : H →+ H'} (h : ∀ z z', m (π z) = π' z' → ProjectiveCoordinateCover.complex_vector_relation (τ ∘ f z) (f' z')) :
    ∃ M' : Matrix ν I ℂ, ∀ Q x, variety_base_change.map_abelian_variety_points A _ c Q = u x → m (κ Q) = π' (M' *ᵥ x) := by
  obtain ⟨P, P0, hP⟩ := exists_polynomial_relation_for_section k s e l
  have c' : (τ.symm : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun y => by
    have := DFunLike.congr_fun c y
    simp only [RingHom.comp_apply, RingHom.coe_coe] at this ⊢
    exact τ.symm_apply_eq.2 this.symm
  obtain ⟨M', hM⟩ :=
    ArithmeticLinearAlgebra.AnalyticPolynomial.polynomial_vanishing_on_fibers e'
    (m.comp (κ.comp ((variety_base_change.map_abelian_variety_points A _ c').comp u)))
    (τ := fun z r => sectionValue_1 (u z).point_morphism V (t r)) (analyticAt_pi_iff.2 fun j =>
      analytic_on_nhd_of_differentiable_on (k.integral_of_derivation_valuation_bounds V (t j)).1 (k.integral_of_derivation_valuation_bounds V (t j)).2 0 k.mem) k.deriv
    (P := MvPolynomial.map (τ : ℂ →+* ℂ) P)
    (fun n => P0 (MvPolynomial.map_injective (τ : ℂ →+* ℂ) τ.injective (n.trans (map_zero _).symm)))
    (mem_of_superset ((k.integral_of_derivation_valuation_bounds V 0).1.mem_nhds k.mem) fun x hx w i j hw n => by
      obtain ⟨a, b⟩ := section_value_base_change_1 hx (τ.symm : ℂ →+* ℂ)
      obtain ⟨z, hz⟩ := e.exists_theta_mem_mul_with_smul_identity (κ (variety_base_change.map_abelian_variety_points A _ c' (u x)))
      have p := h z w (by rw [hz, hw]; rfl)
      have n' : f z j ≠ 0 := fun q => (projective_coord_ne_zero_iff p j).2 n (by simp [q])
      have := congrArg (τ : ℂ →+* ℂ) (hP (variety_base_change.map_abelian_variety_points A _ c' (u x)) a z i j hz n')
      rw [MvPolynomial.map_eval, map_zero] at this
      refine Eq.trans ?_ this
      congr 2
      funext o
      cases o with
      | none => simpa using (div_eq_of_projective_equiv p i j).symm
      | some r => exact ((congrArg τ (b (t r))).trans (τ.apply_symm_apply _)).symm)
  refine ⟨M', fun Q x hx => ?_⟩
  rw [← hM x]
  have : variety_base_change.map_abelian_variety_points A _ c' (u x) = Q := by
    rw [← hx, ring_hom_comp_compatibility (χ := RingHom.id ℂ) (by ext; simp) c c' rfl]
    apply variety_base_change.ext
    show Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) ≫ Q.point_morphism = _
    simp
  rw [← this]
  rfl

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end
