module
public import P.IsEtalePolynomialPresentation_M20256

public section

namespace Corollaries_1

open Polynomial WeierstrassCurve

open scoped Classical

variable {p : ℕ} [Fact p.Prime]

private noncomputable def ring_hom_to_zmod_alg_hom {A B : Type*} [Ring A] [Ring B] [Algebra (ZMod p) A]
    [Algebra (ZMod p) B] (f : A →+* B) : A →ₐ[ZMod p] B where
  __ := f
  commutes' c := RingHom.congr_fun
    (RingHom.ext_zmod (f.comp (algebraMap (ZMod p) A)) (algebraMap (ZMod p) B)) c

private noncomputable def prime_field_frobenius (F : Type*) [Field F] [Algebra (ZMod p) F] :
    F →ₐ[ZMod p] F :=
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  ring_hom_to_zmod_alg_hom (frobenius F p)

private lemma frobenius_apply_1 (F : Type*) [Field F] [Algebra (ZMod p) F] (z : F) :
    prime_field_frobenius (p := p) F z = z ^ p := rfl

private lemma map_comp_frobenius {F K : Type*} [Field F] [Field K] [Algebra (ZMod p) F]
    [Algebra (ZMod p) K] (g : F →ₐ[ZMod p] K) (φ : K →ₐ[ZMod p] K) (hφ : ∀ z, φ z = z ^ p) :
    g.comp (prime_field_frobenius F) = φ.comp g :=
  AlgHom.ext fun z => by simp [frobenius_apply_1, hφ]

private lemma map_endomorphism_combination {K L : Type} [Field K] [Field L] [Algebra (ZMod p) K]
    [Algebra (ZMod p) L] (W : WeierstrassCurve (ZMod p)) (φ : K →ₐ[ZMod p] K)
    (ψ : L →ₐ[ZMod p] L) (g : K →ₐ[ZMod p] L) (hg : g.comp φ = ψ.comp g) (i j l : ℤ)
    (P : (W.baseChange K).toAffine.Point) :
    Affine.Point.map (W' := W) g (endomorphism_combination W φ i j l P) =
      endomorphism_combination W ψ i j l (Affine.Point.map (W' := W) g P) := by
  have h : ∀ Q, Affine.Point.map (W' := W) g (Affine.Point.map (W' := W) φ Q) =
      Affine.Point.map (W' := W) ψ (Affine.Point.map (W' := W) g Q) := fun Q => by
    rw [Affine.Point.map_map, Affine.Point.map_map, hg]
  simp only [endomorphism_combination, map_add, map_zsmul, h]

private lemma endomorphism_combination_neg_1 {K : Type} [Field K] [Algebra (ZMod p) K]
    (W : WeierstrassCurve (ZMod p)) (φ : K →ₐ[ZMod p] K) (i j l : ℤ)
    (P : (W.baseChange K).toAffine.Point) :
    endomorphism_combination W φ i j l (-P) = -endomorphism_combination W φ i j l P := by
  simp only [endomorphism_combination, map_neg, smul_neg, neg_add]

private lemma map_point_ne_zero {K L : Type} [Field K] [Field L] [Algebra (ZMod p) K]
    [Algebra (ZMod p) L] (W : WeierstrassCurve (ZMod p)) (g : K →ₐ[ZMod p] L)
    (Q : (W.baseChange K).toAffine.Point) (n : Fin 2) :
    (Affine.Point.map (W' := W) g Q).xRep n = g (Q.xRep n) := by
  rcases Q with _ | ⟨x, y, h⟩
  · show (Affine.Point.map (W' := W) g 0).xRep n = g ((0 : (W.baseChange K).toAffine.Point).xRep n)
    rw [map_zero, Affine.Point.xRep_zero, Affine.Point.xRep_zero]
    fin_cases n <;> simp
  · fin_cases n <;> simp [Affine.Point.xRep, Affine.Point.map_some]

private noncomputable def function_field_x (W : WeierstrassCurve (ZMod p)) : W.toAffine.FunctionField :=
  algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ X)

private noncomputable def function_field_y (W : WeierstrassCurve (ZMod p)) : W.toAffine.FunctionField :=
  algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.root _)

private lemma generic_point_equation (W : WeierstrassCurve (ZMod p)) :
    (W.baseChange W.toAffine.FunctionField).toAffine.Equation (function_field_x W) (function_field_y W) := by
  have h0 : AdjoinRoot.mk W.toAffine.polynomial (X ^ 2 + C (C W.a₁ * X + C W.a₃) * X -
      C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) = 0 := AdjoinRoot.mk_self
  have h := congrArg (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField) h0
  rw [Affine.equation_iff']
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  simp only [function_field_x, function_field_y, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, IsScalarTower.algebraMap_apply (ZMod p) W.toAffine.CoordinateRing
      W.toAffine.FunctionField, AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
    Polynomial.algebraMap_eq]
  linear_combination h

private noncomputable def augmented_substitution (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0) :
    (W.baseChange W.toAffine.FunctionField).toAffine.Point :=
  .some (function_field_x W) (function_field_y W) ((Affine.equation_iff_nonsingular_of_Δ_ne_zero (by
    simpa [WeierstrassCurve.baseChange] using hΔ)).mp (generic_point_equation W))

private noncomputable def coordinate_ring_eval (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y) :
    W.toAffine.CoordinateRing →ₐ[ZMod p] K :=
  AdjoinRoot.liftAlgHom W.toAffine.polynomial (aeval x) y (by
    rw [Affine.equation_iff'] at h
    simp only [Affine.polynomial, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at h
    simp only [AlgHom.coe_toRingHom, map_add, map_mul, map_pow, aeval_X, aeval_C]
    linear_combination h)

private lemma injective_of_transcendental_coordinate (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y)
    (hx : Transcendental (ZMod p) x) : Function.Injective (coordinate_ring_eval W h) := by
  have : Module.Finite (ZMod p)[X] W.toAffine.CoordinateRing :=
    Module.Finite.of_basis (Affine.CoordinateRing.basis W.toAffine)
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨a, b, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq f
  rw [← Algebra.norm_eq_zero_iff (R := (ZMod p)[X])]
  by_contra eva_108
  apply hx
  refine ⟨_, eva_108, ?_⟩
  have hf' : aeval x a + aeval x b * y = 0 := by
    rw [← hf]
    simp [coordinate_ring_eval, Affine.CoordinateRing.smul]
  rw [Affine.equation_iff'] at h
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at h
  rw [Affine.CoordinateRing.norm_smul_basis]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
  linear_combination (aeval x a - aeval x b * (y + algebraMap (ZMod p) K W.a₁ * x +
    algebraMap (ZMod p) K W.a₃)) * hf' + aeval x b ^ 2 * h

private noncomputable def coordinate_ring_end (W : WeierstrassCurve (ZMod p)) :
    W.toAffine.CoordinateRing →ₐ[(ZMod p)[X]] W.toAffine.CoordinateRing :=
  AdjoinRoot.liftAlgHom W.toAffine.polynomial (Algebra.ofId _ _)
    (-AdjoinRoot.root _ - AdjoinRoot.of _ (C W.a₁ * X + C W.a₃)) (by
      have h0 : AdjoinRoot.mk W.toAffine.polynomial (X ^ 2 + C (C W.a₁ * X + C W.a₃) * X -
          C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) = 0 := AdjoinRoot.mk_self
      simp only [map_add, map_sub, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h0
      change eval₂ _ _ (X ^ 2 + C (C W.a₁ * X + C W.a₃) * X -
          C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) = 0
      simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
        AlgHom.coe_toRingHom, Algebra.ofId_apply, AdjoinRoot.algebraMap_eq, map_add, map_mul,
        map_pow]
      linear_combination h0)

private lemma coordinate_ring_involution (W : WeierstrassCurve (ZMod p))
    (f : W.toAffine.CoordinateRing) : coordinate_ring_end W (coordinate_ring_end W f) = f := by
  have : (coordinate_ring_end W).comp (coordinate_ring_end W) = AlgHom.id _ _ := by
    apply AdjoinRoot.algHom_ext
    simp only [coordinate_ring_end, AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, map_sub, map_neg,
      AdjoinRoot.liftAlgHom_of, Algebra.ofId_apply, AdjoinRoot.algebraMap_eq, AlgHom.id_apply]
    ring
  exact AlgHom.congr_fun this f

private lemma exists_polynomial_of_invariant (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0)
    (u : W.toAffine.CoordinateRing) (hu : coordinate_ring_end W u = u) :
    ∃ e : (ZMod p)[X], u = AdjoinRoot.of _ e := by
  obtain ⟨a, b, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq u
  refine ⟨a, ?_⟩
  have hb : b = 0 := by
    by_contra hb
    have hz : (b * (C W.a₁ * X + C W.a₃)) • (1 : W.toAffine.CoordinateRing) +
        (2 * b) • AdjoinRoot.mk W.toAffine.polynomial X = 0 := by
      simp only [map_add, map_smul, map_one, AdjoinRoot.mk_X, coordinate_ring_end,
        AdjoinRoot.liftAlgHom_root] at hu
      simp only [Affine.CoordinateRing.smul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_mul,
        map_add, map_ofNat] at hu ⊢
      linear_combination -1 * hu
    obtain ⟨h1, h2⟩ := Affine.CoordinateRing.smul_basis_eq_zero hz
    have hc : C W.a₁ * X + C W.a₃ = 0 := (mul_eq_zero.mp h1).resolve_left hb
    have h2' : (2 : (ZMod p)[X]) = 0 := (mul_eq_zero.mp h2).resolve_right hb
    have harnack_imaginary_part : W.a₁ = 0 := by simpa using congrArg (coeff · 1) hc
    have analytic_germ_condition_holds : W.a₃ = 0 := by simpa using congrArg (coeff · 0) hc
    have h_loc_4741 : (2 : ZMod p) = 0 := by simpa using congrArg (coeff · 0) h2'
    apply hΔ
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, harnack_imaginary_part, analytic_germ_condition_holds]
    linear_combination (-8 * W.a₂ ^ 2 * (4 * W.a₂ * W.a₆ - W.a₄ ^ 2) - 32 * W.a₄ ^ 3 -
      216 * W.a₆ ^ 2 + 144 * W.a₂ * W.a₄ * W.a₆) * h_loc_4741
  subst hb
  simp [Affine.CoordinateRing.smul]

omit [Fact p.Prime] in
private lemma adjoin_root_of_injective (W : WeierstrassCurve (ZMod p)) :
    Function.Injective (AdjoinRoot.of W.toAffine.polynomial) := by
  rw [← AdjoinRoot.algebraMap_eq]
  exact FaithfulSMul.algebraMap_injective _ _

private noncomputable def function_field_eval (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y)
    (hx : Transcendental (ZMod p) x) : W.toAffine.FunctionField →ₐ[ZMod p] K :=
  IsFractionRing.liftAlgHom (injective_of_transcendental_coordinate W h hx)

private lemma eval_coordinate_ring (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y)
    (hx : Transcendental (ZMod p) x) (f : W.toAffine.CoordinateRing) :
    function_field_eval W h hx (algebraMap _ _ f) = coordinate_ring_eval W h f := by
  simp [function_field_eval, IsFractionRing.lift_algebraMap]

private lemma eval_coordinate_polynomial_4 (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y)
    (hx : Transcendental (ZMod p) x) (q : (ZMod p)[X]) :
    function_field_eval W h hx (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (AdjoinRoot.of W.toAffine.polynomial q)) = aeval x q := by
  rw [eval_coordinate_ring]
  simp [coordinate_ring_eval]

private lemma map_generic_point_of_transcendental (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0)
    {K : Type} [Field K] [Algebra (ZMod p) K] {x y : K}
    (h : (W.baseChange K).toAffine.Nonsingular x y) (hx : Transcendental (ZMod p) x) :
    Affine.Point.map (W' := W) (function_field_eval W h.1 hx) (augmented_substitution W hΔ) = .some x y h := by
  rw [augmented_substitution, Affine.Point.map_some]
  simp only [Affine.Point.some.injEq, function_field_x, function_field_y, eval_coordinate_ring]
  simp [coordinate_ring_eval]

private lemma function_field_map_injective (W : WeierstrassCurve (ZMod p)) :
    Function.Injective ((IsScalarTower.toAlgHom (ZMod p) W.toAffine.CoordinateRing
      W.toAffine.FunctionField).comp ((coordinate_ring_end W).restrictScalars (ZMod p))) :=
  (IsFractionRing.injective _ _).comp
    (Function.LeftInverse.injective (coordinate_ring_involution W))

private noncomputable def function_field_endomorphism (W : WeierstrassCurve (ZMod p)) :
    W.toAffine.FunctionField →ₐ[ZMod p] W.toAffine.FunctionField :=
  IsFractionRing.liftAlgHom (function_field_map_injective W)

private lemma weierstrass_map_algebra_map (W : WeierstrassCurve (ZMod p)) (f : W.toAffine.CoordinateRing) :
    function_field_endomorphism W (algebraMap _ _ f) = algebraMap _ _ (coordinate_ring_end W f) := by
  rw [function_field_endomorphism, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
  rfl

private lemma map_generic_point (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0) :
    Affine.Point.map (W' := W) (function_field_endomorphism W) (augmented_substitution W hΔ) = -augmented_substitution W hΔ := by
  rw [augmented_substitution, Affine.Point.map_some, Affine.Point.neg_some]
  simp only [Affine.Point.some.injEq, function_field_x, function_field_y, weierstrass_map_algebra_map]
  constructor
  · simp [coordinate_ring_end]
  · simp only [coordinate_ring_end, AdjoinRoot.liftAlgHom_root,
      Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₃, IsScalarTower.algebraMap_apply (ZMod p)
        W.toAffine.CoordinateRing W.toAffine.FunctionField, AdjoinRoot.algebraMap_eq',
      RingHom.comp_apply, Polynomial.algebraMap_eq, map_sub, map_neg, map_add, map_mul]
    ring

private lemma generic_point_map_comparison (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0)
    (Q : (W.baseChange W.toAffine.FunctionField).toAffine.Point)
    (hQ : Affine.Point.map (W' := W) (function_field_endomorphism W) Q = -Q) :
    ∃ N D : (ZMod p)[X], IsCoprime N D ∧
      Q.xRep 0 * algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ D) =
        Q.xRep 1 * algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ N) := by
  rcases Q with _ | ⟨x₁, y₁, h₁⟩
  · exact ⟨1, 0, isCoprime_one_left, by simp [Affine.Point.xRep]⟩
  rw [Affine.Point.map_some, Affine.Point.neg_some] at hQ
  have hx₁ : function_field_endomorphism W x₁ = x₁ := (Affine.Point.some.inj hQ).1
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) x₁
  have hinj : Function.Injective
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField) :=
    IsFractionRing.injective _ _
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have h_ne_zero_790 : coordinate_ring_end W g ≠ 0 := fun h0 => hg0 (by
    rw [← coordinate_ring_involution W g, h0, map_zero])
  have h_le_4758 : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField g ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hg0
  have h_loc_20231 : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (coordinate_ring_end W g) ≠ 0 := (map_ne_zero_iff _ hinj).mpr h_ne_zero_790
  have hrel : coordinate_ring_end W f * g = f * coordinate_ring_end W g := by
    apply hinj
    rw [map_div₀, weierstrass_map_algebra_map, weierstrass_map_algebra_map, div_eq_div_iff h_loc_20231 h_le_4758] at hx₁
    rw [map_mul, map_mul, hx₁]
  obtain ⟨e, he⟩ := exists_polynomial_of_invariant W hΔ (f * coordinate_ring_end W g) (by
    rw [map_mul, coordinate_ring_involution, hrel])
  obtain ⟨n, hn⟩ := exists_polynomial_of_invariant W hΔ (g * coordinate_ring_end W g) (by
    rw [map_mul, coordinate_ring_involution, mul_comm])
  have form_nonneg_of_mem : n ≠ 0 := by
    rintro rfl
    rw [map_zero] at hn
    exact mul_ne_zero hg0 h_ne_zero_790 hn
  have key : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField f /
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField g *
        algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ n) =
      algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ e) := by
    rw [← hn, ← he, map_mul, map_mul]
    field_simp
  have co_mul_vec_eq_map_of_real_mul_vec := isCoprime_div_gcd_div_gcd (p := e) form_nonneg_of_mem
  have has_matrix_derivative_at_ratio : GCDMonoid.gcd e n ≠ 0 := gcd_ne_zero_of_right form_nonneg_of_mem
  have lie_bracket_eq_zero_of_ne := (EuclideanDomain.mul_div_cancel' has_matrix_derivative_at_ratio (gcd_dvd_left e n)).symm
  have hn' := (EuclideanDomain.mul_div_cancel' has_matrix_derivative_at_ratio (gcd_dvd_right e n)).symm
  generalize GCDMonoid.gcd e n = d at co_mul_vec_eq_map_of_real_mul_vec has_matrix_derivative_at_ratio lie_bracket_eq_zero_of_ne hn'
  refine ⟨e / d, n / d, co_mul_vec_eq_map_of_real_mul_vec, ?_⟩
  have h_inj_109 : Function.Injective fun q : (ZMod p)[X] =>
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (AdjoinRoot.of W.toAffine.polynomial q) := hinj.comp (adjoin_root_of_injective W)
  have eventually_det_norm_controls_sum : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (AdjoinRoot.of _ d) ≠ 0 := fun h0 => has_matrix_derivative_at_ratio (h_inj_109 (h0.trans (by simp)))
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  apply mul_left_cancel₀ eventually_det_norm_controls_sum
  rw [lie_bracket_eq_zero_of_ne, hn', map_mul, map_mul, map_mul, map_mul] at key
  linear_combination key

theorem weierstrass_polynomial_relation_3 : endomorphism_combination_polynomial_spec := by
  intro p _ W hΔ i j l
  obtain ⟨N, D, hcop, h_loc_9999⟩ := generic_point_map_comparison W hΔ
    (endomorphism_combination W (prime_field_frobenius W.toAffine.FunctionField) i j l (augmented_substitution W hΔ))
    (((map_endomorphism_combination W (prime_field_frobenius _) (prime_field_frobenius _) (function_field_endomorphism W)
      (map_comp_frobenius _ _ (frobenius_apply_1 _)) i j l (augmented_substitution W hΔ)).trans
        (congrArg (endomorphism_combination W (prime_field_frobenius _) i j l)
          (map_generic_point W hΔ))).trans (endomorphism_combination_neg_1 _ _ _ _ _ _))
  refine ⟨N, D, fun K _ _ φ hφ x y h hx => ⟨hcop, ?_⟩⟩
  have h_loc_22623 := (map_endomorphism_combination W (prime_field_frobenius _) φ (function_field_eval W h.1 hx)
    (map_comp_frobenius _ φ hφ) i j l (augmented_substitution W hΔ)).trans
      (congrArg (endomorphism_combination W φ i j l) (map_generic_point_of_transcendental W hΔ h hx))
  rw [← h_loc_22623, map_point_ne_zero, map_point_ne_zero, ← eval_coordinate_polynomial_4 W h.1 hx, ← eval_coordinate_polynomial_4 W h.1 hx, ← map_mul,
    ← map_mul, h_loc_9999]

end Corollaries_1
