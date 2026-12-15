module
public import P.ExistsIntegrallyClosedPolynomialQuotie_M05803

@[expose] public section

namespace w_arith.AbelianHeights_1.dedekind_fiber

open MvPolynomial DirectSum IsLocalization

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {σ : Type} (w : σ → ℕ)

private noncomputable def rational_substitution (c : ℚ) : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial σ ℚ :=
  (toAlgebra ℚ (fun m ↦ weightedHomogeneousSubmodule ℚ w m)
    (fun m ↦ c ^ m • (weightedHomogeneousSubmodule ℚ w m).subtype)
    (by simp [SetLike.coe_gOne])
    (fun a b ↦ by
      simp only [LinearMap.smul_apply, Submodule.subtype_apply, SetLike.coe_gMul, pow_add]
      rw [smul_mul_smul_comm])).comp
    (decomposeAlgEquiv (weightedHomogeneousSubmodule ℚ w)).toAlgHom

private lemma weighted_scale_eq_smul (c : ℚ) {m : ℕ} {P : MvPolynomial σ ℚ}
    (hP : P.IsWeightedHomogeneous w m) : rational_substitution w c P = c ^ m • P := by
  have hmem : P ∈ weightedHomogeneousSubmodule ℚ w m := hP
  simp only [rational_substitution, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
    decomposeAlgEquiv_apply, decompose_of_mem _ hmem, toAlgebra_apply]
  exact toSemiring_of
    (fun i ↦ (c ^ i • (weightedHomogeneousSubmodule ℚ w i).subtype).toAddMonoidHom) _ _ m _

private lemma sum_homogeneous_components_eq_self (P : MvPolynomial σ ℚ) :
    ∑ m ∈ P.support.image (Finsupp.weight w), weightedHomogeneousComponent w m P = P := by
  classical
  conv_rhs => rw [← sum_weightedHomogeneousComponent w P]
  refine (finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_).symm
  by_contra h
  refine hm (weightedHomogeneousComponent_eq_zero' m P fun d hd hdm ↦ h ?_)
  exact Finset.mem_image.2 ⟨d, hd, hdm⟩

private lemma weighted_scale_eq_sum_components (c : ℚ) (P : MvPolynomial σ ℚ) :
    rational_substitution w c P = ∑ m ∈ P.support.image (Finsupp.weight w),
      c ^ m • weightedHomogeneousComponent w m P := by
  conv_lhs => rw [← sum_homogeneous_components_eq_self w P]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ weighted_scale_eq_smul w c
    (weightedHomogeneousComponent_isWeightedHomogeneous m P)

private lemma weighted_scale_inv_cancel {c : ℚ} (hc : c ≠ 0) (P : MvPolynomial σ ℚ) :
    rational_substitution w c (rational_substitution w c⁻¹ P) = P := by
  have h : (rational_substitution w c).comp (rational_substitution w c⁻¹) = AlgHom.id ℚ _ := by
    ext s
    have hX := isWeightedHomogeneous_X ℚ w s
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
      weighted_scale_eq_smul w _ hX, map_smul, smul_smul, ← mul_pow,
      inv_mul_cancel₀ hc, one_pow, one_smul]
  exact DFunLike.congr_fun h P

variable (𝔭 : Ideal (MvPolynomial σ ℚ)) in
private def conductor_1 : Ideal (MvPolynomial σ ℚ) where
  carrier := {P | ∀ y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭), IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) y →
    IsInteger (MvPolynomial σ ℚ ⧸ 𝔭) (algebraMap _ _ (Ideal.Quotient.mk 𝔭 P) * y)}
  add_mem' {P Q} hP hQ y hy := by
    simpa [add_mul] using isInteger_add (hP y hy) (hQ y hy)
  zero_mem' y _ := by simpa using isInteger_zero
  smul_mem' Q P hP y hy := by
    rw [smul_eq_mul, map_mul, map_mul, mul_assoc]
    exact isInteger_mul ⟨_, rfl⟩ (hP y hy)

private lemma fraction_quotient_constant (𝔭 : Ideal (MvPolynomial σ ℚ)) (q : ℚ) :
    algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 (C q)) =
      algebraMap ℚ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) q := by
  rw [IsScalarTower.algebraMap_apply ℚ (MvPolynomial σ ℚ ⧸ 𝔭)]
  rfl

private lemma components_mem_of_scaled_sum_mem (hV : integral_polynomial_condition_1) {V : Type} [AddCommGroup V]
    [Module ℚ V] (U : Submodule ℚ V) (T : Finset ℕ) (x : ℕ → V)
    (hx : ∀ c : ℚ, c ≠ 0 → ∑ m ∈ T, c ^ m • x m ∈ U) : ∀ m ∈ T, x m ∈ U := by
  intro m hm
  have := hV ℚ V U (T.image (↑)) (fun i ↦ x i.toNat) (fun c hc ↦ by
    rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.cast_injective h]
    simpa using hx c hc) m (Finset.mem_image_of_mem _ hm)
  simpa using this

section GradedScalingLift

variable {w} {𝔭 : Ideal (MvPolynomial σ ℚ)}
  (h_prime_4 : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
include h_prime_4

private lemma weighted_scale_mem_prime (c : ℚ) {P : MvPolynomial σ ℚ} (hP : P ∈ 𝔭) :
    rational_substitution w c P ∈ 𝔭 := by
  rw [weighted_scale_eq_sum_components]
  exact Ideal.sum_mem _ fun m _ ↦ Submodule.smul_of_tower_mem _ _ (h_prime_4 P hP m)

private noncomputable def quotient_parameter_endomorphism (c : ℚ) :
    MvPolynomial σ ℚ ⧸ 𝔭 →ₐ[ℚ] MvPolynomial σ ℚ ⧸ 𝔭 :=
  Ideal.quotientMapₐ 𝔭 (rational_substitution w c) fun _ hP ↦ weighted_scale_mem_prime h_prime_4 c hP

private lemma quotient_map_polynomial_transform (c : ℚ) (P : MvPolynomial σ ℚ) :
    quotient_parameter_endomorphism h_prime_4 c (Ideal.Quotient.mk 𝔭 P) = Ideal.Quotient.mk 𝔭 (rational_substitution w c P) :=
  rfl

private lemma quotient_scale_scale_inv {c : ℚ} (hc : c ≠ 0) (a : MvPolynomial σ ℚ ⧸ 𝔭) :
    quotient_parameter_endomorphism h_prime_4 c (quotient_parameter_endomorphism h_prime_4 c⁻¹ a) = a := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [quotient_map_polynomial_transform, quotient_map_polynomial_transform, weighted_scale_inv_cancel w hc]

private lemma weighted_quotient_scale_injective {c : ℚ} (hc : c ≠ 0) :
    Function.Injective (quotient_parameter_endomorphism h_prime_4 c) := by
  refine Function.LeftInverse.injective (g := quotient_parameter_endomorphism h_prime_4 c⁻¹) fun a ↦ ?_
  simpa using quotient_scale_scale_inv h_prime_4 (inv_ne_zero hc) a

variable [𝔭.IsPrime]

private noncomputable def fraction_scaling_hom {c : ℚ} (hc : c ≠ 0) :
    FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) →+* FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) :=
  IsFractionRing.lift (g := (algebraMap _ _).comp (quotient_parameter_endomorphism h_prime_4 c).toRingHom)
    fun _ _ hab ↦ weighted_quotient_scale_injective h_prime_4 hc (IsFractionRing.injective _
      (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) hab)

private lemma fraction_map_algebra_map {c : ℚ} (hc : c ≠ 0) (a : MvPolynomial σ ℚ ⧸ 𝔭) :
    fraction_scaling_hom h_prime_4 hc (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) a) =
      algebraMap _ _ (quotient_parameter_endomorphism h_prime_4 c a) :=
  IsFractionRing.lift_algebraMap _ _

private lemma weighted_fraction_scale_inv_cancel {c : ℚ} (hc : c ≠ 0) (y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :
    fraction_scaling_hom h_prime_4 hc (fraction_scaling_hom h_prime_4 (inv_ne_zero hc) y) = y := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ ℚ ⧸ 𝔭) y
  simp only [map_div₀, fraction_map_algebra_map, quotient_scale_scale_inv h_prime_4 hc]

private lemma is_integral_quotient_scale {c : ℚ} (hc : c ≠ 0)
    {y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)} (hy : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) y) :
    IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) (fraction_scaling_hom h_prime_4 hc y) :=
  hy.map_of_comp_eq (quotient_parameter_endomorphism h_prime_4 c).toRingHom (fraction_scaling_hom h_prime_4 hc)
    (RingHom.ext fun a ↦ (fraction_map_algebra_map h_prime_4 hc a).symm)

private lemma weighted_scale_mem_conductor {c : ℚ} (hc : c ≠ 0) {P : MvPolynomial σ ℚ}
    (hP : P ∈ conductor_1 𝔭) : rational_substitution w c P ∈ conductor_1 𝔭 := by
  intro y hy
  obtain ⟨s, hs⟩ := hP _ (is_integral_quotient_scale h_prime_4 (inv_ne_zero hc) hy)
  refine ⟨quotient_parameter_endomorphism h_prime_4 c s, ?_⟩
  have := congrArg (fraction_scaling_hom h_prime_4 hc) hs
  rwa [fraction_map_algebra_map, map_mul, fraction_map_algebra_map, weighted_fraction_scale_inv_cancel,
    quotient_map_polynomial_transform] at this

end GradedScalingLift

theorem integral_polynomial_condition_holds : integral_polynomial_condition_78 := by
  intro filtered_interpolant hV σ _ w 𝔭 _ h_prime_4 x hx
  have : Algebra.FiniteType ℚ (MvPolynomial σ ℚ ⧸ 𝔭) :=
    .of_surjective (Ideal.Quotient.mkₐ ℚ 𝔭) (Ideal.Quotient.mkₐ_surjective ℚ 𝔭)
  have hfin := (filtered_interpolant ℚ (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
    (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))).1
  obtain ⟨t, ht⟩ := hfin.fg_top
  obtain ⟨⟨b, hb⟩, hbt⟩ := exist_integer_multiples (nonZeroDivisors (MvPolynomial σ ℚ ⧸ 𝔭)) t
    (fun y : integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) ↦
      (y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))
  have h_loc_18740 (y : integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))) :
      IsInteger (MvPolynomial σ ℚ ⧸ 𝔭)
        (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) b * (y : FractionRing _)) := by
    have hy : y ∈ Submodule.span _ (t : Set _) := ht ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem z hz => simpa [Algebra.smul_def] using hbt z hz
    | zero => simpa using isInteger_zero
    | add z z' _ _ h h' => simpa [mul_add] using isInteger_add h h'
    | smul r z _ h =>
      rw [Subalgebra.coe_smul, mul_smul_comm]
      exact isInteger_smul h
  obtain ⟨B, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hB : B ∈ conductor_1 𝔭 := fun y hy ↦ h_loc_18740 ⟨y, hy⟩
  have h_loc_18308 : B ∉ 𝔭 := fun h ↦
    nonZeroDivisors.ne_zero hb (Ideal.Quotient.eq_zero_iff_mem.2 h)
  have hcomp := components_mem_of_scaled_sum_mem hV ((conductor_1 𝔭).restrictScalars ℚ)
    (B.support.image (Finsupp.weight w)) (fun m ↦ weightedHomogeneousComponent w m B)
    fun c hc ↦ by
      rw [← weighted_scale_eq_sum_components]
      exact weighted_scale_mem_conductor h_prime_4 hc hB
  obtain ⟨d, h_loc_24193, h_arg_10347⟩ : ∃ d ∈ B.support.image (Finsupp.weight w),
      weightedHomogeneousComponent w d B ∉ 𝔭 := by
    by_contra! h
    exact h_loc_18308 (sum_homogeneous_components_eq_self w B ▸ Ideal.sum_mem _ h)
  set h := weightedHomogeneousComponent w d B
  have h_loc_9557 : h.IsWeightedHomogeneous w d := weightedHomogeneousComponent_isWeightedHomogeneous _ _
  have ha0 : algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 h) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
      fun h0 ↦ h_arg_10347 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  obtain ⟨s₀, hs₀⟩ := hcomp d h_loc_24193 x hx
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective s₀
  have hxe : x = ∑ m ∈ P.support.image (Finsupp.weight w),
      algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
        (Ideal.Quotient.mk 𝔭 (weightedHomogeneousComponent w m P)) /
      algebraMap _ _ (Ideal.Quotient.mk 𝔭 h) := by
    rw [← Finset.sum_div, ← map_sum, ← map_sum, sum_homogeneous_components_eq_self, hs₀,
      mul_div_cancel_left₀ _ ha0]
  refine ⟨h, d, h_loc_9557, h_arg_10347, P.support.image (Finsupp.weight w),
    fun m ↦ weightedHomogeneousComponent w m P,
    fun m ↦ weightedHomogeneousComponent_isWeightedHomogeneous _ _, hxe, ?_⟩
  let U : Submodule ℚ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
    { carrier := {z | IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) z}
      add_mem' := IsIntegral.add
      zero_mem' := isIntegral_zero
      smul_mem' := fun q z hz ↦ by
        change IsIntegral _ (q • z)
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ (MvPolynomial σ ℚ ⧸ 𝔭)]
        exact isIntegral_algebraMap.mul hz }
  refine components_mem_of_scaled_sum_mem hV U _ _ fun c hc ↦ ?_
  have key : ∑ m ∈ P.support.image (Finsupp.weight w), c ^ m •
      (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
        (Ideal.Quotient.mk 𝔭 (weightedHomogeneousComponent w m P)) /
      algebraMap _ _ (Ideal.Quotient.mk 𝔭 h)) = c ^ d • fraction_scaling_hom h_prime_4 hc x := by
    have hc' : algebraMap ℚ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) c ≠ 0 := (map_ne_zero _).2 hc
    rw [hxe, map_sum]
    simp only [Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_div₀, fraction_map_algebra_map, fraction_map_algebra_map, quotient_map_polynomial_transform,
      quotient_map_polynomial_transform, weighted_scale_eq_smul w c h_loc_9557,
      weighted_scale_eq_smul w c
        (weightedHomogeneousComponent_isWeightedHomogeneous m P), smul_eq_C_mul, smul_eq_C_mul]
    simp only [map_mul, fraction_quotient_constant, map_pow]
    field_simp
  exact key ▸ U.smul_mem _ (is_integral_quotient_scale h_prime_4 hc hx)

end w_arith.AbelianHeights_1.dedekind_fiber
