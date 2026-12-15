import Mathlib
import P.InvolutionPreservingRepresentation_M54188

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row
open Matrix
open W (aeval_eq_zero_iff_of_prime_relation bounded_presentation_embedding valuative_differential_condition)
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le)

section
variable {R : Type} [CommRing R]

theorem map_ad_1 {m : ℕ} (L : IntegralLieBracket m) {S : Type} [CommRing S] (φ : R →+* S) (x : complex_coordinate_condition m R) :
    (ad L R x).map φ = ad L S (fun i => φ (x i)) := by
  ext a b
  simp [ad, Matrix.map_apply, Matrix.sum_apply, map_sum, smul_eq_mul, map_mul, map_intCast]

theorem ad_eq_sum_smul_basis {m : ℕ} (L : IntegralLieBracket m) (v : complex_coordinate_condition m R) :
    ad L R v = ∑ i, v i • ad L R (Pi.single i 1) := by
  unfold ad
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem map_intertwines_ad {D D₁ : IsHypersurfacePresentation} {ι : ThetaOrbitSeparation D D₁} (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι)
    (φ : ℚ →+* R) (z : complex_coordinate_condition D.n R) : ι.map φ * ad D.L R z = ad D₁.L R (ι.map φ *ᵥ z) * ι.map φ := by
  have base : ∀ i, ι.map φ * ad D.L R (Pi.single i 1) = ad D₁.L R (ι.map φ *ᵥ Pi.single i 1) * ι.map φ := by
    intro i
    have e := congrArg (fun A => A.map φ) (h (Pi.single i 1))
    simp only [Matrix.map_mul, map_ad_1] at e
    have s1 : (fun j => φ ((Pi.single i (1 : ℚ) : complex_coordinate_condition D.n ℚ) j)) = (Pi.single i 1 : complex_coordinate_condition D.n R) := by
      ext j; by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    have s2 : (fun j => φ ((ι *ᵥ (Pi.single i (1 : ℚ) : complex_coordinate_condition D.n ℚ)) j)) = ι.map φ *ᵥ (Pi.single i 1 : complex_coordinate_condition D.n R) := by
      ext j; simp [Matrix.mulVec_single]
    rw [s1, s2] at e
    exact e
  rw [ad_eq_sum_smul_basis D.L z, Matrix.mul_sum]
  rw [ad_eq_sum_smul_basis D₁.L (ι.map φ *ᵥ z), Matrix.sum_mul]
  have col : ∀ i, ad D₁.L R (ι.map φ *ᵥ Pi.single i 1) = ∑ k, ι.map φ k i • ad D₁.L R (Pi.single k 1) := by
    intro i; rw [ad_eq_sum_smul_basis D₁.L]; simp [Matrix.mulVec_single]
  simp only [Matrix.mul_smul, base, col, Matrix.mulVec, dotProduct, Finset.sum_smul, Matrix.sum_mul, Matrix.smul_mul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
end

open Complex

theorem ad_self_eq_zero_1 {m : ℕ} (L : IntegralLieBracket m) (x : complex_coordinate_condition m ℂ) : ad L ℂ x *ᵥ x = 0 := by
  ext k
  have e : (ad L ℂ x *ᵥ x) k = ∑ i, ∑ j, x i * x j * (L.c i k j : ℂ) := by
    simp only [ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hS : (∑ i, ∑ j, x i * x j * (L.c i k j : ℂ)) = -(∑ i, ∑ j, x i * x j * (L.c i k j : ℂ)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [L.alt j i k]; push_cast; ring
  have h2 : (2 : ℂ) * (∑ i, ∑ j, x i * x j * (L.c i k j : ℂ)) = 0 := by linear_combination hS
  rw [e, Pi.zero_apply]
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

theorem pm_mul_vec_self (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) : D.pm y *ᵥ block_mem_lie_algebra_iff y = 0 := by
  have a : D.complex_structure_intertwine y *ᵥ block_mem_lie_algebra_iff y = 0 := ad_self_eq_zero_1 D.L (block_mem_lie_algebra_iff y)
  unfold IsHypersurfacePresentation.pm
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec, a,
    Matrix.mulVec_zero, smul_zero, sub_zero, smul_zero]

theorem coordinate_difference_self (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) : D.co y y = 0 := by
  unfold IsHypersurfacePresentation.co; rw [pm_mul_vec_self, Matrix.mulVec_zero, smul_zero]

theorem sq_intertwine {m n : ℕ} {A₁ : transform_compatible m ℂ} {A : transform_compatible n ℂ} {T : Matrix (Fin m) (Fin n) ℂ} (h : A₁ * T = T * A) :
    A₁ ^ 2 * T = T * A ^ 2 := by
  rw [pow_two, pow_two, Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

abbrev complexify_matrix {m n : ℕ} (ι : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℂ := ι.map (Rat.castHom ℂ)

section
variable {D D₁ : IsHypersurfacePresentation} {ι : ThetaOrbitSeparation D D₁}

theorem complexify_mul_vec_identity (y : complex_coordinate_condition D.n ℝ) : block_mem_lie_algebra_iff (aeval_eq_zero_iff_of_prime_relation ι y) = complexify_matrix ι *ᵥ block_mem_lie_algebra_iff y := by
  ext i
  simp [block_mem_lie_algebra_iff, aeval_eq_zero_iff_of_prime_relation, complexify_matrix, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

variable (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι)
include h

theorem complexify_intertwines_complex_structure (y : complex_coordinate_condition D.n ℝ) : D₁.complex_structure_intertwine (aeval_eq_zero_iff_of_prime_relation ι y) * complexify_matrix ι = complexify_matrix ι * D.complex_structure_intertwine y := by
  unfold IsHypersurfacePresentation.complex_structure_intertwine; rw [complexify_mul_vec_identity]; exact (map_intertwines_ad h (Rat.castHom ℂ) (block_mem_lie_algebra_iff y)).symm

theorem projector_intertwines_complexification (y : complex_coordinate_condition D.n ℝ) : D₁.pm (aeval_eq_zero_iff_of_prime_relation ι y) * complexify_matrix ι = complexify_matrix ι * D.pm y := by
  have a := complexify_intertwines_complex_structure h y
  have a2 := sq_intertwine a
  unfold IsHypersurfacePresentation.pm
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, a, a2]

theorem complexify_intertwines_annihilator (y : complex_coordinate_condition D.n ℝ) : D₁.exi_101 (aeval_eq_zero_iff_of_prime_relation ι y) * complexify_matrix ι = complexify_matrix ι * D.exi_101 y := by
  have a := complexify_intertwines_complex_structure h y
  have a2 := sq_intertwine a
  unfold IsHypersurfacePresentation.exi_101
  rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, a, a2]

theorem complexify_intertwines_quadratic_map (Z : complex_coordinate_condition D.n ℂ) : D₁.e2 (complexify_matrix ι *ᵥ Z) * complexify_matrix ι = complexify_matrix ι * D.e2 Z := by
  have a := (map_intertwines_ad h (Rat.castHom ℂ) Z).symm
  have a2 := sq_intertwine a
  unfold IsHypersurfacePresentation.e2
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, a,
    Matrix.smul_mul, Matrix.mul_smul, a2]

abbrev complex_transition_matrix (D : IsHypersurfacePresentation) (y₁ y : complex_coordinate_condition D.n ℝ) : transform_compatible D.n ℂ := D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁)

theorem complexify_intertwines_transform (y₁ y : complex_coordinate_condition D.n ℝ) : complex_transition_matrix D₁ (aeval_eq_zero_iff_of_prime_relation ι y₁) (aeval_eq_zero_iff_of_prime_relation ι y) * complexify_matrix ι = complexify_matrix ι * complex_transition_matrix D y₁ y := by
  have p := projector_intertwines_complexification h y
  have p₁ := projector_intertwines_complexification h y₁
  have q : (1 - D₁.pm (aeval_eq_zero_iff_of_prime_relation ι y)) * complexify_matrix ι = complexify_matrix ι * (1 - D.pm y) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, p]
  have q₁ : (1 - D₁.pm (aeval_eq_zero_iff_of_prime_relation ι y₁)) * complexify_matrix ι = complexify_matrix ι * (1 - D.pm y₁) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, p₁]
  simp only [complex_transition_matrix]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, p₁, ← Matrix.mul_assoc, p, Matrix.mul_assoc,
    Matrix.mul_assoc (1 - _), q₁, ← Matrix.mul_assoc (1 - D₁.pm (aeval_eq_zero_iff_of_prime_relation ι y)) (complexify_matrix ι), q]
  simp only [Matrix.mul_assoc]

theorem co_map_embedding (inj : Function.Injective (complexify_matrix ι).mulVec) (y₁ y : complex_coordinate_condition D.n ℝ)
    (hM : IsUnit (complex_transition_matrix D₁ (aeval_eq_zero_iff_of_prime_relation ι y₁) (aeval_eq_zero_iff_of_prime_relation ι y)).det) :
    D₁.co (aeval_eq_zero_iff_of_prime_relation ι y₁) (aeval_eq_zero_iff_of_prime_relation ι y) = complexify_matrix ι *ᵥ D.co y₁ y := by
  have h_loc_10984 := complexify_intertwines_transform h y₁ y
  set M₁ := complex_transition_matrix D₁ (aeval_eq_zero_iff_of_prime_relation ι y₁) (aeval_eq_zero_iff_of_prime_relation ι y)
  set M := complex_transition_matrix D y₁ y
  have i₁ : Function.Injective M₁.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hM)
  have iM : Function.Injective M.mulVec := by
    intro u v e
    apply inj; apply i₁
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h_loc_10984, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]
  have h_loc_8730 : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 iM)
  have key : ∀ w, M₁⁻¹ *ᵥ (complexify_matrix ι *ᵥ w) = complexify_matrix ι *ᵥ (M⁻¹ *ᵥ w) := by
    intro w; apply i₁
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec, Matrix.mulVec_mulVec, h_loc_10984,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h_loc_8730, Matrix.mul_one]
  have hw : D₁.pm (aeval_eq_zero_iff_of_prime_relation ι y) *ᵥ block_mem_lie_algebra_iff (aeval_eq_zero_iff_of_prime_relation ι y₁) = complexify_matrix ι *ᵥ (D.pm y *ᵥ block_mem_lie_algebra_iff y₁) := by
    rw [complexify_mul_vec_identity, Matrix.mulVec_mulVec, projector_intertwines_complexification h y, ← Matrix.mulVec_mulVec]
  unfold IsHypersurfacePresentation.co
  rw [hw, key, Matrix.mulVec_smul]
end

section
variable {D D₁ : IsHypersurfacePresentation} {ι : ThetaOrbitSeparation D D₁}
variable (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι)
include h

theorem annihilator_map_complement (β₁ : transform_compatible D₁.n ℂ) (g : transform_compatible D.n ℂ) (hβ : β₁ * complexify_matrix ι = complexify_matrix ι * g) (y₀ : complex_coordinate_condition D.n ℝ)
    (Z : complex_coordinate_condition D.n ℂ) :
    (D₁.exi_101 (aeval_eq_zero_iff_of_prime_relation ι y₀) * β₁ * D₁.e2 (complexify_matrix ι *ᵥ Z) * D₁.exi_101 (aeval_eq_zero_iff_of_prime_relation ι y₀) + (1 - D₁.exi_101 (aeval_eq_zero_iff_of_prime_relation ι y₀))) * complexify_matrix ι =
      complexify_matrix ι * (D.exi_101 y₀ * g * D.e2 Z * D.exi_101 y₀ + (1 - D.exi_101 y₀)) := by
  have p := complexify_intertwines_annihilator h y₀
  have e := complexify_intertwines_quadratic_map h Z
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, p,
    Matrix.mul_assoc _ (D₁.exi_101 _), p, ← Matrix.mul_assoc, Matrix.mul_assoc _ (D₁.e2 _), e, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ β₁, hβ, ← Matrix.mul_assoc, p]
  simp only [Matrix.mul_assoc]
end

theorem real_injective_of_complexify_injective {D D₁ : IsHypersurfacePresentation} {ι : ThetaOrbitSeparation D D₁} (inj : Function.Injective (complexify_matrix ι).mulVec) :
    Function.Injective (aeval_eq_zero_iff_of_prime_relation ι : complex_coordinate_condition D.n ℝ → complex_coordinate_condition D₁.n ℝ) := by
  intro u v e
  have e' : complexify_matrix ι *ᵥ block_mem_lie_algebra_iff u = complexify_matrix ι *ᵥ block_mem_lie_algebra_iff v := by rw [← complexify_mul_vec_identity, ← complexify_mul_vec_identity, e]
  have := inj e'
  funext i
  exact Complex.ofReal_injective (congrFun this i)

section
variable {D D₁ : IsHypersurfacePresentation} {ι : ThetaOrbitSeparation D D₁}
variable (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι) (inj : Function.Injective (complexify_matrix ι).mulVec)
  (hX : ∀ y ∈ D.X, aeval_eq_zero_iff_of_prime_relation ι y ∈ D₁.X) (hy : D₁.y₀ = aeval_eq_zero_iff_of_prime_relation ι D.y₀) (hinj : Set.InjOn (D₁.co D₁.y₀) D₁.X)
include h inj hX hy hinj

theorem coordinate_difference_map {y : complex_coordinate_condition D.n ℝ} (h_loc_20036 : y ∈ D.X) : D₁.co D₁.y₀ (aeval_eq_zero_iff_of_prime_relation ι y) = complexify_matrix ι *ᵥ D.co D.y₀ y := by
  have m0 : D₁.y₀ ∈ D₁.X := show D₁.y₀ ∈ connectedComponentIn (homogeneous_system_of_integral_extension D₁.L) D₁.y₀ from mem_connectedComponentIn D₁.mem
  by_cases hM : IsUnit (complex_transition_matrix D₁ (aeval_eq_zero_iff_of_prime_relation ι D.y₀) (aeval_eq_zero_iff_of_prime_relation ι y)).det
  · rw [hy]; exact co_map_embedding h inj _ _ hM
  · have z : D₁.co D₁.y₀ (aeval_eq_zero_iff_of_prime_relation ι y) = D₁.co D₁.y₀ D₁.y₀ := by
      rw [coordinate_difference_self, hy]; unfold IsHypersurfacePresentation.co; rw [Matrix.nonsing_inv_apply_not_isUnit _ hM]; simp
    have e := hinj (hX y h_loc_20036) m0 z
    rw [hy] at e
    have := real_injective_of_complexify_injective inj e
    subst this
    rw [hy, coordinate_difference_self, coordinate_difference_self, Matrix.mulVec_zero]

theorem comp_mem_affine_pullback {f : complex_coordinate_condition D₁.n ℝ → ℂ} (hf : f ∈ D₁.affine_pullback_mem) : (fun y => f (aeval_eq_zero_iff_of_prime_relation ι y)) ∈ D.affine_pullback_mem := by
  obtain ⟨⟨φ, hφ, hfe⟩, C, k, hC⟩ := hf
  refine ⟨⟨fun z => φ (complexify_matrix ι *ᵥ z), ?_, ?_⟩, ?_⟩
  · have lin : Differentiable ℂ (fun z : complex_coordinate_condition D.n ℂ => complexify_matrix ι *ᵥ z) := by
      have : (fun z : complex_coordinate_condition D.n ℂ => complexify_matrix ι *ᵥ z) =
          ⇑(LinearMap.toContinuousLinearMap (Matrix.mulVecLin (complexify_matrix ι))) := by
        funext z; simp
      rw [this]; exact ContinuousLinearMap.differentiable _
    refine hφ.comp lin.differentiableOn ?_
    rintro _ ⟨y, h_loc_20036, rfl⟩
    exact ⟨aeval_eq_zero_iff_of_prime_relation ι y, hX y h_loc_20036, coordinate_difference_map h inj hX hy hinj h_loc_20036⟩
  · intro y h_loc_20036
    show f (aeval_eq_zero_iff_of_prime_relation ι y) = φ (complexify_matrix ι *ᵥ D.co D.y₀ y)
    rw [hfe _ (hX y h_loc_20036), coordinate_difference_map h inj hX hy hinj h_loc_20036]
  · set L := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (ι.map (Rat.cast : ℚ → ℝ)))
    have hL : ∀ y, aeval_eq_zero_iff_of_prime_relation ι y = L y := by intro y; simp [L, aeval_eq_zero_iff_of_prime_relation]
    refine ⟨max C 0 * (1 + ‖L‖) ^ k, k, fun y h_loc_20036 => ?_⟩
    have b : 1 + ‖aeval_eq_zero_iff_of_prime_relation ι y‖ ≤ (1 + ‖L‖) * (1 + ‖y‖) := by
      rw [hL]; nlinarith [L.le_opNorm y, norm_nonneg y, norm_nonneg L]
    calc ‖f (aeval_eq_zero_iff_of_prime_relation ι y)‖ ≤ C * (1 + ‖aeval_eq_zero_iff_of_prime_relation ι y‖) ^ k := hC _ (hX y h_loc_20036)
      _ ≤ max C 0 * (1 + ‖aeval_eq_zero_iff_of_prime_relation ι y‖) ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C 0 * ((1 + ‖L‖) * (1 + ‖y‖)) ^ k := by gcongr
      _ = max C 0 * (1 + ‖L‖) ^ k * (1 + ‖y‖) ^ k := by rw [mul_pow]; ring
end

theorem complexified_mul_vec_injective_of_rank {m n : ℕ} (ι : Matrix (Fin m) (Fin n) ℚ) (hr : ι.rank = n) :
    Function.Injective (complexify_matrix ι).mulVec := by
  have iq : Function.Injective ι.mulVec := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ι)
    rw [← Matrix.rank, hr, Module.finrank_fin_fun] at h1
    have h0 : LinearMap.ker (Matrix.mulVecLin ι) = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    exact LinearMap.ker_eq_bot.1 h0
  have G : IsUnit (ιᵀ * ι).det := by
    have h_mem_2255 : Function.Injective (ιᵀ * ι).mulVec := by
      intro a b hab
      have hz : ι *ᵥ (a - b) = 0 := by
        have h0 : (ιᵀ * ι) *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
        have h1 : (a - b) ⬝ᵥ ((ιᵀ * ι) *ᵥ (a - b)) = (ι *ᵥ (a - b)) ⬝ᵥ (ι *ᵥ (a - b)) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [h0, dotProduct_zero] at h1
        exact dotProduct_self_eq_zero.1 h1.symm
      exact sub_eq_zero.1 (iq (by rw [hz, Matrix.mulVec_zero]))
    exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 h_mem_2255)
  have Gc : IsUnit ((complexify_matrix ι)ᵀ * complexify_matrix ι).det := by
    have : (complexify_matrix ι)ᵀ * complexify_matrix ι = (ιᵀ * ι).map (Rat.castHom ℂ) := by
      rw [Matrix.map_mul, Matrix.transpose_map]
    rw [this]
    have hd := RingHom.map_det (Rat.castHom ℂ) (ιᵀ * ι)
    rw [RingHom.mapMatrix_apply] at hd
    rw [← hd]; exact G.map _
  have h_loc_15495 := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 Gc)
  intro u v e
  apply h_loc_15495
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]

theorem base_point_mem_2 (D : IsHypersurfacePresentation) : D.y₀ ∈ D.X :=
  show D.y₀ ∈ connectedComponentIn (homogeneous_system_of_integral_extension D.L) D.y₀ from mem_connectedComponentIn D.mem

theorem inj_on_base_coordinates (hc : Lie.bounded_convex_lie_chart_laws) (coe : Lie.matrix_extension_property) (D : IsHypersurfacePresentation) : Set.InjOn (D.co D.y₀) D.X := by
  obtain ⟨-, -, co_mul_vec_eq_map_of_real_mul_vec⟩ := coe D D.y₀ (base_point_mem_2 D)
  have hb := (hc D.n D.L D.y₀ D.mem).1
  intro y hy y' hy' e
  obtain ⟨b, hb1, rfl⟩ := hb.surjOn hy
  obtain ⟨b', h_loc_12395, rfl⟩ := hb.surjOn hy'
  rw [(co_mul_vec_eq_map_of_real_mul_vec b hb1).1, (co_mul_vec_eq_map_of_real_mul_vec b' h_loc_12395).1] at e
  have : b = b' := by
    funext i
    have := congrArg (fun v => (v i).re) e
    simpa [Lie.hermitian_pairing_eq_twice_norm_sq, block_mem_lie_algebra_iff] using this
  rw [this]

def rebase_presentation (D : IsHypersurfacePresentation) (y₁ : complex_coordinate_condition D.n ℝ) (m : y₁ ∈ D.X) : IsHypersurfacePresentation := ⟨D.n, D.L, y₁, connectedComponentIn_subset _ _ m⟩

theorem rebase_domain_eq (D : IsHypersurfacePresentation) (y₁ : complex_coordinate_condition D.n ℝ) (m : y₁ ∈ D.X) : (rebase_presentation D y₁ m).X = D.X :=
  (connectedComponentIn_eq m).symm

theorem basepoint_change_group_eq (D : IsHypersurfacePresentation) (y₁ : complex_coordinate_condition D.n ℝ) (m : y₁ ∈ D.X) (M : ℕ) : (rebase_presentation D y₁ m).norm_kronecker_eq_mul M = D.norm_kronecker_eq_mul M := by
  have e : prime_quotient_substitution_relations (rebase_presentation D y₁ m).L (rebase_presentation D y₁ m).y₀ = prime_quotient_substitution_relations D.L D.y₀ := rebase_domain_eq D y₁ m
  simp only [IsHypersurfacePresentation.norm_kronecker_eq_mul, real_matrix_condition]
  rw [e]
  rfl

def exists_multiplier_for_rebased_analytic_tests : Prop := ∀ (D : IsHypersurfacePresentation) (y₁ : complex_coordinate_condition D.n ℝ) (m : y₁ ∈ D.X), ∃ j : complex_coordinate_condition D.n ℝ → ℂ, (∀ y ∈ D.X, j y ≠ 0) ∧
  ∀ Γ : Subgroup (matrix_transformation_group D.n), Γ ≤ D.norm_kronecker_eq_mul 3 → ∀ k, ∀ f ∈ exists_local_analytic_test D Γ k, (fun y => j y ^ k * f y) ∈ exists_local_analytic_test (rebase_presentation D y₁ m) Γ k

def smooth_coordinate_condition : Prop := ∀ D D₁ (ι : ThetaOrbitSeparation D D₁) N X, valuative_differential_condition D → valuative_differential_condition D₁ → bounded_presentation_embedding D D₁ ι N X → D₁.y₀ = aeval_eq_zero_iff_of_prime_relation ι D.y₀ →
  ∃ e : ℕ, 0 < e ∧ e ≤ D₁.n ∧ ∀ (β : matrix_transformation_group D₁.n) (γ : matrix_transformation_group D.n), β ∈ D₁.norm_kronecker_eq_mul 3 → γ ∈ D.norm_kronecker_eq_mul 3 → ι * pairing_condition_of_abs_det_le γ.1 = pairing_condition_of_abs_det_le β.1 * ι →
    ∀ y ∈ D.X, D₁.automorphy_factor_pow_ne_zero_and_continuous (β.1.map (Int.cast : ℤ → ℂ)) (aeval_eq_zero_iff_of_prime_relation ι y) = D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map (Int.cast : ℤ → ℂ)) y ^ e

theorem embedding_arithmetic_action {D D₁ : IsHypersurfacePresentation} {ι : ThetaOrbitSeparation D D₁} {γ : matrix_transformation_group D.n} {β : matrix_transformation_group D₁.n} (e : ι * pairing_condition_of_abs_det_le γ.1 = pairing_condition_of_abs_det_le β.1 * ι)
    (y : complex_coordinate_condition D.n ℝ) : aeval_eq_zero_iff_of_prime_relation ι (arithmeticAction_1 γ y) = arithmeticAction_1 β (aeval_eq_zero_iff_of_prime_relation ι y) := by
  have e' : (ι * pairing_condition_of_abs_det_le γ.1).map (Rat.castHom ℝ) = (pairing_condition_of_abs_det_le β.1 * ι).map (Rat.castHom ℝ) := by rw [e]
  rw [Matrix.map_mul, Matrix.map_mul] at e'
  have map_zeta_ratio_inv_action : (pairing_condition_of_abs_det_le γ.1).map (Rat.castHom ℝ) = γ.1.map (Int.cast : ℤ → ℝ) := by
    ext a b; simp [multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le]
  have determinant_product_equations_of_fintype : (pairing_condition_of_abs_det_le β.1).map (Rat.castHom ℝ) = β.1.map (Int.cast : ℤ → ℝ) := by
    ext a b; simp [multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le]
  rw [map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, Rat.coe_castHom] at e'
  simp only [aeval_eq_zero_iff_of_prime_relation, arithmeticAction_1, Matrix.mulVec_mulVec, e']

theorem mem_level_of_intertwining (hc : Lie.bounded_convex_lie_chart_laws) (coe : Lie.matrix_extension_property) {D D₁ : IsHypersurfacePresentation} {ι : ThetaOrbitSeparation D D₁} {N X : ℕ} (hB : bounded_presentation_embedding D D₁ ι N X)
    (hy : D₁.y₀ = aeval_eq_zero_iff_of_prime_relation ι D.y₀) {e : ℕ}
    (hd : ∀ (β : matrix_transformation_group D₁.n) (γ : matrix_transformation_group D.n), β ∈ D₁.norm_kronecker_eq_mul 3 → γ ∈ D.norm_kronecker_eq_mul 3 → ι * pairing_condition_of_abs_det_le γ.1 = pairing_condition_of_abs_det_le β.1 * ι →
      ∀ y ∈ D.X, D₁.automorphy_factor_pow_ne_zero_and_continuous (β.1.map (Int.cast : ℤ → ℂ)) (aeval_eq_zero_iff_of_prime_relation ι y) = D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map (Int.cast : ℤ → ℂ)) y ^ e)
    (Γ : Subgroup (matrix_transformation_group D.n)) (hΓ : Γ ≤ D.norm_kronecker_eq_mul 3) (Γ₁ : Subgroup (matrix_transformation_group D₁.n)) (h_arg_7697 : Γ₁ ≤ D₁.norm_kronecker_eq_mul 3)
    (hc' : ∀ γ ∈ Γ, ∃ β ∈ Γ₁, ι * pairing_condition_of_abs_det_le γ.1 = pairing_condition_of_abs_det_le β.1 * ι) (k : ℕ) (g : complex_coordinate_condition D₁.n ℝ → ℂ) (hg : g ∈ exists_local_analytic_test D₁ Γ₁ k) :
    (fun y => g (aeval_eq_zero_iff_of_prime_relation ι y)) ∈ exists_local_analytic_test D Γ (e * k) := by
  obtain ⟨-, hr, h, hX, -⟩ := hB
  have inj := complexified_mul_vec_injective_of_rank ι hr
  refine ⟨comp_mem_affine_pullback h inj hX hy (inj_on_base_coordinates hc coe D₁) hg.1, fun γ hγ y h_loc_20036 => ?_⟩
  obtain ⟨β, hβ, eβ⟩ := hc' γ hγ
  show g (aeval_eq_zero_iff_of_prime_relation ι (arithmeticAction_1 γ y)) = _ * g (aeval_eq_zero_iff_of_prime_relation ι y)
  rw [embedding_arithmetic_action eβ, hg.2 β hβ _ (hX y h_loc_20036), hd β γ (h_arg_7697 hβ) (hΓ hγ) eβ y h_loc_20036, ← pow_mul]

theorem matrix_submodule_of_extension (hc : Lie.bounded_convex_lie_chart_laws) (coe : Lie.matrix_extension_property) (mv : exists_multiplier_for_rebased_analytic_tests) (dt : smooth_coordinate_condition) : weighted_pullback_of_analytic_tests := by
  intro D D₁ ι N X h_loc_14320 h_arg_4347 hB
  have m : aeval_eq_zero_iff_of_prime_relation ι D.y₀ ∈ D₁.X := hB.2.2.2.1 _ (base_point_mem_2 D)
  obtain ⟨j₁, h_arg_4405, hj₁⟩ := mv D₁ _ m
  have hX' := rebase_domain_eq D₁ _ m
  have hB' : bounded_presentation_embedding D (rebase_presentation D₁ _ m) ι N X := by
    obtain ⟨a, b, c, d, e, f⟩ := hB
    exact ⟨a, b, c, fun y hy => hX' ▸ d y hy, e, f⟩
  have h_loc_16816 : valuative_differential_condition (rebase_presentation D₁ _ m) := by
    refine ⟨fun h0 => h_loc_14320.1 (real_injective_of_complexify_injective (complexified_mul_vec_injective_of_rank ι hB.2.1) ?_), h_arg_4347.2⟩
    have : aeval_eq_zero_iff_of_prime_relation ι (0 : complex_coordinate_condition D.n ℝ) = 0 := by simp [aeval_eq_zero_iff_of_prime_relation]
    rw [this]; exact h0
  obtain ⟨e, e0, en, dif_105⟩ := dt D (rebase_presentation D₁ _ m) ι N X h_loc_14320 h_loc_16816 hB' rfl
  refine ⟨e, fun y => j₁ (aeval_eq_zero_iff_of_prime_relation ι y), e0, en, fun y hy => h_arg_4405 _ (hB.2.2.2.1 y hy), ?_⟩
  intro Γ hΓ Γ₁ h_arg_7697 hc' k f hf
  have hf' := hj₁ Γ₁ h_arg_7697 k f hf
  have h_loc_10359 : Γ₁ ≤ (rebase_presentation D₁ _ m).norm_kronecker_eq_mul 3 := by rw [basepoint_change_group_eq]; exact h_arg_7697
  exact mem_level_of_intertwining hc coe hB' rfl dif_105 Γ hΓ Γ₁ h_loc_10359 hc' k _ hf'

def rational_block_linear_map {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ) :
    (Fin e → Fin n → ℚ) →ₗ[ℚ] (Fin n₁ → ℚ) :=
  ∑ a, (Matrix.mulVecLin (ω a * ι)).comp (LinearMap.proj a)

theorem block_action_eq_sum_mul_vec {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ)
    (v : Fin e → Fin n → ℚ) : rational_block_linear_map ι ω v = ∑ a, (ω a * ι) *ᵥ v a := by
  simp [rational_block_linear_map]

theorem adjoint_embedding_of_irreducible {n n₁ : ℕ} (L : IntegralLieBracket n) (L₁ : IntegralLieBracket n₁) (ι : Matrix (Fin n₁) (Fin n) ℚ) (hn : 0 < n)
    (h : ∀ x, ι * ad L ℚ x = ad L₁ ℚ (ι *ᵥ x) * ι)
    (cont_diff_at_smul_fderiv_apply : ∀ U : Submodule ℚ (Fin n → ℚ), (∀ x, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) → U = ⊥ ∨ U = ⊤)
    (sp : ⊤ ≤ Submodule.span ℚ {v | ∃ (ω : Matrix (Fin n₁) (Fin n₁) ℚ) (x : Fin n → ℚ),
      (∀ z, ω * ad L₁ ℚ z = ad L₁ ℚ z * ω) ∧ v = ω *ᵥ ι *ᵥ x}) :
    ∃ (e : ℕ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ), (∀ a z, ω a * ad L₁ ℚ z = ad L₁ ℚ z * ω a) ∧
      Function.Bijective (rational_block_linear_map ι ω) := by
  classical
  let P : ℕ → Prop := fun e => ∃ ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ,
    (∀ a z, ω a * ad L₁ ℚ z = ad L₁ ℚ z * ω a) ∧ Function.Injective (rational_block_linear_map ι ω)
  have bound : ∀ e, P e → e ≤ n₁ := by
    rintro e ⟨ω, -, hi⟩
    have := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi_fintype] at this
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    nlinarith
  have P0 : P 0 := ⟨Fin.elim0, fun a => Fin.elim0 a, fun u v _ => funext fun a => Fin.elim0 a⟩
  set e₀ := Nat.findGreatest P n₁ with he₀
  have period_lattice : P e₀ := Nat.findGreatest_spec (P := P) (Nat.zero_le n₁) P0
  obtain ⟨ω, hω, hi⟩ := period_lattice
  refine ⟨e₀, ω, hω, hi, ?_⟩
  rw [← LinearMap.range_eq_top]
  by_contra hR
  set R := LinearMap.range (rational_block_linear_map ι ω)
  have exists_ring_maps_with_nilpotent_images : ∀ (ω' : Matrix (Fin n₁) (Fin n₁) ℚ), (∀ z, ω' * ad L₁ ℚ z = ad L₁ ℚ z * ω') → ∀ x w,
      ad L₁ ℚ (ι *ᵥ x) *ᵥ ((ω' * ι) *ᵥ w) = (ω' * ι) *ᵥ (ad L ℚ x *ᵥ w) := by
    intro ω' hc x w
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, Matrix.mul_assoc, h]
  have h_mem_513 : ∀ x, ∀ r ∈ R, ad L₁ ℚ (ι *ᵥ x) *ᵥ r ∈ R := by
    rintro x _ ⟨v, rfl⟩
    refine ⟨fun a => ad L ℚ x *ᵥ v a, ?_⟩
    rw [block_action_eq_sum_mul_vec, block_action_eq_sum_mul_vec, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun a _ => (exists_ring_maps_with_nilpotent_images (ω a) (hω a) x (v a)).symm
  obtain ⟨ω', x₀, hc', hx₀⟩ : ∃ (ω' : Matrix (Fin n₁) (Fin n₁) ℚ) (x : Fin n → ℚ),
      (∀ z, ω' * ad L₁ ℚ z = ad L₁ ℚ z * ω') ∧ (ω' * ι) *ᵥ x ∉ R := by
    by_contra hno
    push_neg at hno
    apply hR
    refine eq_top_iff.2 (le_trans sp (Submodule.span_le.2 ?_))
    rintro _ ⟨ω', x, hc, rfl⟩
    have := hno ω' x hc
    rwa [Matrix.mulVec_mulVec] at *
  set K := Submodule.comap (Matrix.mulVecLin (ω' * ι)) R
  have hK : K = ⊥ ∨ K = ⊤ := cont_diff_at_smul_fderiv_apply K fun x y hy => by
    show (ω' * ι) *ᵥ (ad L ℚ x *ᵥ y) ∈ R
    rw [← exists_ring_maps_with_nilpotent_images ω' hc' x y]; exact h_mem_513 x _ hy
  have K0 : K = ⊥ := hK.resolve_right fun ht => hx₀ (show x₀ ∈ K by rw [ht]; trivial)
  have scaled_corrections_mem_valuation_subring : P (e₀ + 1) := by
    refine ⟨Fin.snoc ω ω', fun a => Fin.lastCases (by simpa using hc') (fun i => by simpa using hω i) a, ?_⟩
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v wed_100
    rw [block_action_eq_sum_mul_vec, Fin.sum_univ_castSucc] at wed_100
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at wed_100
    have hl : v (Fin.last e₀) ∈ K := by
      show (ω' * ι) *ᵥ v (Fin.last e₀) ∈ R
      have : (ω' * ι) *ᵥ v (Fin.last e₀) = rational_block_linear_map ι ω (fun a : Fin e₀ => -v a.castSucc) := by
        rw [block_action_eq_sum_mul_vec]
        simp only [Matrix.mulVec_neg, Finset.sum_neg_distrib]
        exact eq_neg_of_add_eq_zero_right wed_100
      rw [this]; exact LinearMap.mem_range_self _ _
    rw [K0, Submodule.mem_bot] at hl
    rw [hl, Matrix.mulVec_zero, add_zero] at wed_100
    have hc0 : (fun a : Fin e₀ => v a.castSucc) = 0 := hi (by rw [map_zero, block_action_eq_sum_mul_vec]; exact wed_100)
    funext a
    refine Fin.lastCases ?_ (fun i => ?_) a
    · exact hl
    · exact congrFun hc0 i
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self e₀) (bound _ scaled_corrections_mem_valuation_subring) scaled_corrections_mem_valuation_subring

theorem intertwine_block_columns {n n₁ e : ℕ} (W : Fin e → Matrix (Fin n₁) (Fin n) ℂ) (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : ∀ a, A₁ * W a = W a * A) :
    A₁ * Matrix.of (fun r (t : Fin n × Fin e) => W t.2 r t.1) =
      Matrix.of (fun r (t : Fin n × Fin e) => W t.2 r t.1) * Matrix.blockDiagonal (fun _ => A) := by
  classical
  ext r ⟨i, a⟩
  refine (congrFun (congrFun (hA a) r) i).trans (Eq.trans ?_ (Matrix.mul_apply (M := Matrix.of fun r (t : Fin n × Fin e) => W t.2 r t.1)).symm)
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

theorem dimension_eq_of_bijective {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ)
    (hb : Function.Bijective (rational_block_linear_map ι ω)) : e * n = n₁ := by
  have diagonal_exponent_le_add_one := LinearEquiv.finrank_eq (LinearEquiv.ofBijective (rational_block_linear_map ι ω) hb)
  rw [Module.finrank_pi_fintype] at diagonal_exponent_le_add_one
  simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at diagonal_exponent_le_add_one
  exact diagonal_exponent_le_add_one

theorem intertwine_complexified_family {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ)
    (hb : Function.Bijective (rational_block_linear_map ι ω)) (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ a, A₁ * (ω a * ι).map (Rat.castHom ℂ) = (ω a * ι).map (Rat.castHom ℂ) * A) : A₁.det = A.det ^ e := by
  classical
  let W : Fin e → Matrix (Fin n₁) (Fin n) ℂ := fun a => (ω a * ι).map (Rat.castHom ℂ)
  let MapComplexityBound : Matrix (Fin n₁) (Fin n × Fin e) ℚ := Matrix.of fun r t => (ω t.2 * ι) r t.1
  have hP : ∀ w, MapComplexityBound *ᵥ w = rational_block_linear_map ι ω (fun a i => w (i, a)) := by
    intro w; ext r
    rw [block_action_eq_sum_mul_vec, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, MapComplexityBound, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have card : Fintype.card (Fin n × Fin e) = Fintype.card (Fin n₁) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact dimension_eq_of_bijective ι ω hb
  let σ : Fin n × Fin e ≃ Fin n₁ := Fintype.equivOfCardEq card
  let Q : Matrix (Fin n₁) (Fin n₁) ℚ := MapComplexityBound.submatrix id σ.symm
  have polynomial_size_bound_of_real_parameter : Function.Injective Q.mulVec := by
    intro u v huv
    have hQ : ∀ u, Q *ᵥ u = MapComplexityBound *ᵥ (u ∘ σ) := by
      intro u; ext r
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.submatrix_apply, id, Function.comp]
      rw [← Equiv.sum_comp σ]
      simp only [Equiv.symm_apply_apply]
    rw [hQ, hQ, hP, hP] at huv
    have := hb.1 huv
    funext s
    have := congrFun (congrFun this (σ.symm s).2) (σ.symm s).1
    simpa using this
  have theta_relation_value : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 polynomial_size_bound_of_real_parameter)
  let projections_preserve_neg_eigenspace : Matrix (Fin n₁) (Fin n × Fin e) ℂ := Matrix.of fun r t => W t.2 r t.1
  let compact_domain_coordinate_bound : Matrix (Fin n × Fin e) (Fin n × Fin e) ℂ := Matrix.blockDiagonal fun _ => A
  have key : A₁ * projections_preserve_neg_eigenspace = projections_preserve_neg_eigenspace * compact_domain_coordinate_bound := intertwine_block_columns W A₁ A hA
  have one_sub_commutes_ad : projections_preserve_neg_eigenspace.submatrix id σ.symm = Q.map (Rat.castHom ℂ) := by
    ext r s; simp [projections_preserve_neg_eigenspace, W, Q, MapComplexityBound]
  have mul_106 : A₁ * projections_preserve_neg_eigenspace.submatrix id σ.symm = projections_preserve_neg_eigenspace.submatrix id σ.symm * compact_domain_coordinate_bound.submatrix σ.symm σ.symm := by
    calc A₁ * projections_preserve_neg_eigenspace.submatrix id σ.symm = (A₁ * projections_preserve_neg_eigenspace).submatrix id σ.symm := by
          rw [Matrix.submatrix_mul A₁ projections_preserve_neg_eigenspace id id σ.symm Function.bijective_id, Matrix.submatrix_id_id]
      _ = (projections_preserve_neg_eigenspace * compact_domain_coordinate_bound).submatrix id σ.symm := by rw [key]
      _ = _ := Matrix.submatrix_mul projections_preserve_neg_eigenspace compact_domain_coordinate_bound id σ.symm σ.symm σ.symm.bijective
  have h_ne_zero_984 : (projections_preserve_neg_eigenspace.submatrix id σ.symm).det ≠ 0 := by
    have hd := RingHom.map_det (Rat.castHom ℂ) Q
    rw [RingHom.mapMatrix_apply] at hd
    rw [one_sub_commutes_ad, ← hd]
    exact (theta_relation_value.map (Rat.castHom ℂ)).ne_zero
  have := congrArg Matrix.det mul_106
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_comm] at this
  exact mul_left_cancel₀ h_ne_zero_984 this

theorem commute_complex_ad {m : ℕ} (L : IntegralLieBracket m) (ω : Matrix (Fin m) (Fin m) ℚ) (hc : ∀ z, ω * ad L ℚ z = ad L ℚ z * ω)
    (W : complex_coordinate_condition m ℂ) : ω.map (Rat.castHom ℂ) * ad L ℂ W = ad L ℂ W * ω.map (Rat.castHom ℂ) := by
  have base : ∀ i, ω.map (Rat.castHom ℂ) * ad L ℂ (Pi.single i 1) = ad L ℂ (Pi.single i 1) * ω.map (Rat.castHom ℂ) := by
    intro i
    have e := congrArg (fun A => A.map (Rat.castHom ℂ)) (hc (Pi.single i 1))
    simp only [Matrix.map_mul, map_ad_1] at e
    have s1 : (fun j => (Rat.castHom ℂ) ((Pi.single i (1 : ℚ) : complex_coordinate_condition m ℚ) j)) = (Pi.single i 1 : complex_coordinate_condition m ℂ) := by
      ext j; by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    rw [s1] at e
    exact e
  rw [ad_eq_sum_smul_basis L W, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul, base]

def continuous_derivative_bound_1 : Prop := ∀ D₁ : IsHypersurfacePresentation, valuative_differential_condition D₁ → ∀ β ∈ D₁.norm_kronecker_eq_mul 3, ∀ ω : transform_compatible D₁.n ℚ,
  (∀ z, ω * ad D₁.L ℚ z = ad D₁.L ℚ z * ω) → pairing_condition_of_abs_det_le β.1 * ω = ω * pairing_condition_of_abs_det_le β.1

theorem integral_property_of_matrix_extension (hc : Lie.bounded_convex_lie_chart_laws) (coe : Lie.matrix_extension_property) (idempotent_fixed_of_congruence : continuous_derivative_bound_1) : smooth_coordinate_condition := by
  intro D D₁ ι N X h_loc_14320 h_arg_4347 hB hy
  obtain ⟨-, hr, h, hX, -, sp⟩ := hB
  have inj := complexified_mul_vec_injective_of_rank ι hr
  have hinj := inj_on_base_coordinates hc coe D₁
  have pos : ∀ E : IsHypersurfacePresentation, valuative_differential_condition E → 0 < E.n := by
    intro E affine_product_remainder_le
    by_contra h0
    apply affine_product_remainder_le.1
    funext i
    exact absurd i.2 (by omega)
  obtain ⟨e, ω, hω, hb⟩ := adjoint_embedding_of_irreducible D.L D₁.L ι (pos D h_loc_14320) h h_loc_14320.2 sp
  have hcard := dimension_eq_of_bijective ι ω hb
  have n0 := pos D h_loc_14320
  have n1 := pos D₁ h_arg_4347
  refine ⟨e, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0, zero_mul] at hcard; omega
    · exact h0
  · rw [← hcard]; exact Nat.le_mul_of_pos_right e n0
  intro β γ hβ hγ eβ y h_loc_20036
  have h_le_8613 : β.1.map (Int.cast : ℤ → ℂ) * complexify_matrix ι = complexify_matrix ι * γ.1.map (Int.cast : ℤ → ℂ) := by
    have e' : (ι * pairing_condition_of_abs_det_le γ.1).map (Rat.castHom ℂ) = (pairing_condition_of_abs_det_le β.1 * ι).map (Rat.castHom ℂ) := by rw [eβ]
    rw [Matrix.map_mul, Matrix.map_mul] at e'
    have map_zeta_ratio_inv_action : (pairing_condition_of_abs_det_le γ.1).map (Rat.castHom ℂ) = γ.1.map (Int.cast : ℤ → ℂ) := by ext a b; simp [multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le]
    have determinant_product_equations_of_fintype : (pairing_condition_of_abs_det_le β.1).map (Rat.castHom ℂ) = β.1.map (Int.cast : ℤ → ℂ) := by ext a b; simp [multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le]
    rw [map_zeta_ratio_inv_action, determinant_product_equations_of_fintype] at e'
    exact e'.symm
  unfold IsHypersurfacePresentation.automorphy_factor_pow_ne_zero_and_continuous
  rw [coordinate_difference_map h inj hX hy hinj h_loc_20036, hy]
  apply intertwine_complexified_family ι ω hb
  intro a
  set A₁ := D₁.exi_101 (aeval_eq_zero_iff_of_prime_relation ι D.y₀) * β.1.map (Int.cast : ℤ → ℂ) * D₁.e2 (complexify_matrix ι *ᵥ D.co D.y₀ y) * D₁.exi_101 (aeval_eq_zero_iff_of_prime_relation ι D.y₀) +
    (1 - D₁.exi_101 (aeval_eq_zero_iff_of_prime_relation ι D.y₀))
  have bounded_weighted_family_estimate : ∀ W : complex_coordinate_condition D₁.n ℂ, Commute ((ω a).map (Rat.castHom ℂ)) (ad D₁.L ℂ W) := fun W => commute_complex_ad D₁.L (ω a) (hω a) W
  have tendsto_of_completion_fixed : ∀ w, Commute ((ω a).map (Rat.castHom ℂ)) (D₁.exi_101 w) := by
    intro w; unfold IsHypersurfacePresentation.exi_101 IsHypersurfacePresentation.complex_structure_intertwine
    exact (((bounded_weighted_family_estimate _).smul_right I).add_right ((bounded_weighted_family_estimate _).pow_right 2)).smul_right _ |>.neg_right
  have h_loc_18659 : ∀ W, Commute ((ω a).map (Rat.castHom ℂ)) (D₁.e2 W) := by
    intro W; unfold IsHypersurfacePresentation.e2
    exact ((Commute.one_right _).add_right (bounded_weighted_family_estimate W)).add_right (((bounded_weighted_family_estimate W).pow_right 2).smul_right _)
  have cβ : Commute ((ω a).map (Rat.castHom ℂ)) (β.1.map (Int.cast : ℤ → ℂ)) := by
    have e1 := congrArg (fun A => A.map (Rat.castHom ℂ)) (idempotent_fixed_of_congruence D₁ h_arg_4347 β hβ (ω a) (hω a))
    simp only [Matrix.map_mul] at e1
    have determinant_product_equations_of_fintype : (pairing_condition_of_abs_det_le β.1).map (Rat.castHom ℂ) = β.1.map (Int.cast : ℤ → ℂ) := by ext a b; simp [multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le]
    rw [determinant_product_equations_of_fintype] at e1
    exact e1.symm
  have isa_101 : Commute ((ω a).map (Rat.castHom ℂ)) A₁ :=
    ((((tendsto_of_completion_fixed _).mul_right cβ).mul_right (h_loc_18659 _)).mul_right (tendsto_of_completion_fixed _)).add_right ((Commute.one_right _).sub_right (tendsto_of_completion_fixed _))
  have hj := annihilator_map_complement h (β.1.map (Int.cast : ℤ → ℂ)) (γ.1.map (Int.cast : ℤ → ℂ)) h_le_8613 D.y₀ (D.co D.y₀ y)
  rw [Matrix.map_mul, ← Matrix.mul_assoc, ← isa_101.eq, Matrix.mul_assoc, hj]
  exact (Matrix.mul_assoc _ _ _).symm

end finite_scale_index.indexed_polynomial_row
