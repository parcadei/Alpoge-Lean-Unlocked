import P.ExistsNonzeroMaximalMinor_M40721
import P.IntegralThetaFamily_M57593
import P.ExistsNormalizedGenericPoint_M31616

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {h : ℕ} (W : Matrix (Fin h) (Fin h) ℂ)

noncomputable def period_lattice_term (κ : ℂ) (k : ℕ) (z : period_coordinate_space (Fin h)) (l : (Fin h →
    ℤ) × (Fin h → ℤ)) : ℂ :=
  κ * stable_of_integral_pairing 1 (torsion_card_le_degree_pow k l) (theta_value_1 W) z

structure IntegralPeriodEndomorphism (v : period_coordinate_space (Fin h) →ₗ[ℝ] period_coordinate_space (Fin h)) : Prop where
  complex : ∃ M : Matrix _ _ ℂ, ∀ a, period_vector W (v a) = M *ᵥ period_vector W a
  integral : ∀ l, ∃ m, v (period_lattice_vector l) = period_lattice_vector m

structure TwistedHolomorphicRepresentation (R : Subring ℂ) (r t : ℕ) (B : period_coordinate_space (Fin h) → period_coordinate_space (Fin h) →
    ℝ) (F : period_coordinate_space (Fin h) → ℂ) : Prop where
  integral_of_derivation_valuation_bounds : ∃ (v : period_coordinate_space (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ), Differentiable ℂ f ∧
    (∀ a, F a = complex_phase (v a ⬝ᵥ period_vector W a) * f (period_vector W a)) ∧ ∀ a b,
      v a ⬝ᵥ period_vector W b = v b ⬝ᵥ period_vector W a + B a b
  period : ∀ l x, complex_phase (B (r ^ 2 • period_lattice_vector l) x) * F (x + r ^ 2 • period_lattice_vector l) =
    ((-1) ^ (l.1 ⬝ᵥ l.2)) ^ t * F x
  value : ∀ (i : ℕ) l, F (torsion_card_le_degree_pow (r ^ i) l) ∈ R

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g h k j n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ}
    {R : Subring ℂ}
  {x z : period_coordinate_space (Fin h)} {B B' : period_coordinate_space (Fin h) → period_coordinate_space (Fin h) →
    ℝ} {F G : period_coordinate_space (Fin h) → ℂ} {v w : period_coordinate_space (Fin h) →ₗ[ℝ] period_coordinate_space (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {N Q' : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space
    (Fin h)} {Q : period_coordinate_space (Fin h) →ₗ[ℝ] period_coordinate_space (Fin g)}
  {q : ℕ}

private theorem real_pairing_integral_of_mem_ker (φ : period_coordinate_space (Fin h) →ₗ[ℝ] ℝ) :
    ∃ x, ∀ c, real_pairing x c = φ c := by
  refine ⟨(fun i => φ (0, Pi.single i 1), fun i => -φ (Pi.single i 1, 0)), fun c => ?_⟩
  have e : c = ∑ i, c.2 i • ((0, Pi.single i 1) : period_coordinate_space (Fin h)) + ∑ i, c.1 i • (Pi.single i 1,
    0) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_rhs => rw [e]
  simp only [map_add, map_sum, map_smul]
  simp [real_pairing, dotProduct, mul_comm]

private theorem exists_nondegenerate_symmetric_pairing (hW : is_period_matrix W) :
    ∃ J : period_coordinate_space (Fin h) → period_coordinate_space (Fin h),
    (∀ a, period_vector W (J a) = Complex.I • period_vector W a) ∧
      (∀ a b, real_pairing (J a) b = real_pairing (J b) a) ∧
      ∀ a, real_pairing (J a) a = 0 → a = 0 := by
  obtain ⟨P, hP⟩ := hW.exists_period_linear_equiv
  obtain ⟨J, blo_104⟩ : ∃ J : period_coordinate_space (Fin h) → period_coordinate_space (Fin h), ∀ a,
    period_vector W (J a) = Complex.I • period_vector W a :=
    ⟨fun a => P.symm (Complex.I • P a), fun a => by rw [← hP, P.apply_symm_apply]⟩
  have im : ∀ a, (fun i => (period_vector W a i).im) = W.map Complex.im *ᵥ a.1 := fun a => by
    rw [← im_mul_vec_complexify]
    funext i
    simp [period_vector, complexify_vector_1]
  have re : ∀ a, (fun i => (period_vector W a i).re) = W.map Complex.im *ᵥ (J a).1 := fun a => by
    rw [← im, blo_104]
    funext i
    simp
  have exists_equal_valuation_of_sum_eq_zero : ∀ a, J (J a) = -a := fun a => P.injective (by
    rw [map_neg, hP, blo_104, blo_104, smul_smul, Complex.I_mul_I, neg_one_smul])
  have form : ∀ a b, real_pairing a b = a.1 ⬝ᵥ W.map Complex.im *ᵥ
    (J b).1 - b.1 ⬝ᵥ W.map Complex.im *ᵥ (J a).1 := by
    intro a b
    have e := congrArg Complex.re (dot_mul_vec_comm_of_symm hW.1 (complexify_vector_1 a.1)
      (complexify_vector_1 b.1))
    rw [← re, ← re]
    simp only [period_vector, complexify_vector_1, dotProduct, Complex.re_sum, Complex.re_ofReal_mul,
      Pi.add_apply, Complex.add_re,
      Complex.ofReal_re, mul_add, Finset.sum_add_distrib, real_pairing] at e ⊢
    rw [e, Finset.sum_congr rfl fun i _ => mul_comm (a.2 i) (b.1 i)]
    ring
  have swap : ∀ x y : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ y = y ⬝ᵥ W.map Complex.im *ᵥ x :=
    fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hW.1.map _).eq, dotProduct_comm]
  have value : ∀ a b, real_pairing (J a) b =
      (J a).1 ⬝ᵥ W.map Complex.im *ᵥ (J b).1 + b.1 ⬝ᵥ W.map Complex.im *ᵥ a.1 := fun a b => by
    rw [form, exists_equal_valuation_of_sum_eq_zero, Prod.fst_neg, mulVec_neg, dotProduct_neg, sub_neg_eq_add]
  refine ⟨J, blo_104, fun a b => by rw [value, value, swap, swap b.1], fun a e => ?_⟩
  rw [value, add_eq_zero_iff_of_nonneg (by
    simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg (J a).1)
    (by simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg a.1)] at e
  have zero : ∀ x : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ x = 0 → x = 0 := fun x k => by
    by_contra ne
    exact (hW.2.dotProduct_mulVec_pos ne).ne' (by simpa using k)
  refine P.map_eq_zero_iff.1 (funext fun i => Complex.ext ?_ ?_)
  · simpa [hP, zero _ e.1] using congrFun (re a) i
  · simpa [hP, zero _ e.2] using congrFun (im a) i

private theorem exists_orbit_matrix_intertwiner (hW : is_period_matrix W) {J : period_coordinate_space (Fin g) →
    period_coordinate_space (Fin g)} {J' : period_coordinate_space (Fin h) → period_coordinate_space (Fin h)}
    (blo_104 : ∀ a, period_vector Ω (J a) = Complex.I • period_vector Ω a) (hJ' : ∀ a,
      period_vector W (J' a) = Complex.I • period_vector W a)
    (hN : ∃ M : Matrix _ _ ℂ, ∀ a, period_vector W (N a) = M *ᵥ period_vector Ω a)
      (a : period_coordinate_space (Fin g)) : N (J a) = J' (N a) := by
  obtain ⟨P, hP⟩ := hW.exists_period_linear_equiv
  obtain ⟨M, hM⟩ := hN
  exact P.injective (by rw [hP, hM, blo_104, hJ', hM, mulVec_smul])

theorem real_pairing_ext (e : ∀ a, real_pairing x a = real_pairing z a) : x = z := by
  ext i
  · simpa [real_pairing, dotProduct, Pi.single_apply] using e (0, Pi.single i 1)
  · simpa [real_pairing, dotProduct, Pi.single_apply] using e (Pi.single i 1, 0)

theorem integral_period_endomorphism_zero : IntegralPeriodEndomorphism W 0 := by
  refine ⟨⟨0, fun a => ?_⟩, fun _ => ⟨0, period_lattice_vector_zero.symm⟩⟩
  funext i
  simp [period_vector, complexify_vector_1, mulVec, dotProduct]

theorem IntegralPeriodEndomorphism.comp (wed_100 : IntegralPeriodEndomorphism W v) (hw : IntegralPeriodEndomorphism W w) :
    IntegralPeriodEndomorphism W (v ∘ₗ w) := by
  obtain ⟨M, hM⟩ := wed_100.complex
  obtain ⟨M', hM'⟩ := hw.complex
  refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
  obtain ⟨m, e⟩ := hw.integral l
  rw [LinearMap.comp_apply, e]
  exact wed_100.integral m

theorem IntegralPeriodEndomorphism.exists_pairing_multiple (wed_100 : IntegralPeriodEndomorphism W v) (hW : is_period_matrix W) :
    ∃ w, IntegralPeriodEndomorphism W w ∧ ∀ a c, real_pairing (w a) c = real_pairing a (v c) := by
  choose u hu using fun a : period_coordinate_space (Fin h) => real_pairing_integral_of_mem_ker
    { toFun c := real_pairing a (v c)
      map_add' c d := by rw [map_add, real_pairing_add_right_1]
      map_smul' t c := by rw [map_smul, real_pairing_smul_right_2]; rfl }
  replace hu : ∀ a c, real_pairing (u a) c = real_pairing a (v c) := hu
  let w : period_coordinate_space (Fin h) →ₗ[ℝ] period_coordinate_space (Fin h) :=
    { toFun := u
      map_add' a b := real_pairing_ext fun c => by
        rw [real_pairing_add_left, hu, hu, hu, real_pairing_add_left]
      map_smul' t a := real_pairing_ext fun c => by
        rw [real_pairing_smul_left_1, hu, hu, real_pairing_smul_left_1]; rfl }
  refine ⟨w, ⟨?_, fun l => exists_lattice_vector_of_integral_pairing fun m => ?_⟩, hu⟩
  · obtain ⟨J, blo_104, symm, -⟩ := exists_nondegenerate_symmetric_pairing hW
    obtain ⟨P, hP⟩ := hW.exists_period_linear_equiv
    have comm : ∀ a, w (J a) = J (w a) := fun a => real_pairing_ext fun c => by
      change real_pairing (u _) _ = real_pairing (J (u a)) c
      rw [hu, symm, ← exists_orbit_matrix_intertwiner hW blo_104 blo_104 wed_100.complex, real_pairing_skew_2, ← hu,
        ← real_pairing_skew_2, symm]
    have unit : ∀ y, P (w (P.symm (Complex.I • y))) = Complex.I • P (w (P.symm y)) := fun y => by
      have : P.symm (Complex.I • y) = J (P.symm y) := P.injective (by
        rw [P.apply_symm_apply, hP, blo_104, ← hP, P.apply_symm_apply])
      rw [this, comm, hP, blo_104]
    let T : (Fin h → ℂ) →ₗ[ℂ] (Fin h → ℂ) :=
      { toFun y := P (w (P.symm y))
        map_add' y y' := by simp only [map_add]
        map_smul' t y := by
          have e : ∀ y : Fin h → ℂ, t • y = t.re • y + t.im • Complex.I • y := fun y => by
            rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
          simp only [RingHom.id_apply, e, map_add, map_smul, unit] }
    refine ⟨LinearMap.toMatrix' T, fun a => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, ← hP]
    simp [T]
  · obtain ⟨m', e⟩ := wed_100.integral m
    exact ⟨_, by rw [real_pairing_skew_2]; change -real_pairing (u _) _ = _; rw [hu, e,
      ← real_pairing_skew_2,  real_pairing_period_vectors]⟩

theorem ComplexTorusAction.CompatibleTorusMaps.exists_pairing_multiple (r : X.CompatibleTorusMaps W N Q' Q q n) :
    IntegralPeriodEndomorphism W (N ∘ₗ Q) ∧
    ∃ w, IntegralPeriodEndomorphism W w ∧ (∀ a c, real_pairing (w a) c = real_pairing a (N (Q c))) ∧
      ∃ m : ℕ, m ≠ 0 ∧ ∀ a, N (Q (w (N a))) = m • N a := by
  have exists_matrix_of_integral_pairing : IntegralPeriodEndomorphism W (N ∘ₗ Q) := by
    obtain ⟨M, hM⟩ := r.exists_bounded_rational_representation.1.1
    obtain ⟨M', hM'⟩ := r.exists_bounded_rational_representation.2.2.1
    refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
    obtain ⟨m, hm, e⟩ := r.exists_theta_mem_mul_with_smul_identity l
    rw [LinearMap.comp_apply, e]
    exact r.lie_comparison_of_sequence_inclusion m hm
  obtain ⟨w, hw, adj⟩ := exists_matrix_of_integral_pairing.exists_pairing_multiple r.exi_130
  have e : ∀ a, w (N a) = Q' a := fun a => real_pairing_ext fun c => by
    rw [adj, LinearMap.comp_apply, r.pullback, r.adjoint]
  refine ⟨exists_matrix_of_integral_pairing, w, hw, adj, ?_⟩
  obtain rfl | n₀ := eq_or_ne n 0
  · obtain ⟨J, blo_104, -⟩ := exists_nondegenerate_symmetric_pairing X.exi_130
    obtain ⟨J', hJ', -, pos⟩ := exists_nondegenerate_symmetric_pairing r.exi_130
    have zero : ∀ a, Q' a = 0 := fun a => pos _ (by
      rw [← exists_orbit_matrix_intertwiner r.exi_130 blo_104 hJ' r.exists_bounded_rational_representation.2.1.1, r.adjoint, r.square]
      simp [real_pairing])
    refine ⟨1, one_ne_zero, fun a => ?_⟩
    obtain rfl : a = 0 := real_pairing_ext fun c => by
      have := r.adjoint a (N c)
      rw [zero, r.retract] at this
      simpa [real_pairing, r.ne_zero] using this.symm
    simp
  · exact ⟨n, n₀, fun a => by rw [e, r.square, map_nsmul]⟩

end NumberFieldEmbeddings_1

end
