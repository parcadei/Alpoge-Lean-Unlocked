import P.TwistedHolomorphicRepresentation_M92619
import P.ExistsLatticePreimageOfIntegralPairing_M65890

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple is_dependent_over_set Matrix

variable {g h k j n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
  {x z : V (Fin h)} {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {N Q' : V (Fin g) →ₗ[ℝ] V (Fin h)} {Q : V (Fin h) →ₗ[ℝ] V (Fin g)}
  {q : ℕ}

private theorem sym_integral_on_kernel (φ : V (Fin h) →ₗ[ℝ] ℝ) : ∃ x, ∀ c, sym x c = φ c := by
  refine ⟨(fun i => φ (0, Pi.single i 1), fun i => -φ (Pi.single i 1, 0)), fun c => ?_⟩
  have e : c = ∑ i, c.2 i • ((0, Pi.single i 1) : V (Fin h)) + ∑ i, c.1 i • (Pi.single i 1, 0) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_rhs => rw [e]
  simp only [map_add, map_sum, map_smul]
  simp [sym, dotProduct, mul_comm]

private theorem exists_nondegenerate_symmetric_pairing (hW : Adj_101 W) : ∃ J : V (Fin h) → V (Fin h),
    (∀ a, eve_101 W (J a) = Complex.I • eve_101 W a) ∧ (∀ a b, sym (J a) b = sym (J b) a) ∧
      ∀ a, sym (J a) a = 0 → a = 0 := by
  obtain ⟨P, hP⟩ := hW.exists_continuous_linear_equiv_uniformization
  obtain ⟨J, blo_104⟩ : ∃ J : V (Fin h) → V (Fin h), ∀ a, eve_101 W (J a) = Complex.I • eve_101 W a :=
    ⟨fun a => P.symm (Complex.I • P a), fun a => by rw [← hP, P.apply_symm_apply]⟩
  have im : ∀ a, (fun i => (eve_101 W a i).im) = W.map Complex.im *ᵥ a.1 := fun a => by
    rw [← im_mul_vec_real_1]
    funext i
    simp [eve_101, complex_of_rooted_direction_system]
  have re : ∀ a, (fun i => (eve_101 W a i).re) = W.map Complex.im *ᵥ (J a).1 := fun a => by
    rw [← im, blo_104]
    funext i
    simp
  have exists_equal_valuation_of_sum_eq_zero : ∀ a, J (J a) = -a := fun a => P.injective (by
    rw [map_neg, hP, blo_104, blo_104, smul_smul, Complex.I_mul_I, neg_one_smul])
  have form : ∀ a b, sym a b = a.1 ⬝ᵥ W.map Complex.im *ᵥ (J b).1 - b.1 ⬝ᵥ W.map Complex.im *ᵥ (J a).1 := by
    intro a b
    have e := congrArg Complex.re (dot_mulvec_comm_of_symmetric hW.1 (complex_of_rooted_direction_system a.1) (complex_of_rooted_direction_system b.1))
    rw [← re, ← re]
    simp only [eve_101, complex_of_rooted_direction_system, dotProduct, Complex.re_sum, Complex.re_ofReal_mul, Pi.add_apply, Complex.add_re,
      Complex.ofReal_re, mul_add, Finset.sum_add_distrib, sym] at e ⊢
    rw [e, Finset.sum_congr rfl fun i _ => mul_comm (a.2 i) (b.1 i)]
    ring
  have swap : ∀ x y : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ y = y ⬝ᵥ W.map Complex.im *ᵥ x := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hW.1.map _).eq, dotProduct_comm]
  have value : ∀ a b, sym (J a) b =
      (J a).1 ⬝ᵥ W.map Complex.im *ᵥ (J b).1 + b.1 ⬝ᵥ W.map Complex.im *ᵥ a.1 := fun a b => by
    rw [form, exists_equal_valuation_of_sum_eq_zero, Prod.fst_neg, mulVec_neg, dotProduct_neg, sub_neg_eq_add]
  refine ⟨J, blo_104, fun a b => by rw [value, value, swap, swap b.1], fun a e => ?_⟩
  rw [value, add_eq_zero_iff_of_nonneg (by simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg (J a).1)
    (by simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg a.1)] at e
  have zero : ∀ x : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ x = 0 → x = 0 := fun x k => by
    by_contra ne
    exact (hW.2.dotProduct_mulVec_pos ne).ne' (by simpa using k)
  refine P.map_eq_zero_iff.1 (funext fun i => Complex.ext ?_ ?_)
  · simpa [hP, zero _ e.1] using congrFun (re a) i
  · simpa [hP, zero _ e.2] using congrFun (im a) i

private theorem exists_orbit_matrix_intertwiner (hW : Adj_101 W) {J : V (Fin g) → V (Fin g)} {J' : V (Fin h) → V (Fin h)}
    (blo_104 : ∀ a, eve_101 Ω (J a) = Complex.I • eve_101 Ω a) (hJ' : ∀ a, eve_101 W (J' a) = Complex.I • eve_101 W a)
    (hN : ∃ M : Matrix _ _ ℂ, ∀ a, eve_101 W (N a) = M *ᵥ eve_101 Ω a) (a : V (Fin g)) : N (J a) = J' (N a) := by
  obtain ⟨P, hP⟩ := hW.exists_continuous_linear_equiv_uniformization
  obtain ⟨M, hM⟩ := hN
  exact P.injective (by rw [hP, hM, blo_104, hJ', hM, mulVec_smul])

theorem eq_of_sym_eq (e : ∀ a, sym x a = sym z a) : x = z := by
  ext i
  · simpa [sym, dotProduct, Pi.single_apply] using e (0, Pi.single i 1)
  · simpa [sym, dotProduct, Pi.single_apply] using e (Pi.single i 1, 0)

theorem integral_period_endomorphism_zero : IntegralPeriodEndomorphism W 0 := by
  refine ⟨⟨0, fun a => ?_⟩, fun _ => ⟨0, lattice_embedding_zero.symm⟩⟩
  funext i
  simp [eve_101, complex_of_rooted_direction_system, mulVec, dotProduct]

theorem IntegralPeriodEndomorphism.comp (wed_100 : IntegralPeriodEndomorphism W v) (hw : IntegralPeriodEndomorphism W w) : IntegralPeriodEndomorphism W (v ∘ₗ w) := by
  obtain ⟨M, hM⟩ := wed_100.complex
  obtain ⟨M', hM'⟩ := hw.complex
  refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
  obtain ⟨m, e⟩ := hw.integral l
  rw [LinearMap.comp_apply, e]
  exact wed_100.integral m

theorem IntegralPeriodEndomorphism.exists_pairing_multiple (wed_100 : IntegralPeriodEndomorphism W v) (hW : Adj_101 W) :
    ∃ w, IntegralPeriodEndomorphism W w ∧ ∀ a c, sym (w a) c = sym a (v c) := by
  choose u hu using fun a : V (Fin h) => sym_integral_on_kernel
    { toFun c := sym a (v c)
      map_add' c d := by rw [map_add, sym_add_right_1]
      map_smul' t c := by rw [map_smul, sym_smul_right_2]; rfl }
  replace hu : ∀ a c, sym (u a) c = sym a (v c) := hu
  let w : V (Fin h) →ₗ[ℝ] V (Fin h) :=
    { toFun := u
      map_add' a b := eq_of_sym_eq fun c => by rw [sym_add_left_2, hu, hu, hu, sym_add_left_2]
      map_smul' t a := eq_of_sym_eq fun c => by rw [sym_smul_left, hu, hu, sym_smul_left]; rfl }
  refine ⟨w, ⟨?_, fun l => exists_lattice_preimage_of_integral_pairings fun m => ?_⟩, hu⟩
  · obtain ⟨J, blo_104, symm, -⟩ := exists_nondegenerate_symmetric_pairing hW
    obtain ⟨P, hP⟩ := hW.exists_continuous_linear_equiv_uniformization
    have comm : ∀ a, w (J a) = J (w a) := fun a => eq_of_sym_eq fun c => by
      change sym (u _) _ = sym (J (u a)) c
      rw [hu, symm, ← exists_orbit_matrix_intertwiner hW blo_104 blo_104 wed_100.complex, sym_skew, ← hu, ← sym_skew, symm]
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
    exact ⟨_, by rw [sym_skew]; change -sym (u _) _ = _; rw [hu, e, ← sym_skew, sym_lattice_embedding]⟩

theorem ComplexTorusAction.CompatibleTorusMaps.exists_pairing_multiple (r : X.CompatibleTorusMaps W N Q' Q q n) : IntegralPeriodEndomorphism W (N ∘ₗ Q) ∧
    ∃ w, IntegralPeriodEndomorphism W w ∧ (∀ a c, sym (w a) c = sym a (N (Q c))) ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ a, N (Q (w (N a))) = m • N a := by
  have exists_matrix_of_integral_pairing : IntegralPeriodEndomorphism W (N ∘ₗ Q) := by
    obtain ⟨M, hM⟩ := r.exists_bounded_rational_representation.1.1
    obtain ⟨M', hM'⟩ := r.exists_bounded_rational_representation.2.2.1
    refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
    obtain ⟨m, hm, e⟩ := r.exists_theta_mem_mul_with_smul_identity l
    rw [LinearMap.comp_apply, e]
    exact r.lie_comparison_of_sequence_inclusion m hm
  obtain ⟨w, hw, adj⟩ := exists_matrix_of_integral_pairing.exists_pairing_multiple r.exi_130
  have e : ∀ a, w (N a) = Q' a := fun a => eq_of_sym_eq fun c => by
    rw [adj, LinearMap.comp_apply, r.pullback, r.adjoint]
  refine ⟨exists_matrix_of_integral_pairing, w, hw, adj, ?_⟩
  obtain rfl | n₀ := eq_or_ne n 0
  · obtain ⟨J, blo_104, -⟩ := exists_nondegenerate_symmetric_pairing X.exi_130
    obtain ⟨J', hJ', -, pos⟩ := exists_nondegenerate_symmetric_pairing r.exi_130
    have zero : ∀ a, Q' a = 0 := fun a => pos _ (by
      rw [← exists_orbit_matrix_intertwiner r.exi_130 blo_104 hJ' r.exists_bounded_rational_representation.2.1.1, r.adjoint, r.square]
      simp [sym])
    refine ⟨1, one_ne_zero, fun a => ?_⟩
    obtain rfl : a = 0 := eq_of_sym_eq fun c => by
      have := r.adjoint a (N c)
      rw [zero, r.retract] at this
      simpa [sym, r.ne_zero] using this.symm
    simp
  · exact ⟨n, n₀, fun a => by rw [e, r.square, map_nsmul]⟩

end NumberFieldEmbeddings_1
