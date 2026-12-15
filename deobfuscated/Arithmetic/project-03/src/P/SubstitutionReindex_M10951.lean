import P.ScaledBallMeanLeIntegral_M52004
import P.ExistsUniformTraceBound_M06476
import P.WittCoordinateLift_M82723
import P.TrdegOfIndependentCoordinatePolynomial_M73764
import P.MemOfCoordinateExtension_M12673

namespace PlaneCurveParametrizationData

open int_106 is_dependent_over_set ComplexArithmetic.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : Equ_100} [NumberField M] {E : ℚ → Alg_100} {θ : auxiliary_index_type n → Alg_100}
  {Φ : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type n ⧸ NondegenerateAdjointRepresentation n)} {e : Alg_100 →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (auxiliary_index_type n)} {R : Finset (auxiliary_index_type n)} {F : V n → ℂ}
section
open Complex

theorem compatible_positive_complex_structure (h : Adj_101 Ω) : ∃ J : V n → V n, (∀ a, eve_101 Ω (J a) = Complex.I • eve_101 Ω a) ∧
    (∀ a b, sym (J a) (J b) = sym a b ∧ sym (J a) b = sym (J b) a) ∧
      ∀ a ≠ 0, 0 < sym (J a) a := by
  obtain ⟨E, hE⟩ := h.exists_continuous_linear_equiv_uniformization
  choose J blo_104 using fun a => E.surjective (Complex.I • eve_101 Ω a)
  rw [hE] at blo_104
  have d := pairing_eq_dot_product_add h.1
  have im : ∀ a b : V n, (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω b).im = a.1 ⬝ᵥ Ω.map im *ᵥ b.1 := fun a b => by
    rw [imaginary_part_real_dot_product, ← im_mul_vec_real_1]
    simp [eve_101, complex_of_rooted_direction_system]
  refine ⟨J, blo_104, fun a b => ?_, fun a ha => ?_⟩
  · have e₁ := d (J a) (J b)
    have e₂ := d (J a) b
    have e₃ := d (J b) a
    simp only [blo_104, dotProduct_smul, smul_eq_mul] at e₁ e₂ e₃
    have : (sym (J a) (J b) : ℂ) = sym a b + Complex.I * (sym (J a) b - sym (J b) a) := by
      linear_combination -e₁ + Complex.I * e₂ - Complex.I * e₃ + d a b +
        (complex_of_rooted_direction_system b.1 ⬝ᵥ eve_101 Ω a - complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω b) * I_mul_I
    exact ⟨by simpa using congrArg Complex.re this, by simpa [sub_eq_zero] using (congrArg Complex.im this).symm⟩
  · have e₁ := congrArg Complex.re (d (J a) a)
    have e₂ := im (J a) (J a)
    simp only [blo_104, dotProduct_smul, smul_eq_mul, add_re, I_mul_re, I_mul_im, ofReal_re, im] at e₁ e₂
    have p := fun x => h.2.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at p
    refine (add_nonneg (p a.1) (p (J a).1)).lt_of_ne' (fun q => ha ?_) |>.trans_eq (by linarith)
    have z : ∀ x : n → ℝ, x ⬝ᵥ Ω.map Complex.im *ᵥ x = 0 → x = 0 := fun x e => by_contra fun n =>
      (h.2.dotProduct_mulVec_pos n).ne' e
    have a1 := z a.1 (by linarith [p a.1, p (J a).1])
    have a2 := z (J a).1 (by linarith [p a.1, p (J a).1])
    refine Prod.ext a1 (funext fun i => ?_)
    have := (congrArg (fun v => (v i).im) (blo_104 a)).symm
    simpa [eve_101, a1, a2, complex_of_rooted_direction_system, mulVec, dotProduct] using this

variable (Ω) in
noncomputable def operator_matrix (T : V n → V n) : Matrix n n ℂ :=
  (Matrix.of fun j => eve_101 Ω (T (Pi.single j 1, 0)))ᵀ

variable (Ω) in
noncomputable def operator_matrix_1 (T : V n → V n) : Matrix n n ℂ :=
  (Matrix.of fun j => eve_101 Ω (T (0, Pi.single j 1)))ᵀ

omit [DecidableEq n] in
theorem bijective_of_preserves_symplectic_form {T : V n →ₗ[ℝ] V n} (hs : ∀ a b, sym (T a) (T b) = sym a b) :
    Function.Bijective T := by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))
  exact ⟨this, LinearMap.injective_iff_surjective.1 this⟩

theorem scale_estimate_transform (h : Adj_101 Ω) {T₀ : V n →ₗ[ℝ] V n} (k : ∀ a b, sym (T₀ a) (T₀ b) = sym a b) :
    (operator_matrix_1 Ω T₀).det ≠ 0 ∧ Adj_101 ((operator_matrix_1 Ω T₀)⁻¹ * operator_matrix Ω T₀) ∧
      ∀ a, eve_101 Ω (T₀ a) = operator_matrix_1 Ω T₀ *ᵥ eve_101 ((operator_matrix_1 Ω T₀)⁻¹ * operator_matrix Ω T₀) a := by
  obtain ⟨T, rfl⟩ : ∃ T : V n ≃ₗ[ℝ] V n, T₀ = T := ⟨.ofBijective T₀ (bijective_of_preserves_symplectic_form k), rfl⟩
  replace k : ∀ a b, sym (T a) (T b) = sym a b := k
  obtain ⟨J, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := compatible_positive_complex_structure h
  obtain ⟨E, hE⟩ := h.exists_continuous_linear_equiv_uniformization
  let φ := T.trans E.toLinearEquiv
  have h_loc_24077 : ∀ a, φ a = eve_101 Ω (T a) := fun a => congrFun hE _
  let K := fun a => T.symm (J (T a))
  have φK : ∀ a, φ (K a) = Complex.I • φ a := fun a => by rw [h_loc_24077, h_loc_24077, T.apply_symm_apply, derivation_coordinate_eq_sum]
  have k' : ∀ a b, sym (T.symm a) b = sym a (T b) := fun a b => by
    rw [← k, T.apply_symm_apply]
  have mul_106 : ∀ a b, sym (K a) (K b) = sym a b ∧ sym (K a) b = sym (K b) a := fun a b =>
    ⟨by rw [k', T.apply_symm_apply, (deriv_eq_sub_base_value _ _).1, k], by rw [k', k', (deriv_eq_sub_base_value _ _).2]⟩
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ a ≠ 0, 0 < sym (K a) a := fun a ha => k' _ _ ▸ tensor_valuation_bound _ (by simpa using ha)
  have e : ∀ a : V n, φ a = operator_matrix Ω T.toLinearMap *ᵥ complex_of_rooted_direction_system a.1 + operator_matrix_1 Ω T.toLinearMap *ᵥ complex_of_rooted_direction_system a.2 :=
    fun a => by
      conv_lhs => rw [show a = ∑ i, a.1 i • (Pi.single i 1, 0) + ∑ i, a.2 i • (0, Pi.single i 1) by
        ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
      simp only [map_add, map_sum, map_smul]
      simp only [h_loc_24077]
      ext i
      simp [operator_matrix, operator_matrix_1, mulVec, dotProduct, complex_of_rooted_direction_system, mul_comm]
  generalize operator_matrix Ω T.toLinearMap = A, operator_matrix_1 Ω T.toLinearMap = N at e ⊢
  have c0 : complex_of_rooted_direction_system (0 : n → ℝ) = 0 := AnalyticDifferentials.valuation_estimate_zero
  have u : IsUnit N := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero N.mulVecLin).2
    fun v q => by
      have s : v = complex_of_rooted_direction_system (fun i => (v i).re) + Complex.I • complex_of_rooted_direction_system fun i => (v i).im := by
        ext i
        simp [complex_of_rooted_direction_system, mul_comm Complex.I]
      generalize (fun i => (v i).re) = x, (fun i => (v i).im) = y at s
      subst s
      have z : (0, x) + K (0, y) = 0 := φ.map_eq_zero_iff.1 (by
        rw [map_add, φK, e, e]
        simpa [c0, mulVec_add, mulVec_smul] using q)
      have frame_residual : ((0, y) : V n) = 0 := by_contra fun m => (ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ m).ne' (by
        rw [eq_neg_of_add_eq_zero_right z]
        simp [sym])
      obtain rfl : y = 0 := congrArg Prod.snd frame_residual
      simp only [mulVecLin_apply, c0, smul_zero, add_zero] at q ⊢
      have : φ (0, x) = 0 := by rw [e, c0, mulVec_zero, zero_add, q]
      rw [show x = 0 from congrArg Prod.snd (φ.map_eq_zero_iff.1 this), c0])
  have u' := (isUnit_iff_isUnit_det _).1 u
  have p : ∀ a, N *ᵥ eve_101 (N⁻¹ * A) a = φ a := fun a => by
    rw [eve_101, mulVec_add, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u', e]
  generalize N⁻¹ * A = W at p
  have w : ∀ x, K (0, W.map im *ᵥ x) = (x, -(W.map Complex.re *ᵥ x)) := fun x =>
    φ.injective (by
      rw [φK, ← p, ← p, ← mulVec_smul]
      congr 1
      ext i
      apply Complex.ext <;> simp [eve_101, complex_of_rooted_direction_system, mulVec, dotProduct])
  have s1 : ∀ i j, (W i j).re = (W j i).re ∧ (W i j).im = (W j i).im := fun i j => by
    have := mul_106 (0, W.map im *ᵥ Pi.single i 1) (0, W.map im *ᵥ Pi.single j 1)
    simp only [w] at this
    simpa [sym, sub_eq_zero, neg_add_eq_zero] using this
  refine ⟨u'.ne_zero, ⟨Matrix.ext fun i j => Complex.ext (s1 j i).1 (s1 j i).2,
    .of_dotProduct_mulVec_pos (Matrix.ext fun i j => by simpa using (s1 j i).2) fun x hx => ?_⟩,
    fun a => (h_loc_24077 a).symm.trans (p a).symm⟩
  have := ad_mul_vec_eq_inclusion_mul_ad_mul_projection (0, W.map im *ᵥ x) fun q => hx (by
    have := w x
    rw [q] at this
    have z : φ (K 0) = 0 := by rw [φK, map_zero, smul_zero]
    rw [φ.map_eq_zero_iff.1 z] at this
    exact (congrArg Prod.fst this).symm)
  rw [w] at this
  simpa [sym] using this

end

omit [Fintype n] [DecidableEq n] in
theorem reindex_add_1 (a b : auxiliary_index_type n) : chain_of_injective_reindexing (a + b) = chain_of_injective_reindexing a + chain_of_injective_reindexing b := by ext <;> simp [chain_of_injective_reindexing]

omit [DecidableEq n] in
theorem substitution_reindex (a b : auxiliary_index_type n) : sym (chain_of_injective_reindexing a) (chain_of_injective_reindexing b) = auxiliary_polynomial_substitution_1 a b := by simp [sym, auxiliary_polynomial_substitution_1, chain_of_injective_reindexing, dotProduct]

theorem dense_range_reindexing : DenseRange (chain_of_injective_reindexing : auxiliary_index_type n → V n) :=
  dense_rat.mono fun _ => IntegralPolynomials_4.exists_preimage_of_is_rat

theorem exists_symplectic_extension {T : auxiliary_index_type n ≃ₗ[ℚ] auxiliary_index_type n} (h : ∀ a b, auxiliary_polynomial_substitution_1 (T a) (T b) = auxiliary_polynomial_substitution_1 a b) :
    ∃ T' : V n →L[ℝ] V n, (∀ a, T' (chain_of_injective_reindexing a) = chain_of_injective_reindexing (T a)) ∧ ∀ a b, sym (T' a) (T' b) = sym a b := by
  let r : auxiliary_index_type n →ₗ[ℚ] V n := (AddMonoidHom.mk' chain_of_injective_reindexing reindex_add_1).toRatLinearMap
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T' := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => chain_of_injective_reindexing (T (b' i)))
  have e : ∀ a, T' (chain_of_injective_reindexing a) = chain_of_injective_reindexing (T a) := LinearMap.congr_fun (b'.ext
    (f₁ := (T'.toLinearMap.restrictScalars ℚ).comp r) (f₂ := r.comp T.toLinearMap) fun i => by
      have : chain_of_injective_reindexing (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [chain_of_injective_reindexing, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (chain_of_injective_reindexing (b' i)) = _
      rw [this, b.constr_basis]
      rfl)
  refine ⟨T', e, fun x y => dense_range_reindexing.induction_on₂ (p := fun x y => sym (T' x) (T' y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => ?_) x y⟩
  rw [e, e, substitution_reindex, substitution_reindex, h]

end PlaneCurveParametrizationData
