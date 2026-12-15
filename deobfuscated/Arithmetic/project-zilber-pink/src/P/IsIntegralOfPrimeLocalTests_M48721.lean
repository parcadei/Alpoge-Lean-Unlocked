import P.LinearFactorPowDvdOfWeightGap_M27517

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.ProjectiveVarieties_1
open Matrix finite_scale_index ArithmeticMatrix.S AddSubgroup Kronecker
open SiegelGeometry (ThresholdIndexedPath)
variable {a b c d : Type} {q q' : ℚ}

theorem polynomial_backward_orbit_and {P Q : ℕ → Prop} (h : ThresholdIndexedPath P) (h' : ThresholdIndexedPath Q) : ThresholdIndexedPath fun M => P M ∧ Q M :=
  let ⟨m, p, h⟩ := h; let ⟨m', p', h'⟩ := h'
  ⟨m * m', Nat.mul_pos p p', fun M o e => ⟨h M o (dvd_of_mul_right_dvd e), h' M o (dvd_of_mul_left_dvd e)⟩⟩
theorem supported_mono_of_le {P Q : ℕ → Prop} (h : ThresholdIndexedPath P) (i : ∀ M, 0 < M → P M → Q M) : ThresholdIndexedPath Q :=
  let ⟨m, p, h⟩ := h; ⟨m, p, fun M o e => i M o (h M o e)⟩
theorem backward_orbit_bounded_forall [Fintype a] {P : a → ℕ → Prop} (h : ∀ i, ThresholdIndexedPath (P i)) : ThresholdIndexedPath fun M => ∀ i, P i M := by
  choose m p h using h
  exact ⟨∏ i, m i, Finset.prod_pos fun i _ => p i, fun M o e i => h i M o ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans e)⟩
theorem exists_positive_of_backward_orbit {P : ℕ → Prop} (h : ThresholdIndexedPath P) : ∃ M, 0 < M ∧ P M := let ⟨m, p, h⟩ := h; ⟨m, p, h m p dvd_rfl⟩

def GeneratedFunctionAlgebra (q : ℚ) (A : Matrix a b ℚ) : Prop := ∀ i j, A i j ∈ zmultiples q
theorem map_int_matrix_mul_1 {x y : ℚ} (h : x ∈ zmultiples q) (h' : y ∈ zmultiples q') : x * y ∈ zmultiples (q * q') := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨l, rfl⟩ := h'
  exact ⟨k * l, by simp only [zsmul_eq_mul]; push_cast; ring⟩
theorem matrix_integrality_of_dvd {x : ℚ} (k : ℤ) (e : q = k * q') (h : x ∈ zmultiples q) : x ∈ zmultiples q' := by
  obtain ⟨l, rfl⟩ := h
  exact ⟨l * k, by simp only [zsmul_eq_mul, e]; push_cast; ring⟩
section
variable {A A' : Matrix a b ℚ} {B : Matrix b c ℚ}
theorem GeneratedFunctionAlgebra.mul [Fintype b] (h : GeneratedFunctionAlgebra q A) (h' : GeneratedFunctionAlgebra q' B) : GeneratedFunctionAlgebra (q * q') (A * B) := fun i j => sum_mem fun k _ => map_int_matrix_mul_1 (h i k) (h' k j)
theorem GeneratedFunctionAlgebra.bifiltration_and_deriv_compatibility_of_over [Fintype b] (h : GeneratedFunctionAlgebra q A) (h' : GeneratedFunctionAlgebra 1 B) : GeneratedFunctionAlgebra q (A * B) := by simpa using h.mul h'
theorem GeneratedFunctionAlgebra.scaled_det_eq_of_mem_span [Fintype b] (h : GeneratedFunctionAlgebra 1 A) (h' : GeneratedFunctionAlgebra q B) : GeneratedFunctionAlgebra q (A * B) := by simpa using h.mul h'
theorem GeneratedFunctionAlgebra.add (h : GeneratedFunctionAlgebra q A) (h' : GeneratedFunctionAlgebra q A') : GeneratedFunctionAlgebra q (A + A') := fun i j => add_mem (h i j) (h' i j)
theorem GeneratedFunctionAlgebra.fg_adjoin_and_is_transcendence_basis (h : GeneratedFunctionAlgebra q A) (h' : GeneratedFunctionAlgebra q A') : GeneratedFunctionAlgebra q (A - A') := fun i j => sub_mem (h i j) (h' i j)
theorem GeneratedFunctionAlgebra.exi_106 (h : GeneratedFunctionAlgebra q A) : GeneratedFunctionAlgebra q (-A) := fun i j => neg_mem (h i j)
theorem GeneratedFunctionAlgebra.trdeg_of_independent_coordinate_polynomials (h : GeneratedFunctionAlgebra q A) : GeneratedFunctionAlgebra q Aᵀ := fun i j => h j i
theorem GeneratedFunctionAlgebra.mono (h : GeneratedFunctionAlgebra q A) (k : ℤ) (e : q = k * q') : GeneratedFunctionAlgebra q' A := fun i j => matrix_integrality_of_dvd k e (h i j)
theorem GeneratedFunctionAlgebra.tendsto_of_flat_valuation_transfer {N : ℕ} (h : GeneratedFunctionAlgebra N A) : GeneratedFunctionAlgebra 1 A := h.mono N (by simp)
theorem GeneratedFunctionAlgebra.cont_diff_at_smul_fderiv_apply (h : GeneratedFunctionAlgebra q A) (t : ℚ) : GeneratedFunctionAlgebra (t * q) (t • A) := fun i j => map_int_matrix_mul_1 (mem_zmultiples t) (h i j)
theorem generated_algebra_zero : GeneratedFunctionAlgebra q (0 : Matrix a b ℚ) := fun _ _ => zero_mem _
theorem generated_algebra_of_integral (A : Matrix a b ℤ) : GeneratedFunctionAlgebra 1 (A.map (Int.cast : ℤ → ℚ)) := fun i j => ⟨A i j, by simp⟩
theorem exists_bounded_weight_map [DecidableEq a] : GeneratedFunctionAlgebra 1 (1 : Matrix a a ℚ) := by simpa using generated_algebra_of_integral (1 : Matrix a a ℤ)
theorem GeneratedFunctionAlgebra.lift (h : GeneratedFunctionAlgebra 1 A) : ∃ Z : Matrix a b ℤ, Z.map (Int.cast : ℤ → ℚ) = A := by
  choose k e using h
  exact ⟨of k, Matrix.ext fun i j => by simpa using e i j⟩
theorem integral_cast_mem_of_dvd {N : ℕ} {Z : Matrix a b ℤ} (h : ∀ i j, (N : ℤ) ∣ Z i j) : GeneratedFunctionAlgebra N (Z.map (Int.cast : ℤ → ℚ)) := fun i j =>
  let ⟨k, e⟩ := h i j; ⟨k, by simp [e, mul_comm]⟩
theorem rational_congruence_of_entrywise_dvd [DecidableEq a] {N : ℕ} {Z : Matrix a a ℤ} (h : ∀ i j, (N : ℤ) ∣ (Z - 1) i j) :
    GeneratedFunctionAlgebra N (Z.map (Int.cast : ℤ → ℚ) - 1) := by
  simpa [Matrix.map_sub] using integral_cast_mem_of_dvd h
theorem GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul {B : Matrix a d ℚ} {C : Matrix c b ℚ} {E : Matrix c d ℚ} (h : GeneratedFunctionAlgebra q A) (h' : GeneratedFunctionAlgebra q B) (k : GeneratedFunctionAlgebra q C) (k' : GeneratedFunctionAlgebra q E) :
    GeneratedFunctionAlgebra q (fromBlocks A B C E) := by
  rintro (i | i) (j | j)
  exacts [h i j, h' i j, k i j, k' i j]
theorem GeneratedFunctionAlgebra.exists_bounded_integer_kernel_generators {E : Matrix c d ℚ} (h : GeneratedFunctionAlgebra q A) (h' : GeneratedFunctionAlgebra q' E) : GeneratedFunctionAlgebra (q * q') (A ⊗ₖ E) := fun i j => map_int_matrix_mul_1 (h i.1 j.1) (h' i.2 j.2)
end
variable [Fintype a] [Fintype b] [Fintype c] [Fintype d]
theorem backward_orbit_generated_algebra {f : Matrix a b ℚ → Matrix c d ℚ} (l : IsLinearMap ℚ f) {N : ℕ} (hN : 0 < N) : ThresholdIndexedPath fun M => ∀ X, GeneratedFunctionAlgebra M X → GeneratedFunctionAlgebra N (f X) := by
  classical
  refine supported_mono_of_le (backward_orbit_bounded_forall (P := fun (p : (a × b) × c × d) M => (M : ℚ) * f (single p.1.1 p.1.2 1) p.2.1 p.2.2 ∈ zmultiples (N : ℚ)) fun p => ?_)
    fun M _ h X x i j => ?_
  · generalize f (single p.1.1 p.1.2 1) p.2.1 p.2.2 = t
    refine ⟨t.den * N, Nat.mul_pos t.den_pos hN, ?_⟩
    rintro _ - ⟨k, rfl⟩
    exact ⟨k * t.num, by simp only [zsmul_eq_mul]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩
  · rw [show f X = ∑ p, ∑ p', X p p' • f (single p p' 1) by
      conv_lhs => rw [matrix_eq_sum_single X, ← l.mk'_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ => (map_sum _ _ _).trans (Finset.sum_congr rfl fun p' _ => ?_)
      rw [l.mk'_apply, ← l.map_smul, smul_single, smul_eq_mul, mul_one]]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine sum_mem fun p _ => sum_mem fun p' _ => ?_
    obtain ⟨k, e⟩ := x p p'
    rw [← e, smul_mul_assoc]
    exact zsmul_mem (h ((p, p'), i, j)) k
theorem paired_bounds_of_parity_reduction {R : Type} [Field R] (G : Matrix a b R) : ∃ C : Matrix b a R, G * C * G = G := by
  classical
  obtain ⟨s, hs⟩ := (toLin' G).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨p, hp⟩ := (LinearMap.range (toLin' G)).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨LinearMap.toMatrix' (s ∘ₗ p), toLin'.injective (LinearMap.ext fun v => ?_)⟩
  have := congrArg Subtype.val (LinearMap.congr_fun hs (p (toLin' G v)))
  rw [show p (toLin' G v) = _ from LinearMap.congr_fun hp ⟨_, v, rfl⟩] at this
  rw [toLin'_mul, toLin'_mul, toLin'_toMatrix']
  exact (congrArg (fun u => toLin' G (s u)) (LinearMap.congr_fun hp ⟨_, v, rfl⟩)).trans this
variable [DecidableEq a] [DecidableEq b]
theorem matrix_base_change_transpose {R : Type} [Field R] (A : Matrix a b ℚ) : minpoly_eq_of_monic_irreducible R Aᵀ = (minpoly_eq_of_monic_irreducible R A)ᵀ := rfl
theorem base_change_injective_1 {R : Type} [Field R] [CharZero R] {A B : Matrix c d ℚ} (h : minpoly_eq_of_monic_irreducible R A = minpoly_eq_of_monic_irreducible R B) : A = B :=
  Matrix.ext fun i j => Rat.cast_injective (α := R) (congrFun (congrFun h i) j)
theorem transpose_eq_of_pos_def {Q : Matrix a a ℝ} (p : Q.PosDef) : Qᵀ = Q := p.isHermitian
theorem det_pairing_change_frame {K : Matrix a a ℚ} {θ : Matrix a a ℝ} (p : (minpoly_eq_of_monic_irreducible ℝ K * θ).PosDef) : K⁻¹ * K = 1 := nonsing_inv_mul _ (Ne.isUnit fun e => by
  have := p.det_pos
  rw [det_mul, show (minpoly_eq_of_monic_irreducible ℝ K).det = _ from ((Rat.castHom ℝ).map_det K).symm, e, map_zero, zero_mul] at this
  exact this.false)
theorem isi_100 {K x : Matrix a a ℚ} {θ : Matrix a a ℝ} (p : (minpoly_eq_of_monic_irreducible ℝ K * θ).PosDef) (c : minpoly_eq_of_monic_irreducible ℝ x * θ = θ * minpoly_eq_of_monic_irreducible ℝ x) :
    x = 0 ∨ 0 < (K⁻¹ * xᵀ * K * x).trace := or_iff_not_imp_left.2 fun z => by
  have k : minpoly_eq_of_monic_irreducible ℝ K⁻¹ * minpoly_eq_of_monic_irreducible ℝ K = 1 := by rw [← map_rational_matrix_mul_1, det_pairing_change_frame p, matrix_invariant_one]
  have i := mul_nonsing_inv _ p.det_pos.ne'.isUnit
  have := (p.inv.kronecker p).dotProduct_mulVec_pos (x := (minpoly_eq_of_monic_irreducible ℝ x).vec) fun e =>
    z (Matrix.ext fun i j => by simpa [minpoly_eq_of_monic_irreducible] using congrFun e (j, i))
  rw [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_eq_of_pos_def p.inv, mul_assoc _ θ, ← c, mul_assoc, mul_assoc,
    show θ * (minpoly_eq_of_monic_irreducible ℝ K * θ)⁻¹ = minpoly_eq_of_monic_irreducible ℝ K⁻¹ by rw [← one_mul θ, ← k, mul_assoc, mul_assoc, k, one_mul, ← mul_assoc _ θ, i, mul_one],
    ← mul_assoc, ← mul_assoc, trace_mul_comm, ← matrix_base_change_transpose, ← map_rational_matrix_mul_1, ← map_rational_matrix_mul_1, ← map_rational_matrix_mul_1,
    show (minpoly_eq_of_monic_irreducible ℝ _).trace = _ from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm] at this
  simpa [mul_assoc] using this
theorem congruence_orbit_bound (K e : Matrix a a ℚ) : ThresholdIndexedPath fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ), g * g' = 1 → GeneratedFunctionAlgebra M (g - 1) → GeneratedFunctionAlgebra 1 g' →
    gᵀ * K * g = K → (minpoly_eq_of_monic_irreducible ℝ K * θ').PosDef → minpoly_eq_of_monic_irreducible ℝ e * θ = θ * minpoly_eq_of_monic_irreducible ℝ e → minpoly_eq_of_monic_irreducible ℝ e * θ' = θ' * minpoly_eq_of_monic_irreducible ℝ e → minpoly_eq_of_monic_irreducible ℝ g * θ = θ' * minpoly_eq_of_monic_irreducible ℝ g →
      g * e = e * g := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * (K⁻¹ * eᵀ * K * e).trace)
  obtain ⟨N, hN, l⟩ := exists_positive_of_backward_orbit (backward_orbit_generated_algebra (f := fun X => K⁻¹ * Xᵀ * K) ⟨by simp [mul_add, add_mul], by simp⟩ k.succ_pos)
  refine supported_mono_of_le (backward_orbit_generated_algebra (f := fun X => X * e - e * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ hN)
    fun M _ h g g' θ θ' i m m' s p c c' t => ?_
  have i' := mul_eq_one_comm.1 i
  have d : GeneratedFunctionAlgebra N (g * e * g' - e) := by
    convert (h _ m).bifiltration_and_deriv_compatibility_of_over m' using 1
    linear_combination (norm := noncomm_ring) e * i
  have iR : minpoly_eq_of_monic_irreducible ℝ g * minpoly_eq_of_monic_irreducible ℝ g' = 1 := by rw [← map_rational_matrix_mul_1, i, matrix_invariant_one]
  have x : minpoly_eq_of_monic_irreducible ℝ (g * e * g') * θ' = θ' * minpoly_eq_of_monic_irreducible ℝ (g * e * g') := by
    have := mul_eq_one_comm.1 iR
    rw [map_rational_matrix_mul_1, map_rational_matrix_mul_1, ← mul_assoc, ← mul_assoc, ← t, mul_assoc _ θ, ← c, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    rw [← mul_one θ', ← iR, ← mul_assoc θ', ← t, ← mul_assoc (minpoly_eq_of_monic_irreducible ℝ g'), ← mul_assoc (minpoly_eq_of_monic_irreducible ℝ g'), this, one_mul]
  have transfer_of_algebraic_independent_images : g' * K⁻¹ * g'ᵀ = K⁻¹ := (inv_eq_left_inv (by
    conv_lhs => enter [2]; rw [← s]
    rw [mul_assoc, ← mul_assoc g'ᵀ, ← mul_assoc g'ᵀ, ← transpose_mul, i, transpose_one, one_mul, mul_assoc, ← mul_assoc K⁻¹, det_pairing_change_frame p,
      one_mul, i'])).symm
  have n : (K⁻¹ * (g * e * g')ᵀ * K * (g * e * g')).trace = (K⁻¹ * eᵀ * K * e).trace := by
    rw [← mul_assoc, trace_mul_comm]
    congr 1
    conv_rhs => rw [← transfer_of_algebraic_independent_images]; enter [1, 2]; rw [← s]
    simp only [transpose_mul, mul_assoc]
  generalize hx : g * e * g' = y at d x n
  have n1 := isi_100 (x := y + e) p (by rw [show minpoly_eq_of_monic_irreducible ℝ (y + e) = minpoly_eq_of_monic_irreducible ℝ y + minpoly_eq_of_monic_irreducible ℝ e from Matrix.ext fun _ _ => Rat.cast_add _ _, add_mul, mul_add, x, c'])
  rcases isi_100 (x := y - e) p (by rw [show minpoly_eq_of_monic_irreducible ℝ (y - e) = minpoly_eq_of_monic_irreducible ℝ y - minpoly_eq_of_monic_irreducible ℝ e from Matrix.ext fun _ _ => Rat.cast_sub _ _, sub_mul, mul_sub, x, c'])
    with z | z
  · rw [← mul_one (g * e), ← i', ← mul_assoc, hx, sub_eq_zero.1 z]
  obtain ⟨j, hj⟩ : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ∈ zmultiples (k.succ : ℚ) := sum_mem fun i _ => (l _ d).bifiltration_and_deriv_compatibility_of_over d.tendsto_of_flat_valuation_transfer i i
  have power_growth_estimate_of_le_pow : 0 ≤ (K⁻¹ * (y + e)ᵀ * K * (y + e)).trace := n1.elim (fun z => by simp [z]) le_of_lt
  have polynomial_bound_by_sixth_power : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ≤ 4 * (K⁻¹ * eᵀ * K * e).trace := by
    simp only [transpose_add, transpose_sub, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub] at power_growth_estimate_of_le_pow ⊢
    linarith
  rw [← hj] at z polynomial_bound_by_sixth_power
  simp only [zsmul_eq_mul, Nat.cast_succ] at z polynomial_bound_by_sixth_power
  have com_109 : (0 : ℚ) < k + 1 := by positivity
  have : (1 : ℚ) ≤ j := by exact_mod_cast (show (0 : ℤ) < j by exact_mod_cast (mul_pos_iff_of_pos_right com_109).1 z)
  nlinarith
theorem backward_orbit_of_symmetric_matrix (K : Matrix a a ℚ) (hK : Kᵀ = K) (A : Matrix a b ℚ) : ThresholdIndexedPath fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ) (t t' : Matrix b b ℝ),
    g * g' = 1 → GeneratedFunctionAlgebra M (g - 1) → GeneratedFunctionAlgebra 1 g' → gᵀ * K * g = K → (minpoly_eq_of_monic_irreducible ℝ K * θ).PosDef → (minpoly_eq_of_monic_irreducible ℝ K * θ').PosDef → θ * minpoly_eq_of_monic_irreducible ℝ A = minpoly_eq_of_monic_irreducible ℝ A * t →
      θ' * minpoly_eq_of_monic_irreducible ℝ A = minpoly_eq_of_monic_irreducible ℝ A * t' → minpoly_eq_of_monic_irreducible ℝ g * θ = θ' * minpoly_eq_of_monic_irreducible ℝ g → ∃ h : Matrix b b ℚ, g * A = A * h := by
  obtain ⟨C, period_series_value, hC⟩ : ∃ C : Matrix b b ℚ, Cᵀ = C ∧ Aᵀ * K * A * C * (Aᵀ * K * A) = Aᵀ * K * A := by
    obtain ⟨C, h⟩ := paired_bounds_of_parity_reduction (Aᵀ * K * A)
    have s : (Aᵀ * K * A)ᵀ = Aᵀ * K * A := by simp [transpose_mul, hK, Matrix.mul_assoc]
    have h' := congrArg transpose h
    rw [transpose_mul, s, transpose_mul, s, ← mul_assoc] at h'
    refine ⟨(2 : ℚ)⁻¹ • (C + Cᵀ), by simp [add_comm], ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h, h', ← two_smul ℚ, smul_smul]; simp
  have key : ∀ (θ : Matrix a a ℝ) (t : Matrix b b ℝ), (minpoly_eq_of_monic_irreducible ℝ K * θ).PosDef → θ * minpoly_eq_of_monic_irreducible ℝ A = minpoly_eq_of_monic_irreducible ℝ A * t → A * C * Aᵀ * K * A = A ∧
      minpoly_eq_of_monic_irreducible ℝ (A * C * Aᵀ * K) * θ = θ * minpoly_eq_of_monic_irreducible ℝ (A * C * Aᵀ * K) := fun θ t p h => by
    have k : minpoly_eq_of_monic_irreducible ℝ K⁻¹ * minpoly_eq_of_monic_irreducible ℝ K = 1 := by rw [← map_rational_matrix_mul_1, det_pairing_change_frame p, matrix_invariant_one]
    have hC := congrArg (minpoly_eq_of_monic_irreducible ℝ) hC
    have hK := congrArg (minpoly_eq_of_monic_irreducible ℝ) hK
    have period_series_value := congrArg (minpoly_eq_of_monic_irreducible ℝ) period_series_value
    suffices minpoly_eq_of_monic_irreducible ℝ (A * C * Aᵀ * K * A) = minpoly_eq_of_monic_irreducible ℝ A ∧ _ from ⟨base_change_injective_1 this.1, this.2⟩
    simp only [map_rational_matrix_mul_1, matrix_base_change_transpose] at *
    generalize minpoly_eq_of_monic_irreducible ℝ K = K, minpoly_eq_of_monic_irreducible ℝ A = A, minpoly_eq_of_monic_irreducible ℝ C = C, minpoly_eq_of_monic_irreducible ℝ K⁻¹ = K' at *
    have e1 : A * C * Aᵀ * K * A = A := sub_eq_zero.1 (matrix_ext_of_eval_eq fun v => by
      by_contra z
      have := p.dotProduct_mulVec_pos (by simpa using z)
      have z0 : (A * C * Aᵀ * K * A - A)ᵀ * K * A = 0 := by
        simpa [transpose_mul, hK, period_series_value, Matrix.mul_assoc, Matrix.sub_mul, sub_eq_zero] using hC
      rw [star_trivial, mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, show K * θ * (A * C * Aᵀ * K * A - A) =
        K * A * (t * (C * Aᵀ * K * A - 1)) by simp [Matrix.mul_sub, Matrix.mul_assoc, h, ← Matrix.mul_assoc θ A], ← Matrix.mul_assoc,
        ← Matrix.mul_assoc _ K, z0] at this
      simp at this)
    refine ⟨e1, ?_⟩
    have e2 : θ * (A * C * Aᵀ * K) = A * C * Aᵀ * K * θ * (A * C * Aᵀ * K) := by
      simp only [← Matrix.mul_assoc] at e1 ⊢
      rw [Matrix.mul_assoc _ θ A, h, ← Matrix.mul_assoc _ A t, e1]
    have spe_100 := congrArg transpose (congrArg (K * ·) e2)
    have s := transpose_eq_of_pos_def p
    simp only [transpose_mul, hK, period_series_value, transpose_transpose, Matrix.mul_assoc] at spe_100 s e2 ⊢
    rw [← Matrix.mul_assoc θᵀ, s, Matrix.mul_assoc, ← e2] at spe_100
    simpa only [← Matrix.mul_assoc, k, Matrix.one_mul] using congrArg (K' * ·) spe_100
  refine supported_mono_of_le (congruence_orbit_bound K (A * C * Aᵀ * K)) fun M _ h g g' θ θ' t t' i m m' s p p' c c' w => ⟨C * Aᵀ * K * g * A, ?_⟩
  have := congrArg (· * A) (h g g' θ θ' i m m' s p' (key _ _ p c).2 (key _ _ p' c').2 w)
  simp only [Matrix.mul_assoc g, (key _ _ p c).1] at this
  simpa only [Matrix.mul_assoc] using this
theorem pos_def_from_blocks {P : Matrix a a ℝ} {Q : Matrix b b ℝ} (p : P.PosDef) (p' : Q.PosDef) : (fromBlocks P 0 0 Q).PosDef :=
  .of_dotProduct_mulVec_pos (p.isHermitian.fromBlocks (by simp) p'.isHermitian) fun x z => by
    rw [← Sum.elim_comp_inl_inr x, fromBlocks_mulVec, star_trivial, sumElim_dotProduct_sumElim]
    simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
    by_cases h : x ∘ .inl = 0
    · have := p'.dotProduct_mulVec_pos (x := x ∘ .inr) fun h' => z (by rw [← Sum.elim_comp_inl_inr x, h, h']; simp)
      simpa [h] using this
    · exact add_pos_of_pos_of_nonneg (p.dotProduct_mulVec_pos h) (p'.posSemidef.dotProduct_mulVec_nonneg _)
end ArithmeticMatrix.ProjectiveVarieties_1
