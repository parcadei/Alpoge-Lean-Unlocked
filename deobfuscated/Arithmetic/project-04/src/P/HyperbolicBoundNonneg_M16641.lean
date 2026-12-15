import P.SubstitutionOfIntegralPolynomialTests_M61363

noncomputable section

open Matrix
open scoped ComplexOrder

namespace w_arith.Hyperbolic_1

private theorem of_real_eq_sum_enorm_sq {N : ℕ} (v : Space_1 N) : (exists_bounded_radical_certificate v : ℂ) = star v ⬝ᵥ v := by
  simp only [exists_bounded_radical_certificate, dotProduct, Complex.ofReal_sum, Complex.ofReal_pow, Pi.star_apply, Complex.star_def,
    Complex.conj_mul']

private theorem hyperbolic_bound_nonneg {N : ℕ} (v : Space_1 N) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem radical_bound_pos_of_unit {N : ℕ} {y : Space_1 N} (hy : y ≠ 0) : 0 < exists_bounded_radical_certificate y := by
  refine (hyperbolic_bound_nonneg y).lt_of_ne fun h => hy ?_
  have : star y ⬝ᵥ y = 0 := by rw [← of_real_eq_sum_enorm_sq, ← h, Complex.ofReal_zero]
  exact dotProduct_star_self_eq_zero.mp this

private theorem det_mul_eq_sum_choices {R : Type} [CommRing R] {k N : ℕ} (A : Matrix (Fin k) (Fin N) R)
    (C : Matrix (Fin N) (Fin k) R) :
    (A * C).det = ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det * ∏ i, C (p i) i := by
  simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

private theorem sum_det_prod_reindex {R : Type} [CommRing R] {k N : ℕ} (A : Matrix (Fin k) (Fin N) R)
    (C : Matrix (Fin N) (Fin k) R) (τ : Equiv.Perm (Fin k)) :
    ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det * ∏ i, C (p i) i =
      ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det *
        ((Equiv.Perm.sign τ : ℤ) * ∏ j, C (p j) (τ.symm j)) := by
  rw [← Equiv.sum_comp (Equiv.arrowCongr τ.symm (Equiv.refl (Fin N)))]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (of fun a b => A a ((Equiv.arrowCongr τ.symm (Equiv.refl (Fin N)) p) b)) =
      (of fun a b => A a (p b)).submatrix id τ := by
    ext a b; rfl
  have h2 : ∏ i, C ((Equiv.arrowCongr τ.symm (Equiv.refl (Fin N)) p) i) i = ∏ j, C (p j) (τ.symm j) := by
    rw [← Equiv.prod_comp τ (fun j => C (p j) (τ.symm j))]
    simp only [Equiv.symm_apply_apply]; rfl
  rw [h1, h2, det_permute']
  ring

private theorem factorial_mul_det_mul {R : Type} [CommRing R] {k N : ℕ} (A : Matrix (Fin k) (Fin N) R)
    (C : Matrix (Fin N) (Fin k) R) :
    (k.factorial : R) * (A * C).det =
      ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det * (of fun a b => C (p a) b).det := by
  have hk : (k.factorial : R) * (A * C).det = ∑ τ : Equiv.Perm (Fin k), (A * C).det := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hk]
  rw [Finset.sum_congr rfl fun τ _ => (det_mul_eq_sum_choices A C).trans (sum_det_prod_reindex A C τ)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← det_transpose, det_apply']
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun τ => ?_
  simp [Equiv.Perm.inv_def]

private theorem det_gram_eq_cast {N k : ℕ} (B : Fin k → Space_1 N) :
    (k.factorial : ℂ) * (of fun a b => star (B a) ⬝ᵥ B b).det = (exists_bounded_radical_certificate (row_100 B) : ℂ) := by
  have hAC : (of fun a b => star (B a) ⬝ᵥ B b) =
      (of fun a i => star (B a i)) * (of fun i b => B b i : Matrix (Fin N) (Fin k) ℂ) := by
    ext a b; simp [mul_apply, dotProduct]
  rw [hAC, factorial_mul_det_mul]
  unfold exists_bounded_radical_certificate
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (of fun a b => (of fun a i => star (B a i) : Matrix (Fin k) (Fin N) ℂ) a (p b)).det =
      starRingEnd ℂ (row_100 B p) := by
    rw [row_100, RingHom.map_det]; rfl
  have h2 : (of fun a b => (of fun i b => B b i : Matrix (Fin N) (Fin k) ℂ) (p a) b).det = row_100 B p := by
    rw [row_100, ← det_transpose]; rfl
  rw [h1, h2, Complex.conj_mul']

private theorem relation_bound_eq_det_certificate {N k : ℕ} (B : Fin k → Space_1 N) :
    (k.factorial : ℝ) * sum_100 B = exists_bounded_radical_certificate (row_100 B) := by
  have h := congrArg Complex.re (det_gram_eq_cast B)
  simpa [sum_100] using h

private theorem gram_pos_iff_linear_independent {N k : ℕ} (B : Fin k → Space_1 N) : 0 < sum_100 B ↔ LinearIndependent ℂ B := by
  classical
  set G := (of fun a b => star (B a) ⬝ᵥ B b : Matrix (Fin k) (Fin k) ℂ) with hG
  have hnn : 0 ≤ sum_100 B := by
    have h := relation_bound_eq_det_certificate B
    have : 0 ≤ exists_bounded_radical_certificate (row_100 B) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← h] at this
    exact nonneg_of_mul_nonneg_right this (by exact_mod_cast Nat.factorial_pos k)
  have dif_105 : G.det = (sum_100 B : ℂ) := by
    have h1 := det_gram_eq_cast B
    rw [← relation_bound_eq_det_certificate B] at h1
    have eva_108 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    apply mul_left_cancel₀ eva_108
    rw [h1]; push_cast; ring
  have h_loc_3952 : Matrix.gram ℂ (fun a => (WithLp.toLp 2 (B a) : EuclideanSpace ℂ (Fin N))) = G := by
    ext a b
    simp [hG, PiLp.inner_apply, dotProduct, mul_comm]
  rw [hnn.lt_iff_ne', ← Complex.ofReal_ne_zero, ← dif_105, ← h_loc_3952,
    Matrix.det_gram_ne_zero_iff_linearIndependent]
  constructor
  · intro h
    exact LinearIndependent.of_comp (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).symm.toLinearMap h
  · intro h
    exact LinearIndependent.of_comp (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).toLinearMap h

private theorem gram_weight_linear_change {N k : ℕ} (B : Fin k → Space_1 N) (M : Matrix (Fin k) (Fin k) ℂ) :
    sum_100 (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * sum_100 B := by
  have h_loc_21243 : (of fun a b => star (∑ c, M a c • B c) ⬝ᵥ ∑ d, M b d • B d : Matrix (Fin k) (Fin k) ℂ) =
      M.map (starRingEnd ℂ) * (of fun a b => star (B a) ⬝ᵥ B b) * Mᵀ := by
    ext a b
    simp only [of_apply, star_sum, star_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, mul_apply, map_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    simp only [Complex.star_def]
    ring
  unfold sum_100
  rw [h_loc_21243, det_mul, det_mul, det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    mul_comm _ M.det, ← mul_assoc, mul_comm M.det, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]

private theorem gram_det_cons_orthogonal_projection {N k : ℕ} (y : Space_1 N) (hy : y ≠ 0) (V : Fin k → Space_1 N) :
    sum_100 (Fin.cons y V : Fin (k + 1) → Space_1 N) =
      exists_bounded_radical_certificate y * sum_100 (fun j => V j - (star y ⬝ᵥ V j / (exists_bounded_radical_certificate y : ℂ)) • y) := by
  set c : Fin k → ℂ := fun j => star y ⬝ᵥ V j / (exists_bounded_radical_certificate y : ℂ) with hc
  set W : Fin k → Space_1 N := fun j => V j - c j • y with hW
  have hny : (exists_bounded_radical_certificate y : ℂ) ≠ 0 := by
    rw [of_real_eq_sum_enorm_sq]
    intro h
    exact hy (dotProduct_star_self_eq_zero.mp h)
  set M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
    of fun a b => (if a = b then 1 else 0) - (if b = 0 then (Fin.cons 0 c : Fin (k + 1) → ℂ) a else 0) with hM
  have hMdet : M.det = 1 := by
    rw [det_of_isLowerTriangular M ?_]
    · refine Finset.prod_eq_one fun i _ => ?_
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [hM]
    · intro i j hij
      have hj : j ≠ 0 := by rintro rfl; exact absurd hij (Fin.not_lt_zero _)
      have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
      simp [hM, hj, ne_of_lt hij']
  have adm_100 : (fun a => ∑ b, M a b • (Fin.cons y V : Fin (k + 1) → Space_1 N) b) = Fin.cons y W := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [Fin.sum_univ_succ]
      simp [hM, Fin.succ_ne_zero]
      exact Finset.sum_eq_zero fun x _ => by simp [(Fin.succ_ne_zero x).symm]
    · rw [Fin.sum_univ_succ]
      simp only [hM, of_apply, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ite_false, ite_true,
        Fin.succ_inj, sub_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, hW]
      simp [sub_eq_add_neg, add_comm]
  have h1 := gram_weight_linear_change (Fin.cons y V : Fin (k + 1) → Space_1 N) M
  rw [adm_100, hMdet, norm_one, one_pow, one_mul] at h1
  rw [← h1]
  unfold sum_100
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  have hz : ∀ j : Fin k, star y ⬝ᵥ W j = 0 := by
    intro j
    simp only [hW, hc, dotProduct_sub, dotProduct_smul, smul_eq_mul, ← of_real_eq_sum_enorm_sq]
    field_simp
    ring
  simp only [of_apply, Fin.cons_zero, Fin.cons_succ, hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Fin.val_zero, pow_zero, one_mul, ← of_real_eq_sum_enorm_sq, Fin.succAbove_zero]
  rw [Complex.re_ofReal_mul]
  rfl

private theorem prod_le_arithmetic_mean_pow {k : ℕ} (z : Fin k → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / k) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ => (1 : ℝ)) z (fun _ _ => zero_le_one)
    (by simp; exact_mod_cast hk) (fun i _ => hz i)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_mul] at h
  have hp : 0 ≤ ∏ i, z i := Finset.prod_nonneg fun i _ => hz i
  calc ∏ i, z i = ((∏ i, z i) ^ ((k : ℝ)⁻¹)) ^ k := (Real.rpow_inv_natCast_pow hp hk.ne').symm
    _ ≤ ((∑ i, z i) / k) ^ k := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h k

private theorem gram_det_le_mean_norm_sq_pow {N k : ℕ} (W : Fin k → Space_1 N) :
    sum_100 W ≤ ((∑ j, exists_bounded_radical_certificate (W j)) / k) ^ k := by
  set G : Matrix (Fin k) (Fin k) ℂ := of fun a b => star (W a) ⬝ᵥ W b with hG
  have hG' : G = Matrix.gram ℂ (fun a => WithLp.toLp 2 (W a) : Fin k → EuclideanSpace ℂ (Fin N)) := by
    ext a b
    simp [hG, Matrix.gram_apply, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have h_loc_19974 : G.PosSemidef := hG' ▸ Matrix.posSemidef_gram ℂ _
  have h2 : G.trace = ∑ j, (exists_bounded_radical_certificate (W j) : ℂ) := by simp [Matrix.trace, hG, of_real_eq_sum_enorm_sq]
  have trace_bound_of_entry_bounds : ∑ j, exists_bounded_radical_certificate (W j) = ∑ i, h_loc_19974.isHermitian.eigenvalues i := by
    have := congrArg Complex.re (h2.symm.trans h_loc_19974.isHermitian.trace_eq_sum_eigenvalues)
    simpa using this
  have dif_105 : sum_100 W = ∏ i, h_loc_19974.isHermitian.eigenvalues i := by
    show G.det.re = _
    rw [h_loc_19974.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    exact Complex.ofReal_re _
  rw [dif_105, trace_bound_of_entry_bounds]
  exact prod_le_arithmetic_mean_pow _ h_loc_19974.eigenvalues_nonneg

private theorem orthogonal_projection_norm_identity {N : ℕ} (y : Space_1 N) (hy : y ≠ 0) (V : Space_1 N) :
    exists_bounded_radical_certificate (V - (star y ⬝ᵥ V / (exists_bounded_radical_certificate y : ℂ)) • y) = exists_bounded_radical_certificate y * measurable_fiber_integral_sum y V := by
  have hn : (exists_bounded_radical_certificate y : ℂ) ≠ 0 := by exact_mod_cast (radical_bound_pos_of_unit hy).ne'
  have hconj : star (star y ⬝ᵥ V) = star V ⬝ᵥ y := by
    simp [dotProduct, mul_comm]
  have hnorm : ((‖star y ⬝ᵥ V‖ ^ 2 : ℝ) : ℂ) = (star V ⬝ᵥ y) * (star y ⬝ᵥ V) := by
    rw [← hconj, Complex.ofReal_pow, Complex.star_def]; exact (Complex.conj_mul' _).symm
  apply Complex.ofReal_injective
  rw [of_real_eq_sum_enorm_sq (V - _)]
  simp only [measurable_fiber_integral_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow, hnorm]
  simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    star_div₀, hconj, Complex.star_def, Complex.conj_ofReal, ← of_real_eq_sum_enorm_sq]
  field_simp
  ring

private theorem derivative_log_det (hL : matrix_analyticity_hypothesis) {N : ℕ} (y : Space_1 N) (hy : y ≠ 0) (V : Space_1 N) :
    mem_weight_subgroup_of_block_diagonal (fun z => Real.log (exists_bounded_radical_certificate z)) y V = measurable_fiber_integral_sum y V := by
  have hpos := radical_bound_pos_of_unit hy
  have h_loc_16538 : ContDiffAt ℝ 2 (exists_bounded_radical_certificate : Space_1 N → ℝ) y := by
    have : ContDiff ℝ 2 (exists_bounded_radical_certificate : Space_1 N → ℝ) :=
      ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
    exact this.contDiffAt
  have exh_100 : ContDiffAt ℝ 2 Real.log (exists_bounded_radical_certificate y) := Real.contDiffAt_log.mpr hpos.ne'
  have h := hL.2.2.1 (Space_1 N) Real.log exists_bounded_radical_certificate y V h_loc_16538 exh_100
  have hd : deriv (deriv Real.log) (exists_bounded_radical_certificate y) = -(exists_bounded_radical_certificate y ^ 2)⁻¹ := by
    rw [Real.deriv_log', deriv_inv]
  change mem_weight_subgroup_of_block_diagonal (Real.log ∘ exists_bounded_radical_certificate) y V = _
  rw [h, hd, Real.deriv_log, (hL.2.2.2 N y V).1, (hL.2.2.2 N y V).2, measurable_fiber_integral_sum]
  field_simp
  ring

private theorem fiber_integral_sum_nonneg {N : ℕ} (y V : Space_1 N) : 0 ≤ measurable_fiber_integral_sum y V := by
  by_cases hy : y = 0
  · simp [measurable_fiber_integral_sum, hy, exists_bounded_radical_certificate]
  have h := orthogonal_projection_norm_identity y hy V
  have := hyperbolic_bound_nonneg (V - (star y ⬝ᵥ V / (exists_bounded_radical_certificate y : ℂ)) • y)
  exact nonneg_of_mul_nonneg_right (h ▸ this) (radical_bound_pos_of_unit hy)

private theorem fiber_integral_le_of_bounded_lattice {N : ℕ} (y : Space_1 N) (hy : y ≠ 0) (V : Space_1 N) :
    measurable_fiber_integral_sum y V ≤ exists_bounded_radical_certificate V / exists_bounded_radical_certificate y := by
  have h := radical_bound_pos_of_unit hy
  rw [measurable_fiber_integral_sum, div_le_div_iff₀ (by positivity) h]
  nlinarith [sq_nonneg ‖star y ⬝ᵥ V‖, hyperbolic_bound_nonneg V]

private theorem fiber_integral_shear_invariant {N : ℕ} (y : Space_1 N) (hy : y ≠ 0) (V : Space_1 N) (c a : ℂ) (hc : c ≠ 0) :
    measurable_fiber_integral_sum (c • y) (c • V + a • y) = measurable_fiber_integral_sum y V := by
  have hny : (exists_bounded_radical_certificate y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (radical_bound_pos_of_unit hy).ne'
  have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hconj : (starRingEnd ℂ) (star y ⬝ᵥ V) = star V ⬝ᵥ y := by
    simp [dotProduct, map_sum, mul_comm]
  apply Complex.ofReal_injective
  simp only [measurable_fiber_integral_sum]
  push_cast
  simp only [of_real_eq_sum_enorm_sq, ← Complex.ofReal_pow, hsq]
  simp only [star_add, star_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, map_add, map_mul, Complex.star_def, Complex.conj_conj, hconj]
  rw [← of_real_eq_sum_enorm_sq] at *
  rw [Complex.conj_ofReal]
  have hc' : (starRingEnd ℂ) c ≠ 0 := (map_ne_zero _).mpr hc
  field_simp
  ring

theorem matrix_linear_independence_property : structural_condition_12 := by
  intro hL N k
  refine ⟨fun B => ⟨relation_bound_eq_det_certificate B, gram_pos_iff_linear_independent B, gram_weight_linear_change B⟩, fun y hy => ⟨fun V => ?_,
    fun V => ⟨derivative_log_det hL y hy V, fiber_integral_sum_nonneg y V, fiber_integral_le_of_bounded_lattice y hy V,
      fun c a hc => fiber_integral_shear_invariant y hy V c a hc⟩⟩⟩
  have hy0 : 0 < exists_bounded_radical_certificate y := radical_bound_pos_of_unit hy
  rw [gram_det_cons_orthogonal_projection y hy V]
  calc exists_bounded_radical_certificate y * sum_100 (fun j => V j - (star y ⬝ᵥ V j / (exists_bounded_radical_certificate y : ℂ)) • y)
      ≤ exists_bounded_radical_certificate y * ((∑ j, exists_bounded_radical_certificate (V j - (star y ⬝ᵥ V j / (exists_bounded_radical_certificate y : ℂ)) • y)) / k) ^ k :=
        mul_le_mul_of_nonneg_left (gram_det_le_mean_norm_sq_pow _) hy0.le
    _ = exists_bounded_radical_certificate y ^ (k + 1) * ((∑ j, measurable_fiber_integral_sum y (V j)) / k) ^ k := by
        simp_rw [orthogonal_projection_norm_identity y hy, ← Finset.mul_sum, mul_div_assoc, mul_pow, pow_succ]
        ring

end w_arith.Hyperbolic_1
