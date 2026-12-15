import P.LieRepresentationOfAdjointGeneration_M84997
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.number_field_prime_condition_16
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

theorem complex_quadratic_matrix_scale {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) :
    ((D : ℂ)⁻¹ • com_124 A)ᵀ * com_124 Ω * ((D : ℂ)⁻¹ • com_124 A) = com_124 Ω := by
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← complexify_transpose_1, ← map_mul, ← map_mul, hA, complexify_matrix_rat_smul_1,
    smul_smul, smul_smul]
  convert one_smul ℂ (com_124 Ω); push_cast; field_simp
theorem symplectic_block_bound (h : CommonFormallyEtaleHypersurfaceChart Ω) {a : Matrix ι ι ℂ} (ha : aᵀ * com_124 Ω * a = com_124 Ω) :
    (-(com_124 Ω * aᵀ * com_124 Ω)) * a = 1 ∧ a * (-(com_124 Ω * aᵀ * com_124 Ω)) = 1 := by
  have : (-(com_124 Ω * aᵀ * com_124 Ω)) * a = 1 := by
    rw [neg_mul, mul_assoc (com_124 Ω), mul_assoc (com_124 Ω), ha, ← map_mul, h.sq]; simp
  exact ⟨this, mul_eq_one_comm.1 this⟩
theorem complexify_quadratic_matrix_injective {A B : Matrix ι ι ℤ} (h : com_124 A = com_124 B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℂ) = B i j)

theorem addition_formula_derivatives {χ₁ χ₂ h_arg_6346 h_arg_8724 : (ι → ℤ) → ℂ} {J₁ J₂ J₁' h_arg_6338 : Matrix ι ι ℝ} {h_arg_10458 h_arg_14000 h_arg_541 h_arg_850 : (ι → ℂ) → ℂ}
    {u₁ finite_index_system_data : ℕ → Matrix ι ι ℤ} (D₁ : ApproximateRootTranslations Ω χ₁ J₁ h_arg_10458) (D₂ : ApproximateRootTranslations Ω χ₂ J₂ h_arg_14000) (D₁' : ApproximateRootTranslations Ω h_arg_6346 J₁' h_arg_541)
    (D₂' : ApproximateRootTranslations Ω h_arg_8724 h_arg_6338 h_arg_850) (h₁ : ThetaConjugacySystem Ω σ h_arg_10458 h_arg_541 u₁) (h₂ : ThetaConjugacySystem Ω σ h_arg_14000 h_arg_850 finite_index_system_data)
    {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (blo_104 : bifiltration_and_deriv_compatibility_of_over A * J₁ = J₂ * bifiltration_and_deriv_compatibility_of_over A) :
    ∃ B : Matrix ι ι ℤ, Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω ∧ (∀ N, 0 < N → ConjugatePeriodLattice N (finite_index_system_data N * A) (B * u₁ N)) ∧
      bifiltration_and_deriv_compatibility_of_over B * J₁' = h_arg_6338 * bifiltration_and_deriv_compatibility_of_over B := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := complex_quadratic_matrix_scale hD hA
  set a := (D : ℂ)⁻¹ • com_124 A with eventually_det_norm_controls_sum
  set A' := -(Ω * Aᵀ * Ω) with hA'
  obtain ⟨ist_101, ite_101⟩ := symplectic_block_bound hF ha
  have h_loc_24665 : -(com_124 Ω * aᵀ * com_124 Ω) = (D : ℂ)⁻¹ • com_124 A' := by
    simp [eventually_det_norm_controls_sum, hA', complexify_transpose_1]
  rw [h_loc_24665] at ist_101 ite_101
  have h_loc_18478 : A * A' = ((D : ℤ) ^ 2) • 1 := complexify_quadratic_matrix_injective (by
    rw [map_mul, complexify_matrix_rat_smul_1, map_one, ← ite_101, eventually_det_norm_controls_sum, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    convert (one_smul ℂ _).symm; push_cast; field_simp)
  set a' := (D : ℂ)⁻¹ • com_124 A' with h_arg_12586
  have ha' : a'ᵀ * com_124 Ω * a' = com_124 Ω := by
    calc a'ᵀ * com_124 Ω * a' = (a * a')ᵀ * com_124 Ω * (a * a') := by
          conv_lhs => rw [← ha]
          rw [transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [ite_101]; simp
  have h_loc_2793 : a * exists_nonzero_twisted_power_sum J₁ = exists_nonzero_twisted_power_sum J₂ * a := by
    rw [eventually_det_norm_controls_sum, smul_mul_assoc, mul_smul_comm, ← transform_eq_complexification, ← map_mul, ← map_mul, blo_104]
  have h_loc_11635 : a' * exists_nonzero_twisted_power_sum J₂ = exists_nonzero_twisted_power_sum J₁ * a' := by
    rw [← mul_one (a' * _), ← ite_101, ← mul_assoc, mul_assoc a', ← h_loc_2793, ← mul_assoc, ist_101, one_mul]
  have hp := D₂.proj (period_family_comp_matrix ha' h_loc_11635 D₁.integral_of_derivation_valuation_bounds) (fun h => D₁.ne (funext fun y => by
      simpa [ist_101] using congrFun h (a *ᵥ y))) hD (fun m => funext fun y => by
    have : a' *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (((2 * D : ℕ) : ℤ) • m) = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A' *ᵥ m + A' *ᵥ m) := by
      rw [complex_map_nsmul, h_arg_12586, mulVec_smul, smul_mulVec, smul_smul, complexify_matrix_mul_vec_eq, map_add, ← two_smul ℂ]
      congr 1; push_cast; field_simp
    rw [translate_comp_mul_vec ha', this, D₁.law, D₁.eliminant_degree_eq_two, one_smul])
  obtain ⟨G, hG, N₀, hN₀, hrel⟩ := bounded_correspondence_span (Ω := Ω) (J' := J₁') (σ := σ) (u := u₁) (fun y => a *ᵥ y) (by
    rintro f ⟨x, hx, rfl⟩
    have hq : bounded_ideal_neighborhood (a' *ᵥ x) := by rw [h_arg_12586, smul_mulVec]; exact (hx.mul _).hol_100 hD
    convert h₁.bounded_correspondence_of_neighborhood D₁' hq using 2
    rw [translate_comp_mul_vec ha', mulVec_mulVec, ist_101, one_mulVec]) hp
  obtain ⟨w₁, m₁, hw₁⟩ := h₁.exi_104 D₁'
  obtain ⟨w₂, m₂, hw₂⟩ := h₂.exi_104 D₂'
  obtain ⟨κ, hκ, wed_100⟩ := h₂.val
  let b : ℕ → Matrix ι ι ℤ := fun N => finite_index_system_data N * A * w₁ N
  have cyclotomic_exponents_compatible : ∀ N N', 0 < N' → N ∣ N' → ConjugatePeriodLattice N (b N) (b N') := fun N N' h h' => conjugate_period_lattice_iff_local.2 (by
    simp only [b, map_mul, conjugate_period_lattice_iff_local.1 (h₂.cyclotomic_exponents_compatible N N' h h'), conjugate_period_lattice_iff_local.1 (m₁.cyclotomic_exponents_compatible N N' h h')])
  have star : ∀ N N' : ℕ, N₀ ∣ N → 0 < N' → 2 * N ^ 2 ∣ N' → ∀ t, (N : ℂ) • t ∈ adjoint_orbit_functions ι →
      κ * h_arg_850 (com_124 (b N') *ᵥ t) = G ((D : ℂ) • t) := fun N N' c1 c2 curve_point_vanishing_of_fiber_hypotheses t ht => by
    have h_loc_9617 : (N : ℂ) • (D : ℂ) • t ∈ adjoint_orbit_functions ι := by rw [smul_comm]; exact nat_smul_mem_adjoint_orbit D ht
    have e1 := (hrel N N' c1 c2 curve_point_vanishing_of_fiber_hypotheses _ (smul_mul_vec_mem_of_integral (w₁ N') h_loc_9617)).1
    obtain ⟨v, hv', e⟩ := (conjugate_period_lattice_iff_local.2 (by simpa using (hw₁ N' c2).2) : ConjugatePeriodLattice N' (u₁ N' * w₁ N') 1).complex_matrix_vector_shift curve_point_vanishing_of_fiber_hypotheses h_loc_9617
    rw [mulVec_mulVec _ (com_124 (u₁ N')), ← map_mul, e, map_one, one_mulVec, (hrel N N' c1 c2 curve_point_vanishing_of_fiber_hypotheses _ h_loc_9617).2 v hv'] at e1
    have e2 := wed_100 N N' c2 curve_point_vanishing_of_fiber_hypotheses _ (smul_mul_vec_mem_of_integral A (smul_mul_vec_mem_of_integral (w₁ N') ht))
    beta_reduce at e1
    rw [← e1, eventually_det_norm_controls_sum, smul_mulVec, mulVec_smul, mulVec_smul, inv_smul_smul₀ h0, e2]
    simp only [b, map_mul, mulVec_mulVec, mul_assoc]
  have hco_100 := hG.1.1
  obtain ⟨B, hB⟩ := D₂'.continuous_at_gram_of_coordinates cyclotomic_exponents_compatible (G := fun t => ‖G ((D : ℂ) • t)‖ / ‖κ‖) (by fun_prop)
    (by
      rintro t t' ⟨N, hN, ht⟩ ht' ⟨N₁, hN₁, hg⟩
      have c : 0 < 2 * (N * N₀) ^ 2 * N₁ := by positivity
      rw [← star (N * N₀) _ (Dvd.intro_left _ rfl) c (Dvd.intro _ rfl) t (smul_mem_of_dvd (Dvd.intro _ rfl) ht), norm_mul,
        ← D₂'.theta_norm_add_period (bounded_ideal_neighborhood.mul ⟨N, hN, ht⟩ _).commute_or_bounded_common_multiple (hg _ c (Dvd.intro_left _ rfl)), add_sub_cancel,
        mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hκ)])
    (by
      intro t' ht'
      obtain ⟨n, hn, hz⟩ := (ht'.hol_100 hD).hol_100 hD
      refine ⟨_, bounded_ideal_neighborhood.mul ⟨n, hn, hz⟩ (u₁ n * A' * w₂ n), n, hn, fun N hN hd => ?_⟩
      have : ConjugatePeriodLattice n (((D : ℤ) ^ 2) • 1) (b N * (u₁ n * A' * w₂ n)) := conjugate_period_lattice_iff_local.2 (by
        rw [map_mul, ← conjugate_period_lattice_iff_local.1 (cyclotomic_exponents_compatible n N hN hd)]
        simp only [b, map_mul, mul_assoc]
        rw [← mul_assoc (lie_representation_of_adjoint_generation n (w₁ n)), (hw₁ n hn).1, one_mul, ← mul_assoc (lie_representation_of_adjoint_generation n A), ← map_mul _ A, h_loc_18478, lie_representation_zsmul,
          map_one, smul_mul_assoc, mul_smul_comm, one_mul, (hw₂ n hn).2])
      obtain ⟨v, wed_100, e⟩ := this.exi_110 (e := 1) (N := n) (by simp) hz
      rw [complexify_matrix_rat_smul_1, map_one, smul_mulVec, one_mulVec, smul_smul, smul_smul] at e
      rw [mulVec_mulVec, ← map_mul]
      convert wed_100 using 1
      have h1 : ((((D : ℤ) ^ 2 : ℤ) : ℂ) * (D : ℂ)⁻¹ * (D : ℂ)⁻¹) = 1 := by push_cast; field_simp
      rw [h1, one_smul, Nat.cast_one, one_smul] at e
      rw [sub_eq_iff_eq_add']; exact e)
  have link : ∀ N, 0 < N → ConjugatePeriodLattice N (finite_index_system_data N * A) (B * u₁ N) := fun N hN => conjugate_period_lattice_iff_local.2 (by
    rw [map_mul _ B, conjugate_period_lattice_iff_local.1 (hB N hN)]
    simp only [b, map_mul, mul_assoc, (hw₁ N hN).1, mul_one])
  have hBs : Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω := vanish_of_conjugate_period_zeros fun N hN => conjugate_period_lattice_iff_local.2 (by
    obtain ⟨k₁, e₁, c₁⟩ := h₁.mul N hN
    obtain ⟨k₂, e₂, c₂⟩ := h₂.mul N hN
    have hk := zmod_eq_of_exponential_eq hN (e₁.symm.trans e₂)
    rw [conjugate_period_lattice_iff_local, map_mul, map_mul, representation_transpose, lie_representation_zsmul] at c₁ c₂
    have c₃ := congrArg (lie_representation_of_adjoint_generation N) hA
    rw [map_mul, map_mul, representation_transpose, lie_representation_zsmul] at c₃ ⊢
    rw [conjugate_period_lattice_iff_local.1 (hB N hN)]
    simp only [b, map_mul]
    have c₄ := (hw₁ N hN).2
    generalize lie_representation_of_adjoint_generation N (u₁ N) = U at *
    generalize lie_representation_of_adjoint_generation N (finite_index_system_data N) = V at *
    generalize lie_representation_of_adjoint_generation N (w₁ N) = W at *
    generalize lie_representation_of_adjoint_generation N A = X at *
    generalize lie_representation_of_adjoint_generation N Ω = O at *
    calc (V * X * W)ᵀ * O * (V * X * W) = Wᵀ * (Xᵀ * (Vᵀ * O * V) * X) * W := by
          simp only [transpose_mul, mul_assoc]
      _ = Wᵀ * ((((D : ℤ) ^ 2 : ℤ) : ZMod N) • (Uᵀ * O * U)) * W := by
          rw [c₂, c₁, mul_smul_comm, smul_mul_assoc, c₃, hk, smul_comm]
      _ = (((D : ℤ) ^ 2 : ℤ) : ZMod N) • ((U * W)ᵀ * O * (U * W)) := by
          simp only [transpose_mul, mul_assoc, mul_smul_comm, smul_mul_assoc]
      _ = _ := by rw [c₄]; simp)
  refine ⟨B, hBs, link, ?_⟩
  have hβ := complex_quadratic_matrix_scale hD hBs
  set β := (D : ℂ)⁻¹ • com_124 B with h_loc_17078
  have szp_100 : ∀ y, κ * h_arg_850 (β *ᵥ y) = G y := by
    refine complex_function_condition_2.rank_correction_bound ((complex_function_condition_const κ).mul (by simpa using D₂'.integral_of_derivation_valuation_bounds.1.comp β.mulVecLin 0)) hG.1 fun y hy => ?_
    obtain ⟨N, hN, ht⟩ := hy.hol_100 hD
    have ht' := smul_mem_of_dvd (Dvd.intro N₀ rfl) ht
    have c : 0 < 2 * (N * N₀) ^ 2 := by positivity
    obtain ⟨v, wed_100, e⟩ := (hB _ c).complex_matrix_vector_shift dvd_rfl ht'
    rw [h_loc_17078, smul_mulVec, ← mulVec_smul, e, D₂'.eve_101 (smul_mul_vec_mem_of_integral _ ht') wed_100,
      star _ _ (Dvd.intro_left _ rfl) c dvd_rfl _ ht', smul_inv_smul₀ h0]
  have h_loc_2977 : ∀ p q, exists_integral_adjoint_separator Ω (com_124 B *ᵥ (exists_nonzero_twisted_power_sum J₁' *ᵥ p + I • p)) (exists_nonzero_twisted_power_sum h_arg_6338 *ᵥ q + I • q) = 0 := fun p q => by
    refine exists_rescaled_parameter_bounds hF D₂'.ne (fun c y => ?_) (D₂'.integral_of_derivation_valuation_bounds.2 _ (complex_structure_eigenvector_1 D₂'.sq q))
    set v := (c * D) • (exists_nonzero_twisted_power_sum J₁' *ᵥ p + I • p) with h_loc_15804
    have e1 : c • com_124 B *ᵥ (exists_nonzero_twisted_power_sum J₁' *ᵥ p + I • p) = β *ᵥ v := by
      rw [h_loc_17078, h_loc_15804, smul_mulVec, mulVec_smul, smul_smul]; congr 1; field_simp
    obtain ⟨z, rfl⟩ : ∃ z, y = β *ᵥ z := ⟨-(com_124 Ω * βᵀ * com_124 Ω) *ᵥ y, by rw [mulVec_mulVec, (symplectic_block_bound hF hβ).2, one_mulVec]⟩
    have e2 := hG.2 v (by rw [h_loc_15804, mulVec_smul, complex_structure_eigenvector_1 D₁'.sq, smul_comm]) z
    rw [← szp_100, ← szp_100, mulVec_add, mul_left_comm] at e2
    rw [e1, mul_left_cancel₀ hκ e2, quadratic_pairing_congruence, hβ]; rfl
  have h_mem_2487 : bifiltration_and_deriv_compatibility_of_over Ω * bifiltration_and_deriv_compatibility_of_over Ω = -1 := by rw [← map_mul, hF.sq]; simp
  have h3 : (bifiltration_and_deriv_compatibility_of_over B * J₁')ᵀ * bifiltration_and_deriv_compatibility_of_over Ω + (bifiltration_and_deriv_compatibility_of_over B)ᵀ * (bifiltration_and_deriv_compatibility_of_over Ω * h_arg_6338) = 0 := by
    ext i j
    have := congrArg im (h_loc_2977 (siegel_lattice_integrality (Pi.single i 1)) (siegel_lattice_integrality (Pi.single j 1)))
    rw [← transform_eq_complexification B, mulVec_add, mulVec_smul] at this
    simp only [matrix_action_on_siegel_lattice, quadratic_pairing_add_left, separator_add_right, separator_smul_left, separator_smul_right, exists_integral_adjoint_separator, ← transform_eq_complexification Ω, mulVec_add, mulVec_smul] at this
    simpa [dotProduct, siegel_lattice_integrality, mul_apply, mulVec, Pi.single_apply, Finset.sum_add_distrib, add_comm, mul_comm] using this
  rw [eq_neg_of_add_eq_zero_right D₂'.sp, mul_neg, ← mul_assoc, ← transpose_mul, ← sub_eq_add_neg, ← sub_mul] at h3
  have h4 := congrArg (· * bifiltration_and_deriv_compatibility_of_over Ω) h3
  simp only [mul_assoc, h_mem_2487, mul_neg, mul_one, zero_mul, neg_eq_zero, sub_eq_zero] at h4
  exact transpose_injective h4

variable {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ scale_eq_1 h_arg_8115 : (ι → ℂ) → ℂ} {u u' : ℕ → Matrix ι ι ℤ}
theorem matrix_realization_zsmul (n : ℤ) (X : Matrix ι ι ℤ) : bifiltration_and_deriv_compatibility_of_over (n • X) = (n : ℝ) • bifiltration_and_deriv_compatibility_of_over X := by
  ext i j; rw [lift_integer_matrix_apply, Matrix.smul_apply, Matrix.smul_apply, lift_integer_matrix_apply]; simp
theorem is_unit_of_det_ne_zero {S : Matrix ι ι ℤ} (h : S.det ≠ 0) : IsUnit (bifiltration_and_deriv_compatibility_of_over S) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, bifiltration_and_deriv_compatibility_of_over, ← RingHom.map_det]; simpa using h
theorem exists_integral_matrix_of_commuting_action (D₁ : ApproximateRootTranslations Ω χ J Θ) (D₁' : ApproximateRootTranslations Ω χ' J' scale_eq_1) (h : ThetaConjugacySystem Ω σ Θ scale_eq_1 u) {t : Matrix ι ι ℤ}
    (ht : tᵀ * Ω + Ω * t = 0) (blo_104 : bifiltration_and_deriv_compatibility_of_over t * J = J * bifiltration_and_deriv_compatibility_of_over t) : ∃ (Δ : ℤ) (T : Matrix ι ι ℤ), Δ ≠ 0 ∧
      (∀ N, 0 < N → ConjugatePeriodLattice N (u N * (Δ • t)) (T * u N)) ∧ bifiltration_and_deriv_compatibility_of_over T * J' = J' * bifiltration_and_deriv_compatibility_of_over T := by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert 0 t.charpoly.roots.toFinset)
  simp only [Finset.mem_insert, Multiset.mem_toFinset, Polynomial.mem_roots t.charpoly_monic.ne_zero, not_or,
    Polynomial.IsRoot, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal] at hc
  obtain ⟨hc, hδ⟩ := hc
  set P := c • (1 : Matrix ι ι ℤ) + t with hP
  set Q := c • (1 : Matrix ι ι ℤ) - t with hQ
  have hD : 0 < Q.det.natAbs ^ 2 := by positivity
  have hD' : ((Q.det.natAbs ^ 2 : ℕ) : ℤ) = Q.det * Q.det := by push_cast; rw [sq_abs, sq]
  set D := Q.det.natAbs ^ 2
  set A := Q.det • (P * Q.adjugate) with hA
  have h_loc_19459 : A * Q = (D : ℤ) • P := by
    rw [hA, smul_mul_assoc, mul_assoc, adjugate_mul, mul_smul_comm, mul_one, smul_smul, hD']
  have hPQ : Pᵀ * Ω * P = Qᵀ * Ω * Q := by
    simp only [hP, hQ, transpose_add, transpose_sub, transpose_smul, transpose_one, add_mul, mul_add, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, eq_neg_of_add_eq_zero_left ht]
    module
  have coordinate_field_const : bifiltration_and_deriv_compatibility_of_over P * J = J * bifiltration_and_deriv_compatibility_of_over P := by simp only [hP, map_add, matrix_realization_zsmul, map_one, add_mul, mul_add, blo_104]; simp
  have differential_coefficient_eval : bifiltration_and_deriv_compatibility_of_over Q * J = J * bifiltration_and_deriv_compatibility_of_over Q := by simp only [hQ, map_sub, matrix_realization_zsmul, map_one, sub_mul, mul_sub, blo_104]; simp
  obtain ⟨B, -, hB, h_loc_13168⟩ := addition_formula_derivatives D₁ D₁ D₁' D₁' h h (A := A) hD (by
      calc Aᵀ * Ω * A = (Q.det * Q.det) • (Q.adjugateᵀ * (Pᵀ * Ω * P) * Q.adjugate) := by
            simp only [hA, transpose_smul, transpose_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
        _ = (Q.det * Q.det) • ((Q * Q.adjugate)ᵀ * Ω * (Q * Q.adjugate)) := by
            rw [hPQ]; simp only [transpose_mul, mul_assoc]
        _ = _ := by
            simp only [mul_adjugate, transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
              mul_one, hD', sq])
    ((is_unit_of_det_ne_zero hδ).mul_right_cancel (by
      rw [mul_assoc, ← differential_coefficient_eval, ← mul_assoc, mul_assoc J, ← map_mul, h_loc_19459, matrix_realization_zsmul, smul_mul_assoc, mul_smul_comm, coordinate_field_const]))
  set S := (D : ℤ) • (1 : Matrix ι ι ℤ) + B with hS
  have hE : ∀ N, 0 < N → ((D : ℤ) : ZMod N) • (lie_representation_of_adjoint_generation N (u N) * ((c : ZMod N) • 1 + lie_representation_of_adjoint_generation N t)) =
      lie_representation_of_adjoint_generation N B * lie_representation_of_adjoint_generation N (u N) * ((c : ZMod N) • 1 - lie_representation_of_adjoint_generation N t) := fun N hN => by
    have e1 := congrArg (lie_representation_of_adjoint_generation N) h_loc_19459
    have e2 := conjugate_period_lattice_iff_local.1 (hB N hN)
    simp only [map_mul, lie_representation_zsmul, hP, hQ, map_add, map_sub, map_one] at e1 e2
    rw [← e2, mul_assoc, e1, mul_smul_comm]
  have h_loc_15499 : ∀ N, lie_representation_of_adjoint_generation N S = ((D : ℤ) : ZMod N) • 1 + lie_representation_of_adjoint_generation N B := fun N => by rw [hS, map_add, lie_representation_zsmul, map_one]
  have hΔ : S.det ≠ 0 := fun h0 => by
    obtain ⟨w, -, hw⟩ := h.exi_104 D₁'
    have : (2 * c * D) ^ Fintype.card ι = 0 := int_eq_zero_of_all_pos_dvd fun N hN => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have e1 : lie_representation_of_adjoint_generation N S * (lie_representation_of_adjoint_generation N (u N) * ((c : ZMod N) • 1 - lie_representation_of_adjoint_generation N t)) = ((2 * c * D : ℤ) : ZMod N) • lie_representation_of_adjoint_generation N (u N) := by
        rw [h_loc_15499, add_mul, ← mul_assoc (lie_representation_of_adjoint_generation N B), ← hE N hN]
        simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_add, mul_sub]
        push_cast; module
      have e2 := congrArg (fun X => (X * lie_representation_of_adjoint_generation N (w N)).det) e1
      have spe_100 : (lie_representation_of_adjoint_generation N S).det = 0 := by rw [lie_representation_of_adjoint_generation, ← RingHom.map_det, h0, map_zero]
      simp only [smul_mul_assoc, (hw N hN).2, det_mul, spe_100, zero_mul, det_smul, det_one, mul_one] at e2
      rw [Int.cast_pow, ← e2]
    have h2 := pow_eq_zero_iff (M₀ := ℤ) (n := Fintype.card ι + 1) (a := 2 * c * D) (by omega)
    rw [pow_succ, this, zero_mul] at h2
    exact mul_ne_zero (mul_ne_zero two_ne_zero hc) (by exact_mod_cast hD.ne') (h2.1 rfl)
  refine ⟨S.det, S.adjugate * (c • (B - (D : ℤ) • 1)), hΔ, fun N hN => conjugate_period_lattice_iff_local.2 ?_, (is_unit_of_det_ne_zero hΔ).mul_left_cancel ?_⟩
  · have e1 : lie_representation_of_adjoint_generation N S * (lie_representation_of_adjoint_generation N (u N) * lie_representation_of_adjoint_generation N t) = lie_representation_of_adjoint_generation N (c • (B - (D : ℤ) • 1)) * lie_representation_of_adjoint_generation N (u N) := by
      have := hE N hN
      simp only [h_loc_15499, lie_representation_zsmul, map_sub, map_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_add, mul_sub,
        add_mul, sub_mul, mul_assoc] at this ⊢
      linear_combination (norm := module) this
    rw [map_mul, map_mul, map_mul, mul_assoc, ← e1, ← mul_assoc, ← map_mul _ S.adjugate, adjugate_mul, lie_representation_zsmul,
      lie_representation_zsmul, map_one, smul_mul_assoc, mul_smul_comm, one_mul]
  · have cS : bifiltration_and_deriv_compatibility_of_over S * J' = J' * bifiltration_and_deriv_compatibility_of_over S := by simp only [hS, map_add, matrix_realization_zsmul, map_one, add_mul, mul_add, h_loc_13168]; simp
    rw [← mul_assoc, ← mul_assoc _ J', cS,           mul_assoc J', ← map_mul, ← mul_assoc, mul_adjugate]
    simp only [map_mul, matrix_realization_zsmul, map_sub, map_one,   smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_sub, sub_mul,
      h_loc_13168]
theorem ThetaConjugacySystem.witt_filtration_finset_prod (h : ThetaConjugacySystem Ω σ Θ scale_eq_1 u) : ThetaConjugacySystem (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => scale_eq_1 (y ∘ .inl) * scale_eq_1 (y ∘ .inr)) fun N => fromBlocks (u N) 0 0 (u N) := by
  obtain ⟨κ, hκ, wed_100⟩ := h.val
  refine ⟨fun N N' a b => ?_, fun N hN => ?_, κ * κ, mul_ne_zero hκ hκ, fun N N' a b y ⟨m, hm⟩ => ?_⟩
  · have := h.cyclotomic_exponents_compatible N N' a b
    rintro (i | i) (j | j) <;> first | exact this i j | simp
  · obtain ⟨k, h1, h2⟩ := h.mul N hN
    refine ⟨k, h1, ?_⟩
    simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, transpose_zero, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, smul_zero]
    rintro (i | i) (j | j) <;> first | exact h2 i j | simp
  · have e1 : (com_124 (fromBlocks (u N') 0 0 (u N')) *ᵥ y) ∘ .inl = com_124 (u N') *ᵥ (y ∘ .inl) := by
      ext i; simp [mulVec, dotProduct, complexify_quadratic_matrix_apply]
    have e2 : (com_124 (fromBlocks (u N') 0 0 (u N')) *ᵥ y) ∘ .inr = com_124 (u N') *ᵥ (y ∘ .inr) := by
      ext i; simp [mulVec, dotProduct, complexify_quadratic_matrix_apply]
    rw [map_mul, e1, e2, wed_100 N N' a b (y ∘ .inl) ⟨m ∘ .inl, funext fun i => congrFun hm (.inl i)⟩,
      wed_100 N N' a b (y ∘ .inr) ⟨m ∘ .inr, funext fun i => congrFun hm (.inr i)⟩]
    ring
theorem exists_conjugate_period_lattice_matrix (D₁ : ApproximateRootTranslations Ω χ J Θ) (D₁' : ApproximateRootTranslations Ω χ' J' scale_eq_1) (h : ThetaConjugacySystem Ω σ Θ scale_eq_1 u) {φ : Matrix ι ι ℤ}
    (blo_104 : bifiltration_and_deriv_compatibility_of_over φ * J = J * bifiltration_and_deriv_compatibility_of_over φ) : ∃ (Δ : ℤ) (T : Matrix ι ι ℤ), Δ ≠ 0 ∧
      (∀ N, 0 < N → ConjugatePeriodLattice N (u N * (Δ • φ)) (T * u N)) ∧ bifiltration_and_deriv_compatibility_of_over T * J' = J' * bifiltration_and_deriv_compatibility_of_over T := by
  have hb : ∀ a b c d : Matrix ι ι ℤ, bifiltration_and_deriv_compatibility_of_over (fromBlocks a b c d) = fromBlocks (bifiltration_and_deriv_compatibility_of_over a) (bifiltration_and_deriv_compatibility_of_over b) (bifiltration_and_deriv_compatibility_of_over c) (bifiltration_and_deriv_compatibility_of_over d) := fun a b c d => by
    ext (i | i) (j | j) <;> rfl
  have h_mem_2487 : bifiltration_and_deriv_compatibility_of_over Ω * bifiltration_and_deriv_compatibility_of_over Ω = -1 := by rw [← map_mul, D₁.form.sq]; simp
  have a1 := eq_neg_of_add_eq_zero_right D₁.sp
  have a2 : J * bifiltration_and_deriv_compatibility_of_over Ω = -(bifiltration_and_deriv_compatibility_of_over Ω * Jᵀ) := by
    have := congrArg (fun X => bifiltration_and_deriv_compatibility_of_over Ω * X * bifiltration_and_deriv_compatibility_of_over Ω) a1
    simp only [← mul_assoc, h_mem_2487, mul_neg, neg_mul, one_mul] at this
    rw [mul_assoc _ (bifiltration_and_deriv_compatibility_of_over Ω), h_mem_2487] at this
    simpa [neg_eq_iff_eq_neg] using this
  obtain ⟨Δ, T, h1, h2, h3⟩ := exists_integral_matrix_of_commuting_action D₁.witt_filtration_finset_prod D₁'.witt_filtration_finset_prod h.witt_filtration_finset_prod (t := fromBlocks 0 φ (Ω * φᵀ * Ω) 0) (by
      have evr_100 : (Ω * φᵀ * Ω)ᵀ * Ω + Ω * φ = 0 := by simp [D₁.form.ad_kernel_stable, mul_assoc, D₁.form.sq]
      have blm_100 : φᵀ * Ω + Ω * (Ω * φᵀ * Ω) = 0 := by simp [← mul_assoc, D₁.form.sq]
      simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, transpose_zero, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, evr_100, blm_100, fromBlocks_zero]) (by
      have evr_100 : bifiltration_and_deriv_compatibility_of_over (Ω * φᵀ * Ω) * J = J * bifiltration_and_deriv_compatibility_of_over (Ω * φᵀ * Ω) := by
        rw [map_mul, map_mul, matrix_map_transpose, mul_assoc, a1, ← mul_assoc J, ← mul_assoc J, a2, mul_neg, neg_mul, neg_mul,
          ← mul_assoc, mul_assoc (bifiltration_and_deriv_compatibility_of_over Ω), mul_assoc (bifiltration_and_deriv_compatibility_of_over Ω) Jᵀ, ← transpose_mul, ← transpose_mul, blo_104]
      simp only [hb, fromBlocks_multiply, map_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, evr_100, blo_104])
  refine ⟨Δ, T.toBlocks₁₂, h1, fun N hN i j => ?_, ?_⟩
  · have := h2 N hN (.inl i) (.inr j)
    rw [← fromBlocks_toBlocks T] at this
    simp only [fromBlocks_smul, fromBlocks_multiply, smul_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add] at this
    exact this
  · rw [← fromBlocks_toBlocks T, hb] at h3
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_inj] at h3
    exact h3.2.1
theorem ThetaConjugacySystem.trans {σ' : ℂ ≃+* ℂ} (h : ThetaConjugacySystem Ω σ Θ scale_eq_1 u) (h' : ThetaConjugacySystem Ω σ' scale_eq_1 h_arg_8115 u') :
    ThetaConjugacySystem Ω (σ.trans σ') Θ h_arg_8115 fun N => u' N * u N := by
  obtain ⟨κ, hκ, wed_100⟩ := h.val
  obtain ⟨κ', hκ', hv'⟩ := h'.val
  refine ⟨fun N N' a b => conjugate_period_lattice_iff_local.2 ?_, fun N hN => ?_, σ' κ * κ', by simp [hκ, hκ'], fun N N' a b y hy => ?_⟩
  · simp only [map_mul, conjugate_period_lattice_iff_local.1 (h.cyclotomic_exponents_compatible N N' a b), conjugate_period_lattice_iff_local.1 (h'.cyclotomic_exponents_compatible N N' a b)]
  · obtain ⟨k, a, b⟩ := h.mul N hN
    obtain ⟨k', a', b'⟩ := h'.mul N hN
    refine ⟨k * k', ?_, ?_⟩
    · rw [RingEquiv.trans_apply, a, ← mul_one_div, map_ex_int_mul a', Int.cast_mul, mul_div_assoc]
    · simp only [conjugate_period_lattice_iff_local, map_mul, representation_transpose, lie_representation_zsmul, transpose_mul] at b b' ⊢
      rw [mul_assoc, mul_assoc, ← mul_assoc (lie_representation_of_adjoint_generation N Ω), ← mul_assoc (lie_representation_of_adjoint_generation N (u' N))ᵀ, ← mul_assoc (lie_representation_of_adjoint_generation N (u' N))ᵀ, b',
        smul_mul_assoc, mul_smul_comm, ← mul_assoc, b, smul_smul, Int.cast_mul, mul_comm]
  · rw [RingEquiv.trans_apply, wed_100 N N' a b y hy, map_mul, hv' N N' a b _ (smul_mul_vec_mem_of_integral _ hy), map_mul, mulVec_mulVec,
      mul_assoc]
theorem exists_nonzero_theta_multiplier_1 (D₁ : ApproximateRootTranslations Ω χ J Θ) (D₁' : ApproximateRootTranslations Ω χ' J' scale_eq_1) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω)
    (hχ : ∀ m, χ' (γ *ᵥ m) = χ m) (blo_104 : bifiltration_and_deriv_compatibility_of_over γ * J = J' * bifiltration_and_deriv_compatibility_of_over γ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, Θ y = κ * scale_eq_1 (com_124 γ *ᵥ y) := by
  have ha : (com_124 γ)ᵀ * com_124 Ω * com_124 γ = com_124 Ω := by rw [← complexify_transpose_1, ← map_mul, ← map_mul, hγ]
  obtain ⟨c, hc⟩ := D₁.uniq _ (period_family_comp_matrix ha (by rw [← transform_eq_complexification, ← map_mul, ← map_mul, blo_104]) D₁'.integral_of_derivation_valuation_bounds) fun m =>
    funext fun y => by rw [translate_comp_mul_vec ha, complexify_matrix_mul_vec_eq, D₁'.law, hχ]; rfl
  have h0 : c ≠ 0 := fun h => D₁'.ne (funext fun y => by
    simpa [h, (symplectic_block_bound D₁.form ha).2, -mul_neg] using congrFun hc ((-(com_124 Ω * (com_124 γ)ᵀ * com_124 Ω)) *ᵥ y))
  refine ⟨c⁻¹, inv_ne_zero h0, fun y => ?_⟩
  rw [show scale_eq_1 (com_124 γ *ᵥ y) = c * Θ y from congrFun hc y, inv_mul_cancel_left₀ h0]
theorem character_mul_vec_eq (D₁ : ApproximateRootTranslations Ω χ J Θ) (D₁' : ApproximateRootTranslations Ω χ' J' scale_eq_1) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) {κ : ℂ}
    (h : ∀ y, bounded_ideal_neighborhood y → Θ y = κ * scale_eq_1 (com_124 γ *ᵥ y)) (m : ι → ℤ) : χ' (γ *ᵥ m) = χ m := by
  have ha : (com_124 γ)ᵀ * com_124 Ω * com_124 γ = com_124 Ω := by rw [← complexify_transpose_1, ← map_mul, ← map_mul, hγ]
  have h' := D₁.integral_of_derivation_valuation_bounds.1.rank_correction_bound ((complex_function_condition_const κ).mul (by simpa using D₁'.integral_of_derivation_valuation_bounds.1.comp (com_124 γ).mulVecLin 0)) h
  obtain ⟨y, hy⟩ := Function.ne_iff.1 D₁.ne
  have := h' (y + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m)
  rw [mulVec_add, complexify_matrix_mul_vec_eq, D₁.theta_transform_formula, D₁'.theta_transform_formula, ← complexify_matrix_mul_vec_eq, quadratic_pairing_congruence, ha, mul_left_comm, ← h'] at this
  exact (mul_right_cancel₀ (ex_pow_succ_ne_zero _) (mul_right_cancel₀ hy this)).symm
theorem theta_conjugacy_identity {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) (h : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, Θ y = κ * scale_eq_1 (com_124 γ *ᵥ y)) :
    ThetaConjugacySystem Ω (RingEquiv.refl ℂ) Θ scale_eq_1 fun _ => γ := by
  obtain ⟨κ, hκ, h⟩ := h
  exact ⟨fun _ _ _ _ => conjugate_period_lattice_iff_local.2 rfl, fun N _ => ⟨1, by simp, conjugate_period_lattice_iff_local.2 (by rw [hγ, one_smul])⟩, κ, hκ,
    fun _ _ _ _ y _ => h y⟩

end SiegelGeometry.number_field_prime_condition_16
