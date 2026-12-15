module
public import P.PeriodActionMul_M71763

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MatrixFiniteSum_1

variable {g : ℕ}

private def principal_congruence_condition (g M : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  ∃ (σ : Der_100 g M ≃ Der_100 g M) (ζ : Der_100 g M → ℂ),
    (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
    (∀ T : Finset (Der_100 g M), admissible_rank_indices M T →
      admissible_rank_indices M (T.map σ.toEmbedding)) ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      ∃ h : ℂ, h ^ 2 = (period_matrix_action γ τ).det ∧
        ∀ c, theta_value_at_level M (siegel_transform γ τ) c = h * ζ c * theta_value_at_level M τ (σ c)

private lemma root_of_unity_residue_separation (hsym : polynomial_expansion_condition_1) {M : ℕ} (hM : 0 < M)
    (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (p q : Der_100 g M → Fin g → ℤ)
    (ξ : Der_100 g M → ℂ) (hξ : ∀ c, ξ c ^ (8 * M ^ 2) = 1)
    (hinj : ∀ c c', (∀ j, (M : ℤ) ∣ p c j - p c' j) → (∀ j, (M : ℤ) ∣ q c j - q c' j) → c = c')
    (h_le_6844 : ∀ c, theta_index_condition M c → ∀ j, (M : ℤ) ∣ 4 * p c j ∧ (M : ℤ) ∣ 4 * q c j)
    (h_loc_5256 : ∀ c c', theta_index_condition M c → theta_index_condition M c' →
      (∀ j, (2 : ℤ) ∣ 4 * p c j / M - 4 * p c' j / M) →
      (∀ j, (2 : ℤ) ∣ 4 * q c j / M - 4 * q c' j / M) → characteristic_multiindices M c = characteristic_multiindices M c')
    (hf : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∃ h : ℂ,
      h ^ 2 = (period_matrix_action γ τ).det ∧ ∀ c, theta_value_at_level M (siegel_transform γ τ) c =
        h * ξ c * theta_characteristic_value τ (fun j => (p c j : ℝ) / M) (fun j => (q c j : ℝ) / M)) :
    principal_congruence_condition g M γ := by
  let f : Der_100 g M → Der_100 g M :=
    fun c => (residue_vector_1 M hM (p c), residue_vector_1 M hM (q c))
  have finj : Function.Injective f := by
    intro c c' hcc
    simp only [f, Prod.mk.injEq] at hcc
    apply hinj
    · intro j
      have e := congrArg (fun v => ((v j : ℕ) : ℤ)) hcc.1
      simp only [cast_residue_eq_mod] at e
      exact Int.ModEq.dvd e.symm
    · intro j
      have e := congrArg (fun v => ((v j : ℕ) : ℤ)) hcc.2
      simp only [cast_residue_eq_mod] at e
      exact Int.ModEq.dvd e.symm
  have hq : ∀ c, theta_index_condition M c → theta_index_condition M (f c) := by
    intro c hc j
    obtain ⟨h1, h2⟩ := h_le_6844 c hc j
    have e1 := (four_mul_mod_parity hM h1).1
    have e2 := (four_mul_mod_parity hM h2).1
    rw [← cast_residue_eq_mod hM (p c) j] at e1
    rw [← cast_residue_eq_mod hM (q c) j] at e2
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
  have nonvanishing_on_closed_ball_of_frequently : ∀ c c', theta_index_condition M c → theta_index_condition M c' →
      characteristic_multiindices M (f c) = characteristic_multiindices M (f c') → characteristic_multiindices M c = characteristic_multiindices M c' := by
    intro c c' hc hc' h
    obtain ⟨h1, h2⟩ := (characteristic_difference_even _ _).mp h
    apply h_loc_5256 c c' hc hc'
    · intro j
      have h := h1 j
      have e1 := (four_mul_mod_parity hM (h_le_6844 c hc j).1).2
      have e2 := (four_mul_mod_parity hM (h_le_6844 c' hc' j).1).2
      simp only [f, cast_residue_eq_mod] at h
      generalize 4 * (p c j % (M : ℤ)) / (M : ℤ) = A at h e1
      generalize 4 * (p c' j % (M : ℤ)) / (M : ℤ) = A' at h e2
      generalize 4 * p c j / (M : ℤ) = B at e1 ⊢
      generalize 4 * p c' j / (M : ℤ) = B' at e2 ⊢
      omega
    · intro j
      have h := h2 j
      have e1 := (four_mul_mod_parity hM (h_le_6844 c hc j).2).2
      have e2 := (four_mul_mod_parity hM (h_le_6844 c' hc' j).2).2
      simp only [f, cast_residue_eq_mod] at h
      generalize 4 * (q c j % (M : ℤ)) / (M : ℤ) = A at h e1
      generalize 4 * (q c' j % (M : ℤ)) / (M : ℤ) = A' at h e2
      generalize 4 * q c j / (M : ℤ) = B at e1 ⊢
      generalize 4 * q c' j / (M : ℤ) = B' at e2 ⊢
      omega
  refine ⟨Equiv.ofBijective f ⟨finj, Finite.injective_iff_surjective.mp finj⟩,
    fun c => ξ c * exp (2 * Real.pi * I * (((fun j => ((p c j % M : ℤ) : ℝ) / M) ⬝ᵥ
      fun j => ((q c j / M : ℤ) : ℝ) : ℝ) : ℂ)), fun c => ?_, fun T hT => ?_, fun τ hτ => ?_⟩
  · rw [mul_pow, hξ, one_mul]
    exact exp_rational_dot_int_pow_eq_one M (fun j => p c j % M) (fun j => q c j / M)
  · have e : T.map (Equiv.ofBijective f ⟨finj, Finite.injective_iff_surjective.mp finj⟩).toEmbedding
        = T.image f := by
      rw [Finset.map_eq_image]
      rfl
    rw [e]
    exact characteristic_multiindices_reflect_eq f finj hq nonvanishing_on_closed_ball_of_frequently T hT
  · obtain ⟨h, hh, hc⟩ := hf τ hτ
    refine ⟨h, hh, fun c => ?_⟩
    rw [hc, exp_dot_mod_eq hsym hM]
    simp only [mul_assoc]
    rfl

private lemma matrix_condition_one (M : ℕ) : principal_congruence_condition g M 1 := by
  have h_loc_5274 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j
    simp [toBlocks₁₁, one_apply]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j
    simp [toBlocks₁₂, one_apply]
  refine ⟨Equiv.refl _, fun _ => 1, fun _ => one_pow _, fun T hT => by simpa using hT,
    fun τ _ => ⟨1, ?_, fun c => ?_⟩⟩
  · simp [period_matrix_action_one]
  · simp [siegel_transform, siegel_matrix_transform, period_matrix_action_one, h_loc_5274, h12]

private lemma matrix_condition_mul (hact : siegel_transform_action_laws) {M : ℕ}
    {γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ' : γ' ∈ symplecticGroup (Fin g) ℤ)
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h' : principal_congruence_condition g M γ')
    (h : principal_congruence_condition g M γ) : principal_congruence_condition g M (γ' * γ) := by
  obtain ⟨σ', ζ', hζ', ht', hf'⟩ := h'
  obtain ⟨σ, ζ, hζ, ht, hf⟩ := h
  refine ⟨σ'.trans σ, fun c => ζ' c * ζ (σ' c), fun c => by rw [mul_pow, hζ', hζ, one_mul],
    fun T hT => ?_, fun τ hτ => ?_⟩
  · rw [Equiv.trans_toEmbedding, ← Finset.map_map]
    exact ht _ (ht' T hT)
  obtain ⟨hu, hs, hcomp⟩ := hact g γ hγ τ hτ
  obtain ⟨k, hk, h_cont_126⟩ := hf τ hτ
  obtain ⟨k', hk', h_loc_16273⟩ := hf' _ hs
  refine ⟨k' * k, ?_, fun c => ?_⟩
  · rw [period_action_mul_1 _ _ _ hu, det_mul, mul_pow, hk', hk]
  · rw [hcomp γ' hγ', h_loc_16273, h_cont_126, Equiv.trans_apply]
    ring

private lemma matrix_condition_inverse (hact : siegel_transform_action_laws) {M : ℕ} (hM : 0 < M)
    {γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hδ : δ ∈ symplecticGroup (Fin g) ℤ) (h_loc_24492 : γ * δ = 1) (h : principal_congruence_condition g M γ) :
    principal_congruence_condition g M δ := by
  obtain ⟨σ, ζ, hζ, ht, hf⟩ := h
  have prime_measure_eq_1 : ∀ c, ζ c ≠ 0 := by
    intro c h0
    have := hζ c
    rw [h0, zero_pow (by positivity)] at this
    exact zero_ne_one this
  refine ⟨σ.symm, fun d => (ζ (σ.symm d))⁻¹, fun d => by rw [inv_pow, hζ, inv_one],
    admissible_rank_indices_reindex σ ht, fun τ hτ => ?_⟩
  obtain ⟨h_mem_2473, hsδ, h_arg_13080⟩ := hact g δ hδ τ hτ
  obtain ⟨h_arg_11660, -, -⟩ := hact g γ hγ _ hsδ
  have hlo_120 : siegel_transform γ (siegel_transform δ τ) = τ := by
    rw [← h_arg_13080 γ hγ, h_loc_24492]
    have h_loc_5274 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
      ext i j
      simp [toBlocks₁₁, one_apply]
    have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
      ext i j
      simp [toBlocks₁₂, one_apply]
    simp [siegel_transform, siegel_matrix_transform, period_matrix_action_one, h_loc_5274, h12]
  obtain ⟨k, hk, h_cont_126⟩ := hf _ hsδ
  rw [hlo_120] at h_cont_126
  have matrix_comparison_of_local_data : k ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hk
    exact h_arg_11660.ne_zero hk.symm
  have h_loc_20504 := period_action_mul_1 γ δ τ h_mem_2473
  rw [h_loc_24492, period_matrix_action_one] at h_loc_20504
  have dif_105 := congrArg Matrix.det h_loc_20504
  rw [det_one, det_mul, ← hk] at dif_105
  refine ⟨k⁻¹, ?_, fun d => ?_⟩
  · rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right dif_105.symm
  · have e := h_cont_126 (σ.symm d)
    rw [Equiv.apply_symm_apply] at e
    rw [e]
    field_simp [prime_measure_eq_1 (σ.symm d), matrix_comparison_of_local_data]

private lemma matrix_condition_symplectic_form (hinv : theta_characteristic_inversion_formula) (hsym : polynomial_expansion_condition_1)
    {M : ℕ} (hM : 0 < M) : principal_congruence_condition g M (J (Fin g) ℤ) := by
  have e1 : exp (Real.pi / 4 * I) ^ 2 = I := by
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  set κ : ℂ := exp (Real.pi / 4 * I) ^ g with hκ
  have h_loc_8506 : κ ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have h_loc_17468 : κ ^ 2 = I ^ g := by rw [hκ, ← pow_mul, mul_comm g 2, pow_mul, e1]
  have h_loc_13192 : κ ^ 8 = 1 := by
    rw [show 8 = 2 * 4 from rfl, pow_mul, h_loc_17468, ← pow_mul, mul_comm g 4, pow_mul,
      Complex.I_pow_four, one_pow]
  have hden : ∀ τ, period_matrix_action (J (Fin g) ℤ) τ = τ := by
    intro τ
    simp [period_matrix_action, J]
  have hact : ∀ τ, siegel_transform (J (Fin g) ℤ) τ = -τ⁻¹ := by
    intro τ
    have hm : ((-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ)) = -1 := by
      ext i j
      by_cases h : i = j <;> simp [one_apply, h]
    rw [siegel_transform, hden]
    simp [siegel_matrix_transform, J, hm]
  have hdvd : ∀ c : Der_100 g M, theta_index_condition M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  apply root_of_unity_residue_separation hsym hM _ (fun c j => ((c.2 j : ℕ) : ℤ))
    (fun c j => -((c.1 j : ℕ) : ℤ)) (fun c => κ⁻¹ * exp (2 * Real.pi * I *
      (((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ fun j => (((c.2 j : ℕ) : ℤ) : ℝ) / M : ℝ) : ℂ)))
  · intro c
    rw [mul_pow, exp_rational_dot_pow_eq_one hM, inv_pow, show 8 * M ^ 2 = 8 * M ^ 2 from rfl, pow_mul,
      h_loc_13192, one_pow, inv_one, one_mul]
  · intro c c' h1 h2
    refine Prod.ext (funext fun j => ?_) (funext fun j => fin_eq_of_dvd_sub (h1 j))
    have := h2 j
    rw [neg_sub_neg] at this
    exact (fin_eq_of_dvd_sub this).symm
  · intro c hc j
    refine ⟨(hdvd c hc j).2, ?_⟩
    rw [mul_neg]
    exact (dvd_neg).mpr (hdvd c hc j).1
  · intro c c' hc hc' h1 h2
    rw [characteristic_difference_even]
    refine ⟨fun j => ?_, h1⟩
    have := h2 j
    simp only [mul_neg] at this
    rw [Int.neg_ediv_of_dvd (hdvd c hc j).1, Int.neg_ediv_of_dvd (hdvd c' hc' j).1,
      neg_sub_neg] at this
    exact dvd_sub_comm.mp this
  · intro τ hτ
    obtain ⟨h, hh, hθ⟩ := hinv g τ hτ
    refine ⟨h * κ, ?_, fun c => ?_⟩
    · rw [hden, mul_pow, hh, h_loc_17468, det_neg, det_smul, Fintype.card_fin]
      calc (-1 : ℂ) ^ g * (I ^ g * τ.det) * I ^ g = ((-1) * I * I) ^ g * τ.det := by ring
        _ = τ.det := by
          rw [show (-1 : ℂ) * I * I = 1 by rw [mul_assoc, I_mul_I]; ring, one_pow, one_mul]
    · rw [hact, (hsym g).2.2, hθ]
      have hneg : -(fun j => ((c.1 j : ℕ) : ℝ) / M) =
          fun j => ((-((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M := by
        funext j
        simp [neg_div]
      rw [hneg, cast_fin_div_eq c.1, cast_fin_div_eq c.2, mul_assoc h κ, ← mul_assoc κ,
        mul_inv_cancel₀ h_loc_8506, one_mul]

private lemma matrix_condition_upper_unipotent (trace_bound_of_entry_bounds : polynomial_coefficient_condition_22)
    (hsym : polynomial_expansion_condition_1) {M : ℕ} (hM2 : 2 ∣ M) (hM : 0 < M)
    (B : Matrix (Fin g) (Fin g) ℤ) (hB : B.IsSymm) :
    principal_congruence_condition g M (fromBlocks 1 B 0 1) := by
  obtain ⟨m, hm⟩ := hM2
  have first_period_eq : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have h_loc_17113 : (M : ℤ) = 2 * m := by exact_mod_cast hm
  have h_loc_23855 : (M : ℝ) = 2 * m := by exact_mod_cast hm
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hden : ∀ τ, period_matrix_action (fromBlocks 1 B 0 1) τ = 1 := by
    intro τ
    simp [period_matrix_action]
  have hact : ∀ τ, siegel_transform (fromBlocks 1 B 0 1) τ = τ + B.map Int.cast := by
    intro τ
    simp [siegel_transform, siegel_matrix_transform, hden]
  have hdvd : ∀ c : Der_100 g M, theta_index_condition M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  have h_le_6021 : ∀ c : Der_100 g M, theta_index_condition M c → ∀ j,
      (M : ℤ) ∣ 4 * (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j := by
    intro c hc j
    rw [scalar_mul_matrix_vector_entry]
    exact dvd_mul_vec_of_dvd_entries B (fun k => (hdvd c hc k).1) j
  have h_le_1496 : ∀ j, (M : ℤ) ∣ 4 * (m * B j j) := fun j => ⟨2 * B j j, by rw [h_loc_17113]; ring⟩
  have hq4 : ∀ c : Der_100 g M, theta_index_condition M c → ∀ j,
      4 * (((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j + m * B j j) / M =
        4 * ((c.2 j : ℕ) : ℤ) / M + (B *ᵥ fun k => 4 * ((c.1 k : ℕ) : ℤ) / M) j + 2 * B j j := by
    intro c hc j
    rw [mul_add, mul_add, Int.add_ediv_of_dvd_right (h_le_1496 j),
      Int.add_ediv_of_dvd_right (h_le_6021 c hc j), scalar_mul_matrix_vector_entry,
      mul_vec_div_eq_mul_vec_div_entries B first_period_eq (fun k => by exact (hdvd c hc k).1),
      show 4 * ((m : ℤ) * B j j) = M * (2 * B j j) by rw [h_loc_17113]; ring,
      Int.mul_ediv_cancel_left _ first_period_eq]
  apply root_of_unity_residue_separation hsym hM _ (fun c j => ((c.1 j : ℕ) : ℤ))
    (fun c j => ((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j + m * B j j)
    (fun c => exp (-(Real.pi * I *
      (((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ
          fun i => ((B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) i : ℝ) / M : ℝ) +
        ((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ fun j => (B j j : ℝ) : ℝ)))))
  · intro c
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    refine exp_pow_eq_one_of_period (-(4 * ((fun j => ((c.1 j : ℕ) : ℤ)) ⬝ᵥ
      B *ᵥ fun j => ((c.1 j : ℕ) : ℤ)) + 4 * M * ((fun j => ((c.1 j : ℕ) : ℤ)) ⬝ᵥ
        fun j => B j j))) ?_
    rw [dot_product_div_div, dot_product_div_left]
    push_cast
    field_simp
    ring
  · intro c c' h1 h2
    have e1 : c.1 = c'.1 := funext fun j => fin_eq_of_dvd_sub (h1 j)
    simp only [e1, add_sub_add_right_eq_sub] at h2
    exact Prod.ext e1 (funext fun j => fin_eq_of_dvd_sub (h2 j))
  · intro c hc j
    refine ⟨(hdvd c hc j).1, ?_⟩
    rw [mul_add, mul_add]
    exact dvd_add (dvd_add (hdvd c hc j).2 (h_le_6021 c hc j)) (h_le_1496 j)
  · intro c c' hc hc' h1 h2
    rw [characteristic_difference_even]
    refine ⟨h1, fun j => ?_⟩
    have h2' := h2 j
    rw [hq4 c hc j, hq4 c' hc' j] at h2'
    have submodule_independence : (2 : ℤ) ∣ (B *ᵥ fun k => 4 * ((c.1 k : ℕ) : ℤ) / M) j -
        (B *ᵥ fun k => 4 * ((c'.1 k : ℕ) : ℤ) / M) j := by
      rw [← Pi.sub_apply, ← mulVec_sub]
      exact dvd_mul_vec_of_dvd_entries B (fun k => h1 k) j
    have := dvd_sub h2' submodule_independence
    convert this using 1
    ring
  · intro τ hτ
    refine ⟨1, by rw [hden, det_one, one_pow], fun c => ?_⟩
    rw [hact, (hsym g).2.2, trace_bound_of_entry_bounds g τ hτ B hB, cast_fin_div_eq c.1, cast_fin_div_eq c.2,
      cast_matrix_mul_vec_div, one_mul]
    congr 2
    funext j
    simp only [Pi.add_apply]
    push_cast
    have hm0 : (m : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h_loc_23855
      exact hMr h_loc_23855
    rw [h_loc_23855]
    field_simp

private lemma matrix_condition_block_diagonal (huni : theta_characteristic_change_of_basis)
    (hsym : polynomial_expansion_condition_1) {M : ℕ} (hM : 0 < M) (U : Matrix (Fin g) (Fin g) ℤ)
    (hU : IsUnit U.det) : principal_congruence_condition g M (fromBlocks U 0 0 (U⁻¹)ᵀ) := by
  have first_period_eq : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hUinv : U⁻¹ * U = 1 := nonsing_inv_mul U hU
  have h_loc_23213 : U * U⁻¹ = 1 := mul_nonsing_inv U hU
  have h_le_6203 : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← transpose_mul, h_loc_23213, transpose_one]
  have hden : ∀ τ, period_matrix_action (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      ((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ) := by
    intro τ
    simp [period_matrix_action]
  have hV : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ))⁻¹ = (U.map Int.cast)ᵀ := by
    refine inv_eq_left_inv ?_
    rw [← transpose_map]
    refine (map_int_cast_mul_2 (R := ℂ) _ _).symm.trans ?_
    rw [← transpose_mul, hUinv, transpose_one, Matrix.map_one] <;> simp
  have hact : ∀ τ, siegel_transform (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      U.map Int.cast * τ * (U.map Int.cast)ᵀ := by
    intro τ
    rw [siegel_transform, hden, hV]
    simp [siegel_matrix_transform]
  have hR : (U.map (Int.cast : ℤ → ℝ))⁻¹ = (U⁻¹).map Int.cast := by
    refine inv_eq_left_inv ?_
    refine (map_int_cast_mul_2 (R := ℝ) _ _).symm.trans ?_
    rw [hUinv, Matrix.map_one] <;> simp
  have dif_105 : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ)).det = (((U⁻¹)ᵀ).det : ℂ) :=
    (RingHom.map_det (Int.castRingHom ℂ) ((U⁻¹)ᵀ)).symm
  have hu : IsUnit ((U⁻¹)ᵀ).det := by
    rw [det_transpose]
    exact isUnit_nonsing_inv_det U hU
  obtain ⟨k, valuation_condition_of_analytic_hypotheses, h_le_8537⟩ : ∃ k : ℂ, k ^ 2 = (((U⁻¹)ᵀ).det : ℂ) ∧ k ^ 4 = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h
    · exact ⟨1, by simp [h], by simp⟩
    · exact ⟨I, by simp [h], Complex.I_pow_four⟩
  have matrix_comparison_of_local_data : k ≠ 0 := by
    rintro rfl
    norm_num at h_le_8537
  have hdvd : ∀ c : Der_100 g M, theta_index_condition M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  apply root_of_unity_residue_separation hsym hM _ (fun c => Uᵀ *ᵥ fun j => ((c.1 j : ℕ) : ℤ))
    (fun c => U⁻¹ *ᵥ fun j => ((c.2 j : ℕ) : ℤ)) (fun _ => k⁻¹)
  · intro c
    rw [inv_pow, show 8 * M ^ 2 = 4 * (2 * M ^ 2) by ring, pow_mul, h_le_8537, one_pow, inv_one]
  · intro c c' h1 h2
    exact Prod.ext (funext fun j => fin_eq_of_dvd_sub (dvd_sub_of_unimodular_mul_vec _ _ h_le_6203 h1 j))
      (funext fun j => fin_eq_of_dvd_sub (dvd_sub_of_unimodular_mul_vec _ _ h_loc_23213 h2 j))
  · intro c hc j
    constructor
    · rw [scalar_mul_matrix_vector_entry]
      exact dvd_mul_vec_of_dvd_entries _ (fun k => (hdvd c hc k).1) j
    · rw [scalar_mul_matrix_vector_entry]
      exact dvd_mul_vec_of_dvd_entries _ (fun k => (hdvd c hc k).2) j
  · intro c c' hc hc' h1 h2
    rw [characteristic_difference_even]
    constructor
    · refine dvd_sub_of_unimodular_mul_vec _ _ h_le_6203 (fun j => ?_)
      have := h1 j
      rwa [scalar_mul_matrix_vector_entry, scalar_mul_matrix_vector_entry, mul_vec_div_eq_mul_vec_div_entries _ first_period_eq (fun k => (hdvd c hc k).1),
        mul_vec_div_eq_mul_vec_div_entries _ first_period_eq (fun k => (hdvd c' hc' k).1)] at this
    · refine dvd_sub_of_unimodular_mul_vec _ _ h_loc_23213 (fun j => ?_)
      have := h2 j
      rwa [scalar_mul_matrix_vector_entry, scalar_mul_matrix_vector_entry, mul_vec_div_eq_mul_vec_div_entries _ first_period_eq (fun k => (hdvd c hc k).2),
        mul_vec_div_eq_mul_vec_div_entries _ first_period_eq (fun k => (hdvd c' hc' k).2)] at this
  · intro τ hτ
    refine ⟨k, by rw [hden, dif_105, valuation_condition_of_analytic_hypotheses], fun c => ?_⟩
    rw [hact, (hsym g).2.2, huni g τ hτ U hU, hR, cast_fin_div_eq c.1, cast_fin_div_eq c.2,
      ← transpose_map, cast_matrix_mul_vec_div, cast_matrix_mul_vec_div, mul_inv_cancel₀ matrix_comparison_of_local_data, one_mul]

theorem finite_matrix_polynomial_continuity : continuous_polynomial_bound_5 := by
  intro hinv trace_bound_of_entry_bounds huni hsym hgen hact g M hM2 hM γ hγ
  suffices key : ∀ x : symplecticGroup (Fin g) ℤ, principal_congruence_condition g M x.1 from key ⟨γ, hγ⟩
  intro x
  have hx : x ∈ Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ} := by
    rw [hgen g]
    exact Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with h | ⟨B, hB, h⟩ | ⟨U, hU, h⟩
    · rw [h]
      exact matrix_condition_symplectic_form hinv hsym hM
    · rw [h]
      exact matrix_condition_upper_unipotent trace_bound_of_entry_bounds hsym hM2 hM B hB
    · rw [h]
      exact matrix_condition_block_diagonal huni hsym hM U hU
  | one => exact matrix_condition_one M
  | mul y z _ _ hy hz => exact matrix_condition_mul hact y.2 z.2 hy hz
  | inv y _ hy =>
    exact matrix_condition_inverse hact hM y.2 (y⁻¹).2 (congrArg Subtype.val (mul_inv_cancel y)) hy

end w_arith.AbelianHeights_1
