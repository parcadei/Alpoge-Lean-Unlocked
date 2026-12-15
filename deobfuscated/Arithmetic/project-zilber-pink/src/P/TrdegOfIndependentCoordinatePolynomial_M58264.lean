import P.WittFiltrationFinsetProd_M34149
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.number_field_prime_condition_16
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ scale_eq_1 : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ}

theorem ApproximateRootTranslations.twisted_lattice_series_formula (D : ApproximateRootTranslations Ω χ J Θ) (x : ι → ℂ) (m : ι → ℤ) :
    L Ω (x + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) Θ = (ex (-exists_integral_adjoint_separator Ω x (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) / 2) * χ m) • L Ω x Θ := by
  have := translation_comp_translation D.form x (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) Θ
  rw [D.law, map_smul] at this
  rw [mul_smul, this, smul_smul, ← determinant_product_equations_add, neg_div, neg_add_cancel, ex_zero_2, one_smul]
theorem ApproximateRootTranslations.theta_periodic_even_lattice (D : ApproximateRootTranslations Ω χ J Θ) {N : ℕ} {x v : ι → ℂ} (hx : (N : ℂ) • x ∈ adjoint_orbit_functions ι) (wed_100 : v ∈ adjoint_orbit_functions ι) :
    L Ω (x + (2 * N : ℂ) • v) Θ = L Ω x Θ := by
  obtain ⟨n, hn⟩ := adjoint_separator_integral Ω hx wed_100
  obtain ⟨m, hm⟩ := nat_smul_mem_adjoint_orbit N wed_100
  rw [mul_smul, two_smul, ← hm, ← map_add, D.twisted_lattice_series_formula, D.eliminant_degree_eq_two, map_add, separator_add_right, hm, separator_smul_right, ← separator_smul_left, hn,
    ex_eq_of_sub_even (b := 0) (-n) (by push_cast; ring), ex_zero_2, one_mul, one_smul]
theorem ApproximateRootTranslations.linear_form_complexification_eq (D : ApproximateRootTranslations Ω χ J Θ) {N N' : ℕ} {X Y : Matrix ι ι ℤ} (h : ConjugatePeriodLattice N' X Y) (hd : 2 * N ^ 2 ∣ N')
    {x : ι → ℂ} (hx : (N : ℂ) • x ∈ adjoint_orbit_functions ι) : L Ω (com_124 X *ᵥ x) Θ = L Ω (com_124 Y *ᵥ x) Θ := by
  obtain ⟨v, wed_100, e⟩ := h.complex_matrix_vector_shift hd hx
  rw [e, D.theta_periodic_even_lattice (smul_mul_vec_mem_of_integral Y hx) wed_100]
theorem linear_factor_sq_dvd_of_double_root {N N' : ℕ} (h : N ∣ N') : 2 * N ^ 2 ∣ 2 * N' ^ 2 := Nat.mul_dvd_mul_left 2 (pow_dvd_pow_of_dvd h 2)
theorem smul_add_mem_lattice {c : ℂ} {x y : ι → ℂ} (hx : c • x ∈ adjoint_orbit_functions ι) (hy : c • y ∈ adjoint_orbit_functions ι) : c • (x + y) ∈ adjoint_orbit_functions ι := by
  rw [smul_add]; exact add_mem hx hy
def Val (σ : ℂ ≃+* ℂ) (Θ scale_eq_1 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (κ : ℂ) : Prop :=
  κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y, (N : ℂ) • y ∈ adjoint_orbit_functions ι → σ (Θ y) = κ * scale_eq_1 (com_124 (u N') *ᵥ y)
def theta_conjugation_relation (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ scale_eq_1 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (N : ℕ) (y y' : ι → ℂ) (c : ℂ) : Prop :=
  ∀ x, (N : ℂ) • x ∈ adjoint_orbit_functions ι → σ (L Ω x Θ y) = c * L Ω (com_124 (u (2 * N ^ 2)) *ᵥ x) scale_eq_1 y'
variable {N : ℕ} {y y' : ι → ℂ} {c κ : ℂ}
theorem Val.pm (h : Val σ Θ scale_eq_1 u κ) (hN : 0 < N) : theta_conjugation_relation Ω σ Θ scale_eq_1 u N 0 0 κ := fun x hx => by
  simpa [translation_operator_apply, projective_pairing_eq, ex_zero_2] using h.2 N _ (by positivity) dvd_rfl x hx
theorem theta_conjugation_relation.at (p : theta_conjugation_relation Ω σ Θ scale_eq_1 u N y y' c) (h : ThetaConjugacySystem Ω σ Θ scale_eq_1 u) (D' : ApproximateRootTranslations Ω χ' J' scale_eq_1) (hN : 0 < N) {M M' : ℕ}
    (hd : M ∣ N) (h0 : 0 < M') (hd' : 2 * M ^ 2 ∣ M') {x : ι → ℂ} (hx : (M : ℂ) • x ∈ adjoint_orbit_functions ι) :
    σ (L Ω x Θ y) = c * L Ω (com_124 (u M') *ᵥ x) scale_eq_1 y' := by
  rw [p x (smul_mem_of_dvd hd hx), ← D'.linear_form_complexification_eq (h.cyclotomic_exponents_compatible _ _ (by positivity) (linear_factor_sq_dvd_of_double_root hd)) dvd_rfl hx,
    D'.linear_form_complexification_eq (h.cyclotomic_exponents_compatible _ _ h0 hd') dvd_rfl hx]
theorem theta_conjugation_relation.galois_prime_set_estimate (p : theta_conjugation_relation Ω σ Θ scale_eq_1 u N y y' c) (h : ThetaConjugacySystem Ω σ Θ scale_eq_1 u) (D' : ApproximateRootTranslations Ω χ' J' scale_eq_1) (hN : 0 < N) {M : ℕ}
    (hd : M ∣ N) : theta_conjugation_relation Ω σ Θ scale_eq_1 u M y y' c := fun _ hx =>
  p.at h D' hN hd (by have := Nat.pos_of_dvd_of_pos hd hN; positivity) dvd_rfl hx
theorem theta_conjugation_relation.galois_double_theta_translate (p : theta_conjugation_relation Ω σ Θ scale_eq_1 u N y y' c) (h : ThetaConjugacySystem Ω σ Θ scale_eq_1 u) (F : CommonFormallyEtaleHypersurfaceChart Ω) (hN : 0 < N) {t x : ι → ℂ}
    (ht : (N : ℂ) • t ∈ adjoint_orbit_functions ι) (hx : (N : ℂ) • x ∈ adjoint_orbit_functions ι) : σ (L Ω t (L Ω x Θ) y) =
      c * L Ω (com_124 (u (2 * N ^ 2)) *ᵥ t) (L Ω (com_124 (u (2 * N ^ 2)) *ᵥ x) scale_eq_1) y' := by
  have e : ∀ a b, exists_integral_adjoint_separator Ω a b = -exists_integral_adjoint_separator Ω b a := fun a b => eq_neg_of_add_eq_zero_left (F.commute_local_parameter_pow a b)
  rw [translation_comp_translation F, translation_comp_translation F, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, p _ (smul_add_mem_lattice ht hx), e t, e (_ *ᵥ t),
    h.quadratic_phase_transform (by positivity) dvd_rfl hx ht, mulVec_add, mul_left_comm]
theorem theta_conjugation_relation.trdeg_of_independent_coordinate_polynomials (p : theta_conjugation_relation Ω σ Θ scale_eq_1 u N y y' c) (h : ThetaConjugacySystem Ω σ Θ scale_eq_1 u) (F : CommonFormallyEtaleHypersurfaceChart Ω) (hN : 0 < N) {t : ι → ℂ}
    (ht : (N : ℂ) • t ∈ adjoint_orbit_functions ι) : theta_conjugation_relation Ω σ Θ scale_eq_1 u N (y + t) (y' + com_124 (u (2 * N ^ 2)) *ᵥ t)
      (c * ex (-exists_integral_adjoint_separator Ω (com_124 (u (2 * N ^ 2)) *ᵥ t) y' / 2) / σ (ex (-exists_integral_adjoint_separator Ω t y / 2))) := fun x hx => by
  have := p.galois_double_theta_translate h F hN ht hx
  rw [translation_operator_apply, translation_operator_apply _ (_ *ᵥ t), map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((map_ne_zero σ).2 (ex_pow_succ_ne_zero _)), mul_comm, this, mul_assoc]
theorem theta_conjugation_relation.shift (p : theta_conjugation_relation Ω σ Θ scale_eq_1 u (2 * N) y y' c) (D' : ApproximateRootTranslations Ω χ' J' scale_eq_1) {v : ι → ℂ} (wed_100 : v ∈ adjoint_orbit_functions ι) :
    theta_conjugation_relation Ω σ Θ scale_eq_1 u (2 * N) y (y' + (2 * N : ℂ) • v) (c * ex (-(N * exists_integral_adjoint_separator Ω v y'))) := fun x hx => by
  obtain ⟨n, hn⟩ := adjoint_separator_integral Ω wed_100 (smul_mul_vec_mem_of_integral (u (2 * (2 * N) ^ 2)) hx)
  rw [p x hx]
  generalize com_124 _ *ᵥ x = z at hn
  rw [translation_operator_apply, translation_operator_apply, add_right_comm, mul_smul, D'.theta_add_two_smul (nat_smul_mem_adjoint_orbit N wed_100), mul_assoc c, ← mul_assoc (ex _) (ex _),
    ← mul_assoc (_ * _) (ex _), ← determinant_product_equations_add, ← determinant_product_equations_add]
  congr 2
  refine ex_eq_of_sub_even (-n) ?_
  simp only [separator_add_right, separator_smul_left, separator_smul_right] at hn ⊢
  push_cast at hn ⊢
  linear_combination -hn + N * D'.form.commute_local_parameter_pow z v

def theta_conjugation_condition (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ scale_eq_1 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) : Prop :=
  ∃ f', complex_function_condition_2 f' ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ∣ N → 0 < N → (∀ y y' c, theta_conjugation_relation Ω σ Θ scale_eq_1 u N y y' c → theta_conjugation_relation Ω σ f f' u N y y' c) ∧
    ∀ y, (N : ℂ) • y ∈ adjoint_orbit_functions ι → ∀ v ∈ adjoint_orbit_functions ι, f' (y + (2 * N : ℂ) • v) = f' y
theorem ThetaConjugacySystem.primitive_extension_bound (h : ThetaConjugacySystem Ω σ Θ scale_eq_1 u) (D : ApproximateRootTranslations Ω χ' J' scale_eq_1) {f : (ι → ℂ) → ℂ}
    (hf : f ∈ Submodule.span ℂ {f | ∃ x, bounded_ideal_neighborhood x ∧ f = L Ω x Θ}) : theta_conjugation_condition Ω σ Θ scale_eq_1 u f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x, ⟨d, hd, hx⟩, rfl⟩ := hf
    have hx' := smul_mul_vec_mem_of_integral (u (2 * d ^ 2)) hx
    refine ⟨_, (period_family_closed_under_translation D.form D.integral_of_derivation_valuation_bounds (com_124 (u (2 * d ^ 2)) *ᵥ x)).1, d, hd, fun N h1 hN =>
      ⟨fun y y' c p t ht => ?_, fun y hy v wed_100 => ?_⟩⟩
    · rw [p.galois_double_theta_translate h D.form hN ht (smul_mem_of_dvd h1 hx), D.linear_form_complexification_eq (h.cyclotomic_exponents_compatible _ _ (by positivity) (linear_factor_sq_dvd_of_double_root h1)) dvd_rfl hx]
    · obtain ⟨n, hn⟩ := adjoint_separator_integral Ω (smul_mem_of_dvd h1 hx') wed_100
      rw [translation_operator_apply, translation_operator_apply, add_right_comm, D.eve_101 (smul_add_mem_lattice hy (smul_mem_of_dvd h1 hx')) wed_100]
      congr 1
      refine (ex_eq_of_sub_even n ?_).symm
      simp only [separator_add_right, separator_smul_left, separator_smul_right] at hn ⊢
      linear_combination hn
  | zero => exact ⟨0, complex_function_condition_const 0, 1, one_pos, fun N _ _ => ⟨fun _ _ _ _ _ _ => by simp, by simp⟩⟩
  | add f g _ _ h h' =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    obtain ⟨g', hg', N₁, h1, h'⟩ := h'
    refine ⟨f' + g', hf'.add hg', N₀ * N₁, by positivity, fun N a b => ?_⟩
    obtain ⟨p, q⟩ := h N ((Dvd.intro _ rfl).trans a) b
    obtain ⟨p', q'⟩ := h' N ((Dvd.intro_left _ rfl).trans a) b
    exact ⟨fun y y' c r x hx => by simp only [Pi.add_apply, map_add, p y y' c r x hx, p' y y' c r x hx, mul_add],
      fun y hy v wed_100 => by simp only [Pi.add_apply, q y hy v wed_100, q' y hy v wed_100]⟩
  | smul a f _ h =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    refine ⟨σ a • f', (complex_function_condition_const _).mul hf', N₀, h0, fun N a b => ?_⟩
    obtain ⟨p, q⟩ := h N a b
    exact ⟨fun y y' c r x hx => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, p y y' c r x hx, mul_left_comm],
      fun y hy v wed_100 => by simp only [Pi.smul_apply, q y hy v wed_100]⟩

theorem approximate_root_translation_comparison {χ₁ χ₂ h_arg_6346 h_arg_8724 : (ι → ℤ) → ℂ} {J₁ J₂ J₁' h_arg_6338 : Matrix ι ι ℝ} {h_arg_10458 h_arg_14000 h_arg_541 h_arg_850 : (ι → ℂ) → ℂ}
    {u₁ finite_index_system_data : ℕ → Matrix ι ι ℤ} (D₁ : ApproximateRootTranslations Ω χ₁ J₁ h_arg_10458) (D₂ : ApproximateRootTranslations Ω χ₂ J₂ h_arg_14000) (D₁' : ApproximateRootTranslations Ω h_arg_6346 J₁' h_arg_541)
    (D₂' : ApproximateRootTranslations Ω h_arg_8724 h_arg_6338 h_arg_850) (h₁ : ThetaConjugacySystem Ω σ h_arg_10458 h_arg_541 u₁) (h₂ : ThetaConjugacySystem Ω σ h_arg_14000 h_arg_850 finite_index_system_data) {κ₁ κ₂ : ℂ}
    (v₁ : Val σ h_arg_10458 h_arg_541 u₁ κ₁) (v₂ : Val σ h_arg_14000 h_arg_850 finite_index_system_data κ₂) {A B : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D)
    (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (blo_104 : bifiltration_and_deriv_compatibility_of_over A * J₁ = J₂ * bifiltration_and_deriv_compatibility_of_over A) (hB : Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω)
    (link : ∀ N, 0 < N → ConjugatePeriodLattice N (finite_index_system_data N * A) (B * u₁ N)) : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N : ℕ) y y' c, 0 < N →
      theta_conjugation_relation Ω σ h_arg_10458 h_arg_541 u₁ (N * N₀) y y' c →
      theta_conjugation_relation Ω σ h_arg_14000 h_arg_850 finite_index_system_data N ((D : ℂ)⁻¹ • com_124 A *ᵥ y) ((D : ℂ)⁻¹ • com_124 B *ᵥ y') (c * κ₂ / κ₁) := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := complex_quadratic_matrix_scale hD hA
  have hβ := complex_quadratic_matrix_scale hD hB
  simp only [← smul_mulVec]
  set a := (D : ℂ)⁻¹ • com_124 A with eventually_det_norm_controls_sum
  set β := (D : ℂ)⁻¹ • com_124 B with h_loc_17078
  obtain ⟨ist_101, ite_101⟩ := symplectic_block_bound hF ha
  have h_loc_24665 : -(com_124 Ω * aᵀ * com_124 Ω) = (D : ℂ)⁻¹ • com_124 (-(Ω * Aᵀ * Ω)) := by simp [eventually_det_norm_controls_sum, complexify_transpose_1]
  rw [h_loc_24665] at ist_101 ite_101
  generalize -(Ω * Aᵀ * Ω) = A' at ist_101 ite_101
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
  obtain ⟨G, hG, N₀, hN₀, hrel⟩ := h₁.primitive_extension_bound D₁' (f := fun y => h_arg_14000 (a *ᵥ y)) (by
    have := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ ℂ fun y => a *ᵥ y) hp
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨a' *ᵥ x, by rw [h_arg_12586, smul_mulVec]; exact (hx.mul _).hol_100 hD, funext fun y => ?_⟩
    rw [LinearMap.funLeft_apply, translate_comp_mul_vec ha', mulVec_mulVec, ist_101, one_mulVec])
  obtain ⟨w, -, hw⟩ := h₁.exi_104 D₁'
  have szp_100 : G = (κ₂ / κ₁) • fun y => h_arg_850 (β *ᵥ y) := by
    refine funext (complex_function_condition_2.rank_correction_bound hG ((complex_function_condition_const _).mul (by simpa using D₂'.integral_of_derivation_valuation_bounds.1.comp β.mulVecLin 0)) fun t ht => ?_)
    obtain ⟨N, hN, ht⟩ := ht.hol_100 hD
    replace ht := smul_mem_of_dvd (Dvd.intro N₀ rfl) ht
    have hN' : 0 < N * N₀ := by positivity
    have c : 0 < 2 * (N * N₀) ^ 2 := by positivity
    have ht' : ((N * N₀ : ℕ) : ℂ) • t ∈ adjoint_orbit_functions ι := by
      have := nat_smul_mem_adjoint_orbit D ht; rwa [smul_comm, smul_inv_smul₀ h0] at this
    obtain ⟨r1, r2⟩ := hrel _ (Dvd.intro_left _ rfl) hN'
    have e1 := r1 _ _ _ (v₁.pm hN') _ (smul_mul_vec_mem_of_integral (w (2 * (N * N₀) ^ 2)) ht')
    obtain ⟨v, wed_100, e⟩ := (conjugate_period_lattice_iff_local.2 (by simpa using (hw _ c).2) : ConjugatePeriodLattice _ (u₁ _ * w _) 1).complex_matrix_vector_shift dvd_rfl ht'
    obtain ⟨v', hv', e'⟩ := (conjugate_period_lattice_iff_local.2 (by
      rw [map_mul, conjugate_period_lattice_iff_local.1 (link _ c), map_mul, mul_assoc, (hw _ c).2, mul_one]) :
        ConjugatePeriodLattice (2 * (N * N₀) ^ 2) (finite_index_system_data (2 * (N * N₀) ^ 2) * A * w (2 * (N * N₀) ^ 2)) B).complex_matrix_vector_shift dvd_rfl ht
    have e2 := v₂.2 _ _ c dvd_rfl _ (smul_mul_vec_mem_of_integral A (smul_mul_vec_mem_of_integral (w (2 * (N * N₀) ^ 2)) ht))
    rw [mulVec_mulVec _ (com_124 (finite_index_system_data _)), mulVec_mulVec _ (_ * _), ← map_mul, ← map_mul, e', D₂'.eve_101 (smul_mul_vec_mem_of_integral _ ht) hv',
      mulVec_smul, mulVec_smul, mulVec_smul, ← smul_mulVec, ← smul_mulVec] at e2
    simp only [translation_operator_apply, projective_pairing_eq, neg_zero, zero_div, ex_zero_2, one_mul, zero_add] at e1
    rw [mulVec_mulVec _ (com_124 (u₁ _)), ← map_mul, e, map_one, one_mulVec, r2 _ ht' v wed_100, e2] at e1
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v₁.1, e1, mul_comm]
  refine ⟨D * D * N₀, by positivity, fun N y y' c hN p x hx => ?_⟩
  have hN' : 0 < N * (D * D * N₀) := by positivity
  have hz : ((N * (D * D * N₀) : ℕ) : ℂ) • (D : ℂ)⁻¹ • a' *ᵥ x ∈ adjoint_orbit_functions ι := by
    have := nat_smul_mem_adjoint_orbit N₀ (smul_mul_vec_mem_of_integral A' hx)
    rw [h_arg_12586, smul_mulVec]; simp only [smul_smul] at this ⊢
    convert this using 2; push_cast; field_simp
  have hz' : ((N * (D * D * N₀) : ℕ) : ℂ) • a' *ᵥ x ∈ adjoint_orbit_functions ι := by
    have := nat_smul_mem_adjoint_orbit D hz; rwa [smul_comm, smul_inv_smul₀ h0] at this
  have e1 := (hrel _ ((Dvd.intro_left _ rfl).mul_left _) hN').1 _ _ _ p _ hz'
  have e2 := D₂'.linear_form_complexification_eq (link _ (by positivity)) dvd_rfl hz
  rw [map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_smul (com_124 A), mulVec_smul (com_124 (u₁ _)),
    mulVec_smul (com_124 B), ← smul_mulVec, ← smul_mulVec, mulVec_mulVec x a, ite_101, one_mulVec] at e2
  rw [translate_comp_mul_vec ha, mulVec_mulVec, ite_101, one_mulVec, szp_100, map_smul, Pi.smul_apply, translate_comp_mul_vec hβ, ← e2,
    ← D₂'.linear_form_complexification_eq (h₂.cyclotomic_exponents_compatible _ _ (by positivity) (linear_factor_sq_dvd_of_double_root (Dvd.intro _ rfl))) dvd_rfl hx] at e1
  rw [e1, smul_eq_mul]; ring

theorem theta_block_diagonal_factorization (f f' : (ι → ℂ) → ℂ) (x y : ι ⊕ ι → ℂ) :
    L (fromBlocks Ω 0 0 Ω) x (fun y => f (y ∘ .inl) * f' (y ∘ .inr)) y =
      L Ω (x ∘ .inl) f (y ∘ .inl) * L Ω (x ∘ .inr) f' (y ∘ .inr) := by
  rw [translation_operator_apply, translation_operator_apply, translation_operator_apply, block_pairing_eq_add, neg_add, add_div, determinant_product_equations_add, mul_mul_mul_comm]; rfl
theorem complexify_from_blocks (a b c d : Matrix ι ι ℤ) : com_124 (fromBlocks a b c d) = fromBlocks (com_124 a) (com_124 b) (com_124 c) (com_124 d) := by
  ext (i | i) (j | j) <;> rfl
theorem block_theta_conjugation_iff {p p' q q' : ι → ℂ} : theta_conjugation_relation (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => scale_eq_1 (y ∘ .inl) * scale_eq_1 (y ∘ .inr)) (fun N => fromBlocks (u N) 0 0 (u N)) N (Sum.elim p q) (Sum.elim p' q') c ↔
    ∀ x z, (N : ℂ) • x ∈ adjoint_orbit_functions ι → (N : ℂ) • z ∈ adjoint_orbit_functions ι → σ (L Ω x Θ p) * σ (L Ω z Θ q) =
      c * (L Ω (com_124 (u (2 * N ^ 2)) *ᵥ x) scale_eq_1 p' * L Ω (com_124 (u (2 * N ^ 2)) *ᵥ z) scale_eq_1 q') := by
  simp only [theta_conjugation_relation, theta_block_diagonal_factorization, complexify_from_blocks, map_zero, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, map_mul,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  refine ⟨fun h x z ⟨m, hm⟩ ⟨n, hn⟩ => h (Sum.elim x z) ⟨Sum.elim m n, ?_⟩, fun h x ⟨m, hm⟩ =>
    h _ _ ⟨m ∘ .inl, funext fun i => congrFun hm (.inl i)⟩ ⟨m ∘ .inr, funext fun i => congrFun hm (.inr i)⟩⟩
  ext (i | i)
  exacts [congrFun hm i, congrFun hn i]
theorem theta_conjugation_relation.witt_filtration_finset_prod {q q' : ι → ℂ} {d : ℂ} (h : theta_conjugation_relation Ω σ Θ scale_eq_1 u N y y' c) (h' : theta_conjugation_relation Ω σ Θ scale_eq_1 u N q q' d) :
    theta_conjugation_relation (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr)) (fun y => scale_eq_1 (y ∘ .inl) * scale_eq_1 (y ∘ .inr))
      (fun N => fromBlocks (u N) 0 0 (u N)) N (Sum.elim y q) (Sum.elim y' q') (c * d) :=
  block_theta_conjugation_iff.2 fun x z hx hz => by rw [h x hx, h' z hz]; ring
theorem theta_conjugation_block_product {p p' q q' : ι → ℂ} (h : theta_conjugation_relation (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => scale_eq_1 (y ∘ .inl) * scale_eq_1 (y ∘ .inr)) (fun N => fromBlocks (u N) 0 0 (u N)) N (Sum.elim p q) (Sum.elim p' q') c)
    (h1 : ∃ x, (N : ℂ) • x ∈ adjoint_orbit_functions ι ∧ L Ω x Θ p ≠ 0) (h2 : ∃ x, (N : ℂ) • x ∈ adjoint_orbit_functions ι ∧ L Ω x Θ q ≠ 0) :
    ∃ a b, theta_conjugation_relation Ω σ Θ scale_eq_1 u N p p' a ∧ theta_conjugation_relation Ω σ Θ scale_eq_1 u N q q' b ∧ a * b = c := by
  obtain ⟨x₀, hx, h1⟩ := h1
  obtain ⟨z₀, hz, h2⟩ := h2
  rw [← map_ne_zero σ] at h1 h2
  replace h := block_theta_conjugation_iff.1 h
  refine ⟨c * L Ω (com_124 (u (2 * N ^ 2)) *ᵥ z₀) scale_eq_1 q' / σ (L Ω z₀ Θ q), c * L Ω (com_124 (u (2 * N ^ 2)) *ᵥ x₀) scale_eq_1 p' / σ (L Ω x₀ Θ p),
    fun x a => ?_, fun z a => ?_, ?_⟩ <;> field_simp
  · linear_combination h x z₀ a hz
  · linear_combination h x₀ z hx a
  · linear_combination -c * h x₀ z₀ hx hz
theorem theta_conjugation_relation.const {c' : ℂ} (h : theta_conjugation_relation Ω σ Θ scale_eq_1 u N y y' c) (h' : theta_conjugation_relation Ω σ Θ scale_eq_1 u N y y' c')
    (h1 : ∃ x, (N : ℂ) • x ∈ adjoint_orbit_functions ι ∧ L Ω x Θ y ≠ 0) : c ≠ 0 ∧ c = c' := by
  obtain ⟨x, hx, h1⟩ := h1
  rw [← map_ne_zero σ, h x hx] at h1
  exact ⟨left_ne_zero_of_mul h1, mul_right_cancel₀ (right_ne_zero_of_mul h1) ((h x hx).symm.trans (h' x hx))⟩

end SiegelGeometry.number_field_prime_condition_16
