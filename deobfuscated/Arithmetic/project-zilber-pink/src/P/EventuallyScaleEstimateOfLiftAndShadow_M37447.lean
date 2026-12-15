import P.ExistsIntegralAdjointSeparator_M20730
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.number_field_prime_condition_16
open Matrix Complex Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure ApproximateRootTranslations (Ω : Matrix ι ι ℤ) (χ : (ι → ℤ) → ℂ) (J : Matrix ι ι ℝ) (Θ : (ι → ℂ) → ℂ) : Prop where
  form : CommonFormallyEtaleHypersurfaceChart Ω
  sq : J * J = -1
  sp : Jᵀ * bifiltration_and_deriv_compatibility_of_over Ω + bifiltration_and_deriv_compatibility_of_over Ω * J = 0
  root_weight_of_positive_form : ∀ m, χ m * χ m = 1
  integral_of_derivation_valuation_bounds : Θ ∈ period_comparison_family Ω J
  law : ∀ m, L Ω (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) Θ = χ m • Θ
  ne : Θ ≠ 0
  uniq : ∀ f ∈ period_comparison_family Ω J, (∀ m, L Ω (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) f = χ m • f) → ∃ c : ℂ, f = c • Θ

variable {Ω : Matrix ι ι ℤ} {χ : (ι → ℤ) → ℂ} {J : Matrix ι ι ℝ} {Θ : (ι → ℂ) → ℂ}

theorem CommonFormallyEtaleHypersurfaceChart.self (h : CommonFormallyEtaleHypersurfaceChart Ω) (x : ι → ℂ) : exists_integral_adjoint_separator Ω x x = 0 := by linear_combination (1 / 2) * h.commute_local_parameter_pow x x
theorem translation_eigenvector_iff {f : (ι → ℂ) → ℂ} {x : ι → ℂ} {c : ℂ} :
    L Ω x f = c • f ↔ ∀ y, f (y + x) = c * ex (exists_integral_adjoint_separator Ω x y / 2) * f y := by
  have key : ∀ y, ex (exists_integral_adjoint_separator Ω x y / 2) * ex (-exists_integral_adjoint_separator Ω x y / 2) = 1 := fun y => by
    rw [← determinant_product_equations_add, ← ex_zero_2]; congr 1; ring
  refine ⟨fun h y => ?_, fun h => funext fun y => ?_⟩
  · have := congrFun h y
    simp only [translation_operator_apply, Pi.smul_apply, smul_eq_mul] at this
    linear_combination ex (exists_integral_adjoint_separator Ω x y / 2) * this - f (y + x) * key y
  · simp only [translation_operator_apply, Pi.smul_apply, smul_eq_mul, h y]
    linear_combination c * f y * key y
theorem complex_structure_eigenvector_1 (blo_104 : J * J = -1) (q : ι → ℂ) : exists_nonzero_twisted_power_sum J *ᵥ (exists_nonzero_twisted_power_sum J *ᵥ q + I • q) = I • (exists_nonzero_twisted_power_sum J *ᵥ q + I • q) := by
  rw [mulVec_add, mulVec_mulVec, ← map_mul, blo_104, mulVec_smul, smul_add, smul_smul, I_mul_I]
  simp [neg_mulVec, add_comm]

namespace ApproximateRootTranslations
variable (D : ApproximateRootTranslations Ω χ J Θ)
include D
theorem bounded_eliminant_add (m m' : ι → ℤ) : χ m * χ m' = ex (exists_integral_adjoint_separator Ω (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m') / 2) * χ (m + m') := by
  have := translation_comp_translation D.form (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m') Θ
  rw [← map_add, D.law, D.law, map_smul, D.law, smul_smul, smul_smul] at this
  rw [mul_comm]; exact smul_left_injective ℂ D.ne this
theorem eliminant_degree_eq_two (m : ι → ℤ) : χ (m + m) = 1 := by
  have := D.bounded_eliminant_add m m
  rw [D.root_weight_of_positive_form, D.form.self, zero_div, ex_zero_2, one_mul] at this; exact this.symm
theorem eliminant_zero : χ 0 = 1 := by simpa using D.eliminant_degree_eq_two 0
theorem character_add_double (m m' : ι → ℤ) : χ (m + (m' + m')) = χ m := by
  have := D.bounded_eliminant_add m (m' + m')
  obtain ⟨n, hn⟩ := adjoint_separator_integral Ω (integer_frequency_mem m) (integer_frequency_mem m')
  rw [D.eliminant_degree_eq_two, map_add, separator_add_right, hn, add_self_div_two, quadratic_exp_invariant_int_shift] at this
  simpa using this.symm
theorem theta_transform_formula (m : ι → ℤ) (y : ι → ℂ) : Θ (y + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) = χ m * ex (exists_integral_adjoint_separator Ω (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) y / 2) * Θ y := translation_eigenvector_iff.1 (D.law m) y
theorem theta_add_two_smul {v : ι → ℂ} (wed_100 : v ∈ adjoint_orbit_functions ι) (y : ι → ℂ) : Θ (y + (2 : ℂ) • v) = ex (exists_integral_adjoint_separator Ω v y) * Θ y := by
  obtain ⟨m, rfl⟩ := wed_100
  rw [two_smul, ← map_add, D.theta_transform_formula, D.eliminant_degree_eq_two, map_add, quadratic_pairing_add_left, add_self_div_two, one_mul]
theorem eve_101 {N : ℕ} {y v : ι → ℂ} (hy : (N : ℂ) • y ∈ adjoint_orbit_functions ι) (wed_100 : v ∈ adjoint_orbit_functions ι) : Θ (y + (2 * N : ℂ) • v) = Θ y := by
  obtain ⟨n, hn⟩ := adjoint_separator_integral Ω wed_100 hy
  rw [mul_smul, D.theta_add_two_smul (nat_smul_mem_adjoint_orbit N wed_100), separator_smul_left, ← separator_smul_right, hn, quadratic_exp_invariant_int_shift, one_mul]
theorem theta_norm_add_period {y v : ι → ℂ} (hy : arithmetic_compatibility_of_three_comparisons y) (wed_100 : v ∈ adjoint_orbit_functions ι) : ‖Θ (y + v)‖ = ‖Θ y‖ := by
  have h1 := adjoint_separator_im_eq_zero Ω (bounded_neighborhood_of_adjoint wed_100).commute_or_bounded_common_multiple hy
  obtain ⟨m, rfl⟩ := wed_100
  have h2 : ‖χ m‖ = 1 := by
    have := congrArg norm (D.root_weight_of_positive_form m)
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg (χ m)]
  rw [D.theta_transform_formula, norm_mul, norm_mul, h2, automorphy_bound_of_finite_cosets]; simp [h1]
theorem split (y : ι → ℂ) : ∃ r v, arithmetic_compatibility_of_three_comparisons r ∧ exists_nonzero_twisted_power_sum J *ᵥ v = I • v ∧ y = r + v := by
  refine ⟨siegel_lattice_integrality ((fun i => (y i).re) - J *ᵥ fun i => (y i).im), _, siegel_lattice_integrality_bound _, complex_structure_eigenvector_1 D.sq (siegel_lattice_integrality fun i => (y i).im), ?_⟩
  rw [matrix_action_on_siegel_lattice]; ext i; apply Complex.ext <;> simp [siegel_lattice_integrality]

theorem period_coordinate_is_int {p : ι → ℂ} (hp : arithmetic_compatibility_of_three_comparisons p) (h : ∀ y, bounded_ideal_neighborhood y → ‖Θ (y + p)‖ = ‖Θ y‖) (i : ι) : ∃ n : ℤ, p i = n := by
  have hc := D.integral_of_derivation_valuation_bounds.1.1
  have hf := period_family_closed_under_translation D.form D.integral_of_derivation_valuation_bounds p
  set f := L Ω p Θ with hfd
  have h1 : ∀ y, ‖f y‖ = ‖Θ y‖ := fun y => by
    obtain ⟨r, v, hr, wed_100, rfl⟩ := D.split y
    have : ‖Θ (r + p)‖ = ‖Θ r‖ := valuation_bound_induction (isClosed_eq (by fun_prop) (by fun_prop)) h hr
    rw [hf.2 v wed_100, D.integral_of_derivation_valuation_bounds.2 v wed_100, norm_mul, norm_mul, hfd, translation_operator_apply, norm_mul, this, automorphy_bound_of_finite_cosets (-exists_integral_adjoint_separator Ω p r / 2)]
    simp [adjoint_separator_im_eq_zero Ω hp hr]
  obtain ⟨y, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y ≠ 0 := hy
  have h2 : ∀ q, f (y + q) * Θ y = f y * Θ (y + q) := fun q => by
    have hA := hf.1.2 y q
    have hB := D.integral_of_derivation_valuation_bounds.1.2 y q
    have eva_108 : ∀ᶠ ζ : ℂ in 𝓝 0, Θ (y + ζ • q) ≠ 0 := hB.continuous.continuousAt.eventually_ne (by simpa using hy)
    have h3 := eventually_eq_of_isLocalMax_norm (f := fun ζ : ℂ => f (y + ζ • q) / Θ (y + ζ • q)) (c := 0)
      (eva_108.mono fun ζ h => (hA ζ).div (hB ζ) h)
      (eva_108.mono fun ζ h => by simp [h1, h, hy])
    have h4 : (fun ζ : ℂ => f (y + ζ • q) * Θ y) = fun ζ : ℂ => f y * Θ (y + ζ • q) := by
      refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 0) (fun x _ => (hA.mul_const _).analyticAt x)
        (fun x _ => (hB.const_mul _).analyticAt x) ?_
      filter_upwards [h3, eva_108] with ζ h h'
      simp only [zero_smul, add_zero] at h
      rw [div_eq_div_iff h' hy] at h; exact h
    simpa using congrFun h4 1
  have hyp : Θ (y + p) ≠ 0 := fun h0 => hy (by have := h1 y; rw [hfd, translation_operator_apply, h0] at this; simpa using this.symm)
  set m : ι → ℤ := (-Ω) *ᵥ Pi.single i 1
  have h5 := h2 (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m)
  have hχ : χ m ≠ 0 := left_ne_zero_of_mul_eq_one (D.root_weight_of_positive_form m)
  rw [hfd, translation_operator_apply, translation_operator_apply, add_right_comm, D.theta_transform_formula, D.theta_transform_formula] at h5
  obtain ⟨n, hn⟩ := exp_ad_and_neg_eq (a := -exists_integral_adjoint_separator Ω p (y + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) / 2 + exists_integral_adjoint_separator Ω (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) (y + p) / 2)
    (b := -exists_integral_adjoint_separator Ω p y / 2 + exists_integral_adjoint_separator Ω (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) y / 2) (by
      rw [determinant_product_equations_add, determinant_product_equations_add]
      refine mul_right_cancel₀ (mul_ne_zero hχ (mul_ne_zero hy hyp)) ?_
      linear_combination h5)
  have abv_100 : exists_integral_adjoint_separator Ω p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) = p i := by
    rw [← complexify_matrix_mul_vec_eq, D.form.exists_dual_coordinate_expansion]; simp [dotProduct, int_family_apply, Pi.single_apply]
  refine ⟨-n, ?_⟩
  simp only [separator_add_right] at hn
  push_cast; linear_combination -hn - abv_100 + (1 / 2) * D.form.commute_local_parameter_pow p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m)

theorem proj {f : (ι → ℂ) → ℂ} (hf : f ∈ period_comparison_family Ω J) (h0 : f ≠ 0) {E : ℕ} (hE : 0 < E)
    (hp : ∀ m : ι → ℤ, L Ω (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (((2 * E : ℕ) : ℤ) • m)) f = f) :
    Θ ∈ Submodule.span ℂ {h | ∃ x, bounded_ideal_neighborhood x ∧ h = L Ω x f} := by
  set e := 2 * E with he
  have : NeZero e := ⟨by omega⟩
  have he0 : (e : ℂ) ≠ 0 := NeZero.ne _
  set M : (ι → ℤ) → ((ι → ℂ) → ℂ) →ₗ[ℂ] ((ι → ℂ) → ℂ) := fun m => χ m • L Ω (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) with hM
  have h_loc_10984 : ∀ m m' h, M m (M m' h) = M (m + m') h := fun m m' h => by
    obtain ⟨n, hn⟩ := adjoint_separator_integral Ω (integer_frequency_mem m) (integer_frequency_mem m')
    simp only [hM, LinearMap.smul_apply, map_smul, translation_comp_translation D.form, smul_smul, map_add]
    congr 1
    have : ex (n / 2) * ex (n / 2) = 1 := by rw [← determinant_product_equations_add, add_halves, quadratic_exp_invariant_int_shift]
    have h2 := D.bounded_eliminant_add m m'
    rw [hn] at h2 ⊢
    linear_combination ex (n / 2) * h2 + χ (m + m') * this
  let lift : (ι → ZMod e) → ι → ℤ := fun μ i => (μ i).val
  let disjoint_average_norm_dist_bounds : (ι → ℤ) → ι → ZMod e := fun m i => m i
  have hlift : ∀ m μ, M m (M (lift μ) f) = M (lift (μ + disjoint_average_norm_dist_bounds m)) f := fun m μ => by
    have : ∀ i, ∃ k : ℤ, (m + lift μ) i - lift (μ + disjoint_average_norm_dist_bounds m) i = e * k := fun i => by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ e).1 ?_
      simp [lift, disjoint_average_norm_dist_bounds, add_comm]
    choose k hk using this
    have h1 : m + lift μ = lift (μ + disjoint_average_norm_dist_bounds m) + (e : ℤ) • k := by
      ext i; have := hk i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
    have h2 : M ((e : ℤ) • k) f = f := by
      have : (e : ℤ) • k = (E : ℤ) • k + (E : ℤ) • k := by rw [← add_smul, he]; congr 1; push_cast; ring
      simp only [hM, LinearMap.smul_apply, hp]; rw [this, D.eliminant_degree_eq_two, one_smul]
    rw [h_loc_10984, h1, ← h_loc_10984, h2]
  let ψ : AddChar (ZMod e) ℂ := ZMod.stdAddChar
  let G : (ι → ZMod e) → (ι → ℂ) → ℂ := fun k => ∑ μ, ψ (k ⬝ᵥ μ) • M (lift μ) f
  have hG : ∃ k, G k ≠ 0 := by
    by_contra! hz
    have h1 : ∑ k, G k = 0 := by simp [hz]
    simp only [G] at h1
    rw [Finset.sum_comm, Finset.sum_eq_single 0] at h1
    · have : lift 0 = 0 := by ext; simp [lift]
      rw [← Finset.sum_smul] at h1
      simp [this, hM, D.eliminant_zero, translation_zero_apply, h0, NeZero.ne e] at h1
    · intro μ _ hμ
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hμ
      let Ψ : AddChar (ι → ZMod e) ℂ := ⟨fun k => ψ (k ⬝ᵥ μ), by simp, fun a b => by simp [AddChar.map_add_eq_mul]⟩
      have : ∑ k, Ψ k = 0 := AddChar.sum_eq_zero_iff_ne_zero.2 fun h => hi (by
        have : Ψ (Pi.single i 1) = 1 := by rw [h]; rfl
        refine ZMod.injective_stdAddChar ?_
        simpa [Ψ, ψ] using this)
      rw [← Finset.sum_smul]; exact smul_eq_zero_of_left this _
    · simp
  obtain ⟨k, hk⟩ := hG
  have h_loc_5358 : ∀ m, ψ (k ⬝ᵥ disjoint_average_norm_dist_bounds m) • M m (G k) = G k := fun m => by
    simp only [G, map_sum, map_smul, hlift, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.addRight (disjoint_average_norm_dist_bounds m)) _ _ fun μ => ?_
    simp [AddChar.map_add_eq_mul, mul_comm]
  set x : ι → ℂ := com_124 (-Ω) *ᵥ ((e : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (lift k)) with hx
  have hxq : bounded_ideal_neighborhood x := ((bounded_neighborhood_of_adjoint (integer_frequency_mem _)).hol_100 (NeZero.pos e)).mul _
  have hψ : ∀ m, ψ (k ⬝ᵥ disjoint_average_norm_dist_bounds m) = ex (exists_integral_adjoint_separator Ω (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) x) := fun m => by
    have : k ⬝ᵥ disjoint_average_norm_dist_bounds m = ((lift k ⬝ᵥ m : ℤ) : ZMod e) := by simp [dotProduct, lift, disjoint_average_norm_dist_bounds]
    rw [this, hx, D.form.exists_dual_coordinate_expansion, ZMod.stdAddChar_coe, ex]
    congr 1
    simp only [dotProduct, int_family_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, mul_div_assoc,
      Finset.sum_div]
    congr 2; ext i; field_simp
  have hGH : G k ∈ period_comparison_family Ω J := Submodule.sum_mem _ fun μ _ =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (period_family_closed_under_translation D.form hf _))
  obtain ⟨c, hc⟩ := D.uniq _ (period_family_closed_under_translation D.form hGH x) fun m => by
    conv_rhs => rw [← h_loc_5358 m]
    simp only [hM, LinearMap.smul_apply, map_smul, translation_comp_translation D.form, smul_smul, hψ]
    rw [add_comm x]; congr 1
    have : ex (exists_integral_adjoint_separator Ω (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) x) * ex (exists_integral_adjoint_separator Ω x (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) / 2) = ex (exists_integral_adjoint_separator Ω (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) x / 2) := by
      rw [← determinant_product_equations_add]; congr 1; linear_combination (1 / 2) * D.form.commute_local_parameter_pow x (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m)
    linear_combination -this - ex (exists_integral_adjoint_separator Ω (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) x) * ex (exists_integral_adjoint_separator Ω x (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) / 2) * D.root_weight_of_positive_form m
  have hc0 : c ≠ 0 := fun h => linear_transform_ne_zero x hk (by rw [hc, h, zero_smul])
  rw [← Submodule.smul_mem_iff _ hc0, ← hc]
  simp only [G, map_sum, map_smul, hM, LinearMap.smul_apply, translation_comp_translation D.form]
  exact Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, hxq.add (bounded_neighborhood_of_adjoint (integer_frequency_mem _)), rfl⟩)))
end ApproximateRootTranslations

theorem block_pairing_eq_add (x y : ι ⊕ ι → ℂ) :
    exists_integral_adjoint_separator (fromBlocks Ω 0 0 Ω) x y = exists_integral_adjoint_separator Ω (x ∘ .inl) (y ∘ .inl) + exists_integral_adjoint_separator Ω (x ∘ .inr) (y ∘ .inr) := by
  simp [exists_integral_adjoint_separator, dotProduct, mulVec, complexify_quadratic_matrix_apply]
theorem block_diagonal_eigenvector_iff (v : ι ⊕ ι → ℂ) : exists_nonzero_twisted_power_sum (fromBlocks J 0 0 J) *ᵥ v = I • v ↔
    exists_nonzero_twisted_power_sum J *ᵥ (v ∘ .inl) = I • (v ∘ .inl) ∧ exists_nonzero_twisted_power_sum J *ᵥ (v ∘ .inr) = I • (v ∘ .inr) := by
  simp [funext_iff, dotProduct, mulVec, matrix_entry_apply]
theorem ApproximateRootTranslations.witt_filtration_finset_prod (D : ApproximateRootTranslations Ω χ J Θ) : ApproximateRootTranslations (fromBlocks Ω 0 0 Ω) (fun m => χ (m ∘ .inl) * χ (m ∘ .inr))
    (fromBlocks J 0 0 J) (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr)) := by
  obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y₀ ≠ 0 := hy
  have h_loc_16964 : bifiltration_and_deriv_compatibility_of_over (fromBlocks Ω 0 0 Ω) = fromBlocks (bifiltration_and_deriv_compatibility_of_over Ω) 0 0 (bifiltration_and_deriv_compatibility_of_over Ω) := by
    ext (i | i) (j | j) <;> simp [lift_integer_matrix_apply]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, fun m => ?_, ⟨?_, fun v wed_100 y => ?_⟩, fun m => translation_eigenvector_iff.2 fun y => ?_,
    Function.ne_iff.2 ⟨Sum.elim y₀ y₀, mul_ne_zero hy hy⟩, fun f hf hl => ?_⟩
  · simp [fromBlocks_transpose, D.form.ad_kernel_stable, fromBlocks_neg]
  · rw [← fromBlocks_one, fromBlocks_neg]; simp [fromBlocks_multiply, D.form.sq]
  · rw [← fromBlocks_one, fromBlocks_neg]; simp [fromBlocks_multiply, D.sq]
  · simp [h_loc_16964, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, D.sp]
  · linear_combination χ (m ∘ .inr) * χ (m ∘ .inr) * D.root_weight_of_positive_form (m ∘ .inl) + D.root_weight_of_positive_form (m ∘ .inr)
  · have := (D.integral_of_derivation_valuation_bounds.1.comp (LinearMap.funLeft ℂ ℂ (Sum.inl : ι → ι ⊕ ι)) 0).mul
      (D.integral_of_derivation_valuation_bounds.1.comp (LinearMap.funLeft ℂ ℂ Sum.inr) 0)
    simp only [add_zero] at this; exact this
  · obtain ⟨h1, h2⟩ := (block_diagonal_eigenvector_iff v).1 wed_100
    change Θ (y ∘ .inl + v ∘ .inl) * Θ (y ∘ .inr + v ∘ .inr) = _
    rw [D.integral_of_derivation_valuation_bounds.2 _ h1, D.integral_of_derivation_valuation_bounds.2 _ h2, block_pairing_eq_add, neg_add, add_div, determinant_product_equations_add]; ring
  · change Θ (y ∘ .inl + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (m ∘ .inl)) * Θ (y ∘ .inr + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (m ∘ .inr)) = _
    rw [D.theta_transform_formula, D.theta_transform_formula, block_pairing_eq_add, add_div, determinant_product_equations_add]
    change _ = _ * (ex (exists_integral_adjoint_separator Ω (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (m ∘ .inl)) _ / 2) * ex (exists_integral_adjoint_separator Ω (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (m ∘ .inr)) _ / 2)) * _
    ring
  · have h1 : ∀ z, ∃ c : ℂ, (fun y => f (Sum.elim y z)) = c • Θ := fun z => by
      refine D.uniq _ ⟨?_, fun v wed_100 y => ?_⟩ fun m => translation_eigenvector_iff.2 fun y => ?_
      · convert hf.1.comp (fromRows (1 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ)).mulVecLin (Sum.elim 0 z) using 3
        ext (i | i) <;> simp
      · have := hf.2 (Sum.elim v 0) ((block_diagonal_eigenvector_iff _).2 ⟨wed_100, by simp⟩) (Sum.elim y z)
        rw [block_pairing_eq_add] at this
        simpa [adjoint_separator_zero, ← Sum.elim_add_add] using this
      · have := translation_eigenvector_iff.1 (hl (Sum.elim m 0)) (Sum.elim y z)
        have h : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Sum.elim m 0 : ι ⊕ ι → ℤ) = Sum.elim (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) 0 := by ext (i | i) <;> simp [int_family_apply]
        rw [h, block_pairing_eq_add] at this
        simpa [adjoint_separator_zero, ← Sum.elim_add_add, D.eliminant_zero] using this
    have h2 : ∃ c : ℂ, (fun z => f (Sum.elim y₀ z)) = c • Θ := by
      refine D.uniq _ ⟨?_, fun v wed_100 y => ?_⟩ fun m => translation_eigenvector_iff.2 fun y => ?_
      · convert hf.1.comp (fromRows (0 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)).mulVecLin (Sum.elim y₀ 0) using 3
        ext (i | i) <;> simp
      · have := hf.2 (Sum.elim 0 v) ((block_diagonal_eigenvector_iff _).2 ⟨by simp, wed_100⟩) (Sum.elim y₀ y)
        rw [block_pairing_eq_add] at this
        simpa [adjoint_separator_zero, ← Sum.elim_add_add] using this
      · have := translation_eigenvector_iff.1 (hl (Sum.elim 0 m)) (Sum.elim y₀ y)
        have h : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Sum.elim 0 m : ι ⊕ ι → ℤ) = Sum.elim (0 : ι → ℂ) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m) := by ext (i | i) <;> simp [int_family_apply]
        rw [h, block_pairing_eq_add] at this
        simpa [adjoint_separator_zero, ← Sum.elim_add_add, D.eliminant_zero] using this
    obtain ⟨c, hc⟩ := h2
    refine ⟨c / Θ y₀, funext fun y => ?_⟩
    obtain ⟨c', hc'⟩ := h1 (y ∘ .inr)
    have a1 := congrFun hc' (y ∘ .inl)
    have a2 := congrFun hc' y₀
    have a3 := congrFun hc (y ∘ .inr)
    simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_comp_inl_inr] at a1 a2 a3 ⊢
    field_simp
    linear_combination Θ y₀ * a1 - Θ (y ∘ .inl) * a2 + Θ (y ∘ .inl) * a3

end SiegelGeometry.number_field_prime_condition_16
