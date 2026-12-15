import P.NormSqMulPowLeSumOfSquares_M43680
import P.IsTermConditionalProd_M33718
import P.WittFiltrationFinsetProd_M34149

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.complex_span_of_rational_vectors.I
open Matrix Complex SiegelGeometry SiegelGeometry.number_field_prime_condition_16
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {Ω : Matrix ι ι ℤ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ scale_eq_1 : (ι → ℂ) → ℂ}

theorem proj (D : ApproximateRootTranslations Ω χ J Θ) {f : (ι → ℂ) → ℂ} (hf : f ∈ period_comparison_family Ω J) (h0 : f ≠ 0) {E : ℕ} (hE : 0 < E)
    (hp : ∀ m : ι → ℤ, L Ω (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (((2 * E : ℕ) : ℤ) • m)) f = f) :
    ∃ (c : ℂ) (n : (ι → Fin (2 * E)) → ℤ) (y : (ι → Fin (2 * E)) → ι → ℤ), c ≠ 0 ∧
      c • Θ = ∑ μ, ex (n μ / (2 * (2 * E : ℕ))) • L Ω (((2 * E : ℕ) : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (y μ)) f := by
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
  have : ∀ μ, ∃ (n : ℤ) (y : ι → ℤ), L Ω x (ψ (k ⬝ᵥ μ) • M (lift μ) f) =
      ex (n / (2 * e)) • L Ω ((e : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y) f := fun μ => by
    obtain ⟨p, hp⟩ := adjoint_separator_integral Ω (integer_frequency_mem (lift μ)) (complexify_mul_vec_mem_adjoint_orbit (-Ω) (integer_frequency_mem (lift k)))
    obtain ⟨ε, hε⟩ : ∃ ε : ℤ, χ (lift μ) = ex (ε / 2) := (mul_self_eq_one_iff.1 (D.root_weight_of_positive_form _)).elim
      (fun h => ⟨0, by rw [h, Int.cast_zero, zero_div, number_field_prime_condition_16.ex_zero_2]⟩) fun h => ⟨1, by
        rw [h, ← exp_pi_mul_I, ex]; congr 1; push_cast; ring⟩
    have h1 := hψ (lift μ)
    have h2 := D.form.commute_local_parameter_pow x (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (lift μ))
    rw [show exists_integral_adjoint_separator Ω (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (lift μ)) x = (e : ℂ)⁻¹ * p by rw [hx, mulVec_smul, separator_smul_right, hp]] at h1 h2
    rw [show disjoint_average_norm_dist_bounds (lift μ) = μ from funext fun i => by simp [disjoint_average_norm_dist_bounds, lift]] at h1
    refine ⟨p + ε * e, (-Ω) *ᵥ lift k + (e : ℤ) • lift μ, ?_⟩
    rw [map_add, complex_map_nsmul, Int.cast_natCast, smul_add, inv_smul_smul₀ he0, ← complexify_matrix_mul_vec_eq, ← mulVec_smul, ← hx]
    simp only [hM, LinearMap.smul_apply, map_smul, translation_comp_translation D.form, smul_smul, h1, hε, ← determinant_product_equations_add,
      eq_neg_of_add_eq_zero_left h2]
    congr 2
    push_cast
    field_simp
    ring
  choose n y hy using this
  let q : (ι → Fin e) ≃ (ι → ZMod e) := Equiv.piCongrRight fun _ => (ZMod.finEquiv e).toEquiv
  exact ⟨c, n ∘ q, y ∘ q, hc0, by
    rw [← hc, map_sum, Finset.sum_congr rfl fun μ _ => hy μ, ← q.sum_comp]; rfl⟩

theorem symplectic_similitude_product_transport (D₁ : ApproximateRootTranslations Ω χ J Θ) (D₂ : ApproximateRootTranslations Ω χ' J' scale_eq_1) {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D)
    (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (blo_104 : bifiltration_and_deriv_compatibility_of_over A * J = J' * bifiltration_and_deriv_compatibility_of_over A) : ∃ s : ℂ, s ≠ 0 ∧ ∀ M : ℕ, 0 < M → ∀ c : ι → ℤ,
    ∃ (n : (ι → Fin (2 * D)) → ℤ) (x : (ι → Fin (2 * D)) → ι → ℤ), ∀ y,
      s * L Ω ((M : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero c) scale_eq_1 ((D : ℂ)⁻¹ • com_124 A *ᵥ y) = ∑ m, ex (n m / (2 * (2 * D ^ 2 * M) ^ 2 : ℕ)) *
        L Ω (((2 * D ^ 2 * M : ℕ) : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (x m)) Θ y := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := complex_quadratic_matrix_scale hD hA
  obtain ⟨ist_101, ite_101⟩ := symplectic_block_bound hF ha
  have h_loc_2793 : ((D : ℂ)⁻¹ • com_124 A) * number_field_prime_condition_16.exists_nonzero_twisted_power_sum J = number_field_prime_condition_16.exists_nonzero_twisted_power_sum J' * ((D : ℂ)⁻¹ • com_124 A) := by
    rw [smul_mul_assoc, mul_smul_comm, ← transform_eq_complexification, ← map_mul, ← map_mul, blo_104]
  simp only [← smul_mulVec]
  rw [show -(com_124 Ω * ((D : ℂ)⁻¹ • com_124 A)ᵀ * com_124 Ω) = (D : ℂ)⁻¹ • com_124 (-(Ω * Aᵀ * Ω)) by simp [complexify_transpose_1]] at ist_101 ite_101
  generalize (D : ℂ)⁻¹ • com_124 A = a, -(Ω * Aᵀ * Ω) = B at *
  have hz : ∀ m, ((D : ℂ)⁻¹ • com_124 B) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m = (D : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (B *ᵥ m) := fun m => by rw [smul_mulVec, complexify_matrix_mul_vec_eq]
  generalize (D : ℂ)⁻¹ • com_124 B = b at *
  have hb : bᵀ * com_124 Ω * b = com_124 Ω := by
    conv_lhs => rw [← ha, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, ite_101]
    simp
  obtain ⟨s, n, x, s0, e⟩ := proj D₂ (period_family_comp_matrix hb (by
    linear_combination (norm := noncomm_ring) ist_101 * (number_field_prime_condition_16.exists_nonzero_twisted_power_sum J * b) - b * h_loc_2793 * b - b * number_field_prime_condition_16.exists_nonzero_twisted_power_sum J' * ite_101) D₁.integral_of_derivation_valuation_bounds)
    (fun h => D₁.ne (funext fun y => by simpa [ist_101] using congrFun h (a *ᵥ y))) hD fun m => funext fun y => by
      rw [translate_comp_mul_vec hb, hz, mulVec_smul, complex_map_nsmul, smul_smul, show (D : ℂ)⁻¹ * ((2 * D : ℕ) : ℤ) = 2 by
        push_cast; field_simp, two_smul, ← map_add, D₁.law, D₁.eliminant_degree_eq_two, one_smul]
  refine ⟨s, s0, fun M hM c => ?_⟩
  have M0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  choose p hp using fun m => adjoint_separator_integral Ω (integer_frequency_mem c) (integer_frequency_mem (x m))
  refine ⟨fun m => 2 * D ^ 3 * M * (n m * M + p m), fun m => B *ᵥ ((2 * D : ℤ) • c + (M : ℤ) • x m), fun y => ?_⟩
  have := congrFun (congrArg (L Ω ((M : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero c)) e) (a *ᵥ y)
  simp only [map_smul, map_sum, translation_comp_translation hF, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, translate_comp_mul_vec hb, mulVec_mulVec, ist_101,
    one_mulVec, separator_smul_left, separator_smul_right, hp, ← mul_assoc, ← determinant_product_equations_add, mulVec_add, mulVec_smul, hz] at this
  refine this.trans (Finset.sum_congr rfl fun m _ => ?_)
  congr 3
  · push_cast
    field_simp
  · simp only [mulVec_add, mulVec_smul, map_add, complex_map_nsmul, smul_add, smul_smul]
    push_cast
    congr 3 <;> field_simp

theorem block_mul_vec_apply_1 {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × κ → R) (i j) :
    (norm_sq_mul_pow_le_sum_of_squares κ A *ᵥ x) (i, j) = (A *ᵥ fun i => x (i, j)) i := by
  simp [norm_sq_mul_pow_le_sum_of_squares, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

theorem product_pairing_eq_sum (x y : ι × κ → ℂ) : exists_integral_adjoint_separator (norm_sq_mul_pow_le_sum_of_squares κ Ω) x y = ∑ j, exists_integral_adjoint_separator Ω (fun i => x (i, j)) fun i => y (i, j) := by
  rw [exists_integral_adjoint_separator, show com_124 (norm_sq_mul_pow_le_sum_of_squares κ Ω) = norm_sq_mul_pow_le_sum_of_squares κ (com_124 Ω) from blockDiagonal_map _ _ (map_zero _), dotProduct,
    Fintype.sum_prod_type_right]
  simp only [block_mul_vec_apply_1]
  rfl

theorem norm_exp_partial_sum_le (c : ℂ) (x y : ι × κ → ℂ) :
    ex (c * exists_integral_adjoint_separator (norm_sq_mul_pow_le_sum_of_squares κ Ω) x y) = ∏ j, ex (c * exists_integral_adjoint_separator Ω (fun i => x (i, j)) fun i => y (i, j)) := by
  simp only [ex, product_pairing_eq_sum, Finset.mul_sum, exp_sum]

theorem translation_prod_columns (x y : ι × κ → ℂ) : L (norm_sq_mul_pow_le_sum_of_squares κ Ω) x (fun y => ∏ j, Θ fun i => y (i, j)) y =
    ∏ j, L Ω (fun i => x (i, j)) Θ fun i => y (i, j) := by
  simp only [number_field_prime_condition_16.translation_operator_apply, div_eq_inv_mul, ← neg_mul_comm, norm_exp_partial_sum_le, Finset.prod_mul_distrib]
  rfl

theorem pow (D : ApproximateRootTranslations Ω χ J Θ) : ApproximateRootTranslations (norm_sq_mul_pow_le_sum_of_squares κ Ω) (fun m => ∏ j, χ fun i => m (i, j)) (norm_sq_mul_pow_le_sum_of_squares κ J)
    fun y => ∏ j, Θ fun i => y (i, j) := by
  obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y₀ ≠ 0 := hy
  have sq : ∀ {R : Type} [CommRing R] {A : Matrix ι ι R}, A * A = -1 → norm_sq_mul_pow_le_sum_of_squares κ A * norm_sq_mul_pow_le_sum_of_squares κ A = -1 := fun h => by
    rw [norm_sq_mul_pow_le_sum_of_squares, ← blockDiagonal_mul, h, ← blockDiagonal_one, ← blockDiagonal_neg]; rfl
  have isolate_weight_component : ∀ v : ι × κ → ℂ, number_field_prime_condition_16.exists_nonzero_twisted_power_sum (norm_sq_mul_pow_le_sum_of_squares κ J) *ᵥ v = I • v ↔ ∀ j, (number_field_prime_condition_16.exists_nonzero_twisted_power_sum J *ᵥ fun i => v (i, j)) = I • fun i => v (i, j) :=
    fun v => by
      rw [show number_field_prime_condition_16.exists_nonzero_twisted_power_sum (norm_sq_mul_pow_le_sum_of_squares κ J) = norm_sq_mul_pow_le_sum_of_squares κ (number_field_prime_condition_16.exists_nonzero_twisted_power_sum J) from blockDiagonal_map _ _ (map_zero _), funext_iff, Prod.forall,
        forall_comm]
      simp only [block_mul_vec_apply_1, funext_iff, Pi.smul_apply]
  refine ⟨⟨by rw [norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_transpose, ← blockDiagonal_neg, D.form.ad_kernel_stable]; rfl, sq D.form.sq⟩, sq D.sq, ?_,
    fun m => by simp only [← Finset.prod_mul_distrib, D.root_weight_of_positive_form, Finset.prod_const_one], ⟨?_, fun v wed_100 y => ?_⟩,
    fun m => funext fun y => ?_, Function.ne_iff.2 ⟨fun p => y₀ p.1, Finset.prod_ne_zero_iff.2 fun _ _ => hy⟩,
    fun f hf hl => ?_⟩
  · rw [show bifiltration_and_deriv_compatibility_of_over (norm_sq_mul_pow_le_sum_of_squares κ Ω) = norm_sq_mul_pow_le_sum_of_squares κ (bifiltration_and_deriv_compatibility_of_over Ω) from blockDiagonal_map _ _ (map_zero _), norm_sq_mul_pow_le_sum_of_squares, norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_transpose,
      ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_add, ← blockDiagonal_zero]
    exact congrArg _ (funext fun _ => D.sp)
  · have := fun j : κ => D.integral_of_derivation_valuation_bounds.1.comp (LinearMap.funLeft ℂ ℂ fun i => (i, j)) 0
    simp only [add_zero] at this
    exact ⟨continuous_finsetProd _ fun j _ => (this j).1, fun p q =>
      Differentiable.fun_finsetProd fun j _ => (this j).2 p q⟩
  · simp only [div_eq_inv_mul, ← neg_mul_comm, norm_exp_partial_sum_le, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (D.integral_of_derivation_valuation_bounds.2 _ ((isolate_weight_component v).1 wed_100 j) fun i => y (i, j)).trans (by
      rw [neg_div, div_eq_inv_mul, ← neg_mul])
  · rw [translation_prod_columns, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => congrFun (D.law fun i => m (i, j)) _
  have h1 : ∀ j (z : ι × κ → ℂ), ∃ c : ℂ, (fun y => f fun p => if p.2 = j then y p.1 else z p) = c • Θ := fun j z => by
    have o : ∀ v y : ι → ℂ, exists_integral_adjoint_separator (norm_sq_mul_pow_le_sum_of_squares κ Ω) (fun p => if p.2 = j then v p.1 else 0)
        (fun p => if p.2 = j then y p.1 else z p) = exists_integral_adjoint_separator Ω v y := fun v y => by
      rw [product_pairing_eq_sum, Finset.sum_eq_single j (fun l _ h => by simp only [if_neg h]; exact adjoint_separator_zero _ _) (by simp)]
      simp
    have a : ∀ v y : ι → ℂ, (fun p : ι × κ => if p.2 = j then (y + v) p.1 else z p) =
        (fun p => if p.2 = j then y p.1 else z p) + fun p => if p.2 = j then v p.1 else 0 := fun v y =>
      funext fun p => by simp only [Pi.add_apply]; split_ifs <;> simp
    refine D.uniq _ ⟨?_, fun v wed_100 y => ?_⟩ fun m => translation_eigenvector_iff.2 fun y => ?_
    · convert hf.1.comp (LinearMap.pi fun p : ι × κ => if p.2 = j then LinearMap.proj p.1 else 0)
        (fun p => if p.2 = j then 0 else z p) using 3
      ext p
      simp only [Pi.add_apply, LinearMap.pi_apply]
      split_ifs <;> simp
    · simp only [a, ← o]
      refine hf.2 _ ((isolate_weight_component _).2 fun l => ?_) _
      by_cases h : l = j
      · simpa only [if_pos h] using wed_100
      · simp only [if_neg h]
        exact (mulVec_zero _).trans (smul_zero _).symm
    · have := translation_eigenvector_iff.1 (hl fun p => if p.2 = j then m p.1 else 0) fun p => if p.2 = j then y p.1 else z p
      rw [show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (fun p : ι × κ => if p.2 = j then m p.1 else 0) = fun p => if p.2 = j then prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m p.1 else 0 from
        funext fun p => by simp [int_family_apply], o, ← a, Finset.prod_eq_single j (fun l _ h => by
          simp only [if_neg h]; exact D.eliminant_zero) (by simp)] at this
      simpa only [if_true] using this
  have h2 : ∀ (s : Finset κ) z, f z * Θ y₀ ^ s.card =
      (∏ j ∈ s, Θ fun i => z (i, j)) * f fun p => if p.2 ∈ s then y₀ p.1 else z p := fun s z => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      obtain ⟨c, hc⟩ := h1 j fun p => if p.2 ∈ s then y₀ p.1 else z p
      have e1 : (f fun p => if p.2 ∈ s then y₀ p.1 else z p) = c * Θ fun i => z (i, j) :=
        (congrArg f (funext fun p => by
          by_cases h : p.2 = j
          · subst h; simp [hj]
          · simp [h])).trans (congrFun hc _)
      have e2 : (f fun p => if p.2 ∈ insert j s then y₀ p.1 else z p) = c * Θ y₀ :=
        (congrArg f (funext fun p => by by_cases h : p.2 = j <;> simp [h])).trans (congrFun hc _)
      rw [Finset.card_insert_of_notMem hj, Finset.prod_insert hj, pow_succ, ← mul_assoc, ih, e1, e2]
      ring
  exact ⟨(f fun p => y₀ p.1) / Θ y₀ ^ Fintype.card κ, funext fun z => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hy), mul_comm _ (∏ _, _)]
    simpa using h2 Finset.univ z⟩

theorem symplectic_transform_formula {g : ℕ} (τ : WittCoordinateLift g) (N : ℕ) (a : power_series_order_ideal g → ℤ) (y : power_series_order_ideal g → ℝ) :
    MatrixSubmoduleGeometry.PeriodUniformization (-Matrix.J (Fin g) ℤ) (MatrixSubmoduleGeometry.exists_fraction_of_adjoin_eq N a) (finite_place_chordal_distance_properties.complex_series_value τ) y =
      L (Matrix.J (Fin g) ℤ) ((N : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) (period_point_functional τ) (siegel_lattice_integrality y) := by
  rw [MatrixSubmoduleGeometry.PeriodUniformization, number_field_prime_condition_16.translation_operator_apply, finite_place_chordal_distance_properties.complex_transform_eq_cast, show (N : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a = siegel_lattice_integrality (MatrixSubmoduleGeometry.exists_fraction_of_adjoin_eq N a) from funext fun i => by
    simp [siegel_lattice_integrality, MatrixSubmoduleGeometry.exists_fraction_of_adjoin_eq, int_family_apply, div_eq_inv_mul], show siegel_lattice_integrality (y + MatrixSubmoduleGeometry.exists_fraction_of_adjoin_eq N a) = siegel_lattice_integrality y + siegel_lattice_integrality (MatrixSubmoduleGeometry.exists_fraction_of_adjoin_eq N a) from
      funext fun i => ofReal_add _ _, MatrixSubmoduleGeometry.eval_product_coeff_relation, ex]
  generalize Matrix.J (Fin g) ℤ = E
  congr 3
  simp [MatrixSubmoduleGeometry.exists_integral_adjoint_separator, exists_integral_adjoint_separator, dotProduct, mulVec, siegel_lattice_integrality, complexify_quadratic_matrix_apply, -Fintype.sum_sum_type]

theorem complexify_scaled_matrix_mul_vec (A : Matrix ι ι ℤ) (D : ℕ) (y : ι → ℝ) :
    siegel_lattice_integrality ((D : ℝ)⁻¹ • MatrixSubmoduleGeometry.exists_positive_trace_ratio (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le A) *ᵥ y) = (D : ℂ)⁻¹ • com_124 A *ᵥ siegel_lattice_integrality y := funext fun i => by
  simp [siegel_lattice_integrality, MatrixSubmoduleGeometry.exists_positive_trace_ratio, MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le, mulVec, dotProduct, complexify_quadratic_matrix_apply]

theorem eventually_residue_span_bound (l1 : coefficientNorm_1) : norm_bound_galois_field_condition := by
  have q : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ), MatrixSubmoduleGeometry.exists_positive_trace_ratio (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le A) = bifiltration_and_deriv_compatibility_of_over A := fun A =>
    Matrix.ext fun i j => Rat.cast_intCast _
  refine ⟨fun g A D hD hA τ hτ τ' hτ' blo_104 => ?_, fun g τ hτ κ _ _ A D ⟨hD, hA, blo_104⟩ => ?_⟩
  · obtain ⟨s, s0, H⟩ := symplectic_similitude_product_transport (approximate_translations_of_small_range l1 hτ) (approximate_translations_of_small_range l1 hτ') hD hA (q A ▸ blo_104)
    obtain ⟨n, x, e⟩ := H 1 one_pos 0
    refine ⟨s, n, x, s0, fun y => ?_⟩
    have := e (siegel_lattice_integrality y)
    rw [map_zero, smul_zero, translation_zero_apply, ← complexify_scaled_matrix_mul_vec, ← finite_place_chordal_distance_properties.complex_transform_eq_cast, mul_one] at this
    refine this.trans (Finset.sum_congr rfl fun m _ => ?_)
    rw [symplectic_transform_formula, is_admissible_matrix.eval_product_coeff_relation, ex]
    congr 4
    push_cast
    ring
  · have n : ∀ {R : Type} [CommRing R] (X : upper_half_plane_relation g R), norm_sq_mul_pow_le_sum_of_squares κ (-X) = -norm_sq_mul_pow_le_sum_of_squares κ X := fun X => blockDiagonal_neg fun _ => X
    replace blo_104 : norm_sq_mul_pow_le_sum_of_squares κ (-complex_of_rooted_direction_system τ) * _ = _ * norm_sq_mul_pow_le_sum_of_squares κ (-complex_of_rooted_direction_system τ) := blo_104
    rw [n, mul_neg, neg_mul, smul_neg, neg_inj] at hA
    rw [n, mul_neg, neg_mul, neg_inj, q] at blo_104
    obtain ⟨s, s0, H⟩ := symplectic_similitude_product_transport (pow (approximate_translations_of_small_range l1 hτ)) (pow (approximate_translations_of_small_range l1 hτ)) hD hA blo_104.symm
    refine ⟨s, s0, fun M hM c => ?_⟩
    obtain ⟨n, x, e⟩ := H M hM c
    refine ⟨fun m => ex (n m / (2 * (2 * D ^ 2 * M) ^ 2 : ℕ)), x, fun m => by
      rw [← zpow_natCast, ← ex_zpow, Int.cast_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by positivity)),
        quadratic_exp_invariant_int_shift], fun y => ?_⟩
    have := e (siegel_lattice_integrality y)
    simp only [← complexify_scaled_matrix_mul_vec, translation_prod_columns] at this
    simp only [symplectic_transform_formula]
    exact this

end is_admissible_matrix.complex_span_of_rational_vectors.I
