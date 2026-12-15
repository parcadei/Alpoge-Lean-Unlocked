module
public import P.PeriodNeighborhood_M54826

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MeasureTheory Matrix

variable {g : ℕ}

private def period_linear_map (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((Fin g → ℝ) × (Fin g → ℝ)) →ₗ[ℝ] (Fin g → ℂ) where
  toFun binary_component := (fun j => (binary_component.1 j : ℂ)) + τ *ᵥ fun j => (binary_component.2 j : ℂ)
  map_add' a b := by
    ext j
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r a := by
    ext j
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.real_smul]
    exact Finset.sum_congr rfl fun k _ => by ring

private lemma lattice_vector_eq_add_period_mul_vec (τ : Matrix (Fin g) (Fin g) ℂ)
    (binary_component : (Fin g → ℝ) × (Fin g → ℝ)) :
    period_linear_map τ binary_component = (fun j => (binary_component.1 j : ℂ)) + τ *ᵥ fun j => (binary_component.2 j : ℂ) :=
  rfl

private lemma im_period_matrix_mul_vec (τ : Matrix (Fin g) (Fin g) ℂ) (y : Fin g → ℝ) (j : Fin g) :
    ((τ *ᵥ fun k => (y k : ℂ)) j).im = ((τ.map Complex.im) *ᵥ y) j := by
  simp [Matrix.mulVec, dotProduct, Complex.im_sum]

private lemma siegel_map_injective {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    Function.Injective (period_linear_map τ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x, y⟩ h
  have hy : y = 0 := by
    by_contra hy
    have hpos := hτ.2.dotProduct_mulVec_pos hy
    have has_fderiv_at_im_of_has_deriv_at : (τ.map Complex.im) *ᵥ y = 0 := by
      ext j
      have := congrArg (fun v => (v j).im) h
      simpa [lattice_vector_eq_add_period_mul_vec, im_period_matrix_mul_vec] using this
    simp [has_fderiv_at_im_of_has_deriv_at] at hpos
  subst hy
  have hx : x = 0 := by
    ext j
    have := congrArg (fun v => (v j).re) h
    simpa [lattice_vector_eq_add_period_mul_vec, Matrix.mulVec, dotProduct] using this
  simp [hx]

private lemma siegel_map_surjective {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    Function.Surjective (period_linear_map τ) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]; ring)).mp
    (siegel_map_injective hτ)

private lemma sub_lattice_vector_mem_domain (τ : Matrix (Fin g) (Fin g) ℂ) {M : ℕ}
    (hM : 0 < M) (x y : Fin g → ℝ) :
    period_linear_map τ (x, y) - period_lattice_vector_3 τ M (fun j => ⌊x j / M⌋) (fun j => ⌊y j / M⌋)
      ∈ period_neighborhood τ M := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨fun j => x j - M * ⌊x j / M⌋, fun j => y j - M * ⌊y j / M⌋,
    fun j => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · have := Int.floor_le (x j / M)
    rw [le_div_iff₀ hM'] at this
    linarith
  · have := Int.lt_floor_add_one (x j / M)
    rw [div_lt_iff₀ hM'] at this
    linarith
  · have := Int.floor_le (y j / M)
    rw [le_div_iff₀ hM'] at this
    linarith
  · have := Int.lt_floor_add_one (y j / M)
    rw [div_lt_iff₀ hM'] at this
    linarith
  · ext j
    simp only [period_lattice_vector_3, lattice_vector_eq_add_period_mul_vec, Matrix.mulVec, dotProduct,
      Pi.add_apply, Pi.sub_apply]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring

private lemma exists_period_translate_mem_neighborhood {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) {M : ℕ}
    (hM : 0 < M) (z : Fin g → ℂ) :
    ∃ p q : Fin g → ℤ, z - period_lattice_vector_3 τ M p q ∈ period_neighborhood τ M := by
  obtain ⟨⟨x, y⟩, rfl⟩ := siegel_map_surjective hτ z
  exact ⟨_, _, sub_lattice_vector_mem_domain τ hM x y⟩

private lemma periodic_entire_constant_1 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) {M : ℕ}
    (hM : 0 < M) {H : (Fin g → ℂ) → ℂ} (hH : Differentiable ℂ H)
    (hper : ∀ z p q, H (z + period_lattice_vector_3 τ M p q) = H z) : ∃ c, ∀ z, H z = c := by
  have hK : IsCompact (period_linear_map τ ''
      (Set.Icc 0 (fun _ => (M : ℝ)) ×ˢ Set.Icc 0 (fun _ => (M : ℝ)))) :=
    (isCompact_Icc.prod isCompact_Icc).image (LinearMap.continuous_of_finiteDimensional _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hH.continuous.continuousOn
  refine hH.exists_const_forall_eq_of_bounded (isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩)
  rintro _ ⟨z, rfl⟩
  obtain ⟨p, q, a, b, hab, he⟩ := exists_period_translate_mem_neighborhood hτ hM z
  have hz : H z = H (z - period_lattice_vector_3 τ M p q) := by
    rw [← hper (z - period_lattice_vector_3 τ M p q) p q, sub_add_cancel]
  rw [hz]
  refine hC _ ⟨(a, b), ⟨⟨fun j => (hab j).1.1, fun j => (hab j).1.2.le⟩,
    ⟨fun j => (hab j).2.1, fun j => (hab j).2.2.le⟩⟩, ?_⟩
  rw [he]
  rfl

private lemma periodic_of_ae_cross_product {P Q H : (Fin g → ℂ) → ℂ} (hH : Differentiable ℂ H)
    (h_ne_zero_368 : ∀ᵐ z, Q z ≠ 0) (h_arg_90 : ∀ z, P z = H z * Q z) (v : Fin g → ℂ)
    (hper : ∀ᵐ z, P (z + v) * Q z = P z * Q (z + v)) (z : Fin g → ℂ) : H (z + v) = H z := by
  have hshift : ∀ᵐ z, Q (z + v) ≠ 0 := by
    have h0 : volume {z : Fin g → ℂ | Q z = 0} = 0 := by
      rw [ae_iff] at h_ne_zero_368
      simpa using h_ne_zero_368
    rw [ae_iff]
    have : {z : Fin g → ℂ | ¬Q (z + v) ≠ 0} = (fun z => z + v) ⁻¹' {z | Q z = 0} := by
      ext z
      simp
    rw [this, measure_preimage_add_right]
    exact h0
  have hae : ∀ᵐ z, H (z + v) = H z := by
    filter_upwards [h_ne_zero_368, hshift, hper] with z h1 h2 h3
    rw [h_arg_90, h_arg_90 z] at h3
    have h4 : (H (z + v) - H z) * (Q (z + v) * Q z) = 0 := by linear_combination h3
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact sub_eq_zero.1 h5
    · exact absurd h5 (mul_ne_zero h2 h1)
  have hcont : Continuous fun z => H (z + v) :=
    hH.continuous.comp (continuous_id.add continuous_const)
  exact congrFun ((hcont.ae_eq_iff_eq volume hH.continuous).1 hae) z

theorem continuous_differential_transfer : period_neighborhood_dedekind_hypothesis := by
  intro hsq hquot g M hM L _ _ F _ _ ρ s τ' σ ε m hτ hε exists_det_difference_representation hsep hreg
  obtain ⟨P, Q, hP, hQ, h_ne_zero_368, hae, hper, hint⟩ :=
    hquot g M hM L F ρ s τ' σ ε m hτ hε exists_det_difference_representation hsep hreg
  obtain ⟨H, hH, h_arg_90⟩ := hsq g P Q hP hQ h_ne_zero_368 hint
  obtain ⟨c, hc⟩ := periodic_entire_constant_1 hτ hM hH fun z p q =>
    periodic_of_ae_cross_product hH h_ne_zero_368 h_arg_90 _ (hper p q) z
  refine ⟨c, ?_⟩
  filter_upwards [hae, h_ne_zero_368] with z h1 h2
  rw [h1, h_arg_90 z, mul_div_assoc, div_self h2, mul_one, hc]

end w_arith.AbelianHeights_1
