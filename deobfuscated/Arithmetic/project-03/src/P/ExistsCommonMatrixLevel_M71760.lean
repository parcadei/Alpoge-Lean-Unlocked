module
public import P.DifferentiableThetaValue_M84769

@[expose] public section

namespace w_arith.AbelianHeights_1

open Matrix

theorem matrix_bound_of_congruence (g M : ℕ) (hmul : differential_integrality_property_2)
    (hfin : integral_estimate_condition) (h_loc_17908 : derivative_integral_condition_1)
    (hcong : genus_level_condition g M) : matrix_level_condition_1 g M := by
  intro γ τ hγ hτ hfix
  rcases hcong γ hγ with h | h
  · left
    obtain ⟨k, hk, ten_101⟩ := hfin g γ τ hγ.1 hτ hfix
    exact h_loc_17908 _ γ 3 k le_rfl hk ten_101 h
  · right
    have hneg : -γ ∈ symplecticGroup (Fin g) ℤ := SymplecticGroup.neg_mem hγ.1
    have h_loc_19603 : siegel_action (-γ) τ = τ := by
      rw [(hmul g γ γ τ hγ.1 hγ.1 hτ).2]
      exact hfix
    obtain ⟨k, hk, ten_101⟩ := hfin g (-γ) τ hneg hτ h_loc_19603
    have h1 : -γ = 1 := h_loc_17908 _ (-γ) 3 k le_rfl hk ten_101 h
    rw [← neg_neg γ, h1]

theorem exists_common_matrix_level (hB : differential_continuity_condition_8) (hE : differential_continuity_condition_23)
    (h_le_8207 : exists_differentiable_theta_data_lift) (h_loc_3734 : theta_lift_period_increment_constant) (h_loc_19655 : affine_of_constant_period_increments)
    (hInj : theta_equiv_implies_scaled_period_shift) (blo_104 : differential_approximation) (g : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → 2 * K ∣ M →
      ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → Siegel_1 τ' → period_matrix_relation_2 M τ τ' →
        ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
          matrix_congruence_condition_2 (M * 2) γ ∧ τ' = siegel_action γ τ := by
  obtain ⟨K, hK, hle_121⟩ := hE g 2 le_rfl
  refine ⟨K, hK, fun M hM height_ratio_le τ τ' hτ hτ' h_loc_758 => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K, rfl⟩ height_ratio_le
  have hKM : K ∣ M := dvd_trans ⟨2, by ring⟩ height_ratio_le
  have h_loc_13670 := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 h_loc_758
  obtain ⟨F, h_diff_80, hF⟩ := h_le_8207 g 2 τ τ' le_rfl hτ hτ' (hle_121 M hM hKM τ τ' hτ hτ' h_loc_13670)
  have hper := h_loc_3734 g 2 τ τ' F le_rfl hτ hτ' h_diff_80.continuous hF
  obtain ⟨R, b, hRb⟩ := h_loc_19655 g 2 τ F two_pos hτ h_diff_80 hper
  have hF' : ∀ z, theta_data_equivalent 2 τ τ' z (R *ᵥ z + b) := fun z => by
    rw [← hRb z]
    exact hF z
  have outside_exceptional_primes : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ scaled_period_vector τ M p q + b =
      scaled_period_vector τ' M p q + ((2 : ℕ) : ℂ) • weierstrass_uniformization_point τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (scaled_period_vector τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := h_loc_13670 p q
    refine hInj g 2 τ' _ _ le_rfl hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact blo_104 g 2 M τ τ' R b le_rfl hM h2 hτ hτ' hF' outside_exceptional_primes

theorem exists_matrix_level_multiple (hB : differential_continuity_condition_8) (hE : differential_continuity_condition_23)
    (h_le_8207 : exists_differentiable_theta_data_lift) (h_loc_3734 : theta_lift_period_increment_constant) (h_loc_19655 : affine_of_constant_period_increments)
    (hInj : theta_equiv_implies_scaled_period_shift) (blo_104 : differential_approximation) (hS : differentiability_condition_38)
    (g : ℕ) : ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → siegel_action_of_period_relation g M := by
  obtain ⟨K, hK, hC⟩ := exists_common_matrix_level hB hE h_le_8207 h_loc_3734 h_loc_19655 hInj blo_104 g
  obtain ⟨K₂, hK₂, hS'⟩ := hS g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM height_ratio_le τ τ' hτ hτ' h_loc_758 => ?_⟩
  obtain ⟨γ, hγ, hcong, hτ'⟩ :=
    hC M hM (dvd_trans ⟨K₂, rfl⟩ height_ratio_le) τ τ' hτ hτ' h_loc_758
  refine ⟨γ, hS' M hM (dvd_trans ⟨2 * K, by ring⟩ height_ratio_le)
    (dvd_trans ⟨K * K₂, by ring⟩ height_ratio_le) γ τ hγ hcong hτ ?_, hτ'⟩
  rw [← hτ']
  exact h_loc_758

theorem matrix_generation_estimate (hB : differential_continuity_condition_8)
    (hE : differential_continuity_condition_23) (h_le_8207 : exists_differentiable_theta_data_lift) (h_loc_3734 : theta_lift_period_increment_constant)
    (h_loc_19655 : affine_of_constant_period_increments) (hInj : theta_equiv_implies_scaled_period_shift) (blo_104 : differential_approximation)
    (h_loc_7532 : differential_integral_condition) (hmul : differential_integrality_property_2) (bounded_field_representation_one : siegel_action_one_identity)
    (hgen : exists_siegel_point_with_sign_stabilizer) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → genus_level_condition g M := by
  obtain ⟨K, hK, hC⟩ := exists_common_matrix_level hB hE h_le_8207 h_loc_3734 h_loc_19655 hInj blo_104 g
  obtain ⟨τ₀, h_loc_6163, hme_109⟩ := hgen g
  refine ⟨2 * K * 3, by positivity, fun M hM height_ratio_le γ hγ => ?_⟩
  have h3 : (3 : ℤ) ∣ ((M * 2 : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_trans ⟨2 * K, by ring⟩ (dvd_mul_of_dvd_left height_ratio_le 2))
  obtain ⟨γ', hγ', hcong, heq⟩ := hC M hM (dvd_trans ⟨3, rfl⟩ height_ratio_le) τ₀ (siegel_action γ τ₀) h_loc_6163
    (h_loc_7532 g γ τ₀ hγ.1 h_loc_6163).2 (hγ.2 τ₀ h_loc_6163)
  let G : symplecticGroup (Fin g) ℤ := ⟨γ', hγ'⟩
  have h_loc_10037 : ((G⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) *
      γ' = 1 := congrArg Subtype.val (inv_mul_cancel G)
  have h_loc_16373 : γ' * ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1 := congrArg Subtype.val (mul_inv_cancel G)
  set δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
  have hδ : δ ∈ symplecticGroup (Fin g) ℤ := (G⁻¹).2
  have hfix : siegel_action (δ * γ) τ₀ = τ₀ := by
    rw [(hmul g δ γ τ₀ hδ hγ.1 h_loc_6163).1, heq, ← (hmul g δ γ' τ₀ hδ hγ' h_loc_6163).1, h_loc_10037, bounded_field_representation_one]
  have h_loc_11626 : γ = γ' * (δ * γ) := by rw [← mul_assoc, h_loc_16373, one_mul]
  rcases hme_109 (δ * γ) (Submonoid.mul_mem _ hδ hγ.1) hfix with h | h
  · left
    rw [h_loc_11626, h, mul_one]
    exact fun i j => dvd_trans h3 (hcong i j)
  · right
    rw [h_loc_11626, h, mul_neg, mul_one, neg_neg]
    exact fun i j => dvd_trans h3 (hcong i j)

end w_arith.AbelianHeights_1
