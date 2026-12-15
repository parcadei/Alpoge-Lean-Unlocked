module
public import P.EliminationOfContinuousPolynomials_M21670
public import P.CardUpperTriangularIndices_M51581

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex Filter Topology

variable {g : ℕ}

private theorem eventually_pos_def_of_hermitian {T : Type*} [TopologicalSpace T] {t₀ : T}
    {F : T → Matrix (Fin g) (Fin g) ℝ} (hF : ContinuousAt F t₀) (hsymm : ∀ t, (F t).IsHermitian)
    (h0 : (F t₀).PosDef) : ∀ᶠ t in 𝓝 t₀, (F t).PosDef := by
  obtain ⟨-, h_lt_1171⟩ := posDef_iff_dotProduct_mulVec.mp h0
  have hK : IsCompact (Metric.sphere (0 : Fin g → ℝ) 1) := isCompact_sphere 0 1
  have hcont : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × (Fin g → ℝ) => p.2 ⬝ᵥ p.1 *ᵥ p.2 :=
    continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  have hloc : ∀ᶠ Z in 𝓝 (F t₀), ∀ u ∈ Metric.sphere (0 : Fin g → ℝ) 1, 0 < u ⬝ᵥ Z *ᵥ u := by
    refine hK.eventually_forall_of_forall_eventually fun u hu => ?_
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    have hpos : 0 < u ⬝ᵥ F t₀ *ᵥ u := by simpa using h_lt_1171 hu0
    exact (hcont.tendsto (F t₀, u)).eventually (lt_mem_nhds hpos)
  filter_upwards [hF.eventually hloc] with t ht
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hsymm t, fun x hx => ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, hn.ne']
  have h1 := ht _ hu
  have heq : (‖x‖⁻¹ • x) ⬝ᵥ F t *ᵥ (‖x‖⁻¹ • x) = ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ F t *ᵥ x) := by
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [heq] at h1
  have h2 : 0 < x ⬝ᵥ F t *ᵥ x := pos_of_mul_pos_right h1 (by positivity)
  simpa using h2

private theorem is_hermitian_im_add_transpose (x : Matrix (Fin g) (Fin g) ℂ) :
    ((x + xᵀ).map Complex.im).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [add_comm]

private theorem mem_period_set_of_siegel {τ : Matrix (Fin g) (Fin g) ℂ} (h : Siegel_1 τ) :
    τ ∈ period_matrix_set g := by
  have hs : τᵀ = τ := h.1
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [hs, Matrix.map_add _ Complex.add_im]
  exact h.2.add h.2

private theorem is_open_period_matrix_set_1 : IsOpen {x : Fin g → Fin g → ℂ | Matrix.of x ∈ period_matrix_set g} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hc : Continuous fun y : Fin g → Fin g → ℂ =>
      ((Matrix.of y + (Matrix.of y)ᵀ).map Complex.im) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
    fun_prop
  exact eventually_pos_def_of_hermitian hc.continuousAt (fun y => is_hermitian_im_add_transpose _) hx

private theorem eventually_siegel_add_smul {τ X : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (hX : X.IsSymm) :
    ∀ᶠ t : ℂ in 𝓝 0, Siegel_1 (τ + t • X) := by
  have hc : Continuous fun t : ℂ => (τ + t • X).map Complex.im := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hsymm : ∀ t : ℂ, ((τ + t • X).map Complex.im).IsHermitian := fun t =>
    Matrix.IsHermitian.ext fun i j => by
      simp [hτ.1.apply i j, hX.apply i j]
  have h0 : ((τ + (0 : ℂ) • X).map Complex.im).PosDef := by simpa using hτ.2
  filter_upwards [eventually_pos_def_of_hermitian hc.continuousAt hsymm h0] with t ht
  exact ⟨hτ.1.add (hX.smul t), ht⟩


private theorem symplectic_block_transpose_eq {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) ∧
      (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) -
          (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) = 1 ∧
      (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) -
          (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) = 1 ∧
      (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := by
  have h := (SymplecticGroup.mem_iff').1 hγ
  rw [← fromBlocks_toBlocks γ, fromBlocks_transpose, J, fromBlocks_multiply,
    fromBlocks_multiply] at h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
    Matrix.neg_mul] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.1 h
  have shifted_commutator_sandwich_eq_zero := congrArg (Int.castRingHom ℂ).mapMatrix h1
  have mul_106 := congrArg (Int.castRingHom ℂ).mapMatrix h2
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := congrArg (Int.castRingHom ℂ).mapMatrix h3
  have scaled_product_le_scaled_sq := congrArg (Int.castRingHom ℂ).mapMatrix h4
  simp only [map_add, map_neg, map_mul, map_zero, map_one, RingHom.mapMatrix_apply,
    Int.coe_castRingHom] at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq
  refine ⟨add_neg_eq_zero.1 shifted_commutator_sandwich_eq_zero, ?_, ?_, add_neg_eq_zero.1 scaled_product_le_scaled_sq⟩
  · rw [← neg_inj, neg_sub, sub_eq_add_neg]
    exact mul_106
  · rw [sub_eq_add_neg]
    exact ad_mul_vec_eq_inclusion_mul_ad_mul_projection

private theorem siegel_transform_difference {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ τ' : Matrix (Fin g) (Fin g) ℂ} (hτ' : τ'.IsSymm)
    (hQ : IsUnit (period_matrix_action γ τ).det) (hQ' : IsUnit (period_matrix_action γ τ').det)
    (hs : (siegel_transform γ τ').IsSymm) :
    siegel_transform γ τ' - siegel_transform γ τ =
      ((period_matrix_action γ τ')⁻¹)ᵀ * (τ' - τ) * (period_matrix_action γ τ)⁻¹ := by
  obtain ⟨h1, h2, h3, h4⟩ := symplectic_block_transpose_eq hγ
  set A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ)
  set B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)
  set C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ)
  set D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)
  have h_loc_7783 : period_matrix_action γ τ = C * τ + D := rfl
  have h_loc_18629 : period_matrix_action γ τ' = C * τ' + D := rfl
  have h_loc_1758 : siegel_matrix_transform γ τ = A * τ + B := rfl
  have hlo_126 : siegel_matrix_transform γ τ' = A * τ' + B := rfl
  unfold siegel_transform at hs ⊢
  set Q := period_matrix_action γ τ
  set Q' := period_matrix_action γ τ'
  set N := siegel_matrix_transform γ τ
  set N' := siegel_matrix_transform γ τ'
  have hs' : N' * Q'⁻¹ = (Q'⁻¹)ᵀ * N'ᵀ := by
    have := hs
    unfold Matrix.IsSymm at this
    rw [transpose_mul] at this
    exact this.symm
  have h_loc_969 : Q'ᵀ * (Q'⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, nonsing_inv_mul _ hQ', transpose_one]
  have e1 : Q'ᵀ * ((Q'⁻¹)ᵀ * N'ᵀ) * Q = N'ᵀ * Q := by
    rw [← Matrix.mul_assoc Q'ᵀ, h_loc_969, Matrix.one_mul]
  have e2 : Q'ᵀ * (N * Q⁻¹) * Q = Q'ᵀ * N := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hQ, Matrix.mul_one]
  have key : Q'ᵀ * (N' * Q'⁻¹ - N * Q⁻¹) * Q = τ' - τ := by
    rw [hs', Matrix.mul_sub, Matrix.sub_mul, e1, e2, h_loc_7783, h_loc_18629, hlo_126, h_loc_1758, transpose_add,
      transpose_add, transpose_mul, transpose_mul, hτ'.eq]
    have expand : (τ' * Aᵀ + Bᵀ) * (C * τ + D) - (τ' * Cᵀ + Dᵀ) * (A * τ + B) =
        τ' * (Aᵀ * C - Cᵀ * A) * τ + τ' * (Aᵀ * D - Cᵀ * B) + (Bᵀ * C - Dᵀ * A) * τ +
          (Bᵀ * D - Dᵀ * B) := by
      noncomm_ring
    have add_le_mul_add_div : Bᵀ * C - Dᵀ * A = -1 := by rw [← h3]; abel
    rw [expand, h1, sub_self, h2, add_le_mul_add_div, h4, sub_self]
    simp [sub_eq_add_neg]
  have h_loc_8864 : IsUnit Q'ᵀ.det := by rwa [det_transpose]
  have back : N' * Q'⁻¹ - N * Q⁻¹ =
      (Q'ᵀ)⁻¹ * (Q'ᵀ * (N' * Q'⁻¹ - N * Q⁻¹) * Q) * Q⁻¹ := by
    rw [Matrix.mul_assoc Q'ᵀ _ Q, nonsing_inv_mul_cancel_left _ _ h_loc_8864,
      mul_nonsing_inv_cancel_right _ _ hQ]
  rw [back, key, transpose_nonsing_inv]

private theorem siegel_transform_variation {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm)
    (hτ : τ.IsSymm) (hQ : IsUnit (period_matrix_action γ τ).det)
    (exi_115 : ∀ᶠ t : ℂ in 𝓝 0, IsUnit (period_matrix_action γ (τ + t • X)).det ∧
      (siegel_transform γ (τ + t • X)).IsSymm) :
    HasDerivAt (fun t : ℂ => Matrix.of.symm (siegel_transform γ (τ + t • X)))
      (Matrix.of.symm (((period_matrix_action γ τ)⁻¹)ᵀ * X * (period_matrix_action γ τ)⁻¹))
      0 := by
  set Q := period_matrix_action γ τ
  have h_le_7000 : ∀ᶠ t : ℂ in 𝓝[≠] 0,
      slope (fun t : ℂ => Matrix.of.symm (siegel_transform γ (τ + t • X))) 0 t =
        Matrix.of.symm (((period_matrix_action γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds exi_115, self_mem_nhdsWithin]
      with t ht exc_101
    have hsub := siegel_transform_difference hγ (τ := τ) (τ' := τ + t • X) (hτ.add (hX.smul t)) hQ
      ht.1 ht.2
    rw [slope_def_module, sub_zero, zero_smul, add_zero]
    change t⁻¹ • (siegel_transform γ (τ + t • X) - siegel_transform γ τ) =
      ((period_matrix_action γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹
    rw [hsub, add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul,
      inv_smul_smul₀ (Set.mem_compl_singleton_iff.1 exc_101)]
  rw [hasDerivAt_iff_tendsto_slope]
  refine Tendsto.congr'
    (f₁ := fun t : ℂ => Matrix.of.symm (((period_matrix_action γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹))
    (h_le_7000.mono fun t ht => ht.symm) ?_
  have hden : Continuous fun t : ℂ => period_matrix_action γ (τ + t • X) := by
    unfold period_matrix_action
    exact (continuous_const.matrix_mul (continuous_const.add
      (continuous_id.smul continuous_const))).add continuous_const
  have hinv : ContinuousAt Inv.inv (period_matrix_action γ (τ + (0 : ℂ) • X)) := by
    rw [zero_smul, add_zero]
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hQ.ne_zero
  have hc : ContinuousAt
      (fun t : ℂ => ((period_matrix_action γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹) 0 :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_const).continuousAt.comp
      (ContinuousAt.comp (g := Inv.inv)
        (f := fun t : ℂ => period_matrix_action γ (τ + t • X)) hinv hden.continuousAt)
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  simp only [zero_smul, add_zero] at this
  exact this


private def indexed_matrix_phase (M : ℕ) (c : Der_100 g M) (x : Fin g → Fin g → ℂ) : ℂ :=
  theta_value_at_level M (Matrix.of x) c

private theorem differentiable_at_matrix_phase (h_loc_1609 : continuous_differential_condition_2)
    (h_loc_4808 : lattice_differential_continuity_condition) {M : ℕ} (c : Der_100 g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) : DifferentiableAt ℂ (indexed_matrix_phase M c) (Matrix.of.symm τ) := by
  have h_loc_24996 : indexed_matrix_phase M c = fun x => period_polynomial_value M 1 (Matrix.of x) c :=
    funext fun x => (h_loc_4808 g M _ c).1
  rw [h_loc_24996]
  exact ((h_loc_1609 g M 1 c).2.2.1).differentiableAt
    (is_open_period_matrix_set_1.mem_nhds (show Matrix.of (Matrix.of.symm τ) ∈ period_matrix_set g from
      mem_period_set_of_siegel hτ))

private theorem has_deriv_at_affine_line {F : (Fin g → Fin g → ℂ) → ℂ} {x : Fin g → Fin g → ℂ}
    (hF : DifferentiableAt ℂ F x) (D : Fin g → Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => F (x + t • D)) (fderiv ℂ F x D) 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • D) D 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const D).const_add x
  have hF' : HasFDerivAt F (fderiv ℂ F x) (x + (0 : ℂ) • D) := by simpa using hF.hasFDerivAt
  exact hF'.comp_hasDerivAt (0 : ℂ) hl

private theorem triangular_matrix_differential_identity (h_loc_1609 : continuous_differential_condition_2) (h_loc_4808 : lattice_differential_continuity_condition)
    {M : ℕ} (c : Der_100 g M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (p : upper_triangular_indices g) :
    period_upper_entry M τ c p = fderiv ℂ (indexed_matrix_phase M c) (Matrix.of.symm τ)
        (Matrix.of.symm (upper_triangular_basis_matrix p)) / (2 * Real.pi * I) := by
  unfold period_upper_entry
  congr 1
  exact (has_deriv_at_affine_line (differentiable_at_matrix_phase h_loc_1609 h_loc_4808 c hτ) _).deriv


private theorem theta_transformation_of_permutation (h_loc_1609 : continuous_differential_condition_2) (h_loc_4808 : lattice_differential_continuity_condition)
    (h_arg_4449 : siegel_transform_action_laws) {M : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {σ : Der_100 g M ≃ Der_100 g M} {ζ : Der_100 g M → ℂ}
    (orbit_height : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∃ h : ℂ,
      h ^ 2 = (period_matrix_action γ τ).det ∧
        ∀ c, theta_value_at_level M (siegel_transform γ τ) c = h * ζ c * theta_value_at_level M τ (σ c))
    {τ X : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (hX : X.IsSymm)
    (c c₀ : Der_100 g M) :
    fderiv ℂ (indexed_matrix_phase M c) (Matrix.of.symm (siegel_transform γ τ))
          (Matrix.of.symm (((period_matrix_action γ τ)⁻¹)ᵀ * X * (period_matrix_action γ τ)⁻¹)) *
        (ζ c₀ * theta_value_at_level M τ (σ c₀)) +
      theta_value_at_level M (siegel_transform γ τ) c *
        (ζ c₀ * fderiv ℂ (indexed_matrix_phase M (σ c₀)) (Matrix.of.symm τ) (Matrix.of.symm X)) =
    fderiv ℂ (indexed_matrix_phase M c₀) (Matrix.of.symm (siegel_transform γ τ))
          (Matrix.of.symm (((period_matrix_action γ τ)⁻¹)ᵀ * X * (period_matrix_action γ τ)⁻¹)) *
        (ζ c * theta_value_at_level M τ (σ c)) +
      theta_value_at_level M (siegel_transform γ τ) c₀ *
        (ζ c * fderiv ℂ (indexed_matrix_phase M (σ c)) (Matrix.of.symm τ) (Matrix.of.symm X)) := by
  have exi_115 := eventually_siegel_add_smul hτ hX
  have hme_108 := siegel_transform_variation hγ hX hτ.1 (h_arg_4449 g γ hγ τ hτ).1
    (exi_115.mono fun t ht => ⟨(h_arg_4449 g γ hγ _ ht).1, (h_arg_4449 g γ hγ _ ht).2.1.1⟩)
  have hA : ∀ c, HasDerivAt
      (fun t : ℂ => indexed_matrix_phase M c (Matrix.of.symm (siegel_transform γ (τ + t • X))))
      (fderiv ℂ (indexed_matrix_phase M c) (Matrix.of.symm (siegel_transform γ τ))
        (Matrix.of.symm (((period_matrix_action γ τ)⁻¹)ᵀ * X * (period_matrix_action γ τ)⁻¹)))
      0 := by
    intro c
    have hd := differentiable_at_matrix_phase h_loc_1609 h_loc_4808 c (h_arg_4449 g γ hγ τ hτ).2.1
    have hd' : HasFDerivAt (indexed_matrix_phase M c)
        (fderiv ℂ (indexed_matrix_phase M c) (Matrix.of.symm (siegel_transform γ τ)))
        (Matrix.of.symm (siegel_transform γ (τ + (0 : ℂ) • X))) := by
      simpa using hd.hasFDerivAt
    exact hd'.comp_hasDerivAt (0 : ℂ) hme_108
  have hB : ∀ c, HasDerivAt
      (fun t : ℂ => indexed_matrix_phase M c (Matrix.of.symm τ + t • Matrix.of.symm X))
      (fderiv ℂ (indexed_matrix_phase M c) (Matrix.of.symm τ) (Matrix.of.symm X)) 0 :=
    fun c => has_deriv_at_affine_line (differentiable_at_matrix_phase h_loc_1609 h_loc_4808 c hτ) _
  have h1 := (hA c).mul ((hB (σ c₀)).const_mul (ζ c₀))
  have h2 := (hA c₀).mul ((hB (σ c)).const_mul (ζ c))
  have heq : (fun t : ℂ => indexed_matrix_phase M c (Matrix.of.symm (siegel_transform γ (τ + t • X))) *
        (ζ c₀ * indexed_matrix_phase M (σ c₀) (Matrix.of.symm τ + t • Matrix.of.symm X))) =ᶠ[𝓝 0]
      fun t : ℂ => indexed_matrix_phase M c₀ (Matrix.of.symm (siegel_transform γ (τ + t • X))) *
        (ζ c * indexed_matrix_phase M (σ c) (Matrix.of.symm τ + t • Matrix.of.symm X)) := by
    filter_upwards [exi_115] with t ht
    obtain ⟨h', -, h_loc_10794⟩ := orbit_height _ ht
    change theta_value_at_level M (siegel_transform γ (τ + t • X)) c *
        (ζ c₀ * theta_value_at_level M (τ + t • X) (σ c₀)) =
      theta_value_at_level M (siegel_transform γ (τ + t • X)) c₀ *
        (ζ c * theta_value_at_level M (τ + t • X) (σ c))
    rw [h_loc_10794, h_loc_10794]
    ring
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  simpa [indexed_matrix_phase] using this

private theorem theta_norm_of_unit_phase (h_loc_1609 : continuous_differential_condition_2) (h_loc_4808 : lattice_differential_continuity_condition)
    (h_arg_4449 : siegel_transform_action_laws) {M : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {σ : Der_100 g M ≃ Der_100 g M} {ζ : Der_100 g M → ℂ}
    (prime_measure_eq_1 : ∀ c, ζ c ≠ 0)
    (orbit_height : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∃ h : ℂ,
      h ^ 2 = (period_matrix_action γ τ).det ∧
        ∀ c, theta_value_at_level M (siegel_transform γ τ) c = h * ζ c * theta_value_at_level M τ (σ c))
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) {c₁ : Der_100 g M}
    (hc₁ : theta_value_at_level M τ c₁ ≠ 0) {h : ℂ} (h_loc_110 : h ^ 2 = (period_matrix_action γ τ).det)
    (hθ : ∀ c, theta_value_at_level M (siegel_transform γ τ) c = h * ζ c * theta_value_at_level M τ (σ c))
    (f : Frame g M) :
    derivation_divergence M (siegel_transform γ τ) f =
      h ^ matrix_size_bound_3 g * (∏ s, ζ (f s)) * derivation_divergence M τ (fun s => σ (f s)) := by
  have hQ : IsUnit (period_matrix_action γ τ).det := (h_arg_4449 g γ hγ τ hτ).1
  have h_loc_7053 : Siegel_1 (siegel_transform γ τ) := (h_arg_4449 g γ hγ τ hτ).2.1
  have h_loc_17607 : σ (σ.symm c₁) = c₁ := σ.apply_symm_apply c₁
  have hu0 : ζ (σ.symm c₁) * theta_value_at_level M τ (σ (σ.symm c₁)) ≠ 0 :=
    mul_ne_zero (prime_measure_eq_1 _) (by rwa [h_loc_17607])
  obtain ⟨Q, h_loc_22225⟩ : ∃ Q, Q = period_matrix_action γ τ := ⟨_, rfl⟩
  rw [← h_loc_22225] at hQ h_loc_110
  let a : upper_triangular_indices g → ℂ := fun p =>
    (fderiv ℂ (indexed_matrix_phase M (σ.symm c₁)) (Matrix.of.symm (siegel_transform γ τ))
        (Matrix.of.symm (upper_triangular_basis_matrix p)) -
      h * ζ (σ.symm c₁) * fderiv ℂ (indexed_matrix_phase M (σ (σ.symm c₁))) (Matrix.of.symm τ)
        (Matrix.of.symm (Qᵀ * upper_triangular_basis_matrix p * Q))) /
      (ζ (σ.symm c₁) * theta_value_at_level M τ (σ (σ.symm c₁)))
  have hcol : ∀ c p, fderiv ℂ (indexed_matrix_phase M c) (Matrix.of.symm (siegel_transform γ τ))
      (Matrix.of.symm (upper_triangular_basis_matrix p)) =
      ζ c * (h * ∑ q, symmetric_square_matrix Q q p *
          fderiv ℂ (indexed_matrix_phase M (σ c)) (Matrix.of.symm τ) (Matrix.of.symm (upper_triangular_basis_matrix q)) +
        theta_value_at_level M τ (σ c) * a p) := by
    intro c p
    have hXs : (Qᵀ * upper_triangular_basis_matrix p * Q).IsSymm := by
      simp [Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc, (upper_triangular_basis_matrix_symmetric p).eq]
    have hK : (Q⁻¹)ᵀ * (Qᵀ * upper_triangular_basis_matrix p * Q) * Q⁻¹ = upper_triangular_basis_matrix p := by
      have e1 : (Q⁻¹)ᵀ * Qᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hQ, Matrix.transpose_one]
      have e2 : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv _ hQ
      calc (Q⁻¹)ᵀ * (Qᵀ * upper_triangular_basis_matrix p * Q) * Q⁻¹
          = ((Q⁻¹)ᵀ * Qᵀ) * upper_triangular_basis_matrix p * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
        _ = upper_triangular_basis_matrix p := by rw [e1, e2, Matrix.one_mul, Matrix.mul_one]
    have hrel := theta_transformation_of_permutation h_loc_1609 h_loc_4808 h_arg_4449 hγ orbit_height hτ hXs c (σ.symm c₁)
    rw [← h_loc_22225, hK, hθ, hθ] at hrel
    have hsum : Matrix.of.symm (Qᵀ * upper_triangular_basis_matrix p * Q) =
        ∑ q, symmetric_square_matrix Q q p • Matrix.of.symm (upper_triangular_basis_matrix q) := by
      conv_lhs => rw [← sum_upper_triangular_basis_eq hXs]
      rfl
    have hψ : ∀ c', fderiv ℂ (indexed_matrix_phase M c') (Matrix.of.symm τ)
        (Matrix.of.symm (Qᵀ * upper_triangular_basis_matrix p * Q)) = ∑ q, symmetric_square_matrix Q q p *
          fderiv ℂ (indexed_matrix_phase M c') (Matrix.of.symm τ) (Matrix.of.symm (upper_triangular_basis_matrix q)) := by
      intro c'
      rw [hsum, map_sum]
      simp
    rw [← hψ]
    simp only [a]
    have hz : ζ (σ.symm c₁) ≠ 0 := prime_measure_eq_1 _
    have ht : theta_value_at_level M τ (σ (σ.symm c₁)) ≠ 0 := by rwa [h_loc_17607]
    field_simp
    linear_combination hrel
  let W : Matrix (Option (upper_triangular_indices g)) (Option (upper_triangular_indices g)) ℂ :=
    Matrix.of fun s t => t.elim (theta_value_at_level M τ (σ (f s)))
      fun q => period_upper_entry M τ (σ (f s)) q
  let T : Matrix (Option (upper_triangular_indices g)) (Option (upper_triangular_indices g)) ℂ :=
    Matrix.of fun r t => t.elim (r.elim h fun _ => 0)
      fun p => r.elim (a p / (2 * Real.pi * I)) fun q => h * symmetric_square_matrix Q q p
  have blo_104 : (Matrix.of fun s t : Option (upper_triangular_indices g) =>
      t.elim (theta_value_at_level M (siegel_transform γ τ) (f s))
        fun p => period_upper_entry M (siegel_transform γ τ) (f s) p) =
      Matrix.diagonal (fun s => ζ (f s)) * W * T := by
    rw [Matrix.mul_assoc]
    ext s t
    rw [Matrix.diagonal_mul]
    cases t with
    | none =>
      simp [Matrix.mul_apply, Fintype.sum_option, T, W, hθ]
      ring
    | some p =>
      simp only [Matrix.mul_apply, Fintype.sum_option, T, W, Matrix.of_apply,
        Option.elim_none, Option.elim_some, triangular_matrix_differential_identity h_loc_1609 h_loc_4808 _ h_loc_7053,
        triangular_matrix_differential_identity h_loc_1609 h_loc_4808 _ hτ, hcol]
      have hs : ∑ i, fderiv ℂ (indexed_matrix_phase M (σ (f s))) (Matrix.of.symm τ)
            (Matrix.of.symm (upper_triangular_basis_matrix i)) / (2 * Real.pi * I) * (h * symmetric_square_matrix Q i p) =
          h * (∑ q, symmetric_square_matrix Q q p * fderiv ℂ (indexed_matrix_phase M (σ (f s))) (Matrix.of.symm τ)
            (Matrix.of.symm (upper_triangular_basis_matrix q))) / (2 * Real.pi * I) := by
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hs]
      ring
  have hT : T.det = h ^ (Fintype.card (upper_triangular_indices g) + 1) * Q.det ^ (g + 1) := by
    rw [← Matrix.det_reindex_self (Equiv.optionEquivSumPUnit.{0, 0} (upper_triangular_indices g)) T]
    have h_loc_11788 : Matrix.reindex (Equiv.optionEquivSumPUnit.{0, 0} (upper_triangular_indices g))
        (Equiv.optionEquivSumPUnit.{0, 0} (upper_triangular_indices g)) T =
        Matrix.fromBlocks (h • symmetric_square_matrix Q) 0 (Matrix.of fun _ p => a p / (2 * Real.pi * I))
          (Matrix.of fun _ _ => h) := by
      ext (i | i) (j | j) <;> simp [T]
    rw [h_loc_11788, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, det_symmetric_square]
    simp only [Matrix.det_unique, Matrix.of_apply]
    ring
  change (Matrix.of fun s t : Option (upper_triangular_indices g) =>
      t.elim (theta_value_at_level M (siegel_transform γ τ) (f s))
        fun p => period_upper_entry M (siegel_transform γ τ) (f s) p).det = _ * _ * W.det
  rw [blo_104, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hT, ← h_loc_110, card_upper_triangular_indices_3,
    matrix_size_bound_3]
  ring

theorem differentiable_polynomial_continuity : continuous_polynomial_condition_21 := by
  intro h_arg_11816 h_loc_1609 h_loc_4808 h_arg_4449 h_loc_11407 g M h2 hM γ hγ
  obtain ⟨σ, ζ, hζ, hT, orbit_height⟩ := h_arg_11816 g M h2 hM γ hγ
  have prime_measure_eq_1 : ∀ c, ζ c ≠ 0 := fun c h0 => by
    have h := hζ c
    rw [h0, zero_pow (by positivity)] at h
    exact zero_ne_one h
  refine ⟨σ, ζ, hζ, hT, fun τ hτ => ?_⟩
  obtain ⟨h, h_loc_110, hθ⟩ := orbit_height τ hτ
  obtain ⟨c₁, hc₁⟩ := h_loc_11407 g M h2 hM τ hτ
  exact ⟨h, h_loc_110, hθ, theta_norm_of_unit_phase h_loc_1609 h_loc_4808 h_arg_4449 hγ prime_measure_eq_1 orbit_height hτ hc₁ h_loc_110 hθ⟩

end w_arith.AbelianHeights_1
