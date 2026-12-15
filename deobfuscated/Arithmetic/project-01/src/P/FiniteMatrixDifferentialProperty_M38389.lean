module
public import P.ComplexLatticeVector_M94780

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Filter Topology

variable {g : ℕ}

private lemma mem_period_set_iff_positive {τ : Matrix (Fin g) (Fin g) ℂ} :
    τ ∈ period_matrix_set g ↔
      ∀ x : Fin g → ℝ, x ≠ 0 → 0 < x ⬝ᵥ ((τ + τᵀ).map Complex.im *ᵥ x) := by
  have hH : ((τ + τᵀ).map Complex.im).IsHermitian :=
    IsHermitian.ext fun i j => by simp [add_comm]
  rw [period_matrix_set, Set.mem_ofPred_eq, posDef_iff_dotProduct_mulVec]
  simp only [hH, true_and, star_trivial]

private lemma continuous_imaginary_quadratic_form :
    Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℝ) =>
      p.2 ⬝ᵥ ((p.1 + p.1ᵀ).map Complex.im *ᵥ p.2) :=
  continuous_snd.dotProduct
    (((continuous_fst.add continuous_fst.matrix_transpose).matrix_map
      Complex.continuous_im).matrix_mulVec continuous_snd)

private lemma is_open_period_matrix_set : IsOpen (period_matrix_set g) := by
  rw [isOpen_iff_mem_nhds]
  intro τ₁ hτ₁
  have hK : IsCompact (Metric.sphere (0 : Fin g → ℝ) 1) := isCompact_sphere 0 1
  have exi_115 : ∀ᶠ τ in 𝓝 τ₁, ∀ x ∈ Metric.sphere (0 : Fin g → ℝ) 1,
      0 < x ⬝ᵥ ((τ + τᵀ).map Complex.im *ᵥ x) := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    exact continuous_imaginary_quadratic_form.continuousAt.eventually
      (lt_mem_nhds (mem_period_set_iff_positive.mp hτ₁ x hx0))
  filter_upwards [exi_115] with τ hτ
  rw [mem_period_set_iff_positive]
  intro x hx
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, hn.ne']
  have h := hτ _ hy
  simp only [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, ← mul_assoc] at h
  exact pos_of_mul_pos_right h (by positivity)

private lemma convex_period_matrix_set : Convex ℝ (period_matrix_set g) := by
  intro τ₁ h₁ τ₂ h₂ a b ha hb hab
  rw [mem_period_set_iff_positive] at h₁ h₂ ⊢
  intro x hx
  have hS : ((a • τ₁ + b • τ₂) + (a • τ₁ + b • τ₂)ᵀ).map Complex.im =
      a • (τ₁ + τ₁ᵀ).map Complex.im + b • (τ₂ + τ₂ᵀ).map Complex.im := by
    ext i j
    simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, transpose_apply, transpose_add,
      transpose_smul, Complex.add_im, Complex.smul_im, smul_eq_mul]
    ring
  rw [hS, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have q₁ := h₁ x hx
  have q₂ := h₂ x hx
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by simpa using hab
    simpa using q₂
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' q₁) (mul_nonneg hb q₂.le)

private lemma siegel_mem_period_matrix_set {τ : Matrix (Fin g) (Fin g) ℂ} (h : Siegel_1 τ) :
    τ ∈ period_matrix_set g := by
  obtain ⟨hs, hp⟩ := h
  have he : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hs.eq]
    ext i j
    simp
  rw [period_matrix_set, Set.mem_ofPred_eq, he]
  exact hp.add hp

private lemma siegel_of_symmetric_mem_period_set {τ : Matrix (Fin g) (Fin g) ℂ} (hs : τ.IsSymm)
    (h : τ ∈ period_matrix_set g) : Siegel_1 τ := by
  have h' : ((τ + τᵀ).map Complex.im).PosDef := h
  have he : τ.map Complex.im = (1 / 2 : ℝ) • (τ + τᵀ).map Complex.im := by
    rw [hs.eq]
    ext i j
    simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, Complex.add_im, smul_eq_mul]
    ring
  unfold Siegel_1
  exact ⟨hs, he ▸ h'.smul (by norm_num)⟩

theorem finite_matrix_differential_property : siegel_vanishing_of_eventually_zero := by
  intro g F hF τ₀ h₀ exi_115 τ hτ
  set L : ℂ → Matrix (Fin g) (Fin g) ℂ := fun t => τ₀ + t • (τ - τ₀) with hL
  set W : Set ℂ := {t | L t ∈ period_matrix_set g} with hW
  have hLc : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have h_loc_22970 : IsOpen W := is_open_period_matrix_set.preimage hLc
  have h_cont_42 : Convex ℝ W := by
    intro s hs t ht a b ha hb hab
    have h_loc_9177 : L (a • s + b • t) = a • L s + b • L t := by
      obtain rfl : b = 1 - a := by linarith
      ext i j
      simp only [hL, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul,
        smul_eq_mul]
      push_cast
      ring
    show L (a • s + b • t) ∈ period_matrix_set g
    rw [h_loc_9177]
    exact convex_period_matrix_set hs ht ha hb hab
  have hs₀ : τ₀.IsSymm := by obtain ⟨h, -⟩ := h₀; exact h
  have hs : τ.IsSymm := by obtain ⟨h, -⟩ := hτ; exact h
  have hsymm : ∀ t, (L t).IsSymm := fun t => by
    show (L t)ᵀ = L t
    simp only [hL, transpose_add, transpose_smul, transpose_sub, hs₀.eq, hs.eq]
  have h0 : (0 : ℂ) ∈ W := by
    show L 0 ∈ period_matrix_set g
    simpa [hL] using siegel_mem_period_matrix_set h₀
  have h1 : (1 : ℂ) ∈ W := by
    show L 1 ∈ period_matrix_set g
    simpa [hL] using siegel_mem_period_matrix_set hτ
  have hd : DifferentiableOn ℂ (F ∘ L) W := by
    intro t ht
    have h_loc_17868 : F ∘ L = (fun s : ℂ => F (L t + s • (τ - τ₀))) ∘ fun u => u - t := by
      funext u
      simp only [Function.comp_apply, hL, sub_smul]
      congr 1
      abel
    have hF' := hF (L t) ht (τ - τ₀)
    rw [h_loc_17868]
    refine DifferentiableAt.differentiableWithinAt ?_
    exact DifferentiableAt.comp (𝕜 := ℂ) t (by simpa using hF')
      (differentiableAt_id.sub_const t)
  have hT : Tendsto L (𝓝 0) (𝓝[{σ | Siegel_1 σ}] τ₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [hL] using hLc.tendsto 0
    · filter_upwards [h_loc_22970.mem_nhds h0] with t ht
      exact siegel_of_symmetric_mem_period_set (hsymm t) ht
  have hz : (F ∘ L) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hT.eventually exi_115] with t ht
    simpa using ht
  have := (hd.analyticOnNhd h_loc_22970).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    h_cont_42.isPreconnected h0 hz h1
  simpa [hL] using this

end w_arith.AbelianHeights_1
