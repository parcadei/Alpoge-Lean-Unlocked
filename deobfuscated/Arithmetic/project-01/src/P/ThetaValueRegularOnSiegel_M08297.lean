module

public import P.ComplexMatrixDimension_M50626
import P.MatrixGroupConditionHolds_M48801
import P.PolynomialElimination_M37705
import P.ContinuousMatrixSpec_M50149

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex RealPolynomialCoordinates

variable {g : ℕ}

private lemma deformation_upper_entries {τ τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (h_loc_6163 : τ₀.IsSymm) : upper_triangular_deformation τ₀ (upper_triangular_entries (τ - τ₀)) = τ := by
  change τ₀ + symmetric_matrix_of_upper (upper_triangular_entries (τ - τ₀)) = τ
  rw [symmetric_matrix_of_upper_entries (hτ.sub h_loc_6163)]
  abel

private lemma continuous_upper_triangular_entries : Continuous (upper_triangular_entries (g := g)) := by
  refine continuous_pi fun p => ?_
  unfold upper_triangular_entries
  split_ifs <;> fun_prop

private theorem theta_value_regular_on_siegel (M : ℕ) (c : Der_100 g M) :
    ContinuousOn (fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => the_102 M x.1 x.2 c)
      {x | Siegel_1 x.1} := by
  intro x₀ hx₀
  have h_loc_5980 : Siegel_1 x₀.1 := hx₀
  obtain ⟨ε, hε, -, hsmooth⟩ := polynomial_elimination g M x₀.1 h_loc_5980
  let φ : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → (upper_triangular_indices g → ℂ) × (Fin g → ℂ) :=
    fun x => (upper_triangular_entries (x.1 - x₀.1), x.2)
  have hφ : Continuous φ :=
    (continuous_upper_triangular_entries.comp (continuous_fst.sub continuous_const)).prodMk continuous_snd
  have h0 : upper_triangular_entries (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
    funext p
    simp [upper_triangular_entries]
  have hmem : φ x₀ ∈ Metric.ball (0 : upper_triangular_indices g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) := by
    refine ⟨?_, Set.mem_univ _⟩
    simpa [φ, h0] using hε
  have hG := ((hsmooth c).continuousOn.continuousAt
    ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds hmem)).comp hφ.continuousAt
  refine hG.continuousWithinAt.congr (fun x hx => ?_) ?_
  · have hx' : Siegel_1 x.1 := hx
    simp only [Function.comp_apply, φ, deformation_upper_entries hx'.1 h_loc_5980.1]
  · simp only [Function.comp_apply, φ, deformation_upper_entries h_loc_5980.1 h_loc_5980.1]

private lemma continuous_at_period_action_inv {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_loc_6163 : Siegel_1 τ₀) :
    ContinuousAt (fun τ => (period_matrix_action γ τ)⁻¹) τ₀ := by
  have hu := (matrix_group_condition_holds g γ hγ τ₀ h_loc_6163).1
  have hd : Continuous (period_matrix_action γ) := by
    unfold period_matrix_action
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  refine (continuousAt_matrix_inv _ ?_).comp hd.continuousAt
  simpa using NormedRing.inverse_continuousAt hu.unit

private lemma continuous_at_period_inverse_transpose
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_loc_6163 : Siegel_1 τ₀) :
    ContinuousAt (fun τ => (period_matrix_action γ τ)⁻¹ᵀ) τ₀ :=
  continuous_id.matrix_transpose.continuousAt.comp (continuous_at_period_action_inv hγ h_loc_6163)

private lemma continuous_at_siegel_action {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_loc_6163 : Siegel_1 τ₀) :
    ContinuousAt (siegel_action γ) τ₀ := by
  have hn : Continuous (siegel_matrix_transform γ) := by
    unfold siegel_matrix_transform
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hm : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × Matrix (Fin g) (Fin g) ℂ => p.1 * p.2 :=
    continuous_fst.matrix_mul continuous_snd
  exact hm.continuousAt.comp (hn.continuousAt.prodMk (continuous_at_period_action_inv hγ h_loc_6163))

private theorem theta_transformation_symplectic {M : ℕ} (hM : 0 < M)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {ε : Der_100 g M → ℂ} (hε : ∀ c, ε c ≠ 0) {S : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hS : ∀ τ, Siegel_1 τ → ∀ z c,
      the_102 M (siegel_action γ τ) ((period_matrix_action γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (period_matrix_action γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * the_102 M τ z c) :
    ContinuousOn S {τ | Siegel_1 τ} := by
  intro τ₀ h_loc_6163
  have h_loc_24040 : Siegel_1 τ₀ := h_loc_6163
  let c₀ : Der_100 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨z₀, hz₀⟩ := continuous_matrix_spec g M τ₀ h_loc_24040 c₀
  have hθ := theta_value_regular_on_siegel M c₀
  have hP := continuous_at_period_inverse_transpose hγ h_loc_24040
  have hden : ContinuousWithinAt (fun τ => the_102 M τ z₀ c₀) {τ | Siegel_1 τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => the_102 M x.1 x.2 c₀)
      (f := fun τ => (τ, z₀)) (hθ (τ₀, z₀) h_loc_24040)
      (continuous_id.prodMk continuous_const).continuousWithinAt (fun τ hτ => hτ)
  have h_cont_63 : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => X *ᵥ z₀ :=
    continuous_id.matrix_mulVec continuous_const
  have is_unit_of_matrix_base_change : ContinuousAt (fun τ => (siegel_action γ τ, (period_matrix_action γ τ)⁻¹ᵀ *ᵥ z₀))
      τ₀ :=
    (continuous_at_siegel_action hγ h_loc_24040).prodMk (h_cont_63.continuousAt.comp hP)
  have hnum : ContinuousWithinAt
      (fun τ => the_102 M (siegel_action γ τ) ((period_matrix_action γ τ)⁻¹ᵀ *ᵥ z₀) c₀)
      {τ | Siegel_1 τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => the_102 M x.1 x.2 c₀)
      (f := fun τ => (siegel_action γ τ, (period_matrix_action γ τ)⁻¹ᵀ *ᵥ z₀))
      (hθ _ (matrix_group_condition_holds g γ hγ τ₀ h_loc_24040).2.1) is_unit_of_matrix_base_change.continuousWithinAt
      (fun τ (hτ : Siegel_1 τ) => (matrix_group_condition_holds g γ hγ τ hτ).2.1)
  have hq : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => exp (Real.pi * I *
      (z₀ ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * X) *ᵥ z₀)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_const.dotProduct
      ((continuous_const.matrix_mul continuous_id).matrix_mulVec continuous_const)))
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := (hq.continuousAt.comp hP).continuousWithinAt (s := {τ | Siegel_1 τ})
  have eva_108 : ∀ᶠ τ in nhdsWithin τ₀ {τ | Siegel_1 τ}, the_102 M τ z₀ c₀ ≠ 0 :=
    hden.tendsto.eventually_ne hz₀
  have hR := hnum.div ((parabolic_lie_automorphism_exp_of_nilpotent_ad.mul continuousWithinAt_const).mul hden)
    (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)
  refine hR.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [eva_108, self_mem_nhdsWithin] with τ hτ h_mem_1138
    simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ h_mem_1138 z₀ c₀, eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hτ)]
    ring
  · simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ₀ h_loc_24040 z₀ c₀,
      eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)]
    ring


theorem uniform_coordinate_condition_at_double_level :
    double_level_coordinates_of_matrix_condition := by
  intro hT g N hN M hM hKM hNM γ hγ hcong
  obtain ⟨ε, hε0, hε, hτ⟩ := hT g N hN M hM hKM hNM γ hγ hcong
  classical
  let S : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ => if h : Siegel_1 τ then (hτ τ h).choose else 0
  have hS : ∀ τ, Siegel_1 τ → S τ ≠ 0 ∧ ∀ z c,
      the_102 M (siegel_action γ τ) ((period_matrix_action γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (period_matrix_action γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * the_102 M τ z c := by
    intro τ h
    simp only [S, h, ↓reduceDIte]
    exact (hτ τ h).choose_spec
  have hSc := theta_transformation_symplectic hM hγ hε0 (fun τ h => (hS τ h).2)
  have hq : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      exp (Real.pi * I * (p.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * p.1) *ᵥ p.2)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_snd.dotProduct
      ((continuous_const.matrix_mul continuous_fst).matrix_mulVec continuous_snd)))
  refine ⟨ε, fun τ => (period_matrix_action γ τ)⁻¹ᵀ,
    fun x => S x.1 * exp (Real.pi * I * (x.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
      (period_matrix_action γ x.1)⁻¹ᵀ) *ᵥ x.2)),
    hε, fun τ h => (continuous_at_period_inverse_transpose hγ h).continuousWithinAt,
    fun x hx => ?_, fun τ hτ' z => ⟨mul_ne_zero (hS τ hτ').1 (Complex.exp_ne_zero _), fun c => ?_⟩⟩
  · have hE := hq.continuousAt.comp
      (((continuous_at_period_inverse_transpose hγ hx).comp continuousAt_fst).prodMk
        continuousAt_snd)
    exact ((hSc x.1 hx).comp continuousWithinAt_fst (fun y hy => hy)).mul hE.continuousWithinAt
  · exact (hS τ hτ').2 z c

end w_arith.AbelianHeights_1
