module

public import P.ContinuousMatrixCondition_M37677
public import P.PolynomialElimination_M37705
public import P.SymmetricMatrixOfUpperEntries_M99317

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

variable {g : ℕ}

private theorem continuous_on_theta_value (M : ℕ) (c : Der_100 g M) :
    ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => the_102 M p.1 p.2 c)
      {p | Siegel_1 p.1} := by
  rintro ⟨τ₀, z₀⟩ h_loc_6163
  obtain ⟨ε, hε, -, hC⟩ := polynomial_elimination g M τ₀ h_loc_6163
  have hF := ((hC c).continuousOn).continuousAt (x := ((0 : upper_triangular_indices g → ℂ), z₀))
    (prod_mem_nhds (Metric.ball_mem_nhds 0 hε) Filter.univ_mem)
  have hφ : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      (upper_triangular_entries (p.1 - τ₀), p.2) := by
    refine Continuous.prodMk (continuous_pi fun q => ?_) continuous_snd
    simp only [upper_triangular_entries, Matrix.sub_apply]
    split_ifs <;> fun_prop
  have h0 : (upper_triangular_entries (τ₀ - τ₀), z₀) = ((0 : upper_triangular_indices g → ℂ), z₀) := by
    congr 1
    funext q
    simp [upper_triangular_entries]
  refine ((hF.comp_of_eq hφ.continuousAt h0).continuousWithinAt).congr (fun p hp => ?_) ?_
  · change the_102 M p.1 p.2 c =
      the_102 M (τ₀ + symmetric_matrix_of_upper (upper_triangular_entries (p.1 - τ₀))) p.2 c
    rw [symmetric_matrix_of_upper_entries (hp.1.sub h_loc_6163.1), add_sub_cancel]
  · change the_102 M τ₀ z₀ c =
      the_102 M (τ₀ + symmetric_matrix_of_upper (upper_triangular_entries (τ₀ - τ₀))) z₀ c
    rw [symmetric_matrix_of_upper_entries (h_loc_6163.1.sub h_loc_6163.1), add_sub_cancel]

theorem continuous_matrix_property : continuous_matrix_condition_2 := by
  intro g M
  have hθ : ∀ c : Der_100 g M, ContinuousOn
      (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => the_102 M p.1 p.2.1 c)
      {p | Siegel_1 p.1} := fun c =>
    (continuous_on_theta_value M c).comp (f := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (p.1, p.2.1))
      (s := {p | Siegel_1 p.1}) (by fun_prop : Continuous _).continuousOn fun _ hp => hp
  have hθ₀ : ∀ c : Der_100 g M, ContinuousOn
      (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => the_102 M p.1 0 c)
      {p | Siegel_1 p.1} := fun c =>
    (continuous_on_theta_value M c).comp (f := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (p.1, (0 : Fin g → ℂ)))
      (s := {p | Siegel_1 p.1}) (by fun_prop : Continuous _).continuousOn fun _ hp => hp
  have hs : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => p.2.2.1 := by
    fun_prop
  have hr : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => p.2.2.2 := by
    fun_prop
  refine continuousOn_pi.2 fun x => ?_
  rcases x with c | c
  · exact (hs.continuousOn.mul (hθ₀ c)).congr fun p _ => by
      simp [paired_theta_evaluation, period_coordinate_value, theta_value_at_level]
  · exact (hr.continuousOn.mul (hθ c)).congr fun p _ => by simp [paired_theta_evaluation]

end w_arith.AbelianHeights_1
