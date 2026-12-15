module
public import P.MemAdjoinIffExistsPreimage_M90239

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.FiniteWeights_8
variable {R : UltrafilterScale} {S : ResidueDerivationData R}

theorem trace_add_norm_le_im_quadratic_form {n X m tendsto_coeff_sum_smul k : ℝ} (hk : 0 ≤ k) (h : (k + 1) * n ^ 2 - m - (k + 1) * tendsto_coeff_sum_smul * n ≤ X *
    n) :
    n ^ 2 - m - (m / (k + 1) + (k + 2) * tendsto_coeff_sum_smul * n) ≤ (X ^ 2 - k * (n * X)) / (k + 1) := by
  have hK : 0 < k + 1 := by linarith
  rw [le_div_iff₀ hK, sub_mul, sub_mul, add_mul, div_mul_cancel₀ m hK.ne']
  nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ k + 2), sq_nonneg ((k + 1) * n -
      X)]

theorem modular_entry_lipschitz {v : S.HadamardAction} (h : v.EquivariantRadialContraction) (x z z' : S.X) :
    v.modular_matrix_entry x (v.ν z) - v.modular_matrix_entry x (v.ν z') ≤ isi_100 x * dist z z' := by
  have zero : ∀ p, v.modular_matrix_entry 0 p = 0 := fun p => by
    simpa [MetricConeWithPairing.zero_smul'] using h.bound_smul 0 x p
  have exists_eval_growth_lipschitz := h.abs_sub_le_mul_dist x 0 (v.ν z) (v.ν z')
  rw [zero, zero, sub_zero, sub_zero] at exists_eval_growth_lipschitz
  exact exists_eval_growth_lipschitz.trans (mul_le_mul_of_nonneg_left (h.dist_map_le_1 z z') dist_nonneg)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → prime_residue_family} {z : σ → ℕ →
    ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}

theorem con_101 (hn : 0 < R.n) {𝔭 : PadicComplexValuation} (eva_108 : α ≠ γ) (int_109 : R.prime_residue_bounds Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (h_prime_4 : 𝔭.AffineRelationSystem R)
    (hw : weight_vector_condition (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ residue_subspace_element,
        R.locus_weight_bound (𝔭.gram_form_eq_quadratic_of_sum (Z α) (Z γ)) residue_subspace_element)
    (k : ℕ) (a : ℝ≥0) :
    let z₀ := S.K Z w
    let tendsto_coeff_sum_smul := dist z₀ (S.prime_weight_bound_of_uniform_estimate a z₀)
    let m := paired_integrals_eq_diagonal R.n S.κ (fun j => w (α, j)) - paired_integrals_eq_diagonal R.n S.κ fun j => w (γ, j)
    ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.gram_form_eq_quadratic_of_sum (Z α) (Z γ))) w) ≤ tendsto_coeff_sum_smul + √(2 * m / (k + 1)) ∧
      𝔭.depth R * (isi_100 z₀ ^ 2 - m) + S.D x - S.D z₀ - 𝔭.depth R * (m / (k + 1) + (k + 3) * tendsto_coeff_sum_smul *
          isi_100 z₀) ≤
        𝔭.depth R * (S.exists_alg_closed_valuation_extension 𝔭).modular_matrix_entry x ((S.exists_alg_closed_valuation_extension 𝔭).ν z₀) := by
  dsimp only
  obtain ⟨F⟩ := S.nonempty_prime_residue_witness int_109 eva_108 hz w (eventually_injective_mod_prime k) a
  have hL' : ∃ residue_subspace_element, R.locus_weight_bound (den 𝔭 • Z α + 𝔭.encard_ge_of_short_vector • Z γ) residue_subspace_element := by simpa only [sum_assignment_terms] using hL
  obtain ⟨x, y, rep, fibre, lower, upper, mab_100⟩ :=
      S.prime_family_count_comparison hn F int_109 eva_108 k.succ_pos (eventually_injective_mod_prime k) hw
    𝔭.encard_ge_of_short_vector (den 𝔭) (numerator_denominator_count_conditions h_prime_4).1 (numerator_denominator_count_conditions h_prime_4).2 (exists_index_avoiding_fibers h_prime_4 k) hL'
  have node := depth_quadratic_lower_bound F h_prime_4 rep fibre
  have exists_eval_growth_lipschitz := modular_entry_lipschitz (S.exists_bihomogeneous_coordinates h_prime_4) x (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)) (S.K Z w)
  rw [dist_comm] at exists_eval_growth_lipschitz
  have hd : 0 ≤ 𝔭.depth R := (tendsto_log_ratio_and_depth_nonneg h_prime_4).2
  push_cast at lower upper
  have exists_hermitian_quadratic_potential := mul_le_mul_of_nonneg_left (trace_add_norm_le_im_quadratic_form (Nat.cast_nonneg k) lower) hd
  refine ⟨((k + 1 : ℕ) : ℝ≥0)⁻¹ • x, by rw [sum_assignment_terms]; simpa only [Nat.cast_add,
      Nat.cast_one] using mab_100, ?_⟩
  rw [S.density_shift_smul, (S.exists_bihomogeneous_coordinates h_prime_4).bound_smul]
  push_cast
  simp only [div_eq_mul_inv] at exists_hermitian_quadratic_potential ⊢
  have h_loc_3920 : (0 : ℝ) < k + 1 := by positivity
  set c : ℝ := ((k : ℝ) + 1)⁻¹
  have c0 : 0 ≤ c := inv_nonneg.2 h_loc_3920.le
  have one : ∀ t : ℝ, c * ((k + 1) * t) = t := fun t => by
    rw [← mul_assoc, inv_mul_cancel₀ h_loc_3920.ne', one_mul]
  have short : c * (isi_100 x * dist (S.K Z w) (S.prime_weight_bound_of_uniform_estimate a (S.K Z w))) ≤ isi_100 (S.K Z w) *
      dist (S.K Z w) (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)) := by
    calc _ ≤ c * ((k + 1) * (isi_100 (S.K Z w) * dist (S.K Z w) (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)))) := by
          exact mul_le_mul_of_nonneg_left
            (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right upper dist_nonneg) c0
      _ = _ := one _
  have e := one (S.D (S.K Z w))
  linarith [mul_le_mul_of_nonneg_left node c0, mul_le_mul_of_nonneg_left exists_eval_growth_lipschitz (mul_nonneg hd c0),
    mul_le_mul_of_nonneg_left short hd]

end Ari_102.number_field_zeta_condition.FiniteWeights_8
