module

public import P.MemAdjoinIffExistsPreimage_M90239

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.FiniteWeights_8
variable {R : UltrafilterScale} {S : ResidueDerivationData R}

theorem trace_add_norm_le_im_quadratic_form {n X m tendsto_coeff_sum_smul k : ℝ} (hk : 0 ≤ k) (h : (k + 1) * n ^ 2 - m - (k + 1) * tendsto_coeff_sum_smul * n ≤ X * n) :
    n ^ 2 - m - (m / (k + 1) + (k + 2) * tendsto_coeff_sum_smul * n) ≤ (X ^ 2 - k * (n * X)) / (k + 1) := by
  have pos : 0 < k + 1 := by linarith
  rw [le_div_iff₀ pos]
  have e : (n ^ 2 - m - (m / (k + 1) + (k + 2) * tendsto_coeff_sum_smul * n)) * (k + 1) =
      (k + 1) * n ^ 2 - (k + 2) * (m + (k + 1) * tendsto_coeff_sum_smul * n) := by
    field_simp
    ring
  have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ k + 2)
  rw [e]
  nlinarith [sq_nonneg ((k + 1) * n - X)]

theorem modular_entry_lipschitz {v : S.HadamardAction} (h : v.EquivariantRadialContraction) (x z z' : S.X) :
    v.modular_matrix_entry x (v.ν z) - v.modular_matrix_entry x (v.ν z') ≤ isi_100 x * dist z z' := by
  have zero : ∀ p, v.modular_matrix_entry 0 p = 0 := fun p => by simpa [MetricConeWithPairing.zero_smul'] using h.bound_smul 0 x p
  have := h.abs_sub_le_mul_dist x 0 (v.ν z) (v.ν z')
  rw [zero, zero, sub_zero, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left (h.dist_map_le_1 z z') dist_nonneg)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → prime_residue_family} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}

theorem con_101 (hn : 0 < R.n) {𝔭 : PadicComplexValuation} (eva_108 : α ≠ γ) (int_109 : R.prime_residue_bounds Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (h_prime_4 : 𝔭.AffineRelationSystem R)
    (hw : weight_vector_condition (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ residue_subspace_element, R.locus_weight_bound (𝔭.gram_form_eq_quadratic_of_sum (Z α) (Z γ)) residue_subspace_element)
    (k : ℕ) (a : ℝ≥0) :
    let z₀ := S.K Z w
    let tendsto_coeff_sum_smul := dist z₀ (S.prime_weight_bound_of_uniform_estimate a z₀)
    let m := paired_integrals_eq_diagonal R.n S.κ (fun j => w (α, j)) - paired_integrals_eq_diagonal R.n S.κ fun j => w (γ, j)
    ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.gram_form_eq_quadratic_of_sum (Z α) (Z γ))) w) ≤ tendsto_coeff_sum_smul + √(2 * m / (k + 1)) ∧
      𝔭.depth R * (isi_100 z₀ ^ 2 - m) + S.D x - S.D z₀ - 𝔭.depth R * (m / (k + 1) + (k + 3) * tendsto_coeff_sum_smul * isi_100 z₀) ≤
        𝔭.depth R * (S.exists_alg_closed_valuation_extension 𝔭).modular_matrix_entry x ((S.exists_alg_closed_valuation_extension 𝔭).ν z₀) := by
  intro z₀ tendsto_coeff_sum_smul m
  obtain ⟨F⟩ := S.nonempty_prime_residue_witness int_109 eva_108 hz w (eventually_injective_mod_prime k) a
  rw [sum_assignment_terms] at hL ⊢
  obtain ⟨x, y, hy, e, lower, upper, mab_100⟩ := S.prime_family_count_comparison hn F int_109 eva_108 k.succ_pos (eventually_injective_mod_prime k) hw 𝔭.encard_ge_of_short_vector (den 𝔭)
    (numerator_denominator_count_conditions h_prime_4).1 (numerator_denominator_count_conditions h_prime_4).2 (exists_index_avoiding_fibers h_prime_4 k) hL
  have pos : (0 : ℝ) < k + 1 := by positivity
  have depth := (tendsto_log_ratio_and_depth_nonneg h_prime_4).2
  have exists_bihomogeneous_coordinates := S.exists_bihomogeneous_coordinates h_prime_4
  refine ⟨((k + 1 : ℕ) : ℝ≥0)⁻¹ • x, by exact_mod_cast mab_100, ?_⟩
  push_cast at lower upper
  have main := div_le_div_of_nonneg_right (depth_quadratic_lower_bound F h_prime_4 hy e) pos.le
  have exists_hermitian_quadratic_potential := mul_le_mul_of_nonneg_left (trace_add_norm_le_im_quadratic_form k.cast_nonneg lower) depth
  have move : (S.exists_alg_closed_valuation_extension 𝔭).modular_matrix_entry x ((S.exists_alg_closed_valuation_extension 𝔭).ν (S.prime_weight_bound_of_uniform_estimate a z₀)) / (k + 1) ≤
      (S.exists_alg_closed_valuation_extension 𝔭).modular_matrix_entry x ((S.exists_alg_closed_valuation_extension 𝔭).ν z₀) / (k + 1) + tendsto_coeff_sum_smul * isi_100 z₀ := by
    have exists_eval_growth_lipschitz := modular_entry_lipschitz exists_bihomogeneous_coordinates x (S.prime_weight_bound_of_uniform_estimate a z₀) z₀
    rw [dist_comm] at exists_eval_growth_lipschitz
    have := mul_le_mul_of_nonneg_right upper (dist_nonneg : 0 ≤ tendsto_coeff_sum_smul)
    rw [div_add' _ _ _ pos.ne']
    exact div_le_div_of_nonneg_right (by linarith) pos.le
  have matrix_subspace_ratio_bound := mul_le_mul_of_nonneg_left move depth
  have split : (𝔭.depth R * isi_100 x ^ 2 - k * (𝔭.depth R * isi_100 z₀ * isi_100 x) + S.D x - (k + 1) * S.D z₀) / (k + 1) =
      𝔭.depth R * ((isi_100 x ^ 2 - k * (isi_100 z₀ * isi_100 x)) / (k + 1)) + S.D x / (k + 1) - S.D z₀ := by
    field_simp
  rw [split, mul_div_assoc] at main
  rw [S.density_shift_smul, exists_bihomogeneous_coordinates.bound_smul]
  push_cast
  rw [inv_mul_eq_div, inv_mul_eq_div]
  linarith

end Ari_102.number_field_zeta_condition.FiniteWeights_8
