import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ}

private theorem invariant_siegel_family_mono_in_p (hM : modular_measure_condition_1) (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → augmented_index_sum}
    {p p' m : ℝ} (h : Inv_100 S Z p m) (hp : p ≤ p') : Inv_100 S Z p' m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP h_loc_24806 => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP h_loc_24806
  exact ⟨E, hM _ Z E p p' hE hp⟩

private theorem invariant_siegel_family_permute (h_loc_24619 : measure_filtration_condition) (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → augmented_index_sum}
    {p m : ℝ} (h : Inv_100 S Z p m) (hL : ∀ α, Loc (Z α)) (g : configuration_permutation_subgroup) : Inv_100 S (permute_configuration g Z) p m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP h_loc_24806 => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP h_loc_24806
  exact ⟨_, h_loc_24619 _ Z E p hE hL g⟩

private theorem invariant_siegel_family_translate (hO : modular_observable_transfer_add_error) (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z Z' : σ → augmented_index_sum}
    {p m π : ℝ} (h : Inv_100 S Z p m) (int_109 : uniform_polynomial_criterion Z Z' π) : Inv_100 S Z' (p + π) m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP h_loc_24806 => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP h_loc_24806
  exact ⟨E, hO _ Z Z' E p π hE int_109⟩

theorem nonnegative_log_condition : nonnegative_real_bound_condition := by
  intro logarithmic_bound_data A d n K hK σ _ _ Z Z' z g hC hz hcard
  obtain ⟨h_mem_2065, -⟩ := logarithmic_bound_data.rep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, residue_pair_value_1, h_loc_24619, -, -, -, -, -, -, h_loc_13884, -, -, -, -⟩ := logarithmic_bound_data.var
  have hsum : ∑ α, 2 * Real.exp (n * K.S.residue_polynomial_1 - z α) ≤ K.π := by
    calc ∑ α, 2 * Real.exp (n * K.S.residue_polynomial_1 - z α) ≤ ∑ _α : σ, 2 * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2) :=
          Finset.sum_le_sum fun α _ => by
            have := hz α
            gcongr
      _ = (Fintype.card σ : ℝ) * (2 * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K.Q : ℝ) ^ 15 * (2 * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2)) := by
          have hc : (Fintype.card σ : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hcard
          have := Real.exp_pos (n * K.S.residue_polynomial_1 - K.prime_parameter_2)
          gcongr
      _ = 2 * (K.Q : ℝ) ^ 15 * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2) := by ring
      _ ≤ (K.Q : ℝ) ^ 60 * Real.exp (n * K.S.residue_polynomial_1 - K.prime_parameter_2) := by
          have h₁ := hK.mul_pow_le_of_mul_le (i := 15) (j := 60) (by norm_num)
          have h₂ := hK.prime_pow_pos 15
          have h₃ := Real.exp_pos (n * K.S.residue_polynomial_1 - K.prime_parameter_2)
          gcongr
          linarith
      _ ≤ K.π := hK.analytic_component_size.2.2
  have hπ := hK.analytic_component_size.1
  have h₀ := h_mem_2065 K.S Z z 0 hC
  have h₁ : Inv_100 K.S Z K.π 0 := invariant_siegel_family_mono_in_p h_loc_13884 K.S h₀ (by linarith)
  refine ⟨h₁, invariant_siegel_family_mono_in_p h_loc_13884 K.S h₁ (by linarith), fun hZ' => ?_⟩
  exact invariant_siegel_family_mono_in_p h_loc_13884 K.S (invariant_siegel_family_translate residue_pair_value_1 K.S (invariant_siegel_family_permute h_loc_24619 K.S h₁ hC.1 g) hZ') (by linarith)

end w_arith.E.RationalUltrascale
