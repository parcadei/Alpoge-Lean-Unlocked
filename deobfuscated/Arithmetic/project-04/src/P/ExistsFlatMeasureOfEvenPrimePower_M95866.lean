module

public import P.IntegralMulSumSubPowEqZero_M61198
public import P.EvalWeightedHomogeneousScale_M26168
import all P.IntegralMulSumSubPowEqZero_M61198

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open PrimeLocalAnalysis MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] (D : CommonMeasureFamily W)
  {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, measurable_bounded_on_fundamental_interval p (γ α))
  {E : σ → characteristic_locus → ZMod p} (hE : siegel_uniformization_1 fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : Mri_100.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.indicator_transform_at_six (γ α) (E α)))
include rep

private theorem integral_mul_remainder_zero (j : σ) {F : ℝ → ℝ} (hF : BoundedMeasurableFunction F) : ∫ ω, X j ω * F (∑ i, X i ω - X j ω) ∂ν = 0 := by
  have eventually_norm_sub_fderiv_le_second_variable := hE.exists_integral_reindexing (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.bounded_polynomial_sum (fun i : {i // i ≠ j} => hγ i) eventually_norm_sub_fderiv_le_second_variable
  have ske_100 := D.indicator_pairing_eq_zero (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix
  exact D.indicator_pairing_vanishes (hγ j) (hE.tendsto_of_flat_valuation_transfer j) eventually_norm_sub_fderiv_le_second_variable.1 fix fix ske_100 ske_100 (rep j) (D.indep_sum_sub_component rep j)
    (D.indep_sum_sub_component rep j) (hF.mea_102.comp measurable_fst)
    (hF.int_101 (D.integrable_of_indicator_rep (hγ j) (hE.tendsto_of_flat_valuation_transfer j) (rep j)).integrable_comp_measurable (D.all_moments_sum_sub hγ hE rep j).mea_102)

private theorem integral_sq_mul_remainder (hp : 3 ≤ p) (j : σ) {F : ℝ → ℝ} (hF : BoundedMeasurableFunction F) :
    ∫ ω, X j ω ^ 2 * F (∑ i, X i ω - X j ω) ∂ν =
      isi_100 (D.indicator_transform_at_six (γ j) (E j)) ^ 2 * ∫ ω, F (∑ i, X i ω - X j ω) ∂ν := by
  have others := (D.all_moments_sum_sub hγ hE rep j).mea_102
  exact Mri_100.Flat.integral_sq_mul_comparison (rep j) (D.indep_sum_sub_component rep j) (fun a => D.residue_weight_square_formula (fun i : {i // i ≠ j} => hγ i)
    (hE.exists_integral_reindexing (Equiv.optionSubtypeNe j).injective) a hp (hγ j)) hF.mea_102
    (hF.int_101 ((D.integrable_of_indicator_rep (hγ j) (hE.tendsto_of_flat_valuation_transfer j) (rep j)).pow 2).integrable_comp_measurable others) (hF.integrable_comp_measurable others)

private theorem stein_error_le (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : BoundedDerivativePair f f' L) :
    |∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν - (∑ j, isi_100 (D.indicator_transform_at_six (γ j) (E j)) ^ 2) * ∫ ω, f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ t, |t| ^ 3 ∂(D.indicator_transform_at_six (γ j) (E j)).exists_computable_theta_level +
        isi_100 (D.indicator_transform_at_six (γ j) (E j)) ^ 2 * ∫ t, |t| ∂(D.indicator_transform_at_six (γ j) (E j)).exists_computable_theta_level) := by
  simp only [fun j => Mri_100.Flat.level_pairing_eq_integral (rep j) (F := fun t => |t| ^ 3) (by fun_prop),
    fun j => Mri_100.Flat.level_pairing_eq_integral (rep j) (F := fun t => |t|) (by fun_prop)]
  exact h.bound_of_disjoint_prime_supports (fun α => D.integrable_of_indicator_rep (hγ α) (hE.tendsto_of_flat_valuation_transfer α) (rep α)) (fun _ => sq_nonneg _)
    (fun j => integral_mul_remainder_zero D hγ hE rep j h.bdd) fun j => integral_sq_mul_remainder D hγ hE rep hp j h.integrability_data
end Flat

private theorem exists_flat_measure_of_even_prime_power {N q : ℕ} (hq : q = p ^ (2 * N)) : ∃ (E' : (Σ _ : σ, Fin q) → characteristic_locus → ZMod p)
    (_ : siegel_uniformization_1 fun ω j => E' j ω) (ν : Measure ((Σ _ : σ, Fin q) → ℝ)) (_ : IsFiniteMeasure ν)
    (Φ : Mri_100.Flat (W.M.Sub Unit) ν), (∀ j, Φ.Rep (fun ω => ω j) (D.indicator_transform_at_six (γ j.1) (E' j))) ∧
      ∀ F : ℝ → ℝ, Measurable F → ∫ s, F s ∂(D.polynomial_sum_bound γ E).exists_computable_theta_level = ∫ ω, F (((p : ℝ) ^ N)⁻¹ * ∑ j, ω j) ∂ν := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = ((p : ℝ) ^ N)⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (by positivity)]
  obtain ⟨E', hle_121⟩ := exists_uniform_residue_family p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.exists_joint_modular_model (fun _ => q) (fun _ => hq ▸ pow_pos pos _) hE hle_121
  obtain ⟨ν, fin, Φ, rep⟩ := D.exists_finite_measure_representation hle_121 id (fun j => γ j.1) fun j => hγ j.1
  have left : Fin_101.map_mem_cone_of_maps_generators φ hφ (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩)) = D.polynomial_sum_bound γ E := by
    rw [map_finset_sum_character_1]
    exact congrArg _ (funext fun α => (hx α ⟨γ α, hγ α⟩).1)
  have right : Φ.Rep (fun ω => ∑ α, ((p : ℝ) ^ N)⁻¹ * ∑ l, ω ⟨α, l⟩)
      (Fin_101.map_mem_cone_of_maps_generators ψ hψ (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))) := by
    rw [map_finset_sum_character_1]
    refine rep_finset_sum _ fun α => ?_
    simp only [(hx α ⟨γ α, hγ α⟩).2, D.indicator_transform_invariant (hγ α) (hle_121.tendsto_of_flat_valuation_transfer _) hq, ← root]
    exact Φ.smul _ (rep_finset_sum _ fun l => rep ⟨α, l⟩)
  refine ⟨E', hle_121, ν, fin, Φ, rep, fun F hF => ?_⟩
  rw [← left, map_preserves_theta_level, ← map_preserves_theta_level ψ hψ, Mri_100.Flat.level_pairing_eq_integral right hF]
  simp only [← Finset.mul_sum, Fintype.sum_sigma]

private theorem scaled_stein_error_le (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : BoundedDerivativePair f f' L) (N : ℕ) :
    |∫ s, s * f s ∂(D.polynomial_sum_bound γ E).exists_computable_theta_level - (∑ α, isi_100 (D.indicator_transform_at_six (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.polynomial_sum_bound γ E).exists_computable_theta_level| ≤
      ((p : ℝ) ^ N)⁻¹ * (L * ∑ α, (∫ t, |t| ^ 3 ∂(D.indicator_transform_at_six (γ α) (E α)).exists_computable_theta_level +
        isi_100 (D.indicator_transform_at_six (γ α) (E α)) ^ 2 * ∫ t, |t| ∂(D.indicator_transform_at_six (γ α) (E α)).exists_computable_theta_level)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * N) := ⟨_, rfl⟩
  obtain ⟨E', hle_121, ν, _, Φ, rep, law⟩ := exists_flat_measure_of_even_prime_power D hγ hE hq
  obtain ⟨u, hu⟩ : ∃ u, u = ((p : ℝ) ^ N)⁻¹ := ⟨_, rfl⟩
  have mem_sup_of_positive_height : 0 < u := by rw [hu]; positivity
  have paired_splitting_comparison : u ^ 2 * q = 1 := by
    rw [hu, hq, inv_pow, ← pow_mul, Nat.cast_pow, mul_comm N 2]
    exact inv_mul_cancel₀ (by positivity)
  have exists_bihomogeneous_coordinates : ∀ j : Σ _ : σ, Fin q, (D.indicator_transform_at_six (γ j.1) (E' j)).exists_computable_theta_level = (D.indicator_transform_at_six (γ j.1) (E j.1)).exists_computable_theta_level := fun j =>
    D.theta_measure_independent_of_parameter hγ j.1 (hle_121.tendsto_of_flat_valuation_transfer j) (hE.tendsto_of_flat_valuation_transfer j.1)
  have weighted_product_bound_2 : ∀ g : σ → ℝ, ∑ j : Σ _ : σ, Fin q, g j.1 = q * ∑ α, g α := fun g => by
    simp [Fintype.sum_sigma, Finset.mul_sum]
  have main := stein_error_le D (fun j => hγ j.1) hle_121 rep hp (h.eval_weighted_homogeneous_scale u)
  simp only [Mri_100.norm_sq_eq_integral_sq, exists_bihomogeneous_coordinates] at main
  rw [weighted_product_bound_2 fun α => ∫ a, a ^ 2 ∂(D.indicator_transform_at_six (γ α) (E α)).exists_computable_theta_level, weighted_product_bound_2 fun α => ∫ t, |t| ^ 3 ∂(D.indicator_transform_at_six (γ α) (E α)).exists_computable_theta_level +
    (∫ a, a ^ 2 ∂(D.indicator_transform_at_six (γ α) (E α)).exists_computable_theta_level) * ∫ t, |t| ∂(D.indicator_transform_at_six (γ α) (E α)).exists_computable_theta_level, integral_const_mul] at main
  rw [law (fun s => s * f s) (measurable_id'.mul h.bdd.mea_102), law _ h.integrability_data.mea_102, ← hu]
  simp only [Mri_100.norm_sq_eq_integral_sq, mul_assoc u, integral_const_mul]
  have ideal_height_bound_of_extension := mul_le_mul_of_nonneg_left main mem_sup_of_positive_height.le
  rw [← abs_of_pos mem_sup_of_positive_height, ← abs_mul, abs_of_pos mem_sup_of_positive_height] at ideal_height_bound_of_extension
  convert ideal_height_bound_of_extension using 1
  · congr 1
    linear_combination ((∑ α, ∫ a, a ^ 2 ∂(D.indicator_transform_at_six (γ α) (E α)).exists_computable_theta_level) * ∫ ω, f' (u * ∑ j, ω j) ∂ν) * paired_splitting_comparison
  · linear_combination -(u * L * ∑ α, (∫ t, |t| ^ 3 ∂(D.indicator_transform_at_six (γ α) (E α)).exists_computable_theta_level +
      (∫ a, a ^ 2 ∂(D.indicator_transform_at_six (γ α) (E α)).exists_computable_theta_level) * ∫ t, |t| ∂(D.indicator_transform_at_six (γ α) (E α)).exists_computable_theta_level)) * paired_splitting_comparison

theorem integral_derivative_bound_1 (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : BoundedDerivativePair f f' L) :
    ∫ s, s * f s ∂(D.polynomial_sum_bound γ E).exists_computable_theta_level = (∑ α, isi_100 (D.indicator_transform_at_six (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.polynomial_sum_bound γ E).exists_computable_theta_level := by
  have small : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).inv_tendsto_atTop
  have le := ge_of_tendsto' (small.mul_const _) (scaled_stein_error_le D hγ hE hp h)
  rwa [zero_mul, abs_nonpos_iff, sub_eq_zero] at le

end Ari_102.Pri_101
