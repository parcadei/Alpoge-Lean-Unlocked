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
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : Mri_100.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.indicator_transform_at_six (γ α) (E α)))
include rep

private theorem integral_mul_remainder_zero (j : σ) {F : ℝ → ℝ} (hF : BoundedMeasurableFunction F) :
    ∫ ω, X j ω * F (∑ i, X i ω - X j ω) ∂ν = 0 := by
  have eventually_norm_sub_fderiv_le_second_variable := hE.exists_integral_reindexing (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.bounded_polynomial_sum (fun i : {i // i ≠ j} => hγ i) eventually_norm_sub_fderiv_le_second_variable
  exact D.indicator_pairing_vanishes (hγ j) (hE.tendsto_of_flat_valuation_transfer j) eventually_norm_sub_fderiv_le_second_variable.1 fix fix
    (D.indicator_pairing_eq_zero (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix)
    (D.indicator_pairing_eq_zero (hγ j) hE (fun i => i.2) fix)
    (rep j) (D.indep_sum_sub_component rep j) (D.indep_sum_sub_component rep j) (F := fun z => F z.1)
    (hF.mea_102.comp measurable_fst)
    (hF.int_101 (D.integrable_of_indicator_rep (hγ j) (hE.tendsto_of_flat_valuation_transfer j) (rep j)).integrable_comp_measurable
      (D.all_moments_sum_sub hγ hE rep j).mea_102)
private theorem integral_sq_mul_remainder (hp : 3 ≤ p) (j : σ) {F : ℝ → ℝ} (hF : BoundedMeasurableFunction F) :
    ∫ ω, X j ω ^ 2 * F (∑ i, X i ω - X j ω) ∂ν =
      isi_100 (D.indicator_transform_at_six (γ j) (E j)) ^ 2 * ∫ ω, F (∑ i, X i ω - X j ω) ∂ν := by
  have V := (D.all_moments_sum_sub hγ hE rep j).mea_102
  refine Mri_100.Flat.integral_sq_mul_comparison (rep j) (D.indep_sum_sub_component rep j) (fun a => ?_) hF.mea_102
    (hF.int_101 ((D.integrable_of_indicator_rep (hγ j) (hE.tendsto_of_flat_valuation_transfer j) (rep j)).pow 2).integrable_comp_measurable V) (hF.integrable_comp_measurable V)
  exact D.residue_weight_square_formula (fun i : {i // i ≠ j} => hγ i)
    (hE.exists_integral_reindexing (Equiv.optionSubtypeNe j).injective) a hp (hγ j)
private theorem stein_error_le (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : BoundedDerivativePair f f' L) :
    |∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν -
        (∑ j, isi_100 (D.indicator_transform_at_six (γ j) (E j)) ^ 2) * ∫ ω, f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ t, |t| ^ 3 ∂(D.indicator_transform_at_six (γ j) (E j)).exists_computable_theta_level +
        isi_100 (D.indicator_transform_at_six (γ j) (E j)) ^ 2 * ∫ t, |t| ∂(D.indicator_transform_at_six (γ j) (E j)).exists_computable_theta_level) := by
  have key := h.bound_of_disjoint_prime_supports (fun α => D.integrable_of_indicator_rep (hγ α) (hE.tendsto_of_flat_valuation_transfer α) (rep α)) (fun _ => sq_nonneg _)
    (fun j => integral_mul_remainder_zero D hγ hE rep j h.bdd) (fun j => integral_sq_mul_remainder D hγ hE rep hp j h.integrability_data)
  simpa only [fun j => Mri_100.Flat.level_pairing_eq_integral (rep j) (F := fun t => |t| ^ 3) (by fun_prop),
    fun j => Mri_100.Flat.level_pairing_eq_integral (rep j) (F := fun t => |t|) (by fun_prop)] using key
end Flat

private theorem exists_flat_measure_of_even_prime_power {N q : ℕ} (hq : q = p ^ (2 * N)) :
    ∃ (E' : (Σ _ : σ, Fin q) → characteristic_locus → ZMod p)
    (_ : siegel_uniformization_1 fun ω j => E' j ω) (ν : Measure ((Σ _ : σ, Fin q) → ℝ)) (_ : IsFiniteMeasure ν)
    (Φ : Mri_100.Flat (W.M.Sub Unit) ν), (∀ j, Φ.Rep (fun ω => ω j) (D.indicator_transform_at_six (γ j.1) (E' j))) ∧
      ∀ F : ℝ → ℝ, Measurable F →
        ∫ s, F s ∂(D.polynomial_sum_bound γ E).exists_computable_theta_level = ∫ ω, F (((p : ℝ) ^ N)⁻¹ * ∑ j, ω j) ∂ν := by
  obtain ⟨E', hle_121⟩ := exists_uniform_residue_family p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ :=
    D.exists_joint_modular_model (fun _ => q) (fun _ => hq ▸ pow_pos (Fact.out : p.Prime).pos _) hE hle_121
  obtain ⟨ν, fin, Φ, rep⟩ := D.exists_finite_measure_representation hle_121 id (fun j => γ j.1) fun j => hγ j.1
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = ((p : ℝ) ^ N)⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, hq, Nat.cast_pow, pow_mul',
      Real.sqrt_sq (by positivity)]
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
    |∫ s, s * f s ∂(D.polynomial_sum_bound γ E).exists_computable_theta_level -
        (∑ α, isi_100 (D.indicator_transform_at_six (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.polynomial_sum_bound γ E).exists_computable_theta_level| ≤
      ((p : ℝ) ^ N)⁻¹ * (L * ∑ α, (∫ t, |t| ^ 3 ∂(D.indicator_transform_at_six (γ α) (E α)).exists_computable_theta_level +
        isi_100 (D.indicator_transform_at_six (γ α) (E α)) ^ 2 * ∫ t, |t| ∂(D.indicator_transform_at_six (γ α) (E α)).exists_computable_theta_level)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * N) := ⟨_, rfl⟩
  obtain ⟨E', hle_121, ν, _, Φ, rep, law⟩ := exists_flat_measure_of_even_prime_power D hγ hE hq
  set u : ℝ := ((p : ℝ) ^ N)⁻¹ with hu
  have hu0 : 0 ≤ u := by positivity
  have paired_splitting_comparison : u ^ 2 * q = 1 := by
    rw [hu, hq, inv_pow, ← pow_mul, Nat.cast_pow, mul_comm N 2]
    exact inv_mul_cancel₀ (by positivity)
  have exists_bihomogeneous_coordinates : ∀ j : Σ _ : σ, Fin q, (D.indicator_transform_at_six (γ j.1) (E' j)).exists_computable_theta_level = (D.indicator_transform_at_six (γ j.1) (E j.1)).exists_computable_theta_level :=
    fun j => D.theta_measure_independent_of_parameter hγ j.1 (hle_121.tendsto_of_flat_valuation_transfer j) (hE.tendsto_of_flat_valuation_transfer j.1)
  have hc : ∀ j : Σ _ : σ, Fin q,
      isi_100 (D.indicator_transform_at_six (γ j.1) (E' j)) ^ 2 = isi_100 (D.indicator_transform_at_six (γ j.1) (E j.1)) ^ 2 := fun j => by
    rw [Mri_100.norm_sq_eq_integral_sq, Mri_100.norm_sq_eq_integral_sq, exists_bihomogeneous_coordinates]
  have main := stein_error_le D (fun j => hγ j.1) hle_121 rep hp (h.eval_weighted_homogeneous_scale u)
  beta_reduce at main
  simp only [hc, exists_bihomogeneous_coordinates, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, integral_const_mul] at main
  rw [law (fun s => s * f s) (measurable_id.mul h.bdd.mea_102), law _ h.integrability_data.mea_102]
  simp only [mul_assoc, integral_const_mul, ← Finset.mul_sum, Fintype.sum_sigma] at main ⊢
  have fin : ∀ A B C R : ℝ, |A - q * (C * (u * B))| ≤ u ^ 2 * (L * (q * R)) →
      |u * A - C * B| ≤ u * (L * R) := fun A B C R hm => by
    have key : u * A - C * B = u * (A - q * (C * (u * B))) := by linear_combination (C * B) * paired_splitting_comparison
    rw [key, abs_mul, abs_of_nonneg hu0]
    exact (mul_le_mul_of_nonneg_left hm hu0).trans_eq (by linear_combination u * L * R * paired_splitting_comparison)
  exact fin _ _ _ _ main
theorem integral_derivative_bound_1 (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : BoundedDerivativePair f f' L) :
    ∫ s, s * f s ∂(D.polynomial_sum_bound γ E).exists_computable_theta_level =
      (∑ α, isi_100 (D.indicator_transform_at_six (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.polynomial_sum_bound γ E).exists_computable_theta_level := by
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' (x := atTop) ?_ fun N =>
    scaled_stein_error_le D hγ hE hp h N))
  have one : (1 : ℝ) < p := Nat.one_lt_cast.2 (by omega)
  convert (tendsto_pow_atTop_atTop_of_one_lt one).inv_tendsto_atTop.mul_const _ using 2
  simp
end Ari_102.Pri_101
