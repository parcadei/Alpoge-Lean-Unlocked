module

public import P.ObservableRelationTransfer_M01599

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (filtration_integrability_condition smul_preserves_invariants)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] (D : CommonMeasureFamily W)
namespace CommonMeasureFamily
variable {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, measurable_bounded_on_fundamental_interval p (γ α))
  {E : σ → characteristic_locus → ZMod p} (hE : siegel_uniformization_1 fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : Mri_100.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.indicator_transform_at_six (γ α) (E α)))
include rep
omit [W.IsDense] [IsFiniteMeasure ν] hγ hE in
private theorem indep_sum_sub_component (j : σ) :
    Φ.Rep (fun ω => ∑ i, X i ω - X j ω) (D.polynomial_sum_bound (fun i : {i // i ≠ j} => γ i) fun i => E i) := by
  have e : (fun ω => ∑ i, X i ω - X j ω) = fun ω => ∑ i : {i // i ≠ j}, X i ω := funext fun ω => by
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    exact Finset.sum_subtype _ (by simp) _
  rw [e]
  exact rep_finset_sum _ fun i => rep i
private theorem all_moments_sum_sub (j : σ) : HasAllAbsoluteMoments ν fun ω => ∑ i, X i ω - X j ω :=
  (HasAllAbsoluteMoments.pol_100 _ fun i _ => D.integrable_of_indicator_rep (hγ i) (hE.tendsto_of_flat_valuation_transfer i) (rep i)).fg_adjoin_and_is_transcendence_basis
    (D.integrable_of_indicator_rep (hγ j) (hE.tendsto_of_flat_valuation_transfer j) (rep j))
private theorem integral_mul_sum_sub_pow_eq_zero (j : σ) (n : ℕ) : ∫ ω, X j ω * (∑ i, X i ω - X j ω) ^ n ∂ν = 0 := by
  have hR := hE.exists_integral_reindexing (τ := {i // i ≠ j}) Subtype.val_injective
  have exists_map_of_commuting_action := D.bounded_polynomial_sum (fun i : {i // i ≠ j} => hγ i) hR
  have h_mem_2506 := D.indicator_pairing_eq_zero (hγ j) hE (i := Subtype.val) (fun t => t.2) exists_map_of_commuting_action
  have r := D.indep_sum_sub_component rep j
  exact D.indicator_pairing_vanishes (hγ j) (hE.tendsto_of_flat_valuation_transfer j) hR.1 exists_map_of_commuting_action exists_map_of_commuting_action h_mem_2506 h_mem_2506 (rep j) r r
    (F := (·.1 ^ n)) (by fun_prop)
    ((D.integrable_of_indicator_rep (hγ j) (hE.tendsto_of_flat_valuation_transfer j) (rep j)).mul ((D.all_moments_sum_sub hγ hE rep j).pow n)).integrable_comp_measurable
private theorem weighted_tensor_functional_bound (hp : 3 ≤ p) (j : σ) (n : ℕ) :
    ∫ ω, X j ω ^ 2 * (∑ i, X i ω - X j ω) ^ n ∂ν =
    isi_100 (D.indicator_transform_at_six (γ j) (E j)) ^ 2 * ∫ ω, (∑ i, X i ω - X j ω) ^ n ∂ν := by
  have hO := D.all_moments_sum_sub hγ hE rep j
  exact Mri_100.Flat.integral_sq_mul_comparison (rep j) (D.indep_sum_sub_component rep j) (fun a => D.residue_weight_square_formula
    (fun i : {i // i ≠ j} => hγ i) (hE.exists_integral_reindexing (Equiv.optionSubtypeNe j).injective) a hp (hγ j))
    (F := (· ^ n)) (by fun_prop)
    (((D.integrable_of_indicator_rep (hγ j) (hE.tendsto_of_flat_valuation_transfer j) (rep j)).pow 2).mul (hO.pow n)).integrable_comp_measurable (hO.pow n).integrable_comp_measurable
private theorem even_moment_sum_bound (hp : 3 ≤ p) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) *
      ((∑ j, ∫ ω, X j ω ^ 2 ∂ν) * ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂ν) +
        (1 + δ⁻¹) ^ (2 * m) * ∑ j, ∫ ω, X j ω ^ (2 * m + 2) ∂ν) :=
  moment_bound_of_orthogonality (fun j => D.integrable_of_indicator_rep (hγ j) (hE.tendsto_of_flat_valuation_transfer j) (rep j))
    (fun j => integral_nonneg fun ω => sq_nonneg _) hδ m (D.integral_mul_sum_sub_pow_eq_zero hγ hE rep) fun j =>
      Mri_100.Flat.norm_sq_eq_step_sum (rep j) ▸ D.weighted_tensor_functional_bound hγ hE rep hp j (2 * m)
end Flat

theorem integrable_pow_polynomial_sum (n : ℕ) : Integrable (fun t : ℝ => t ^ n) (D.polynomial_sum_bound γ E).exists_computable_theta_level := by
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_finite_measure_representation hE (·) γ hγ
  exact (Mri_100.Flat.integrable_iff_comp_rep (rep_finset_sum _ rep) (by fun_prop)).2
    ((HasAllAbsoluteMoments.pol_100 _ fun i _ => D.integrable_of_indicator_rep (hγ i) (hE.tendsto_of_flat_valuation_transfer i) (rep i)).pow n).integrable_comp_measurable
theorem indicator_transform_sq_le : ∑ α, isi_100 (D.indicator_transform_at_six (γ α) (E α)) ^ 2 ≤ isi_100 (D.polynomial_sum_bound γ E) ^ 2 := by
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_finite_measure_representation hE (·) γ hγ
  have hX := fun α => D.integrable_of_indicator_rep (hγ α) (hE.tendsto_of_flat_valuation_transfer α) (rep α)
  have hU := HasAllAbsoluteMoments.pol_100 Finset.univ fun α _ => hX α
  rw [polynomial_sum_bound, Mri_100.Flat.norm_sq_eq_step_sum (rep_finset_sum Finset.univ rep)]
  refine le_of_eq ?_
  calc ∑ α, isi_100 (D.indicator_transform_at_six (γ α) (E α)) ^ 2 = ∑ α, ∫ ω, ω α * ∑ i, ω i ∂ν :=
        Finset.sum_congr rfl fun α _ => ?_
    _ = _ := by
      rw [← integral_finsetSum _ fun α _ => ((hX α).mul hU).integrable_comp_measurable]
      simp only [← Finset.sum_mul, sq]
  rw [Mri_100.Flat.norm_sq_eq_step_sum (rep α), eq_comm, ← sub_eq_zero,
    ← integral_sub ((hX α).mul hU).integrable_comp_measurable ((hX α).pow 2).integrable_comp_measurable]
  simpa [mul_sub, sq] using D.integral_mul_sum_sub_pow_eq_zero hγ hE rep α 1
omit [W.IsDense] [Fintype σ] [DecidableEq σ] hE in
private theorem theta_measure_independent_of_parameter (α : σ) {e e' : characteristic_locus → ZMod p} (he : siegel_uniformization_1 e) (lie_bracket_eq_zero_of_ne : siegel_uniformization_1 e') :
    (D.indicator_transform_at_six (γ α) e).exists_computable_theta_level = (D.indicator_transform_at_six (γ α) e').exists_computable_theta_level := by
  obtain ⟨g, hg⟩ := conj' he.1 lie_bracket_eq_zero_of_ne.1 fun c => (he.2 c).trans (lie_bracket_eq_zero_of_ne.2 c).symm
  rw [← hg, ← D.eqv (γ α) (hγ α) g e he]
  exact (smul_preserves_invariants g _).1.symm
theorem even_moment_polynomial_sum_bound (hp : 3 ≤ p) (m N : ℕ) {t : ℝ} (ht : t = ((p : ℝ) ^ N)⁻¹) :
    ∫ s, s ^ (2 * m + 2) ∂(D.polynomial_sum_bound γ E).exists_computable_theta_level ≤ (2 * m + 1) * ((1 + t) ^ (2 * m) *
      ((∑ α, isi_100 (D.indicator_transform_at_six (γ α) (E α)) ^ 2) * ∫ s, s ^ (2 * m) ∂(D.polynomial_sum_bound γ E).exists_computable_theta_level) +
        (t ^ 2 + t) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.indicator_transform_at_six (γ α) (E α)).exists_computable_theta_level) := by
  have u0 : (0 : ℝ) < (p : ℝ) ^ N := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) N
  have t0 : 0 < t := ht ▸ inv_pos.2 u0
  generalize hq : p ^ (4 * N) = q
  obtain ⟨E', hle_121⟩ := exists_uniform_residue_family p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ :=
    D.exists_joint_modular_model (fun _ => q) (fun _ => hq ▸ pow_pos (Fact.out : p.Prime).pos _) hE hle_121
  generalize hc : (NNReal.sqrt q)⁻¹ = c
  have cartier_operator_of_perfect_field : (c : ℝ) = t ^ 2 := by
    rw [← hc, NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, ← hq, Nat.cast_pow, ht,
      show (p : ℝ) ^ (4 * N) = (((p : ℝ) ^ N) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
      inv_pow]
  have e1 : (c : ℝ) ^ 2 * q = 1 := by
    rw [cartier_operator_of_perfect_field, ht, ← hq, Nat.cast_pow, ← mul_inv_cancel₀ (pow_ne_zero 4 u0.ne')]
    ring
  have law := (map_preserves_theta_level φ hφ (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))).trans
    (map_preserves_theta_level ψ hψ _).symm
  simp only [map_finset_sum_character_1, hx, hc,
    D.indicator_transform_invariant (hγ _) (hle_121.tendsto_of_flat_valuation_transfer _) (n := 2 * N) (hq.symm.trans (by ring))] at law
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_finite_measure_representation hle_121 (·) (fun j => γ j.1) fun j => hγ j.1
  have exists_eq_of_mixed_moments : ∀ k : ℕ, ∫ s, s ^ k ∂(D.polynomial_sum_bound γ E).exists_computable_theta_level = ∫ ω, (∑ j, (c : ℝ) * ω j) ^ k ∂ν := fun k => by
    rw [polynomial_sum_bound, law, Mri_100.Flat.level_pairing_eq_integral
      (rep_finset_sum _ fun α => Φ.smul c (rep_finset_sum _ fun l => rep ⟨α, l⟩)) (F := (· ^ k)) (by fun_prop)]
    simp only [Fintype.sum_sigma, Finset.mul_sum]
  have bounded_rename_monomial_mul_var : ∀ (j : Σ _ : σ, Fin q) k, ∫ ω, ((c : ℝ) * ω j) ^ k ∂ν =
      (c : ℝ) ^ k * ∫ s, s ^ k ∂(D.indicator_transform_at_six (γ j.1) (E j.1)).exists_computable_theta_level := fun j k => by
    rw [← D.theta_measure_independent_of_parameter hγ j.1 (hle_121.tendsto_of_flat_valuation_transfer j) (hE.tendsto_of_flat_valuation_transfer j.1), Mri_100.Flat.level_pairing_eq_integral (rep j) (F := (· ^ k))
      (by fun_prop), ← integral_const_mul]
    simp only [mul_pow]
  have key := D.even_moment_sum_bound (X := fun j (ω : _ → ℝ) => c * ω j) (fun j => (hγ j.1).smul c) hle_121
    (fun j => by rw [D.smul (hγ j.1) (hle_121.tendsto_of_flat_valuation_transfer j) c]; exact Φ.smul c (rep j)) hp t0 m
  simp only [bounded_rename_monomial_mul_var, Fintype.sum_sigma, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at key
  rw [← mul_assoc ((c : ℝ) ^ 2), e1, one_mul, ← mul_assoc ((c : ℝ) ^ (2 * m + 2)), show (c : ℝ) ^
    (2 * m + 2) * q = c ^ (2 * m) by linear_combination (c : ℝ) ^ (2 * m) * e1] at key
  simp only [exists_eq_of_mixed_moments, Mri_100.norm_sq_eq_integral_sq, Fintype.sum_sigma, ← Finset.mul_sum]
  refine key.trans_eq ?_
  rw [show t ^ 2 + t = (1 + t⁻¹) * c by
    rw [cartier_operator_of_perfect_field, add_mul, one_mul, sq, ← mul_assoc, inv_mul_cancel₀ t0.ne', one_mul], mul_pow]
  ring
theorem even_moment_filtration_estimate (hp : 3 ≤ p) {m : ℕ} (hm : m ≠ 0) : ∫ s, s ^ (2 * m + 2) ∂(D.polynomial_sum_bound γ E).exists_computable_theta_level ≤
    (2 * m + 1) * (isi_100 (D.polynomial_sum_bound γ E) ^ 2 * ∫ s, s ^ (2 * m) ∂(D.polynomial_sum_bound γ E).exists_computable_theta_level) := by
  have ht : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have key : ∀ a b r : ℝ, (∀ N : ℕ, a ≤ (fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * b +
      (t ^ 2 + t) ^ (2 * m) * r)) ((p : ℝ) ^ N)⁻¹) → a ≤ (2 * m + 1) * b := fun a b r h =>
    (ge_of_tendsto' (((by fun_prop : Continuous fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * b +
      (t ^ 2 + t) ^ (2 * m) * r)).tendsto 0).comp ht) h).trans_eq (by simp [hm])
  exact (key _ _ _ fun N => D.even_moment_polynomial_sum_bound hγ hE hp m N rfl).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (D.indicator_transform_sq_le hγ hE)
      (integral_nonneg fun s => (even_two_mul m).pow_nonneg s)) (by positivity))
theorem filtration_integrability_of_prime_ge_three (hp : 3 ≤ p) : filtration_integrability_condition (D.polynomial_sum_bound γ E) := fun k => ⟨D.integrable_pow_polynomial_sum hγ hE _, by
  induction k with
  | zero => simp [(Mri_100.measure_real_univ (D.polynomial_sum_bound γ E)).trans W.mass]
  | succ k ih =>
    rcases k with _ | k
    · simp [Mri_100.norm_sq_eq_integral_sq]
    refine (D.even_moment_filtration_estimate hγ hE hp k.succ_ne_zero).trans <| (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih (by positivity)) (by positivity)).trans_eq ?_
    rw [show 2 * (k + 1 + 1) - 1 = 2 * k + 1 + 2 by omega,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_two]
    push_cast
    ring⟩
end CommonMeasureFamily

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
