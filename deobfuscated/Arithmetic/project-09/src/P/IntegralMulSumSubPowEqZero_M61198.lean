module

public import P.ObservableRelationTransfer_M60447

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] (D : CommonMeasureFamily W)
namespace CommonMeasureFamily
variable {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, measurable_bounded_on_fundamental_interval p (γ α))
  {E : σ → characteristic_locus → ZMod p} (hE : siegel_uniformization_1 fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : Mri_100.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.indicator_transform_at_six (γ α) (E α)))
include rep

omit [W.IsDense] [IsFiniteMeasure ν] hγ hE in
private theorem indep_sum_sub_component (j : σ) :
    Φ.Rep (fun ω => ∑ i, X i ω - X j ω) (D.polynomial_sum_bound (fun i : {i // i ≠ j} => γ i) fun i => E i) := by
  have e : ∀ ω, ∑ i, X i ω - X j ω = ∑ i : {i // i ≠ j}, X i ω := fun ω => by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j, add_sub_cancel_left]
  simpa only [e, polynomial_sum_bound] using rep_finset_sum (Φ := Φ) Finset.univ fun i : {i // i ≠ j} => rep i

private theorem all_moments_sum_sub (j : σ) : HasAllAbsoluteMoments ν fun ω => ∑ i, X i ω - X j ω :=
  have exists_eq_of_mixed_moments := fun α => D.integrable_of_indicator_rep (hγ α) (hE.tendsto_of_flat_valuation_transfer α) (rep α)
  (HasAllAbsoluteMoments.pol_100 _ fun α _ => exists_eq_of_mixed_moments α).fg_adjoin_and_is_transcendence_basis (exists_eq_of_mixed_moments j)

private theorem integral_mul_sum_sub_pow_eq_zero (j : σ) (n : ℕ) : ∫ ω, X j ω * (∑ i, X i ω - X j ω) ^ n ∂ν = 0 := by
  have eventually_norm_sub_fderiv_le_second_variable := hE.exists_integral_reindexing (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.bounded_polynomial_sum (fun i : {i // i ≠ j} => hγ i) eventually_norm_sub_fderiv_le_second_variable
  have ske_100 := D.indicator_pairing_eq_zero (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix
  exact D.indicator_pairing_vanishes (hγ j) (hE.tendsto_of_flat_valuation_transfer j) eventually_norm_sub_fderiv_le_second_variable.1 fix fix ske_100 ske_100 (rep j) (D.indep_sum_sub_component rep j)
    (D.indep_sum_sub_component rep j) (F := fun q => q.1 ^ n) (by fun_prop)
    ((D.integrable_of_indicator_rep (hγ j) (hE.tendsto_of_flat_valuation_transfer j) (rep j)).mul ((D.all_moments_sum_sub hγ hE rep j).pow n)).integrable_comp_measurable

private theorem weighted_tensor_functional_bound (hp : 3 ≤ p) (j : σ) (n : ℕ) : ∫ ω, X j ω ^ 2 * (∑ i, X i ω - X j ω) ^ n ∂ν =
    isi_100 (D.indicator_transform_at_six (γ j) (E j)) ^ 2 * ∫ ω, (∑ i, X i ω - X j ω) ^ n ∂ν := by
  have others := (D.all_moments_sum_sub hγ hE rep j).pow n
  exact Mri_100.Flat.integral_sq_mul_comparison (rep j) (D.indep_sum_sub_component rep j) (fun a => D.residue_weight_square_formula (fun i : {i // i ≠ j} => hγ i)
    (hE.exists_integral_reindexing (Equiv.optionSubtypeNe j).injective) a hp (hγ j)) (F := fun t => t ^ n) (by fun_prop)
    (((D.integrable_of_indicator_rep (hγ j) (hE.tendsto_of_flat_valuation_transfer j) (rep j)).pow 2).mul others).integrable_comp_measurable others.integrable_comp_measurable

private theorem even_moment_sum_bound (hp : 3 ≤ p) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) *
      ((∑ j, isi_100 (D.indicator_transform_at_six (γ j) (E j)) ^ 2) * ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂ν) +
        (1 + δ⁻¹) ^ (2 * m) * ∑ j, ∫ t, t ^ (2 * m + 2) ∂(D.indicator_transform_at_six (γ j) (E j)).exists_computable_theta_level) := by
  simp only [fun j => Mri_100.Flat.level_pairing_eq_integral (rep j) (F := fun t => t ^ (2 * m + 2)) (by fun_prop)]
  exact moment_bound_of_orthogonality (fun α => D.integrable_of_indicator_rep (hγ α) (hE.tendsto_of_flat_valuation_transfer α) (rep α)) (fun _ => sq_nonneg _) hδ m
    (D.integral_mul_sum_sub_pow_eq_zero hγ hE rep) fun j => D.weighted_tensor_functional_bound hγ hE rep hp j _
end Flat

theorem integrable_pow_polynomial_sum (n : ℕ) : Integrable (fun t : ℝ => t ^ n) (D.polynomial_sum_bound γ E).exists_computable_theta_level := by
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_finite_measure_representation hE id γ hγ
  exact (Mri_100.Flat.integrable_iff_comp_rep (rep_finset_sum _ rep) (by fun_prop)).2
    ((HasAllAbsoluteMoments.pol_100 _ fun α _ => D.integrable_of_indicator_rep (hγ α) (hE.tendsto_of_flat_valuation_transfer α) (rep α)).pow n).integrable_comp_measurable

theorem indicator_transform_sq_le : ∑ α, isi_100 (D.indicator_transform_at_six (γ α) (E α)) ^ 2 ≤ isi_100 (D.polynomial_sum_bound γ E) ^ 2 := by
  rw [← pairing_self_eq_norm_sq (D.polynomial_sum_bound γ E)]
  refine (Finset.sum_le_sum fun α _ => ?_).trans (sum_bilinear_form_le _ _ _)
  rw [matrix_family_pairing_comm, ← pairing_self_eq_norm_sq]
  refine le_trans ?_ (sum_bilinear_form_le _ _ _)
  exact Finset.single_le_sum (f := fun β => matrix_family_bilinear_form (D.indicator_transform_at_six (γ α) (E α)) (D.indicator_transform_at_six (γ β) (E β))) (fun β _ =>
    bilinear_form_nonneg_of_equivariant (D.equivariant_filtration_assignment_of_approx (hγ α)) (D.le (hγ α) (hγ α) fun _ _ => le_rfl) (hE.tendsto_of_flat_valuation_transfer α) ((D.bounded_indicator_transform_of_uniformization (hγ β) hE β).parameter_condition_of_local hE.1))
    (Finset.mem_univ α)

omit [W.IsDense] [Fintype σ] [DecidableEq σ] hE in
private theorem theta_measure_independent_of_parameter (α : σ) {e e' : characteristic_locus → ZMod p} (he : siegel_uniformization_1 e) (lie_bracket_eq_zero_of_ne : siegel_uniformization_1 e') :
    (D.indicator_transform_at_six (γ α) e).exists_computable_theta_level = (D.indicator_transform_at_six (γ α) e').exists_computable_theta_level := by
  obtain ⟨g, rfl⟩ := conj' he.1 lie_bracket_eq_zero_of_ne.1 fun c => (he.2 c).trans (lie_bracket_eq_zero_of_ne.2 c).symm
  rw [← D.eqv _ (hγ α) g e he, (smul_preserves_invariants g _).1]

theorem even_moment_polynomial_sum_bound (hp : 3 ≤ p) (m N : ℕ) {t : ℝ} (ht : t = ((p : ℝ) ^ N)⁻¹) :
    ∫ s, s ^ (2 * m + 2) ∂(D.polynomial_sum_bound γ E).exists_computable_theta_level ≤ (2 * m + 1) * ((1 + t) ^ (2 * m) *
      ((∑ α, isi_100 (D.indicator_transform_at_six (γ α) (E α)) ^ 2) * ∫ s, s ^ (2 * m) ∂(D.polynomial_sum_bound γ E).exists_computable_theta_level) +
        (t ^ 2 + t) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.indicator_transform_at_six (γ α) (E α)).exists_computable_theta_level) := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have tpos : 0 < t := by rw [ht]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * (2 * N)) := ⟨_, rfl⟩
  have exists_uniform_fixed_space_bounds : (t ^ 2) ^ 2 * q = 1 := by
    rw [ht, hq, ← pow_mul, inv_pow, ← pow_mul, Nat.cast_pow, show N * (2 * 2) = 2 * (2 * N) by ring]
    exact inv_mul_cancel₀ (by positivity)
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = t ^ 2 := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, eq_inv_of_mul_eq_one_right exists_uniform_fixed_space_bounds, Real.sqrt_inv,
      Real.sqrt_sq (sq_nonneg t), inv_inv]
  obtain ⟨E', hle_121⟩ := exists_uniform_residue_family p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.exists_joint_modular_model (fun _ => q) (fun _ => hq ▸ pow_pos pos _) hE hle_121
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_finite_measure_representation hle_121 id (fun j => γ j.1) fun j => hγ j.1
  have left : Fin_101.map_mem_cone_of_maps_generators φ hφ (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩)) = D.polynomial_sum_bound γ E := by
    rw [map_finset_sum_character_1]
    exact congrArg _ (funext fun α => (hx α ⟨γ α, hγ α⟩).1)
  have right : Φ.Rep (fun ω => ∑ α, t ^ 2 * ∑ l, ω ⟨α, l⟩)
      (Fin_101.map_mem_cone_of_maps_generators ψ hψ (prime_power_fiber_scaling_finset_sum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))) := by
    rw [map_finset_sum_character_1]
    refine rep_finset_sum _ fun α => ?_
    simp only [(hx α ⟨γ α, hγ α⟩).2, D.indicator_transform_invariant (hγ α) (hle_121.tendsto_of_flat_valuation_transfer _) hq, ← root]
    exact Φ.smul _ (rep_finset_sum _ fun l => rep ⟨α, l⟩)
  have moment : ∀ n : ℕ, ∫ s, s ^ n ∂(D.polynomial_sum_bound γ E).exists_computable_theta_level = (t ^ 2) ^ n * ∫ ω, (∑ j, ω j) ^ n ∂ν := fun n => by
    rw [← left, map_preserves_theta_level, ← map_preserves_theta_level ψ hψ, Mri_100.Flat.level_pairing_eq_integral right (by fun_prop), ← integral_const_mul]
    simp only [← Finset.mul_sum, mul_pow, Fintype.sum_sigma]
  have exists_bihomogeneous_coordinates : ∀ j : Σ _ : σ, Fin q, (D.indicator_transform_at_six (γ j.1) (E' j)).exists_computable_theta_level = (D.indicator_transform_at_six (γ j.1) (E j.1)).exists_computable_theta_level := fun j =>
    D.theta_measure_independent_of_parameter hγ j.1 (hle_121.tendsto_of_flat_valuation_transfer j) (hE.tendsto_of_flat_valuation_transfer j.1)
  have main := D.even_moment_sum_bound (fun j => hγ j.1) hle_121 rep hp tpos m
  simp only [Mri_100.norm_sq_eq_integral_sq, exists_bihomogeneous_coordinates, Fintype.sum_sigma (fun j : Σ _ : σ, Fin q => ∫ s, _ ∂(D.indicator_transform_at_six (γ j.1) (E j.1)).exists_computable_theta_level),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at main
  rw [moment, moment]
  refine (mul_le_mul_of_nonneg_left main (by positivity)).trans_eq ?_
  have split : t ^ 2 + t = t ^ 2 * (1 + t⁻¹) := by field_simp
  simp only [Mri_100.norm_sq_eq_integral_sq, split, mul_pow (t ^ 2), pow_add (t ^ 2)]
  linear_combination (2 * m + 1) * (t ^ 2) ^ (2 * m) * ((1 + t) ^ (2 * m) *
    ((∑ α, ∫ s, s ^ 2 ∂(D.indicator_transform_at_six (γ α) (E α)).exists_computable_theta_level) * ∫ ω, (∑ j, ω j) ^ (2 * m) ∂ν) +
      (1 + t⁻¹) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.indicator_transform_at_six (γ α) (E α)).exists_computable_theta_level) * exists_uniform_fixed_space_bounds

theorem even_moment_filtration_estimate (hp : 3 ≤ p) {m : ℕ} (hm : m ≠ 0) : ∫ s, s ^ (2 * m + 2) ∂(D.polynomial_sum_bound γ E).exists_computable_theta_level ≤
    (2 * m + 1) * (isi_100 (D.polynomial_sum_bound γ E) ^ 2 * ∫ s, s ^ (2 * m) ∂(D.polynomial_sum_bound γ E).exists_computable_theta_level) := by
  set c := ∑ α, isi_100 (D.indicator_transform_at_six (γ α) (E α)) ^ 2
  set M := ∫ s, s ^ (2 * m) ∂(D.polynomial_sum_bound γ E).exists_computable_theta_level
  set R := ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.indicator_transform_at_six (γ α) (E α)).exists_computable_theta_level
  have small : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).inv_tendsto_atTop
  have cont : Continuous fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * (c * M) + (t ^ 2 + t) ^ (2 * m) * R) := by
    fun_prop
  have le := ge_of_tendsto' ((cont.tendsto 0).comp small) fun N => D.even_moment_polynomial_sum_bound hγ hE hp m N rfl
  have hM : 0 ≤ M := integral_nonneg fun s => (even_two_mul m).pow_nonneg s
  simp only [add_zero, one_pow, one_mul, zero_pow two_ne_zero, zero_pow (mul_ne_zero two_ne_zero hm), zero_mul] at le
  exact le.trans (by gcongr; exact D.indicator_transform_sq_le hγ hE)

theorem filtration_integrability_of_prime_ge_three (hp : 3 ≤ p) : filtration_integrability_condition (D.polynomial_sum_bound γ E) := fun k => by
  refine ⟨D.integrable_pow_polynomial_sum hγ hE _, ?_⟩
  induction k with
  | zero => simpa using ((Mri_100.measure_real_univ (D.polynomial_sum_bound γ E)).trans W.mass).le
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [Mri_100.norm_sq_eq_integral_sq]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    refine (D.even_moment_filtration_estimate hγ hE hp hm).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) (by positivity)).trans_eq ?_)
    rw [show 2 * (n + 1 + 1) - 1 = 2 * n + 1 + 2 by omega, show 2 * n.succ - 1 = 2 * n + 1 by omega,
      Nat.doubleFactorial_add_two]
    push_cast
    ring
end CommonMeasureFamily

end Ari_102.PrimeLocalAnalysis
