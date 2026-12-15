module

public import P.ValuationEstimateOfLocalCoordinates_M45997
import P.InvariantSiegelFamily_M63356
import P.PairingSingletonEqIntegral_M11882
import P.ResidueDistanceEstimate_M05683
import P.ExistsBoundedTensorExtension_M87443

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition

open MetricCone PrimeResidues_4
namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)
structure PrimeResidueFamilyWitness {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → prime_residue_family) (α γ : σ) (w : σ × Fin R.n → ℝ≥0) (k : ℕ)
    (N : Fin k → ℤ) (a : ℝ≥0) where
  g : Fin k → ProjectiveVarieties_1
  inner_product_bound_le_one : ∀ v, N v = 0 → g v = 1
  smul_rel_update : ∀ v δ, R.residue_family_compatible (g v • Z δ) (Function.update Z α (Z α + (fun _ => N v : prime_measure_index_1) • Z γ) δ)
  dou_100 : ℕ → S.A.M.F
  rep : S.SubmoduleLimitModel dou_100 (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)).1
  ht : S.ht dou_100 ≤ S.D (S.K Z w)
  E : ℕ → DenseRationalPlaceSystem.IntegralUnimodularTuple S.A k
  exists_factorial_unit_threshold_of_std : ∀ i v, (E i).exists_factorial_unit_threshold_of_std v = !![1, -N v; 0, 1]
  z : ∀ i v, (E i).z v = g v i • dou_100 i
  range : ∀ i v, (E i).R v = ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  H : ℕ
  bounded_weight_decomposition : ∀ i, (E i).H = H

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → prime_residue_family} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}
  {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0}

private theorem exists_subset_shift_of_norm_le (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (u : ℤ) : ∃ g : ProjectiveVarieties_1, (u = 0 → g = 1) ∧
      ∀ δ, R.residue_family_compatible (g • Z δ) (Function.update Z α (Z α + (fun _ => u : prime_measure_index_1) • Z γ) δ) := by
  by_cases hu : u = 0
  · refine ⟨1, fun _ => rfl, fun δ => ?_⟩
    have sta_101 : Z α + (fun _ => u : prime_measure_index_1) • Z γ = Z α := by
      funext i ω
      simp [hu]
    rw [sta_101, Function.update_eq_self, one_smul]
    exact .exists_root_reflection_matrix _
  · have small : R.rooted_direction_relation (fun i ω => u * Z γ i ω) fun i => |(u : ℝ)| * Real.exp (z α i) / R.J i := by
      refine (int_109.specialization_add_smul γ).rank_preserving_evaluation_bound.mono' (.of_forall fun _ => measureReal_nonneg) ?_
      filter_upwards [hz, UltrafilterScale.index_tendsto_at_top.eventually_gt_atTop 0] with i hi blo_104
      refine measureReal_mono fun ω (hω : _ < _) => lt_of_le_of_lt (b := Real.exp (z α i) / R.J i) ?_ ?_
      · rwa [le_div_iff₀ blo_104, ← Real.exp_log blo_104, ← Real.exp_add, Real.exp_le_exp]
      · rwa [Int.cast_mul, abs_mul, mul_div_assoc, mul_lt_mul_iff_right₀ (abs_pos.2 (Int.cast_ne_zero.2 hu))] at hω
    obtain ⟨finite_index_condition_3, law⟩ := UltrafilterScale.filtered_model_exponential_bound int_109 α (fun _ x => u * x γ)
      (fun _ _ _ h => congrArg (u * ·) (h γ eva_108.symm)) ⟨_, small⟩
    obtain ⟨g, hg⟩ := UltrafilterScale.exists_compatible_translate int_109.1 finite_index_condition_3.1 law
    exact ⟨g, fun h => absurd h hu, hg⟩

theorem nonempty_prime_residue_witness (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (w) (hN : Function.Injective N) (a) :
    Nonempty (S.PrimeResidueFamilyWitness Z α γ w k N a) := by
  choose g inner_product_bound_le_one smul_rel_update using fun v => exists_subset_shift_of_norm_le int_109 eva_108 hz (N v)
  obtain ⟨y, rep, least⟩ := S.exists_integral_quadratic_vector (S.K Z w)
  obtain ⟨dou_100, sum_coeff_smul_monomial_eq_aeval, height, -, scaled_pair_sum⟩ := rep.prime_weight_bound_of_uniform_estimate a
  let D : ℕ → weighted_atlas_transform.Data_1 S.A.M k := fun i =>
    { g := fun v => cast_int_matrix ℚ (prime_ideal_extension_step (N v))
      det := fun v => by simp [cast_int_matrix, Matrix.det_fin_two]
      exists_uniform_weight_relation := fun v v' h => by simpa [cast_int_matrix] using hN.ne h.symm
      z := fun v => g v i • dou_100 i
      R := fun _ => ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
      int := fun v => RealScaleEstimates.bounded_filtration_permute (scaled_pair_sum i) (g v i) }
  let E : ℕ → DenseRationalPlaceSystem.IntegralUnimodularTuple S.A k := fun i =>
    { D i with
      exists_factorial_unit_threshold_of_std := fun v => prime_ideal_extension_step (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => (sum_coeff_smul_monomial_eq_aeval.1.fin i).aeval_preserves_congruence (g v i)
      H := Finset.univ.sup fun v => valued_linear_size (prime_ideal_extension_step (N v))
      bound := fun v => Finset.le_sup (f := fun v => valued_linear_size (prime_ideal_extension_step (N v))) (Finset.mem_univ v) }
  exact ⟨⟨g, inner_product_bound_le_one, smul_rel_update, dou_100, sum_coeff_smul_monomial_eq_aeval, height.trans_eq least, E, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, _,
    fun _ => rfl⟩⟩

namespace PrimeResidueFamilyWitness
variable {S} (F : S.PrimeResidueFamilyWitness Z α γ w k N a)

private theorem submodule_limit_of_coordinates (v : Fin k) : S.SubmoduleLimitModel (fun i => (F.E i).z v) (F.g v • S.prime_weight_bound_of_uniform_estimate a (S.K Z w)).1 := by
  simp only [F.z]
  exact (F.rep.aeval_preserves_congruence (F.g v)).1

private theorem filtration_pair_component : AdmissibleSequenceBounds S F.E N F.H (k * (2 * a + 1)) where
  exists_factorial_unit_threshold_of_std := F.exists_factorial_unit_threshold_of_std
  adm v := (F.submodule_limit_of_coordinates v).1
  range := (ceil_size_bounds S (2 * a)).mono fun i hi => by
    simp only [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, F.range, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.cast_mul, NNReal.coe_mul,
      NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, mul_assoc (k : ℝ)] at hi ⊢
    exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k)
  bounded_weight_decomposition := F.bounded_weight_decomposition

private theorem compatible_valuation_family_smul (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ) {E} (hE : R.prime_power_residue_family_condition Z E) (v : Fin k) :
    S.CompatibleValuationFamily (F.g v • S.K Z w) (local_integer_parameter S E α γ w (N v)) := by
  rw [S.smul_kernel_eq Z _ w fun δ => ⟨_, int_109.specialization_add_smul δ⟩]
  exact S.compatible_valuation_family_of_residues (fun δ => ⟨_, (int_109.smul (F.g v)).specialization_add_smul δ⟩)
    ((equivariant_row_update hE eva_108 (N v)).residue_condition_congr fun δ => (F.smul_rel_update v δ).symm) w

private theorem tendsto_scaled_prime_distance (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ) {E} (hE : R.prime_power_residue_family_condition Z E) :
    Tendsto (fun p => (∑ v, dist (S.A.map_105 p.2 ((F.E p.1).z v)) (local_integer_parameter S E α γ w (N v) p)) / S.lam p.1) R.prime_scale_filter
      (𝓝 (k * dist (S.K Z w) (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)))) := by
  have theta_addition_condition_of_plane_curve : ∀ v, Tendsto (fun p => dist (S.A.map_105 p.2 ((F.E p.1).z v)) (local_integer_parameter S E α γ w (N v) p) / S.lam p.1)
      R.prime_scale_filter (𝓝 (dist (S.K Z w) (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)))) := fun v =>
    ((S.valuation_estimate_of_local_coordinates.dist_smul_eq (F.g v) _ _).trans (dist_comm _ _)) ▸
      (compatible_residues_of_limit (F.submodule_limit_of_coordinates v)).tendsto_dist_lift (F.compatible_valuation_family_smul int_109 eva_108 hE v)
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => theta_addition_condition_of_plane_curve v

private theorem tendsto_scaled_prime_norm : Tendsto (fun p : ℕ × Nat.Primes =>
    (∑ v, MetricCone.isi_100 (S.A.map_105 p.2 ((F.E p.1).z v))) / S.lam p.1) R.prime_scale_filter (𝓝 (k * isi_100 (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)))) := by
  have theta_addition_condition_of_plane_curve : ∀ v, Tendsto (fun p : ℕ × Nat.Primes => MetricCone.isi_100 (S.A.map_105 p.2 ((F.E p.1).z v)) / S.lam p.1)
      R.prime_scale_filter (𝓝 (isi_100 (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)))) := fun v => by
    rw [isi_100, ← S.valuation_estimate_of_local_coordinates.dist_smul_eq (F.g v), S.valuation_estimate_of_local_coordinates.pri_109]
    exact (compatible_residues_of_limit (F.submodule_limit_of_coordinates v)).tendsto_scaled_values_of_submodule_limit
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => theta_addition_condition_of_plane_curve v
end PrimeResidueFamilyWitness

theorem prime_family_count_comparison (hn : 0 < R.n) (F : S.PrimeResidueFamilyWitness Z α γ w k N a)
    (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ) (hk : 0 < k) (hN : Function.Injective N)
    (hw : weight_vector_condition (fun j => w (α, j)) fun j => w (γ, j)) (s₁ s₂ : prime_measure_index_1) (h₁ : R.finite_family_count_condition s₁) (h₂ : R.finite_family_count_condition s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i)
    (hL : ∃ residue_subspace_element, R.locus_weight_bound (s₂ • Z α + s₁ • Z γ) residue_subspace_element) :
    let z₀ := S.K Z w
    let tendsto_coeff_sum_smul := dist z₀ (S.prime_weight_bound_of_uniform_estimate a z₀)
    let m := paired_integrals_eq_diagonal R.n S.κ (fun j => w (α, j)) - paired_integrals_eq_diagonal R.n S.κ fun j => w (γ, j)
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.SubmoduleLimitModel y x.1 ∧
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (s₁ i, s₂ i)) ∧ weighted_atlas_transform.is_bounded_integral_filtration (y i) (F.E i).arithmetic_compatibility_of_three_comparisons) ∧
      k * isi_100 z₀ ^ 2 - m - k * tendsto_coeff_sum_smul * isi_100 z₀ ≤ isi_100 x * isi_100 z₀ ∧ isi_100 x ≤ k * isi_100 z₀ ∧
      dist ((k : ℝ≥0)⁻¹ • x) (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) ≤ tendsto_coeff_sum_smul + √(2 * m / k) := by
  intro z₀ tendsto_coeff_sum_smul m
  have unit := hs.mono fun _ hi => hi.1
  have pro_100 := EquivariantCone.Inv_100.invariant_siegel_family_of_specialization int_109
  obtain ⟨E, hE⟩ := UltrafilterScale.exists_prime_power_coordinate_pair int_109.1 pro_100.2
  obtain ⟨x, y, rep, fibre⟩ := F.filtration_pair_component.exists_limit_model_of_coprime_sequences h₁ h₂ hs
  have hx := F.filtration_pair_component.dist_le_of_rare_residue_error hN h₁ h₂ (hs.mono fun _ hi => ⟨hi.1, hi.2.2⟩) rep (fibre.mono fun _ hi => hi.1)
  have hz : S.CompatibleValuationFamily _ (local_pair_bound S E α γ w s₁ s₂) := S.compatible_valuation_family_of_residues (pro_100.finite_polynomial_system_estimate eva_108 h₂ unit hL).1 (hE.finite_polynomial_system_estimate eva_108 h₂ unit) w
  have norm : isi_100 (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) = isi_100 z₀ := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricConeWithPairing.norm_sq_eq_step_sum, MetricConeWithPairing.norm_sq_eq_step_sum]
    exact (S.valuation_estimate_of_local_coordinates.bilinear_form_eq_sum_min (pro_100.finite_polynomial_system_estimate eva_108 h₂ unit hL) w w).trans (S.valuation_estimate_of_local_coordinates.bilinear_form_eq_sum_min pro_100 w w).symm
  have exists_eval_growth_lipschitz := eventually_dist_and_weight_le_sum S hN (fun v p => S.A.map_105 p.2 ((F.E p.1).z v)) (fun v => local_integer_parameter S E α γ w (N v)) s₁ s₂
  obtain ⟨lower, mab_100⟩ := exists_bounded_tensor_extension hk hx hz (exists_eval_growth_lipschitz.mono fun _ hp => hp.1) (F.tendsto_scaled_prime_distance int_109 eva_108 hE)
    (by simpa only [← sub_div] using (tendsto_scaled_residue_pairing S fun j => w (α, j)).sub (tendsto_scaled_residue_pairing S fun j => w (γ, j)))
    (residue_distance_estimate S w hE eva_108 hN h₂ unit) (eventually_ratio_approximation S w hn hE eva_108 hN hw h₂ unit)
  refine ⟨x, y, rep, fibre, ?_, ?_, mab_100⟩
  · rw [← norm]
    exact lower.trans (le_of_abs_le (MetricConeWithPairing.abs_bilinear_form_le_1 _ _))
  · refine le_trans (le_of_tendsto_of_tendsto hx.tendsto_scaled_values_of_submodule_limit F.tendsto_scaled_prime_norm (exists_eval_growth_lipschitz.mono fun p hp => ?_))
      (mul_le_mul_of_nonneg_left (S.weight_transform_le a z₀) (Nat.cast_nonneg k))
    exact div_le_div_of_nonneg_right hp.2 (Nat.cast_nonneg _)
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
