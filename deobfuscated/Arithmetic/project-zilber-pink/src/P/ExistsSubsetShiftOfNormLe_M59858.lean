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
structure PrimeResidueFamilyWitness {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → prime_residue_family) (α γ : σ)
    (w : σ × Fin R.n → ℝ≥0) (k : ℕ) (N : Fin k → ℤ) (a : ℝ≥0) where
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

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → prime_residue_family} {z : σ → ℕ → ℝ} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0}

private theorem exists_subset_shift_of_norm_le (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (u : ℤ) :
    ∃ g : ProjectiveVarieties_1, (u = 0 → g = 1) ∧
      ∀ δ, R.residue_family_compatible (g • Z δ) (Function.update Z α (Z α + (fun _ => u : prime_measure_index_1) • Z γ) δ) := by
  have hb : ∃ C : ℝ, R.rooted_direction_relation (fun i ω => u * Z γ i ω) fun i => C * Real.exp (z α i) / R.J i := by
    refine ⟨|(u : ℝ)|, UltrafilterScale.admissible_error_sequence.mono' (int_109.specialization_add_smul γ).rank_preserving_evaluation_bound
      (.of_forall fun _ => measureReal_nonneg) ?_⟩
    filter_upwards [hz, R.hU (R.blo_104.eventually_gt_atTop 0)] with i hi blo_104
    refine measureReal_mono fun ω hω => ?_
    rw [Set.mem_ofPred_eq, Int.cast_mul, abs_mul] at hω
    refine lt_of_mul_lt_mul_left (lt_of_le_of_lt ?_ hω) (abs_nonneg (u : ℝ))
    rw [le_div_iff₀ blo_104, mul_assoc]
    gcongr
    rwa [← Real.exp_log blo_104, ← Real.exp_add, Real.exp_le_exp]
  obtain ⟨finite_index_condition_3, sta_101⟩ := UltrafilterScale.filtered_model_exponential_bound int_109 α (fun _ x => u * x γ)
    (fun _ x y h => congrArg (u * ·) (h γ eva_108.symm)) hb
  obtain ⟨g, hg⟩ := UltrafilterScale.exists_compatible_translate int_109.1 finite_index_condition_3.1 sta_101
  refine ⟨if u = 0 then 1 else g, fun h => if_pos h, fun δ => ?_⟩
  split_ifs with h
  · subst h
    convert UltrafilterScale.residue_family_compatible.exists_root_reflection_matrix (Z δ) using 2 <;> funext i ω <;> by_cases hδ : δ = α <;> simp [hδ]
  · exact hg δ
theorem nonempty_prime_residue_witness (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (w)
    (hN : Function.Injective N) (a) : Nonempty (S.PrimeResidueFamilyWitness Z α γ w k N a) := by
  choose g inner_product_bound_le_one smul_rel_update using fun v => exists_subset_shift_of_norm_le int_109 eva_108 hz (N v)
  let H := Finset.univ.sup fun v => valued_linear_size (prime_ideal_extension_step (N v))
  obtain ⟨y, rep, least⟩ := S.exists_integral_quadratic_vector (S.K Z w)
  obtain ⟨dou_100, sum_coeff_smul_monomial_eq_aeval, le, -, scaled_pair_sum⟩ := rep.prime_weight_bound_of_uniform_estimate a
  exact ⟨{ g, inner_product_bound_le_one, smul_rel_update, dou_100, rep := sum_coeff_smul_monomial_eq_aeval, ht := le.trans_eq least
           E := fun i =>
             { g := fun v => cast_int_matrix ℚ (prime_ideal_extension_step (N v))
               det := fun v => by simp [cast_int_matrix, Matrix.det_fin_two]
               exists_uniform_weight_relation := fun v v' wed_100 e => wed_100 (hN (by simp [cast_int_matrix] at e; exact_mod_cast e.symm))
               z := fun v => g v i • dou_100 i
               R := fun _ => ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
               int := fun v => RealScaleEstimates.bounded_filtration_permute (scaled_pair_sum i) _
               exists_factorial_unit_threshold_of_std := fun v => prime_ideal_extension_step (N v)
               cast := fun _ => rfl
               one := fun _ => by simp [Matrix.det_fin_two]
               fin := fun v => (sum_coeff_smul_monomial_eq_aeval.1.fin i).aeval_preserves_congruence _
               H
               bound := fun v => Finset.le_sup (f := fun v => valued_linear_size (prime_ideal_extension_step (N v)))
                 (Finset.mem_univ v) }
           exists_factorial_unit_threshold_of_std := fun _ _ => rfl, z := fun _ _ => rfl, range := fun _ _ => rfl
           H, bounded_weight_decomposition := fun _ => rfl }⟩
namespace PrimeResidueFamilyWitness
variable {S} (F : S.PrimeResidueFamilyWitness Z α γ w k N a)

private theorem submodule_limit_of_coordinates (v : Fin k) :
    S.SubmoduleLimitModel (fun i => (F.E i).z v) (F.g v • S.prime_weight_bound_of_uniform_estimate a (S.K Z w)).1 := by
  have e : (fun i => (F.E i).z v) = fun i => F.g v i • F.dou_100 i := funext fun i => F.z i v
  rw [e]
  exact (F.rep.aeval_preserves_congruence (F.g v)).1
private theorem filtration_pair_component : AdmissibleSequenceBounds S F.E N F.H (k * (2 * a + 1)) where
  exists_factorial_unit_threshold_of_std := F.exists_factorial_unit_threshold_of_std
  adm v := (F.submodule_limit_of_coordinates v).1
  range := by
    filter_upwards [PrimeResidues_4.ceil_size_bounds S (2 * a)] with i hi
    simp only [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, F.range, Fin.sum_const, smul_eq_mul]
    push_cast at hi ⊢
    nlinarith [hi, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  bounded_weight_decomposition := F.bounded_weight_decomposition
private theorem compatible_valuation_family_smul (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ) {E} (hE : R.prime_power_residue_family_condition Z E) (v : Fin k) :
    S.CompatibleValuationFamily (F.g v • S.K Z w) (local_integer_parameter S E α γ w (N v)) := by
  rw [S.smul_kernel_eq Z (F.g v) w fun δ => ⟨_, int_109.specialization_add_smul δ⟩]
  exact S.compatible_valuation_family_of_residues (fun δ => ⟨_, (int_109.smul (F.g v)).specialization_add_smul δ⟩)
    ((equivariant_row_update hE eva_108 (N v)).residue_condition_congr fun δ => (F.smul_rel_update v δ).symm) w
private theorem tendsto_normalized_sum_prime_scale {f : Fin k → ℕ × Nat.Primes → ℝ} {c : ℝ}
    (h : ∀ v, Tendsto (fun p => f v p / S.lam p.1) R.prime_scale_filter (𝓝 c)) :
    Tendsto (fun p => (∑ v, f v p) / S.lam p.1) R.prime_scale_filter (𝓝 (k * c)) := by
  simpa only [Finset.sum_div, Fin.sum_const, nsmul_eq_mul] using
    tendsto_finset_sum Finset.univ fun v _ => h v
private theorem tendsto_scaled_prime_distance (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ) {E} (hE : R.prime_power_residue_family_condition Z E) :
    Tendsto (fun p => (∑ v, dist (S.A.map_105 p.2 ((F.E p.1).z v)) (local_integer_parameter S E α γ w (N v) p)) /
      S.lam p.1) R.prime_scale_filter (𝓝 (k * dist (S.K Z w) (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)))) := by
  refine tendsto_normalized_sum_prime_scale fun v => ?_
  rw [dist_comm, ← EquivariantCone.dist_smul_eq S.valuation_estimate_of_local_coordinates (F.g v)]
  exact (S.compatible_residues_of_limit (F.submodule_limit_of_coordinates v)).tendsto_dist_lift (F.compatible_valuation_family_smul int_109 eva_108 hE v)
private theorem tendsto_scaled_prime_norm : Tendsto (fun p : ℕ × Nat.Primes =>
    (∑ v, MetricCone.isi_100 (S.A.map_105 p.2 ((F.E p.1).z v))) / S.lam p.1) R.prime_scale_filter
      (𝓝 (k * isi_100 (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)))) := by
  refine tendsto_normalized_sum_prime_scale fun v => ?_
  have e := EquivariantCone.dist_smul_eq S.valuation_estimate_of_local_coordinates (F.g v) (S.prime_weight_bound_of_uniform_estimate a (S.K Z w)) 0
  rw [EquivariantCone.pri_109] at e
  simpa only [e] using (S.compatible_residues_of_limit (F.submodule_limit_of_coordinates v)).tendsto_scaled_values_of_submodule_limit
end PrimeResidueFamilyWitness

theorem prime_family_count_comparison (hn : 0 < R.n) (F : S.PrimeResidueFamilyWitness Z α γ w k N a)
    (int_109 : R.prime_residue_bounds Z z) (eva_108 : α ≠ γ) (hk : 0 < k) (hN : Function.Injective N)
    (hw : weight_vector_condition (fun j => w (α, j)) fun j => w (γ, j)) (s₁ s₂ : prime_measure_index_1) (h₁ : R.finite_family_count_condition s₁)
    (h₂ : R.finite_family_count_condition s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i)
    (hL : ∃ residue_subspace_element, R.locus_weight_bound (s₂ • Z α + s₁ • Z γ) residue_subspace_element) :
    let z₀ := S.K Z w
    let tendsto_coeff_sum_smul := dist z₀ (S.prime_weight_bound_of_uniform_estimate a z₀)
    let m := paired_integrals_eq_diagonal R.n S.κ (fun j => w (α, j)) - paired_integrals_eq_diagonal R.n S.κ fun j => w (γ, j)
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.SubmoduleLimitModel y x.1 ∧
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (s₁ i, s₂ i)) ∧
        weighted_atlas_transform.is_bounded_integral_filtration (y i) (F.E i).arithmetic_compatibility_of_three_comparisons) ∧
      k * isi_100 z₀ ^ 2 - m - k * tendsto_coeff_sum_smul * isi_100 z₀ ≤ isi_100 x * isi_100 z₀ ∧ isi_100 x ≤ k * isi_100 z₀ ∧
      dist ((k : ℝ≥0)⁻¹ • x) (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) ≤
        tendsto_coeff_sum_smul + √(2 * m / k) := by
  intro z₀ tendsto_coeff_sum_smul m
  have unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 := hs.mono fun _ hi => hi.1
  obtain ⟨E, hE⟩ := UltrafilterScale.exists_prime_power_coordinate_pair int_109.1 int_109.residue_family_of_bounds
  have hle_121 := hE.finite_polynomial_system_estimate eva_108 (χ := s₁) h₂ unit
  have sizes : ∀ δ, ∃ h_arg_6993, R.locus_weight_bound (Function.update Z α (s₂ • Z α + s₁ • Z γ) δ) h_arg_6993 :=
    fun δ => by by_cases hδ : δ = α <;> simp [hδ, hL, Exists.intro _ (int_109.specialization_add_smul δ)]
  have hzs := S.compatible_valuation_family_of_residues sizes hle_121 w
  have witt_matrix_residue_comparison : isi_100 (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) = isi_100 z₀ := by
    refine tendsto_nhds_unique hzs.tendsto_scaled_values_of_submodule_limit
      ((S.compatible_valuation_family_of_residues (fun δ => ⟨_, int_109.specialization_add_smul δ⟩) hE w).tendsto_scaled_values_of_submodule_limit.congr' ?_)
    filter_upwards [S.moment_bounds_of_normalization, hE.1, hle_121.1] with p zeta eventually_norm_sub_fderiv_le_second_variable point
    rw [metric_cone_of_uniformizations zeta eventually_norm_sub_fderiv_le_second_variable point w]
  obtain ⟨x, y, rep, sta_101⟩ := F.filtration_pair_component.exists_limit_model_of_coprime_sequences h₁ h₂ hs
  have red := F.filtration_pair_component.dist_le_of_rare_residue_error hN h₁ h₂ (hs.mono fun _ hi => ⟨hi.1, hi.2.2⟩) rep
    (sta_101.mono fun _ hi => hi.1)
  have absolute_value_extension_estimate := PrimeResidues_4.exists_bounded_tensor_extension hk red hzs ((eventually_dist_and_weight_le_sum S hN _ _ s₁ s₂).mono fun _ hp => hp.1)
    (F.tendsto_scaled_prime_distance int_109 eva_108 hE)
    (((tendsto_scaled_residue_pairing S _).sub (tendsto_scaled_residue_pairing S _)).congr fun p => (sub_div _ _ _).symm)
    (residue_distance_estimate S w hE eva_108 hN h₂ unit) (eventually_ratio_approximation S w hn hE eva_108 hN hw h₂ unit)
  rw [witt_matrix_residue_comparison] at absolute_value_extension_estimate
  refine ⟨x, y, rep, sta_101, absolute_value_extension_estimate.1.trans ((le_abs_self _).trans
    ((MetricConeWithPairing.abs_bilinear_form_le_1 x _).trans_eq (by rw [witt_matrix_residue_comparison]))), ?_, absolute_value_extension_estimate.2⟩
  refine (le_of_tendsto_of_tendsto red.tendsto_scaled_values_of_submodule_limit F.tendsto_scaled_prime_norm
    ((eventually_dist_and_weight_le_sum S hN _ 0 s₁ s₂).mono fun p hp =>
      div_le_div_of_nonneg_right hp.2 (Nat.cast_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (S.weight_transform_le a _) (Nat.cast_nonneg k))
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
