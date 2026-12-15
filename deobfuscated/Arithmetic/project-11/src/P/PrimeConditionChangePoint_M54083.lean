import P.LargeParameterBoundAdd_M40161
import P.FiniteExponentialBound_M68437

open scoped NNReal
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

section
variable {A : DenseRationalPlaceSystem} {q : Nat.Primes} {σ : Type} [Fintype σ] {Z : σ → ExplicitBounds_1.residue_measure} {pt : A.X q}

theorem prime_condition_id_zero : residue_concentration_condition Z pt id 0 0 :=
  ⟨1, (by simp [ExplicitBounds_1.residue_family_comparison_1, PrimeLocalAnalysis.thi_100] : residue_family_comparison_1 Z Z 0), by simp⟩

theorem residue_concentration_condition.mono {φ : (σ → ℤ) → σ → ℤ} {p δ p' δ' : ℝ}
    (hφ : residue_concentration_condition Z pt φ p δ) (hp : p ≤ p') (hδ : δ ≤ δ') : residue_concentration_condition Z pt φ p' δ' :=
  let ⟨g, hg, hd⟩ := hφ
  ⟨g, hg.trans hp, hd.trans hδ⟩

theorem residue_concentration_condition.comp (int_109 : ∀ α, Loc (Z α)) {φ φ' : (σ → ℤ) → σ → ℤ} {p δ p' δ' : ℝ}
    (hφ : residue_concentration_condition Z pt φ p δ) (hφ' : residue_concentration_condition Z pt φ' p' δ') :
    residue_concentration_condition Z pt (φ' ∘ φ) (p + p') (δ + δ') := by
  obtain ⟨g, hg, hd⟩ := hφ
  obtain ⟨g', hg', hd'⟩ := hφ'
  refine ⟨g * g', ?_, ?_⟩
  · have hloc : ∀ β, Loc (induced_residue_map φ' Z β) := fun β =>
      (PrimeLocalAnalysis.Loc.wei_100 int_109).comp fun v => φ' v β
    rw [modular_measure_estimate_1, add_comm]
    exact finite_residue_distribution_bound _ _ _ _ _ (finite_modular_measure_bound _ _ _ g (fun α => (int_109 α).prime_power_lift_condition_reindex g') hloc hg')
      (residue_measure_lower_bound_holds _ _ _ hg fun β v => φ' v β)
  · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
          rw [mul_smul]; exact dist_triangle _ _ _
      _ ≤ δ + δ' := by rw [_root_.dist_smul]; linarith

theorem residue_concentration_condition.prime_condition_change_point {φ : (σ → ℤ) → σ → ℤ} {p δ : ℝ} (exists_specialization_aeval_ne_zero : A.X q)
    (hφ : residue_concentration_condition Z pt φ p δ) : residue_concentration_condition Z exists_specialization_aeval_ne_zero φ p (δ + 2 * dist pt exists_specialization_aeval_ne_zero) := by
  obtain ⟨g, hg, hd⟩ := hφ
  refine ⟨g, hg, ?_⟩
  calc dist (g • exists_specialization_aeval_ne_zero) exists_specialization_aeval_ne_zero ≤ dist (g • exists_specialization_aeval_ne_zero) (g • pt) + dist (g • pt) pt + dist pt exists_specialization_aeval_ne_zero :=
        dist_triangle4 _ _ _ _
    _ ≤ δ + 2 * dist pt exists_specialization_aeval_ne_zero := by rw [_root_.dist_smul, dist_comm exists_specialization_aeval_ne_zero]; linarith

end

section
variable {A : DenseRationalPlaceSystem}

private theorem dist_scaled_images_le (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • x)) ((A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.pl q).filtration_projection_properties _ _).1.trans ?_
  rw [Mri_100.filtration_value_smul, Mri_100.filtration_value_smul, MetricCone.dist_smul_smul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (Mri_100.dist_normalize_le_of_zero (A.pl q).pairing_singleton_eq_integral x y) (Nat.cast_nonneg m)

private theorem dist_inv_smul_le {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) :
    dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have hk' : (k : ℝ≥0) ≠ 0 := by positivity
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul val_151 he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

end

namespace LevelParameters
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {K : LevelParameters d n}

theorem LargeParameterHypotheses.prime_interval_of_minor_bounds (h : K.LargeParameterHypotheses) {σ : Type} [Fintype σ]
    [DecidableEq σ] {Z : σ → ExplicitBounds_1.residue_measure} {z : σ → ℝ} {α γ : σ} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F}
    (hc : K.ResidueCoordinateMinorBounds Z z α γ a y) :
    K.level.prime_interval_estimate K.μ fun q => ∀ m : ℕ, m * Real.log (q : ℕ) + z γ + K.measure_condition_3 ≤ z α →
      m * Real.log (q : ℕ) ≤ K.J → residue_concentration_condition (A := A) (q := q) Z
        ((A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y)) (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.number_field_rank_parameter 59) := by
  have hb := h.large_parameter_bounds
  obtain ⟨f, hf, B, hB, exists_square_parameter_configuration⟩ := h.prime_set_exp_bound Z z α γ a y hc
  refine ⟨B, hB, fun q hqW h_loc_18040 m weight_difference_bound blo_104 => ?_⟩
  have exists_square_parameter_configuration := exists_square_parameter_configuration q hqW h_loc_18040 m
  have hq : (1 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt
  have h_loc_12777 : (((q : ℕ) ^ m : ℕ) : ℝ) = Real.exp (m * Real.log (q : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), Nat.cast_pow]
  set u : ℕ := (q : ℕ) ^ m with hu
  have h_loc_18716 : 2 * |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ K.π / (K.Q : ℝ) ^ 20 := by
    have h1 : |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ Real.exp (-K.measure_condition_3) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), h_loc_12777, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-K.measure_condition_3) ≤ K.π / (K.Q : ℝ) ^ 60 := by
      rw [le_div_iff₀ (hb.q_pow_pos 60), mul_comm]
      exact hb.analytic_component_size.2.1
    have h3 := hb.geometric_scale_separation hb.analytic_component_size.1.le (show 20 < 60 by norm_num)
    have h4 : 0 ≤ K.π / (K.Q : ℝ) ^ 60 := div_nonneg hb.analytic_component_size.1.le (hb.q_pow_pos 60).le
    rw [mul_assoc]
    linarith
  obtain ⟨g, hg⟩ := permuted_measure_condition_holds Z (residue_pair_transform Z α γ 1 (u : ℤ))
    z 0 _ hc.finite_index_condition_3
    (finite_exponential_bound_3 Z z 0 hc.finite_index_condition_3 α γ hc.ne (u : ℤ))
  have residue_pair_value_1 : ExplicitBounds_1.residue_family_comparison_1 (permute_configuration_1 g Z) (residue_pair_transform Z α γ 1 (u : ℤ)) (K.π / (K.Q : ℝ) ^ 20) :=
    le_trans hg (by linarith)
  have h_loc_8097 : ExplicitBounds_1.residue_family_comparison_1 (permute_configuration_1 g Z) (residue_pair_transform Z α γ 1 (u : ℤ)) K.π :=
    le_trans residue_pair_value_1 (div_le_self hb.analytic_component_size.1.le (hb.one_le_scale_pow_1 20))
  have happ : induced_residue_map (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) Z =
      residue_pair_transform Z α γ 1 (u : ℤ) := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [induced_residue_map, residue_pair_transform, hu]
    · simp [induced_residue_map, residue_pair_transform, hβ]
  refine ⟨g, happ ▸ residue_pair_value_1, ?_⟩
  have val_151 : 1 ≤ K.k := le_trans (by norm_num) hb.nodes.1
  have he1 : 1 ≤ K.number_field_rank_parameter 60 := hb.one_le_number_field_log_bound_of_le_sixty le_rfl
  have map_product_le_add_degree_1 := smooth_homogeneous_pair hb (Z' := residue_pair_transform Z α γ 1 (u : ℤ)) g hc.finite_index_condition_3 hc.exi_138 hc.card
  have hcc : 1 + 2 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (hb.hundred_mul_pow_le_pow_1 (show 0 < 59 by norm_num))
  have hy := weighted_residue_condition_1.weighted_residue_smul hb hc.dist_segment_le_max hc.rep
  have h_loc_11293 : residue_pair_transform Z α γ 1 ((0 : ℕ) : ℤ) = Z := by simp [residue_pair_transform]
  have h0 := hf 0 (by simpa using (Real.exp_pos K.J).le)
  rw [h_loc_11293] at h0
  have d0 := weighted_residue_condition_1.large_parameter_comparison hb map_product_le_add_degree_1.2.1 hy h0 (by norm_num) (by norm_num) hcc
  have exists_preimage_of_mem_degree_zero : dist y ((K.k : ℝ≥0)⁻¹ • f 0) ≤ 4 * K.number_field_rank_parameter 60 :=
    dist_inv_smul_le val_151 he1 ((le_abs_self _).trans (by simpa [d0.2.2.2.2] using d0.1))
  have hgy : K.weighted_residue_condition_1 (residue_pair_transform Z α γ 1 (u : ℤ)) ((K.k : ℝ≥0) • a) (g • ((K.k : ℝ≥0) • y))
      (K.k * K.number_field_rank_parameter 60) 99 1 :=
    weighted_residue_condition_1.residue_condition_of_succ hb h_loc_8097 (weighted_residue_condition_1.smul hb g hc.finite_index_condition_3.1 hy)
  have hU := hf u (by rw [h_loc_12777]; exact Real.exp_le_exp.2 blo_104)
  have d1 := weighted_residue_condition_1.large_parameter_comparison hb (map_product_le_add_degree_1.2.2 h_loc_8097) hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g • y) := A.permutation_smul g _ y
  have A1 : dist (g • y) ((K.k : ℝ≥0)⁻¹ • f u) ≤ 4 * K.number_field_rank_parameter 60 :=
    dist_inv_smul_le val_151 he1 (hcomm ▸ (le_abs_self _).trans (by simpa [d1.2.2.2.2] using d1.1))
  have h_loc_6260 : g • (A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • y) = (A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (g • y)) := by
    rw [← (A.action_equivariant_and_weight_invariant q g ((m : ℝ≥0) • y) 0 ((A.pl q).exists_fixed_tripotent_of_idempotent 0)).1]
    exact congrArg _ (A.permutation_smul g _ y)
  have e1 := (dist_scaled_images_le q m (g • y) ((K.k : ℝ≥0)⁻¹ • f u)).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have spe_100 := (dist_scaled_images_le q m y ((K.k : ℝ≥0)⁻¹ • f 0)).trans
    (mul_le_mul_of_nonneg_left exists_preimage_of_mem_degree_zero (Nat.cast_nonneg m))
  rw [dist_comm] at spe_100 exists_square_parameter_configuration
  have h_loc_15699 := mul_le_mul_of_nonneg_left (hb.hundred_mul_scale_le (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have h_loc_1208 : 0 ≤ (m : ℝ) * K.number_field_rank_parameter 60 :=
    mul_nonneg (Nat.cast_nonneg m) (hb.log_scale_pos 60).le
  rw [h_loc_6260]
  calc _ ≤ _ := dist_triangle4 _ ((A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • f u))
        ((A.pl q).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • f 0)) _
    _ ≤ m * (4 * K.number_field_rank_parameter 60) + m * K.number_field_rank_parameter 60 + m * (4 * K.number_field_rank_parameter 60) := by gcongr
    _ ≤ m * K.number_field_rank_parameter 59 := by linarith

end LevelParameters

end ExplicitBounds_1.RationalUltrascale
