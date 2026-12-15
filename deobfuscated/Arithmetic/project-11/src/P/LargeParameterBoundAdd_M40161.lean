import P.ContDiffClmApplyOfContDiff_M96521
import P.PrimeConditionOfMeromorphic_M18100

open scoped NNReal
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

namespace LevelParameters
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {K : LevelParameters d n}
  {σ : Type} [Fintype σ] [DecidableEq σ]


private theorem residue_field_condition_holds_1 : meromorphic_valuation_condition_2.residue_field_condition_8 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := meromorphic_valuation_condition_2.valuation_norm_condition_holds; exact h

private theorem finite_valuation_condition_16 : meromorphic_valuation_condition_2.modular_family_condition := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      meromorphic_valuation_condition_2.valuation_norm_condition_holds; exact h

private theorem finite_valuation_bound : meromorphic_valuation_condition_2.prime_reduction_condition_5 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      meromorphic_valuation_condition_2.valuation_norm_condition_holds; exact h

private theorem meromorphic_valuation_index_bound : meromorphic_valuation_condition_2.prime_cutoff_compatibility_pair := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := meromorphic_valuation_condition_2.valuation_norm_condition_holds; exact h

private theorem indexed_valuation_estimate : meromorphic_valuation_condition_2.prime_cutoff_bound_of_zero_off_range := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      meromorphic_valuation_condition_2.valuation_norm_condition_holds
  exact h

private theorem indexed_valuation_condition_1 : meromorphic_valuation_condition_2.prime_residue_condition_111 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    meromorphic_valuation_condition_2.valuation_norm_condition_holds
  exact h

private theorem meromorphic_valuation_finite_estimate : meromorphic_valuation_condition_2.modular_set_condition := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    meromorphic_valuation_condition_2.valuation_norm_condition_holds
  exact h

private theorem finite_index_bound_25 : meromorphic_valuation_condition_2.finite_field_family_condition_1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    meromorphic_valuation_condition_2.valuation_norm_condition_holds
  exact h

private theorem meromorphic_valuation_criterion : meromorphic_valuation_condition_2.prime_modulus_condition_6 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    meromorphic_valuation_condition_2.valuation_norm_condition_holds
  exact h

private theorem valuation_index_reduction : meromorphic_valuation_condition_2.residue_family_condition_7 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    h, -⟩ := meromorphic_valuation_condition_2.valuation_norm_condition_holds
  exact h

private theorem valuation_exponential_bound : meromorphic_valuation_condition_2.modular_matrix_condition_15 :=
    meromorphic_valuation_condition_2.valuation_norm_condition_holds.1

private theorem prime_configuration_residue_condition : PrimeConfigurations.modular_reduction_condition_6 := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := PrimeConfigurations.prime_condition_of_meromorphic_1 auxiliary_arithmetic_condition_holds residue_bound_1
      meromorphic_valuation_condition_2.valuation_norm_condition_holds; exact h

private theorem invariant_siegel_family_mono_2 {S : PrimeCutoffData d n} {Z : σ → residue_measure} {p p' m : ℝ} (int_109 :
    meromorphic_valuation_condition_2.SmoothHomogeneousFamily S Z p m)
    (hp : p ≤ p') : meromorphic_valuation_condition_2.SmoothHomogeneousFamily S Z p' m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_loc_13884, -⟩ :=
    auxiliary_arithmetic_condition_holds
  obtain ⟨B, hB, hW⟩ := int_109
  exact ⟨B, hB, fun P hP h_loc_24806 => (hW P hP h_loc_24806).imp fun E hE => h_loc_13884 _ Z E p p' hE hp⟩

private theorem smooth_family_permute {S : PrimeCutoffData d n} {Z : σ → residue_measure} {p m : ℝ} (int_109 :
    meromorphic_valuation_condition_2.SmoothHomogeneousFamily S Z p m)
    (hL : ∀ α, Loc (Z α)) (g : configuration_permutation_subgroup) : meromorphic_valuation_condition_2.SmoothHomogeneousFamily S (permute_configuration_1 g Z) p m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_loc_24619, -⟩ := auxiliary_arithmetic_condition_holds
  obtain ⟨B, hB, hW⟩ := int_109
  exact ⟨B, hB, fun P hP h_loc_24806 => (hW P hP h_loc_24806).elim fun E hE => ⟨_, h_loc_24619 _ Z E p hE hL g⟩⟩

private theorem smooth_family_shift {S : PrimeCutoffData d n} {Z Z' : σ → residue_measure} {p m π : ℝ} (int_109 :
    meromorphic_valuation_condition_2.SmoothHomogeneousFamily S Z p m)
    (hZ' : residue_family_comparison_1 Z Z' π) : meromorphic_valuation_condition_2.SmoothHomogeneousFamily S Z' (p + π) m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, residue_pair_value_1, -⟩ := auxiliary_arithmetic_condition_holds
  obtain ⟨B, hB, hW⟩ := int_109
  exact ⟨B, hB, fun P hP h_loc_24806 => (hW P hP h_loc_24806).imp fun E hE => residue_pair_value_1 _ Z Z' E p π hE hZ'⟩

private theorem periodic_submodule_zero (S : PrimeCutoffData d n) (Z : σ → residue_measure) (p m : ℝ) (hm : 0 ≤ m) :
    meromorphic_valuation_condition_2.prime_cutoff_bound S Z 0 0 0 p m := by
  refine ⟨∅, by simpa using hm, fun P hP _ E hE => ?_⟩
  have hζ := (S.local_bound P hP).smul E 0 0 hE.1
  simp only [_root_.smul_zero, MetricCone.zero_smul'] at hζ
  have hr := DenseRationalPlaceSystem.map_to_residue_field_smul_2 P (0 : ℝ≥0) (0 : A.M.F)
  simp only [MetricCone.zero_smul'] at hr
  simp [hζ, hr]

theorem weighted_residue_condition_1.mono (h : K.LargeParameterBounds) {Z : σ → residue_measure} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' : ℝ} {i i' c c' : ℕ} (hy : K.weighted_residue_condition_1 Z a y e i c) (he : e ≤ e') (hi : i' ≤ i)
    (hc : c ≤ c') : K.weighted_residue_condition_1 Z a y e' i' c' :=
  ⟨hy.1.mono h hc, residue_field_condition_holds_1 _ _ _ _ _ _ _ _ _ _ hy.2 he
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) h.analytic_component_size.1.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.first_scale_nonneg)⟩

theorem weighted_residue_condition_1.smul (h : K.LargeParameterBounds) {Z : σ → residue_measure} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (g : configuration_permutation_subgroup) (int_109 : ∀ α, Loc (Z α)) (hy : K.weighted_residue_condition_1 Z a y e i c) :
    K.weighted_residue_condition_1 (permute_configuration_1 g Z) a (g • y) e i c :=
  ⟨hy.1.smul h g, finite_valuation_condition_16 _ _ _ _ _ _ _ g hy.2 (meromorphic_valuation_index_bound K.level a).1 int_109⟩

theorem weighted_residue_condition_1.residue_condition_of_succ (h : K.LargeParameterBounds) {Z Z' : σ → residue_measure} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} {i c : ℕ} (int_109 : residue_family_comparison_1 Z Z' K.π) (hy : K.weighted_residue_condition_1 Z a y e (i + 1) c) :
    K.weighted_residue_condition_1 Z' a y e i c := by
  refine ⟨hy.1, ?_⟩
  have h' := finite_valuation_bound _ _ _ _ _ _ _ Z' K.π hy.2 int_109
  rwa [Nat.cast_succ, add_one_mul, add_sub_cancel_right] at h'

theorem weighted_residue_condition_1.large_parameter_bound_add (h : K.LargeParameterBounds) {Z : σ → residue_measure} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' : ℝ} {i c c' : ℕ} (hy : K.weighted_residue_condition_1 Z a y e i c)
    (hy' : K.weighted_residue_condition_1 Z b y' e' i c') (hc : c + c' ≤ K.Q ^ 60) :
    K.weighted_residue_condition_1 Z (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1) := by
  have hei_109 := hy.1.low h ((Nat.le_add_right c c').trans hc)
  have h_loc_3292 := hy'.1.low h ((Nat.le_add_left c' c).trans hc)
  refine ⟨hy.1.large_parameter_bound_add h hy'.1 hc, residue_field_condition_holds_1 _ _ _ _ _ _ _ _ _ _
    (indexed_valuation_condition_1 _ _ _ _ _ _ _ _ _ _ _ hy.2 hy'.2 hei_109 h_loc_3292) ?_ le_rfl ?_⟩
  · linarith [h.residue_constant_le_one]
  · push_cast
    linarith [h.prime_density_constant.2.1]

theorem weighted_residue_condition_1.local_data_add_nsmul (h : K.LargeParameterBounds) {Z : σ → residue_measure} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (N : ℕ) (hy : K.weighted_residue_condition_1 Z a y e i c) :
    K.weighted_residue_condition_1 Z ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c) := by
  have hrep := meromorphic_valuation_finite_estimate _ _ _ _ _ _ _ (N : ℝ≥0) hy.2
  rw [NNReal.coe_natCast] at hrep
  refine ⟨(hy.1.local_data_add_nsmul h N).mono h (Nat.mul_le_mul_right c N.le_succ),
    residue_field_condition_holds_1 _ _ _ _ _ _ _ _ _ _ hrep le_rfl le_rfl ?_⟩
  have := mul_nonneg (mul_nonneg N.cast_nonneg c.cast_nonneg) h.first_scale_nonneg
  push_cast
  linarith

theorem weighted_residue_condition_1.weighted_residue_smul (h : K.LargeParameterBounds) {Z : σ → residue_measure} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} {i : ℕ} (hs : K.admissible_field_element y) (hy : K.weighted_residue_condition_1 Z a y e i 1) :
    K.weighted_residue_condition_1 Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1 := by
  have hrep := meromorphic_valuation_finite_estimate _ _ _ _ _ _ _ (K.k : ℝ≥0) hy.2
  rw [NNReal.coe_natCast] at hrep
  exact ⟨hs.prime_condition_smul h hy.1.1, hrep⟩

theorem weighted_residue_zero (h : K.LargeParameterBounds) (Z : σ → residue_measure) (i : ℕ) : K.weighted_residue_condition_1 Z 0 0 0 i 0 :=
  ⟨zero_satisfies_parameter_bounds h, periodic_submodule_zero _ _ _ _ (by simp)⟩

theorem weighted_residue_condition_1.mixed_weight_reindex (h : K.LargeParameterBounds) {τ : Type} [Fintype τ] [DecidableEq τ] {f : τ → σ}
    {Z : σ → residue_measure} {a : σ × Fin n → ℝ≥0} {b : τ × Fin n → ℝ≥0} {y : A.M.F} {e : ℝ} {i c : ℕ}
    (hf : Function.Injective f) (hab : ∀ β j, a (f β, j) = b (β, j))
    (ha : ∀ x, x.1 ∉ Set.range f → a x = 0) (hy : K.weighted_residue_condition_1 (Z ∘ f) b y e i c) :
    K.weighted_residue_condition_1 Z a y e i c := by
  have hb : (fun x : τ × Fin n => a (f x.1, x.2)) = b := funext fun x => hab x.1 x.2
  refine ⟨hy.1, indexed_valuation_estimate _ ⟨f, hf⟩ _ _ _ _ _ _ ?_ ha⟩
  change meromorphic_valuation_condition_2.prime_cutoff_bound K.level (Z ∘ f)
      (fun x : τ × Fin n => a (f x.1, x.2)) y e _ _
  rw [hb]
  exact hy.2

theorem weighted_residue_condition_1.rescaled_level_condition (h : K.LargeParameterBounds) {Z : σ → residue_measure} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (hy : K.weighted_residue_condition_1 Z a y e i c) :
    PrimeConfigurations.algebraic_coordinate_polynomial_condition K.level Z y e (i * K.π) (c * K.μ) := by
  have hs := prime_configuration_residue_condition K.level Z Z _ y e _ _ 0 (fun _ => AddMonoidHom.id _) hy.2
    (meromorphic_valuation_index_bound K.level a).1 ⟨∅, by simp, fun _ _ _ => ⟨fun x => ⟨x, rfl⟩, fun _ => rfl⟩⟩
  rwa [add_zero] at hs

theorem smooth_homogeneous_pair (h : K.LargeParameterBounds) {Z Z' : σ → residue_measure} {z : σ → ℝ} (g : configuration_permutation_subgroup)
    (int_109 : modular_profile_condition Z z 0) (hz : ∀ α, K.measure_condition_3 ≤ z α) (hcard : Fintype.card σ ≤ K.Q ^ 15) :
    meromorphic_valuation_condition_2.SmoothHomogeneousFamily K.level Z K.π 0 ∧ meromorphic_valuation_condition_2.SmoothHomogeneousFamily K.level Z (10 * K.π) 0 ∧
      (residue_family_comparison_1 (permute_configuration_1 g Z) Z' K.π → meromorphic_valuation_condition_2.SmoothHomogeneousFamily K.level Z' (10 * K.π) 0) := by
  have hsum : ∑ α, 2 * Real.exp (n * K.level.log_scale - z α) ≤ K.π := calc
    _ ≤ ∑ _α : σ, 2 * Real.exp (n * K.level.log_scale - K.measure_condition_3) :=
        Finset.sum_le_sum fun α _ => by have := hz α; gcongr
    _ = Fintype.card σ * (2 * Real.exp (n * K.level.log_scale - K.measure_condition_3)) := by simp
    _ ≤ 100 * (K.Q : ℝ) ^ 15 * Real.exp (n * K.level.log_scale - K.measure_condition_3) := by
        have hc : (Fintype.card σ : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hcard
        nlinarith [Real.exp_pos (n * K.level.log_scale - K.measure_condition_3), h.q_pow_pos 15]
    _ ≤ (K.Q : ℝ) ^ 60 * Real.exp (n * K.level.log_scale - K.measure_condition_3) := by
        gcongr; exact h.hundred_mul_pow_le_pow (by norm_num)
    _ ≤ K.π := h.analytic_component_size.2.2
  have hπ := h.analytic_component_size.1
  have h₁ : meromorphic_valuation_condition_2.SmoothHomogeneousFamily K.level Z K.π 0 := invariant_siegel_family_mono_2 (valuation_exponential_bound K.level Z z 0
      int_109) (by linarith)
  exact ⟨h₁, invariant_siegel_family_mono_2 h₁ (by linarith),
    fun hZ' => invariant_siegel_family_mono_2 (smooth_family_shift (smooth_family_permute h₁ int_109.1 g) hZ') (by linarith)⟩

theorem weighted_residue_condition_1.large_parameter_comparison (h : K.LargeParameterBounds) {Z : σ → residue_measure} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' : ℝ} {i i' c c' : ℕ} (int_109 : meromorphic_valuation_condition_2.SmoothHomogeneousFamily K.level Z (10 * K.π) 0)
    (hy : K.weighted_residue_condition_1 Z a y e i c) (hy' : K.weighted_residue_condition_1 Z b y' e' i' c') (hi : 10 ≤ i)
    (hi' : 10 ≤ i') (hc : c + c' ≤ K.Q ^ 59) :
    |dist y y' - meromorphic_valuation_condition_2.prime_cutoff_pairing K.level a b| ≤ e + e' + 1 ∧
      |matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation y'.exists_maximal_ideal_of_valuation - meromorphic_valuation_condition_2.paired_residue_bound K.level (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
        e * meromorphic_valuation_condition_2.prime_cutoff_pairing K.level b 0 + e' * (meromorphic_valuation_condition_2.prime_cutoff_pairing K.level a 0 + 2 *
            e) + 1 ∧
      |isi_100 y.exists_maximal_ideal_of_valuation - meromorphic_valuation_condition_2.prime_cutoff_pairing K.level a 0| ≤ e ∧ |y.mul_volume_ball_le_lintegral_of_circle_average| ≤ e ∧
          meromorphic_valuation_condition_2.prime_cutoff_pairing K.level a a = 0 := by
  have hμ := h.first_scale_nonneg
  have h_le_6738 : c + c' ≤ K.Q ^ 60 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [h.hundred_le_Q]) (by norm_num))
  have h_loc_2028 : (c : ℝ) * K.μ + c' * K.μ + 0 + K.level.residue_scale < K.level.finite_place_sum_bound.card := by
    refine h.lt_level_place_card ?_
    have h_loc_16502 : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have hQ := h.hundred_mul_pow_le_pow (i := 59) (j := 60) (by norm_num)
    push_cast at h_loc_16502
    nlinarith [h.prime_density_constant.2.1, h.one_le_scale_pow_1 59]
  have h_loc_15417 : (c : ℝ) * K.μ + 0 < K.level.finite_place_sum_bound.card := by
    nlinarith [h.prime_density_constant.1, c'.cast_nonneg (α := ℝ)]
  have h_loc_10975 : (c' : ℝ) * K.μ + 0 < K.level.finite_place_sum_bound.card := by
    nlinarith [h.prime_density_constant.1, c.cast_nonneg (α := ℝ)]
  have hei_109 := hy.1.low h ((Nat.le_add_right c c').trans h_le_6738)
  have h_loc_3292 := hy'.1.low h ((Nat.le_add_left c' c).trans h_le_6738)
  have hp : ∀ j : ℕ, 10 ≤ j → 10 * K.π ≤ j * K.π := fun j hj =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h.analytic_component_size.1.le
  have r : meromorphic_valuation_condition_2.prime_cutoff_bound K.level Z a y e (10 * K.π) (c * K.μ) :=
    residue_field_condition_holds_1 _ _ _ _ _ _ _ _ _ _ hy.2 le_rfl (hp i hi) le_rfl
  have r' : meromorphic_valuation_condition_2.prime_cutoff_bound K.level Z b y' e' (10 * K.π) (c' * K.μ) :=
    residue_field_condition_holds_1 _ _ _ _ _ _ _ _ _ _ hy'.2 le_rfl (hp i' hi') le_rfl
  have hD := finite_index_bound_25 _ _ _ _ _ _ _ _ _ _ _ _ r r' hei_109 h_loc_3292 int_109 h_loc_2028
  have hI := valuation_index_reduction _ _ _ _ _ _ _ _ _ _ _ _ r r' hei_109 h_loc_3292 int_109 h_loc_2028
  have hN := meromorphic_valuation_criterion _ _ _ _ _ _ _ _ r int_109 h_loc_15417
  have hN' := meromorphic_valuation_criterion _ _ _ _ _ _ _ _ r' int_109 h_loc_10975
  have trace_bound_of_entry_bounds := h.residue_constant_le_one
  have h_loc_4960 : 0 ≤ K.level.residue_constant_2 := Real.sqrt_nonneg _
  have lie_bracket_eq_zero_of_ne : 0 ≤ e' := (abs_nonneg _).trans hN'.2.2
  have hny : isi_100 y ≤ meromorphic_valuation_condition_2.prime_cutoff_pairing K.level a 0 + e := by linarith [(abs_le.1 hN.1).2]
  refine ⟨hD.1.trans
      (by linarith), hI.trans ?_, hN.2.1, hN.2.2,
      by simp [meromorphic_valuation_condition_2.prime_cutoff_pairing, meromorphic_valuation_condition_2.paired_residue_bound]⟩
  nlinarith [mul_le_mul_of_nonneg_left hny lie_bracket_eq_zero_of_ne]

end LevelParameters

end ExplicitBounds_1.RationalUltrascale
