import P.SumExtendMul_M90801
import P.FinsumOverFiberEqBaseAddIte_M38777
import P.FilteredGeneratorVanishing_M46515

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem scale_separation_bound (h : K.LargeParameterBounds) {ℓ N X₀ h_arg_14502 : ℝ} (hN : 1 ≤ N)
    (h_loc_11491 : ℓ ≤ K.prime_sum_constant_3) (h_le_5730 : 0 ≤ X₀)
    (h_arg_4140 : K.prime_sum_constant_3 * X₀ ≤ (K.Q : ℝ) ^ 8 * K.prime_sum_constant * K.J / 2) (h_le_5304 : 0 ≤ h_arg_14502)
    (h_arg_12152 : h_arg_14502 ≤ N * (K.Q * K.prime_sum_constant)) :
    ℓ * (N * K.number_field_rank_parameter 50 * X₀ + K.number_field_rank_parameter 60 * (h_arg_14502 + 2 * (N * K.number_field_rank_parameter 50)) + 1) ≤
      N * ((K.number_field_rank_parameter 9 - 2 * K.number_field_rank_parameter 10) * K.prime_sum_constant * K.J) := by
  have blo_104 := h.scale_j_pos
  have homogeneous_pred := h.prime_constant_pos
  have lie_103 : 0 ≤ N := zero_le_one.trans hN
  set P := N * (K.prime_sum_constant * K.J) with hP
  have hP0 : 0 ≤ P := by positivity
  have h_loc_10333 : (K.Q : ℝ) ^ 8 * K.number_field_rank_parameter 50 = K.number_field_rank_parameter 42 := h.pow_mul_log_bound_shift rfl
  have h_loc_19638 : (K.Q : ℝ) ^ 31 * K.number_field_rank_parameter 73 = K.number_field_rank_parameter 42 := h.pow_mul_log_bound_shift rfl
  have eL : K.prime_sum_constant_3 * K.number_field_rank_parameter 60 = K.number_field_rank_parameter 73 * K.J := K.log_bound_shift_identity 60
  have h_le_4474 := (h.log_scale_pos 50).le
  have h_le_2297 := (h.log_scale_pos 60).le
  have b₁ : ℓ * (N * K.number_field_rank_parameter 50 * X₀) ≤ K.number_field_rank_parameter 42 * P / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.prime_sum_constant * K.J / 2 :=
      (mul_le_mul_of_nonneg_right h_loc_11491 h_le_5730).trans h_arg_4140
    calc ℓ * (N * K.number_field_rank_parameter 50 * X₀) = N * K.number_field_rank_parameter 50 * (ℓ * X₀) := by ring
      _ ≤ N * K.number_field_rank_parameter 50 * ((K.Q : ℝ) ^ 8 * K.prime_sum_constant * K.J / 2) :=
        mul_le_mul_of_nonneg_left hX (mul_nonneg lie_103 h_le_4474)
      _ = K.number_field_rank_parameter 42 * P / 2 := by rw [← h_loc_10333]; ring
  have b₂ : ℓ * (K.number_field_rank_parameter 60 * (h_arg_14502 + 2 * (N * K.number_field_rank_parameter 50))) ≤ K.number_field_rank_parameter 42 * P := by
    have h_le_3168 : K.number_field_rank_parameter 50 ≤ K.prime_sum_constant := K.log_bound_zero ▸ h.log_scale_antitone (by norm_num)
    have h_le_3344 : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have := h.hundred_mul_pow_le_pow (i := 1) (j := 31) (by norm_num)
      linarith [h.one_le_scale_q, pow_one (K.Q : ℝ)]
    calc ℓ * (K.number_field_rank_parameter 60 * (h_arg_14502 + 2 * (N * K.number_field_rank_parameter 50)))
        ≤ K.prime_sum_constant_3 * (K.number_field_rank_parameter 60 * (N * (K.Q * K.prime_sum_constant) + 2 * (N * K.prime_sum_constant))) :=
          mul_le_mul h_loc_11491 (mul_le_mul_of_nonneg_left (by nlinarith) h_le_2297)
            (mul_nonneg h_le_2297 (add_nonneg h_le_5304 (mul_nonneg zero_le_two (mul_nonneg lie_103 h_le_4474))))
            h.prime_sum_constant_pos.le
      _ = K.number_field_rank_parameter 73 * ((K.Q : ℝ) + 2) * P := by
          linear_combination (K.Q + 2) * (N * K.prime_sum_constant) * eL
      _ ≤ K.number_field_rank_parameter 73 * (K.Q : ℝ) ^ 31 * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_3344 (h.log_scale_pos 73).le) hP0
      _ = K.number_field_rank_parameter 42 * P := by rw [← h_loc_19638]; ring
  have b₃ : ℓ ≤ K.number_field_rank_parameter 42 * P := by
    have h_loc_1625 : K.prime_sum_constant_3 ≤ K.J := div_le_self blo_104.le (h.one_le_scale_pow_1 13)
    have h1 : 1 ≤ K.number_field_rank_parameter 42 * N * K.prime_sum_constant :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.one_le_number_field_log_bound_of_le_sixty (by norm_num)) hN) h.one_le_prime_sum_constant
    calc ℓ ≤ K.J := h_loc_11491.trans h_loc_1625
      _ ≤ K.number_field_rank_parameter 42 * N * K.prime_sum_constant * K.J := le_mul_of_one_le_left blo_104.le h1
      _ = K.number_field_rank_parameter 42 * P := by ring
  have hm : 2 * K.number_field_rank_parameter 10 + 3 * K.number_field_rank_parameter 42 ≤ K.number_field_rank_parameter 9 := by
    have c₁ := h.hundred_mul_scale_le (i := 9) (j := 10) (by norm_num)
    have c₂ := h.hundred_mul_scale_le (i := 41) (j := 42) (by norm_num)
    have c₃ := h.log_scale_antitone (i := 9) (j := 41) (by norm_num)
    linarith [h.log_scale_pos 10, h.log_scale_pos 42]
  have h_loc_19757 := mul_le_mul_of_nonneg_right hm hP0
  have h_le_2870 := mul_nonneg (h.log_scale_pos 42).le hP0
  clear_value P
  subst hP
  linarith

omit [Fintype ι] [DecidableEq ι] in
private theorem locality_of_coordinate_composition {σ : Type} [Finite σ] (Z : σ → residue_measure) (int_109 : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  have := Fintype.ofFinite σ
  (PrimeLocalAnalysis.Loc.wei_100 int_109).comp f

omit [Fintype ι] [DecidableEq ι] in
private theorem coordinate_fraction_congr (z : ι → ℤ) (E : NormalizedWeightCoordinates dep → residue_measure) (α : NormalizedWeightCoordinates dep) (ω : characteristic_locus) :
    G.exists_fraction_of_adjoin_eq dep z E α ω = G.exists_fraction_of_adjoin_eq dep z (fun α' => E α' ω) α := by
  rcases α with ⟨β, _ | _⟩ <;> rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem normalized_coordinates_mem_adjoin (z : ι → ℤ) (E : NormalizedWeightCoordinates dep → residue_measure) :
    G.exists_fraction_of_adjoin_eq dep z E = fun α ω => G.exists_fraction_of_adjoin_eq dep z (fun α' => E α' ω) α :=
  funext₂ (coordinate_fraction_congr z E)

omit [Fintype ι] [DecidableEq ι] in
private theorem permute_configuration_commutes (g : configuration_permutation_subgroup) (z : ι → ℤ) (E : NormalizedWeightCoordinates dep → residue_measure) :
    permute_configuration_1 g (G.exists_fraction_of_adjoin_eq dep z E) = G.exists_fraction_of_adjoin_eq dep z (permute_configuration_1 g E) := by
  funext α
  rcases α with ⟨β, _ | _⟩ <;> rfl

namespace PrimePowerLogWindow
variable {R : PrimeMeasureConfiguration K dep τ} {q : Nat.Primes} {m : ℕ}

theorem discrete_log_estimate (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) (hg : PrimePowerLogWindow R q m) :
    normalized_weight_condition K q (R.dis_101 q m) R.valuation_comparison_of_linear_forms (tagged_coordinate_weight K dep ∘ lift_weight_coordinate K dep τ) := by
  intro N s t y hN hst hy
  have exh_100 := Real.log_natCast_nonneg (q : ℕ)
  have hℓ : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := mul_nonneg m.cast_nonneg exh_100
  have h_loc_11491 : (m : ℝ) * Real.log (q : ℕ) ≤ K.prime_sum_constant_3 := hg.hi.trans (by linarith [h.degree_cost_le_iterate.1])
  obtain ⟨a, h_arg_440, h_arg_9391, h_arg_2058, h_arg_12971⟩ :=
    exists_lifted_coordinate_weights h hs N s t (m * Real.log (q : ℕ)) hst hg.lo
  have hya : K.weighted_residue_condition_1 R.Z a y (N * K.number_field_rank_parameter 50) 10 (K.Q ^ 10) :=
    hy.mixed_weight_reindex h (lift_weight_coordinate_injective hs) h_arg_440 h_arg_9391
  have extended_function_family := (K.smooth_homogeneous_pair h (Z' := R.Z) 1 R.finite_index_condition_3 (fun x => (tagged_coordinate_size_and_weight h x).2)
    (coordinate_card_bounds h hs).1).2.1
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have := h.hundred_mul_pow_le_pow_1 (i := 10) (j := 59) (by norm_num)
    have := h.one_le_scale_pow 10
    omega
  have hip := (abs_le.1 (hya.large_parameter_comparison h extended_function_family R.representation_data le_rfl (by norm_num) hc).2.1).1
  have h_loc_9018 := ((A.pl q).pairing_le_and_dist_sq_le y ((m : ℝ≥0) • R.y₀)).1
  rw [Mri_100.filtration_value_smul, MetricCone.matrix_family_bilinear_form_smul_right, NNReal.coe_natCast] at h_loc_9018
  have hlo_101 := scale_separation_bound h (Nat.one_le_cast.2 hN) h_loc_11491 (X₀ := meromorphic_valuation_condition_2.prime_cutoff_pairing K.level
      (extend_weight_by_zero K dep τ) 0)
    (Real.sqrt_nonneg _) (extended_weight_sum_le h hs) (h_arg_14502 := meromorphic_valuation_condition_2.prime_cutoff_pairing
        K.level a 0)
    (Real.sqrt_nonneg _) h_arg_2058
  have := mul_le_mul_of_nonneg_left h_loc_9018 exh_100
  have := mul_le_mul_of_nonneg_left (neg_le_sub_iff_le_add.1 hip) hℓ
  unfold PrimeMeasureConfiguration.dis_101
  linarith

theorem residue_index_log_bound (h : K.LargeParameterBounds) (hs : BoundedGeneratorDepths K dep τ) (hg : PrimePowerLogWindow R q m) :
    modular_profile_hypothesis K q (fun l => m * residue_index_1 K τ l) (R.dis_101 q m) R.valuation_comparison_of_linear_forms := by
  obtain ⟨-, -, -, -, h_arg_6218, -, -, -, -, h_arg_14450, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_loc_15387,
    h_arg_12723, -, -, -, -, -⟩ := auxiliary_arithmetic_condition_holds
  rintro z ⟨y, hy, rfl⟩
  obtain ⟨growth_coordinate_locus, h_arg_9809, h_loc_13903⟩ := hg.prime_power_condition_of_log_window h hs
  have int_109 : ∀ α, Loc (R.Z α) := R.finite_index_condition_3.1
  have hπ := h.analytic_component_size.1
  have h_loc_3615 : endpoint_condition (fun β : FilteredNilpotentGenerators dep => (.inr (β, false) : residue_data K dep))
      fun β => .inr (β, true) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have h_loc_7044 : ∀ β : FilteredNilpotentGenerators dep, |((y (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℤ) : ℝ)| *
      Real.exp (tagged_coordinate_weight K dep (.inr (β, true)) + K.measure_condition_3) ≤
        Real.exp (tagged_coordinate_weight K dep (.inr (β, false))) := by
    intro β
    calc |((y (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β) : ℤ) : ℝ)| * Real.exp (K.measure_condition_3 + K.measure_condition_3)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.measure_condition_3 + K.measure_condition_3) :=
          mul_le_mul_of_nonneg_right (hy _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.measure_condition_3) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp K.scale_parameter := Real.exp_le_exp.2 h.degree_cost_le_iterate.2.2.2.1
  obtain ⟨inv_mem_and_exists_lift, h_lt_1137⟩ := h.modular_profile_interpolation (fun β => y (G.FilteredNilpotentGenerators.matrix_evaluations_eq_on_domain β)) h_loc_3615
    hs.card_filtered_generators_le R.finite_index_condition_3 h_loc_7044
  change residue_family_comparison_1 _ (induced_residue_map (translate_residue_function K dep y) R.Z) _ at h_lt_1137
  have h_loc_648 : residue_family_comparison_1 (permute_configuration_1 inv_mem_and_exists_lift (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) (K.π / 4) := by
    have := h_arg_6218 _ _ _ h_lt_1137 fun (x : prime_residue_space_1 K dep) v => v (.inl x)
    simp only [induced_residue_map, extension_apply_left] at this
    exact this
  have h_loc_999 : dist (inv_mem_and_exists_lift • R.dis_101 q m) (R.dis_101 q m) ≤ m * (3 * K.number_field_rank_parameter 60) :=
    hg.discrete_coordinate_log_bound h hs inv_mem_and_exists_lift (h_loc_648.trans (by linarith))
  refine ⟨growth_coordinate_locus⁻¹ * inv_mem_and_exists_lift * growth_coordinate_locus, ?_, ?_⟩
  ·
    set Λ := R.dis_101 q m
    have hdist : dist ((growth_coordinate_locus⁻¹ * inv_mem_and_exists_lift * growth_coordinate_locus) • Λ) Λ ≤ 2 * dist (growth_coordinate_locus • Λ) Λ + dist (inv_mem_and_exists_lift • Λ) Λ := by
      calc dist ((growth_coordinate_locus⁻¹ * inv_mem_and_exists_lift * growth_coordinate_locus) • Λ) Λ = dist (inv_mem_and_exists_lift • growth_coordinate_locus • Λ) (growth_coordinate_locus • Λ) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul growth_coordinate_locus, smul_inv_smul]
        _ ≤ dist (inv_mem_and_exists_lift • growth_coordinate_locus • Λ) (inv_mem_and_exists_lift • Λ) + dist (inv_mem_and_exists_lift • Λ) Λ + dist Λ (growth_coordinate_locus • Λ) :=
            dist_triangle4 _ _ _ _
        _ = 2 * dist (growth_coordinate_locus • Λ) Λ + dist (inv_mem_and_exists_lift • Λ) Λ := by
            rw [_root_.dist_smul, dist_comm Λ]; ring
    have h_le_3717 : (m : ℝ) * Real.log (q : ℕ) ≤ K.prime_sum_constant_3 :=
      hg.hi.trans (by linarith [h.degree_cost_le_iterate.1])
    have h_loc_8636 : K.prime_sum_constant_3 * ((K.Q : ℝ) ^ 2 * K.prime_sum_constant) = K.number_field_rank_parameter 11 * K.J := by
      have h1 := K.log_bound_shift_identity 0
      have h2 : (K.Q : ℝ) ^ 2 * K.number_field_rank_parameter 13 = K.number_field_rank_parameter 11 := h.pow_mul_log_bound_shift rfl
      rw [K.log_bound_zero] at h1
      linear_combination (K.Q : ℝ) ^ 2 * h1 + K.J * h2
    have h_loc_19638 := K.log_bound_shift_identity 60
    have h_le_1325 : K.number_field_rank_parameter 73 ≤ K.number_field_rank_parameter 11 := h.log_scale_antitone (by norm_num)
    have h_loc_5274 : 100 * K.number_field_rank_parameter 11 ≤ K.number_field_rank_parameter 10 := h.hundred_mul_scale_le (by norm_num)
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.prime_sum_constant) + 3 * K.number_field_rank_parameter 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (h.q_pow_pos 2).le h.prime_constant_pos.le))
        (mul_nonneg (by norm_num) (h.log_scale_pos 60).le)
    calc Real.log (q : ℕ) * dist ((growth_coordinate_locus⁻¹ * inv_mem_and_exists_lift * growth_coordinate_locus) • Λ) Λ
        ≤ Real.log (q : ℕ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.prime_sum_constant)) +
            m * (3 * K.number_field_rank_parameter 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) (Real.log_natCast_nonneg _)
      _ = (m * Real.log (q : ℕ)) * (4 * ((K.Q : ℝ) ^ 2 * K.prime_sum_constant) + 3 * K.number_field_rank_parameter 60) := by
          ring
      _ ≤ K.prime_sum_constant_3 * (4 * ((K.Q : ℝ) ^ 2 * K.prime_sum_constant) + 3 * K.number_field_rank_parameter 60) :=
          mul_le_mul_of_nonneg_right h_le_3717 hB
      _ = (4 * K.number_field_rank_parameter 11 + 3 * K.number_field_rank_parameter 73) * K.J := by
          linear_combination 4 * h_loc_8636 + 3 * h_loc_19638
      _ ≤ K.number_field_rank_parameter 10 * K.J :=
          mul_le_mul_of_nonneg_right (by linarith [h.log_scale_pos 11]) h.scale_j_pos.le
  ·
    set u : ℤ := ((q : ℕ) : ℤ) ^ m with hu
    have decode_assignment : residue_family_comparison_1 (permute_configuration_1 growth_coordinate_locus R.valuation_comparison_of_linear_forms)
        (fun α ω => truncated_geometric_transform K dep τ u (fun α' => R.Z α' ω) (lift_weight_coordinate K dep τ α)) (K.π / 4) :=
      h_arg_6218 _ _ _ h_arg_9809 fun α v => v (lift_weight_coordinate K dep τ α)
    have h_loc_586 : ∀ α, Loc (permute_configuration_1 growth_coordinate_locus R.valuation_comparison_of_linear_forms α) := fun α => (int_109 _).prime_power_lift_condition_reindex growth_coordinate_locus
    have h_loc_24832 : ∀ α, Loc ((fun α ω => truncated_geometric_transform K dep τ u (fun α' => R.Z α' ω)
        (lift_weight_coordinate K dep τ α) : NormalizedWeightCoordinates dep → residue_measure) α) :=
      fun α => locality_of_coordinate_composition R.Z int_109 fun v => truncated_geometric_transform K dep τ u v (lift_weight_coordinate K dep τ α)
    have E2 := h_arg_14450 _ _ _ inv_mem_and_exists_lift h_loc_586 h_loc_24832 decode_assignment
    have finitary_prime_condition : residue_family_comparison_1 (permute_configuration_1 inv_mem_and_exists_lift
        fun α ω => truncated_geometric_transform K dep τ u (fun α' => R.Z α' ω) (lift_weight_coordinate K dep τ α))
        (fun α ω => truncated_geometric_transform K dep τ u (translate_residue_function K dep y fun α' => R.Z α' ω) (lift_weight_coordinate K dep τ α))
        (K.π / 4) :=
      h_arg_6218 _ _ _ h_lt_1137 fun α v => truncated_geometric_transform K dep τ u v (lift_weight_coordinate K dep τ α)
    have integral_polynomial_hypothesis : (fun α (ω : characteristic_locus) => truncated_geometric_transform K dep τ u (translate_residue_function K dep y fun α' => R.Z α' ω)
          (lift_weight_coordinate K dep τ α)) =
        G.exists_fraction_of_adjoin_eq dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * residue_index_1 K τ l))
          (fun α ω => truncated_geometric_transform K dep τ u (fun α' => R.Z α' ω) (lift_weight_coordinate K dep τ α)) := by
      funext α ω
      rw [coordinate_fraction_congr]
      simp only [pow_mul, ← hu]
      exact congrFun (truncated_transform_comp_lift hs u y fun α' => R.Z α' ω) α
    rw [integral_polynomial_hypothesis] at finitary_prime_condition
    have E6 := h_arg_6218 _ _ _ (h_loc_15387 _ _ _ decode_assignment) fun α v =>
      G.exists_fraction_of_adjoin_eq dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * residue_index_1 K τ l)) v α
    rw [← normalized_coordinates_mem_adjoin, ← normalized_coordinates_mem_adjoin] at E6
    have T := h_arg_12723 _ _ _ _ _ (h_arg_12723 _ _ _ _ _ E2 finitary_prime_condition) E6
    have h_loc_6666 : ∀ α, Loc (permute_configuration_1 inv_mem_and_exists_lift (permute_configuration_1 growth_coordinate_locus R.valuation_comparison_of_linear_forms) α) :=
        fun α => ((int_109 _).prime_power_lift_condition_reindex growth_coordinate_locus).prime_power_lift_condition_reindex inv_mem_and_exists_lift
    have h_loc_20345 : ∀ α, Loc (G.exists_fraction_of_adjoin_eq dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * residue_index_1 K τ l))
        (permute_configuration_1 growth_coordinate_locus R.valuation_comparison_of_linear_forms) α) := by
      intro α
      rw [normalized_coordinates_mem_adjoin]
      exact locality_of_coordinate_composition (permute_configuration_1 growth_coordinate_locus R.valuation_comparison_of_linear_forms) h_loc_586 fun v =>
        G.exists_fraction_of_adjoin_eq dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * residue_index_1 K τ l)) v α
    have E7 := h_arg_14450 _ _ _ growth_coordinate_locus⁻¹ h_loc_6666 h_loc_20345 T
    have hInv : permute_configuration_1 growth_coordinate_locus⁻¹ (permute_configuration_1 growth_coordinate_locus R.valuation_comparison_of_linear_forms) = R.valuation_comparison_of_linear_forms := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : permute_configuration_1 (growth_coordinate_locus⁻¹ * inv_mem_and_exists_lift * growth_coordinate_locus) R.valuation_comparison_of_linear_forms = permute_configuration_1 growth_coordinate_locus⁻¹ (permute_configuration_1 inv_mem_and_exists_lift (permute_configuration_1 growth_coordinate_locus
        R.valuation_comparison_of_linear_forms)) := by
      rw [hComp, hComp]
    rw [permute_configuration_commutes, hInv, ← hH] at E7
    exact E7.trans (by linarith)

end PrimePowerLogWindow

end ExplicitBounds_1.RationalUltrascale
