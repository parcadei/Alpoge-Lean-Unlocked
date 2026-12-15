module
public import P.EventuallyAvoidSmallDivisors_M74735
public import P.CoprimeSumHypotheses_M25581
public import P.EvalAppendRenameRight_M50171
public import P.CoprimeSumHypotheses_M59837
public import P.EventuallyAvoidSmallDivisors_M86183
public import P.ResidueDerivationData_M13863

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.polynomial_point_condition
variable [w_arith.Pri_100.Ari_100]
open MetricCone
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.w_arith.Pri_100.scale_separation_estimates (hn : 0 < n) (κ : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] (h_ne_zero_218 : κ + 3 ≤ w_arith.Pri_100.Ari_100.al) : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, √(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) / (16 * √n * √(w_arith.Pri_100.hom_200 s)) ≤ 1 / 16 ∧
    12 * (w_arith.Pri_100.hom_200 s) ^ κ ≤ lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam * (√(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) / (16 * √n * √(w_arith.Pri_100.hom_200 s))) ∧ (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) ≤ 1 / √(w_arith.Pri_100.hom_200 s) := by
  filter_upwards [w_arith.Pri_100.eventually_number_field_approximation,
    w_arith.Pri_100.eventually_half_inv_le_sqrt_and_sqrt_le_inv,
    w_arith.Pri_100.aeval_bind_of_aeval_eq (768 * √n) (κ + 2) (w_arith.Pri_100.sqrt_bound_le_family_parameter n) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_scale_bounds] with s hw ⟨w₁, w₂⟩ hl ⟨ht, core_of_structural_hypotheses, _⟩
  clear h_ne_zero_218
  have hn' : 1 ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have ht' : 1 ≤ √(w_arith.Pri_100.hom_200 s) := Real.one_le_sqrt.2 (by linarith)
  have ht₀ : 0 < (w_arith.Pri_100.hom_200 s) := by linarith
  have hst : √(w_arith.Pri_100.hom_200 s) ≤ (w_arith.Pri_100.hom_200 s) := Real.sqrt_le_iff.2 ⟨ht₀.le, by nlinarith⟩
  have hinv : (w_arith.Pri_100.hom_200 s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · calc 12 * (w_arith.Pri_100.hom_200 s) ^ κ = 768 * √n * (w_arith.Pri_100.hom_200 s) ^ (κ + 2) / 2 * ((w_arith.Pri_100.hom_200 s)⁻¹ / 2 / (16 * √n * (w_arith.Pri_100.hom_200 s))) := by field_simp; ring
      _ ≤ s.lam / 2 * (√(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) / (16 * √n * √(w_arith.Pri_100.hom_200 s))) := by
          have : 0 ≤ s.lam := by linarith
          gcongr
      _ ≤ _ := by gcongr; exact hw.lower_scale_ge
  · calc (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) = (w_arith.Pri_100.hom_200 s)⁻¹ * (w_arith.Pri_100.hom_200 s)⁻¹ := sq _
      _ ≤ 1 * (w_arith.Pri_100.hom_200 s)⁻¹ := by gcongr
      _ ≤ 1 / √(w_arith.Pri_100.hom_200 s) := by rw [one_mul, one_div]; gcongr
structure _root_.w_arith.Pri_100.ResidueDerivationData (d : SubspaceDegree A) {s : Sc} (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : characteristic_locus → ℤ
  Y : characteristic_locus → ℤ
  location : Loc X
  local_data : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  left_is_rat : IsRat d y₁ ((w_arith.Pri_100.hom_200 s) + 1) D₁
  right_is_rat : IsRat d y₂ ((w_arith.Pri_100.hom_200 s) + 1) D₂
  iterate_upper_bound_add : w_arith.Pri_100.CompatibleReductionLift 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.EquivariantPeriodMap j α) X
  lift₂ : w_arith.Pri_100.CompatibleReductionLift 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → residue_coordinate_space
  E₁ : ∀ p : TupleClosureAxioms C₀ s.J, characteristic_locus → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : TupleClosureAxioms C₀ s.J, characteristic_locus → ZMod ((p.1 : ℕ) ^ n)
  eventually_norm_sub_fderiv_le_second_variable : ∀ p, siegel_uniformization_1 (exi_114 (E₁ p) (E₂ p))
  hat : ∀ p v, prime_power_residue_family_condition s (homogeneous_gluing_base_change (E₁ p) (E₂ p) (prime_ideal_extension_step k v)) (prime_power_lift_condition_reindex (g v) X) ∧ prime_power_residue_family_condition s (E₂ p) (prime_power_lift_condition_reindex (g v) Y)
abbrev _root_.w_arith.Pri_100.ResidueDerivationData.x {s : Sc} {𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : w_arith.Pri_100.ResidueDerivationData d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : TupleClosureAxioms C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := scaled_pair_sum (𝒮 p).T j α (homogeneous_gluing_base_change (U.E₁ p) (U.E₂ p) (prime_ideal_extension_step k v)) (U.E₂ p)
variable (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.w_arith.Pri_100.eventually_residue_bound_five
    [w_arith.Pri_100.has_normalized_inverse_data (C : ℝ)] : ∃ C' : ℕ, C' = 5 ∧ (∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ)
    (U : w_arith.Pri_100.ResidueDerivationData d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
    ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.type_a_weight_parity_condition (z v)) ∧ (∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).mul_volume_ball_le_lintegral_of_circle_average| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam * (D₁ + D₂ + s.lam ^ C')) ∧
      hol_101 (ε₁ + ε₂ + s.inu_100 1) fun p => ∀ v,
        dist (A.map_105 p.1 (z v)) ((𝒮 p).exi_102 (U.x p v)) ≤ lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 3) := by
  obtain ⟨C', h_arg_5657, outside_exceptional_primes⟩ := w_arith.Pri_100.eventually_exists_scaled_residue_approximation hA h₀
  refine ⟨C', by omega, ?_⟩
  filter_upwards [outside_exceptional_primes,
    w_arith.Pri_100.eventually_number_field_approximation,
    w_arith.Pri_100.eventually_le_scale_parameter 0 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))] with s outside_exceptional_primes hw hl 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα h_le_6526 h_loc_679
  clear h_arg_5657
  obtain ⟨z, R, fin, int, hR, mean, hD, mab_100⟩ := outside_exceptional_primes _ _ _ _ U.left_is_rat U.right_is_rat h_le_6526 h_loc_679
  refine ⟨fun v => U.g v • z, R, fun v => fin.aeval_preserves_congruence _, fun v => scale_radius_one_iff.1
    ((filtration_conditions_smul (U.g v)).2 (scale_radius_one_iff.2 int)), hR, fun v => by rwa [(smul_preserves_invariants _ _).2], ?_, ?_⟩
  · exact sum_le_card_mul_const fun v => (d.degree_invariant_of_weight_parity (U.g v) fin).trans_le hD
  · refine ((U.iterate_upper_bound_add.eve_100 U.lift₂).eve_100 mab_100).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [map_to_residue_field_smul]
    refine scaled_pair_sum_estimate (𝒮 p) hj hα U.location U.local_data (fun E E' hE hle_121 => ?_) _ (U.hat p v).1 (U.hat p v).2
    rw [scaled_pair_sum, EquivariantResidueModel.map_nnreal_smul, EquivariantResidueModel.map_pair_add]
    refine (h₃ _ _).trans ?_
    have : 0 ≤ lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam := by linarith [hw.lower_scale_ge]
    gcongr
    exacts [h₁ E hE, h₂ E' hle_121]
theorem _root_.w_arith.Pri_100.exists_eventual_residue_bound (C₁ : ℝ)
    [w_arith.Pri_100.has_normalized_inverse_data (C₁ : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C : ℝ)] : ∃ C' : ℕ, C' = 21 ∧ (∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : w_arith.Pri_100.ResidueDerivationData d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (isi_100 h * (∑ v, a v - isi_100 h))) ∧
      hol_101 (ε₁ + ε₂ + 3 * s.inu_100 1) fun p => (∀ v, k * |a v - isi_100 (U.x p v)| ≤ k * (lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.map_105 p.1 h) ((𝒮 p).exi_102 (int_109 p.1 (prime_ideal_extension_step k) (U.x p) Q)) ≤ k * (lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 6)) := by
  obtain ⟨c₁, h_arg_5657, outside_exceptional_primes⟩ := w_arith.Pri_100.eventually_residue_bound_five (n := n) hA h₀
  obtain ⟨c₂, h_arg_1518, h_loc_19600⟩ := w_arith.Pri_100.uniform_measure_of_box_bounds hA 2
  refine ⟨c₁ + c₂ + 1, by omega, ?_⟩
  filter_upwards [outside_exceptional_primes,
    h_loc_19600,
    w_arith.Pri_100.differential_family_estimate_3 (n := n) hA h₀ C₁,
    w_arith.Pri_100.eventually_number_field_approximation,
    w_arith.Pri_100.eventually_mul_pow_le_scale 1 c₁ (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_mul_pow_le_scale 2 2 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_scale_bounds,
    w_arith.Pri_100.eventually_le_scale_parameter 4 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))]
    with s outside_exceptional_primes h_loc_19600 h_loc_10644 hw hc₁ h_le_2898 ⟨_, _, h_le_2706⟩ hl 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk exists_compatible_local_transform hQ exh_100 hα h_le_6526 h_loc_679
  clear h_arg_5657 h_arg_1518
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have blo_104 : 1 ≤ s.J := by linarith
  have hl₁ : 1 ≤ s.lam := by linarith
  have hlo : 1 ≤ lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam := by linarith [hw.lower_scale_ge]
  have hJ₁ : s.J ≤ s.J ^ 2 := le_self_pow₀ blo_104 two_ne_zero
  have h_le_547 : s.J ^ 2 / 2 ≤ s.J ^ 3 := (half_le_self (sq_nonneg _)).trans (pow_le_pow_right₀ blo_104 (by norm_num))
  obtain ⟨z, R, hf, hz, hR, mean, hD, mab_100⟩ := outside_exceptional_primes 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (h_le_6526.trans h_le_547) (h_loc_679.trans h_le_547)
  obtain ⟨h_loc_21451, log_height_rat_cast_le_1⟩ := uniform_box_coordinate_bound hA hf hz hQ mean
  have h_loc_19600 := h_loc_19600 (integral_tuple_of_filtration z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl
    (exists_compatible_local_transform.trans (le_self_pow₀ hl₁ two_ne_zero)) hR
  have h_loc_10644 := h_loc_10644 𝒮 z R Q hf hz hQ exists_compatible_local_transform hR exh_100 (hD.trans <|
    calc k * (lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam * (D₁ + D₂ + s.lam ^ c₁)) ≤ k * (lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam * (2 * s.J ^ 2)) := by
          gcongr; linarith
      _ ≤ s.lam * (s.lam * (2 * s.J ^ 2)) := by gcongr; exact hw.lo_le
      _ = 2 * s.lam ^ 2 * s.J ^ 2 := by ring
      _ ≤ s.J ^ 2 * s.J ^ 2 := by gcongr; linarith
      _ = s.J ^ 4 := by ring)
  refine ⟨_, fun v => isi_100 (z v).exists_maximal_ideal_of_valuation, log_height_rat_cast_le_1.mono ?_ (h_loc_19600.trans ?_),
    (mab_100.eve_100 h_loc_10644).mono (by linarith) fun p ⟨h₁, h₂⟩ => ⟨fun v => ?_, ?_⟩⟩
  · calc (k : ℝ) * R + 2 * k ≤ s.lam * s.lam ^ 2 + 2 * s.lam ^ 3 := by
          gcongr; exact exists_compatible_local_transform.trans (le_self_pow₀ hl₁ three_ne_zero)
      _ = 3 * s.lam ^ 3 := by ring
      _ ≤ s.lam * s.lam ^ 3 := by gcongr; linarith
      _ = s.lam ^ 4 := by ring
  · have one : 1 ≤ k * lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
    have h₂ : s.lam ^ c₂ ≤ k * lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam * s.lam ^ c₂ := le_mul_of_one_le_left (by positivity) one
    have h₃ := mul_le_mul_of_nonneg_left (add_powers_le_large_power (show 2 ≤ s.lam by linarith) c₁ c₂) (zero_le_one.trans one)
    change ∑ v, d.D (z v) + Real.log Q * (_ * (∑ v, isi_100 (z v).exists_maximal_ideal_of_valuation - _)) + _ ≤ _
    linarith
  · have := (equivariant_residue_estimate (𝒮 p) _ _).trans ((residue_distance_bound p.1 _ _).trans (add_le_add (mean v) (h₁ v)))
    gcongr
    linarith
  · linarith [(residue_distance_bound p.1 _ _).trans (add_le_add h_loc_21451 (h₂ (U.x p))), sum_le_card_mul_const h₁]
theorem _root_.w_arith.Pri_100.exists_eventual_measure_bound (C₁ : ℝ) (κ : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₁ : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C : ℝ)] (h_ne_zero_218 : κ + 3 ≤ w_arith.Pri_100.Ari_100.al) : ∃ C' : ℕ, C' = 21 ∧ (∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : w_arith.Pri_100.ResidueDerivationData d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * (w_arith.Pri_100.hom_200 s) ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) / (16 * √n * √(w_arith.Pri_100.hom_200 s)) →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + (w_arith.Pri_100.finsum_over_fiber_eq_base_add_ite s) * Real.log Q + s.lam ^ C') ∧
      hol_101 (ε₁ + ε₂ + 3 * s.inu_100 1) fun p => dist (A.map_105 p.1 w) ((𝒮 p).exi_102
        ((𝒮 p).T.EquivariantPeriodMap j (α - 1 / k) (homogeneous_gluing_base_change (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.EquivariantPeriodMap j (1 / k) (U.E₂ p))) ≤
        ε₁ + ε₂ + 12 * s.inu_100 1 + 2 * (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) * √(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) / k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, rfl, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C', h_arg_5657, hme_108⟩ := w_arith.Pri_100.exists_eventual_residue_bound (n := n) hA h₀ C₁
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hme_108,
    w_arith.Pri_100.scale_separation_estimates (n := n) hn κ (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_number_field_approximation,
    w_arith.Pri_100.aeval_bind_of_aeval_eq 2 κ (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_scale_bounds,
    w_arith.Pri_100.eventually_le_scale_parameter 4 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_prime_weight_pos h₀]
    with s hme_108 ⟨b₁, b₂, b₃⟩ hw hκ ⟨ht, _, h_le_2706⟩ hl h_le_6114 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk prime_condition_of_integral_matrix hQ exh_100 hα hα' hε h_le_6526 h_loc_679
  clear h_ne_zero_218 h_arg_5657
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hlo : 1 ≤ lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam := by linarith [hw.lower_scale_ge]
  have one : 1 ≤ k * lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
  have hkp : ∀ p : TupleClosureAxioms C₀ s.J, k ≤ p.1 := fun p => by
    have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
    exact_mod_cast (prime_condition_of_integral_matrix.trans hκ).trans (h_le_2706.trans (this.trans p.2.1))
  obtain ⟨h, a, log_height_rat_cast_le_1, good⟩ := hme_108 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) (prime_condition_of_integral_matrix.trans hκ) hQ exh_100
    ⟨by linarith, hα'⟩ h_le_6526 h_loc_679
  have hti : s.inu_100 1 = s.lam⁻¹ := pow_one _
  have coe : ((((k : ℝ≥0) * scale_tolerance (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam)⁻¹ : ℝ≥0) : ℝ) = (k * lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, scale_tolerance, Real.coe_toNNReal _ (by linarith)]
  refine ⟨_, (log_height_rat_cast_le_1.smul hA ((k : ℝ≥0) * scale_tolerance (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe, inv_mul_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_left (by positivity) one
  ·
    have small : ε₁ + ε₂ + 3 * s.inu_100 1 < 1 := by
      have h₁ : s.lam⁻¹ ≤ 4⁻¹ := by gcongr
      have h₂ := le_mul_of_one_le_left (add_nonneg (exception_bound_nonneg U.iterate_upper_bound_add h_le_6114) (exception_bound_nonneg U.lift₂ h_le_6114)) hk'
      linarith
    obtain ⟨p, ha, hb⟩ := good.weighted_finset_estimate small h_le_6114
    have hβ : k * (lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 6) ≤ lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam * √(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) / (8 * √n * √(w_arith.Pri_100.hom_200 s)) :=
      calc _ = lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam * (k * (ε₁ + ε₂)) + 6 * k := by ring
        _ ≤ lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam * (√(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) / (16 * √n * √(w_arith.Pri_100.hom_200 s))) +
            lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam * (√(det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)) / (16 * √n * √(w_arith.Pri_100.hom_200 s))) :=
            add_le_add (mul_le_mul_of_nonneg_left hε (by linarith)) (by linarith)
        _ = _ := by ring
    have count := scaled_pair_local_tests hw (by linarith) hj hk (hkp p) hα hα' (U.eventually_norm_sub_fderiv_le_second_variable p) Q (𝒮 p).T (by linarith) b₃ hβ ha
      ((equivariant_residue_estimate (𝒮 p) _ _).trans hb)
    rw [coe, inv_mul_le_iff₀ (by linarith), w_arith.Pri_100.finsum_over_fiber_eq_base_add_ite]
    linarith [mul_le_mul_of_nonneg_left count (Real.log_natCast_nonneg Q)]
  · rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2]
    refine dist_inv_smul_le_1 (𝒮 p) hw (by linarith) hj hk (hkp p) hα hα' (U.eventually_norm_sub_fderiv_le_second_variable p) Q (hp.2.trans ?_)
    have : 6 ≤ lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam * (12 * s.inu_100 1) := by
      calc (6 : ℝ) = s.lam / 2 * (12 * s.lam⁻¹) := by field_simp; norm_num
        _ ≤ _ := by rw [hti]; gcongr; exact hw.lower_scale_ge
    rw [mul_assoc, mul_add _ (ε₁ + ε₂)]
    gcongr
end Ari_102.PrimeLocalAnalysis.polynomial_point_condition
