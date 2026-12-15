module

public import P.EventuallyAvoidSmallDivisors_M74735
public import P.CoprimeSumHypotheses_M25581

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.polynomial_point_condition
open MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n C₀ : ℕ}

theorem add_powers_le_large_power {l : ℝ} (hl : 2 ≤ l) (a b : ℕ) : l ^ a + l ^ b ≤ l ^ (a + b + 1) := by
  have ha : l ^ a ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have hb : l ^ b ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h0 : 0 ≤ l ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem sum_le_card_mul_const {k : ℕ} {f : Fin k → ℝ} {c : ℝ} (h : ∀ v, f v ≤ c) : ∑ v, f v ≤ k * c :=
  calc ∑ v, f v ≤ ∑ _v : Fin k, c := Finset.sum_le_sum fun v _ => h v
    _ = k * c := by simp

theorem residue_distance_bound (P : Nat.Primes) (y : A.M.F) (a : (A.res P).M.F) :
    dist (A.map_105 P y.exists_maximal_ideal_of_valuation) a ≤ |y.mul_volume_ball_le_lintegral_of_circle_average| + dist (A.map_105 P y) a := by
  have hc : dist (A.map_105 P y.exists_maximal_ideal_of_valuation) (A.map_105 P y) ≤ |y.mul_volume_ball_le_lintegral_of_circle_average| := by
    calc _ ≤ dist y.exists_maximal_ideal_of_valuation y := dist_map_to_residue_field_le P _ _
      _ = |y.mul_volume_ball_le_lintegral_of_circle_average| := dist_normalized_eq_abs_shift (paired_integrals_unit A) y
  linarith [dist_triangle (A.map_105 P y.exists_maximal_ideal_of_valuation) (A.map_105 P y) a]

theorem equivariant_residue_estimate {P : Nat.Primes} {lam η : ℝ} (S : EquivariantResidueModel (p := P) (A.res P) n lam η)
    (y : A.M.F) (x : S.W.M.F) : |isi_100 y - isi_100 x| ≤ dist (A.map_105 P y) (S.exi_102 x) := by
  rw [← (residue_map_preserves_invariants P y).2, ← (S.projection_preserves_invariants x).2]
  exact abs_integral_test_sub_le_dist _ _

theorem uniform_box_coordinate_bound (hA : UniformBoxBounds d C) {k R Q : ℕ} {z : Fin k → A.M.F} (hf hz) (hQ : 1 ≤ Q)
    (hm : ∀ v, |(z v).mul_volume_ball_le_lintegral_of_circle_average| ≤ 2) :
    let h := (integral_tuple_of_filtration z R hf hz).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))
    |h.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * k ∧ IsRat d h.exists_maximal_ideal_of_valuation (k * R + 2 * k) (d.D h) := by
  intro h
  have off := uniform_criterion_of_avoiding_integers (integral_tuple_of_filtration z R hf hz) (fun _ => rfl) hQ
  have hh : h = (integral_tuple_of_filtration z R hf hz).exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1)) := (weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ off).symm
  have h_loc_21451 : |h.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * k := by
    rw [hh, weighted_atlas_transform.Data_1.projection_weight_eq_sum_1 _ off.1]
    calc |∑ v, (z v).mul_volume_ball_le_lintegral_of_circle_average| ≤ ∑ v, |(z v).mul_volume_ball_le_lintegral_of_circle_average| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ k * 2 := sum_le_card_mul_const hm
      _ = 2 * k := mul_comm _ _
  have hR : filtration_level_condition h (k * R) := by
    have := (scale_radius_one_iff.2 (weighted_atlas_transform.Data_1.integral_filtration_at_infty (integral_tuple_of_filtration z R hf hz).toData_1 off.1)).2
    rw [← hh] at this
    have e : (((integral_tuple_of_filtration z R hf hz).toData_1.arithmetic_compatibility_of_three_comparisons : ℕ) : ℝ) = k * R := by
      simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, integral_tuple_of_filtration, tra_117]
    rwa [e] at this
  refine ⟨h_loc_21451, IsRat.mono (IsRat.exists_maximal_ideal_of_valuation hA (DenseRationalPlaceSystem.weight_parity_transform _ hf _) hR) ?_ le_rfl⟩
  linarith

theorem scale_separation_estimates (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) / (16 * √n * √s.t) ≤ 1 / 16 ∧
    12 * s.t ^ κ ≤ lo s.weight_pairing_of_twisted_conjugacy s.lam * (√(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) / (16 * √n * √s.t)) ∧ s.weight_pairing_of_twisted_conjugacy ≤ 1 / √s.t := by
  filter_upwards [eventually_half_inv_le_sqrt_and_sqrt_le_inv, eventually_scale_bounds, eventually_number_field_approximation, aeval_bind_of_aeval_eq (768 * (n : ℝ)) (κ + 2)] with s hw hp hW hl
  have exc_101 : 0 < s.t := by linarith [hp.1]
  have hsn : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hsn' : √(n : ℝ) ≤ n := by nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  have hst : 1 ≤ √s.t := Real.one_le_sqrt.mpr (by linarith [hp.1])
  have hst' : √s.t ≤ s.t := by nlinarith [Real.mul_self_sqrt exc_101.le]
  have hti : s.t⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp.1
  refine ⟨by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hw.2], ?_, ?_⟩
  · have hD : 16 * √(n : ℝ) * √s.t ≤ 16 * n * s.t := by gcongr
    calc 12 * s.t ^ κ ≤ s.lam / 2 * (s.t⁻¹ / 2 / (16 * n * s.t)) := by
          rw [show s.lam / 2 * (s.t⁻¹ / 2 / (16 * n * s.t)) = s.lam / (64 * n * s.t ^ 2) by
            field_simp; ring, le_div_iff₀ (by positivity)]
          linarith [show 12 * s.t ^ κ * (64 * n * s.t ^ 2) = 768 * n * s.t ^ (κ + 2) by ring]
      _ ≤ lo s.weight_pairing_of_twisted_conjugacy s.lam * (√(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) / (16 * √(n : ℝ) * √s.t)) := by
          gcongr
          all_goals first | exact hW.lower_scale_ge | exact hw.1 | linarith [hW.lower_scale_ge]
  · calc s.weight_pairing_of_twisted_conjugacy = s.t⁻¹ ^ 2 := rfl
      _ ≤ s.t⁻¹ := by nlinarith [inv_nonneg.2 exc_101.le]
      _ ≤ 1 / √s.t := by rw [← one_div]; exact one_div_le_one_div_of_le (by positivity) hst'

structure ResidueDerivationData (d : SubspaceDegree A) {s : Sc} (𝒮 : Inv_100 A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : characteristic_locus → ℤ
  Y : characteristic_locus → ℤ
  location : Loc X
  local_data : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  left_is_rat : IsRat d y₁ (s.t + 1) D₁
  right_is_rat : IsRat d y₂ (s.t + 1) D₂
  iterate_upper_bound_add : CompatibleReductionLift 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.EquivariantPeriodMap j α) X
  lift₂ : CompatibleReductionLift 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → residue_coordinate_space
  E₁ : ∀ p : TupleClosureAxioms C₀ s.J, characteristic_locus → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : TupleClosureAxioms C₀ s.J, characteristic_locus → ZMod ((p.1 : ℕ) ^ n)
  eventually_norm_sub_fderiv_le_second_variable : ∀ p, siegel_uniformization_1 (exi_114 (E₁ p) (E₂ p))
  hat : ∀ p v, prime_power_residue_family_condition s (homogeneous_gluing_base_change (E₁ p) (E₂ p) (prime_ideal_extension_step k v)) (prime_power_lift_condition_reindex (g v) X) ∧ prime_power_residue_family_condition s (E₂ p) (prime_power_lift_condition_reindex (g v) Y)

abbrev ResidueDerivationData.x {s : Sc} {𝒮 : Inv_100 A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : ResidueDerivationData d 𝒮 j k α ε₁ ε₂ D₁ D₂)
    (p : TupleClosureAxioms C₀ s.J) (v : Fin k) : (𝒮 p).W.M.F :=
  scaled_pair_sum (𝒮 p).T j α (homogeneous_gluing_base_change (U.E₁ p) (U.E₂ p) (prime_ideal_extension_step k v)) (U.E₂ p)

private theorem bounded_integral_filtration_smul (g : residue_coordinate_space) {z : A.M.F} {R : ℕ} (h : weighted_atlas_transform.is_bounded_integral_filtration z R) :
    weighted_atlas_transform.is_bounded_integral_filtration (g • z) R := by
  refine ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), ?_, ?_⟩
  · change (A.act.hom g).app Unit (z.step _) = ⊤
    rw [h.2.1]
    exact map_top _
  · change (A.act.hom g).app Unit (z.step _) = ⊥
    rw [h.2.2]
    exact map_bot _

private theorem scale_window_bounds : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, 1 ≤ lo s.weight_pairing_of_twisted_conjugacy s.lam ∧ lo s.weight_pairing_of_twisted_conjugacy s.lam ≤ s.lam := by
  filter_upwards [eventually_number_field_approximation, eventually_scale_bounds] with s hw hp
  exact ⟨by linarith [hw.lower_scale_ge, hp.1, hp.2.1], hw.lo_le⟩

variable (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem eventually_residue_bound_five : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) (j k : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : ResidueDerivationData d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 →
    D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.type_a_weight_parity_condition (z v)) ∧
      (∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).mul_volume_ball_le_lintegral_of_circle_average| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo s.weight_pairing_of_twisted_conjugacy s.lam * (D₁ + D₂ + s.lam ^ C')) ∧
      hol_101 (ε₁ + ε₂ + s.inu_100 1) fun p => ∀ v,
        dist (A.map_105 p.1 (z v)) ((𝒮 p).exi_102 (U.x p v)) ≤ lo s.weight_pairing_of_twisted_conjugacy s.lam * (ε₁ + ε₂) + 3 := by
  obtain ⟨C', hC'⟩ := eventually_exists_uniform_filtration_bound hA h₀
  refine ⟨C', ?_⟩
  filter_upwards [hC', scale_window_bounds] with s hs h_loc_22453
  have hlo : 0 ≤ lo s.weight_pairing_of_twisted_conjugacy s.lam := by linarith [h_loc_22453.1]
  intro 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα h_le_6526 h_loc_679
  obtain ⟨z, R, hf, hz, hR, hm, hD, good⟩ := hs U.y₁ U.y₂ D₁ D₂ U.left_is_rat U.right_is_rat h_le_6526 h_loc_679
  refine ⟨fun v => U.g v • z, R, fun v => hf.aeval_preserves_congruence _, fun v => bounded_integral_filtration_smul _ hz, hR,
    fun v => by rw [(smul_preserves_invariants _ _).2]; exact hm, sum_le_card_mul_const fun v => (d.degree_invariant_of_weight_parity _ hf).trans_le hD, ?_⟩
  refine ((U.iterate_upper_bound_add.eve_100 U.lift₂).eve_100 good).mono le_rfl ?_
  rintro p ⟨⟨h₁, h₂⟩, h₃⟩ v
  beta_reduce
  rw [map_to_residue_field_smul]
  refine scaled_pair_sum_estimate (𝒮 p) hj hα U.location U.local_data (fun E E' hE hle_121 => ?_) (U.g v) (U.hat p v).1
    (U.hat p v).2
  rw [scaled_pair_sum, EquivariantResidueModel.map_nnreal_smul, EquivariantResidueModel.map_pair_add]
  refine (h₃ _ _).trans ?_
  gcongr
  exacts [h₁ E hE, h₂ E' hle_121]

theorem exists_eventual_residue_bound (C₁ : ℝ) : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : ResidueDerivationData d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo s.weight_pairing_of_twisted_conjugacy s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (isi_100 h * (∑ v, a v - isi_100 h))) ∧
      hol_101 (ε₁ + ε₂ + 3 * s.inu_100 1) fun p =>
        (∀ v, k * |a v - isi_100 (U.x p v)| ≤ k * (lo s.weight_pairing_of_twisted_conjugacy s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.map_105 p.1 h) ((𝒮 p).exi_102 (int_109 p.1 (prime_ideal_extension_step k) (U.x p) Q)) ≤
          k * (lo s.weight_pairing_of_twisted_conjugacy s.lam * (ε₁ + ε₂) + 6) := by
  obtain ⟨C₂, hC₂⟩ := eventually_residue_bound_five hA h₀
  obtain ⟨C₃, h_loc_13037⟩ := uniform_measure_of_box_bounds hA 2
  refine ⟨C₂ + C₃ + 1, ?_⟩
  filter_upwards [hC₂, h_loc_13037, differential_family_estimate_3 hA h₀ C₁, scale_window_bounds, eventually_scale_bounds, eventually_mul_pow_le_scale 1 2, eventually_mul_pow_le_scale 1 (C₂ + 2)]
    with s hL hH hF hlo hp hJ2 hJC
  intro 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk exists_compatible_local_transform hQ h_loc_2990 hα h_le_6526 h_loc_679
  obtain ⟨height_pair_one, core_of_structural_hypotheses, h_le_2706⟩ := hp
  have exc_100 : 2 ≤ s.lam := by linarith
  have blo_104 : 2 ≤ s.J := by linarith
  have complex_real_data : s.J ^ 2 / 2 ≤ s.J ^ 3 := by
    nlinarith [pow_le_pow_right₀ (show (1 : ℝ) ≤ s.J by linarith) (show 2 ≤ 3 by norm_num)]
  obtain ⟨z, R, hf, hz, hR, hm, hD, good⟩ :=
    hL 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (h_le_6526.trans complex_real_data) (h_loc_679.trans complex_real_data)
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_loc_11931 : (k : ℝ) ≤ s.lam ^ 2 := exists_compatible_local_transform.trans (by nlinarith)
  obtain ⟨h_loc_21451, log_height_rat_cast_le_1⟩ := uniform_box_coordinate_bound hA hf hz hQ hm
  have h_le_7456 : d.D ((integral_tuple_of_filtration z R hf hz).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))) ≤ ∑ v, d.D (z v) + Real.log Q *
      (isi_100 ((integral_tuple_of_filtration z R hf hz).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))).exists_maximal_ideal_of_valuation * (∑ v, isi_100 (z v).exists_maximal_ideal_of_valuation -
        isi_100 ((integral_tuple_of_filtration z R hf hz).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))).exists_maximal_ideal_of_valuation)) + s.lam ^ C₃ :=
    hH _ R Q hQ (fun _ => rfl) (fun _ => rfl) rfl h_loc_11931 hR
  have h_loc_22266 : ∑ v, d.D (z v) ≤ s.J ^ 4 := by
    have hY : 0 ≤ s.J ^ 2 + s.lam ^ C₂ := by positivity
    have hX : lo s.weight_pairing_of_twisted_conjugacy s.lam * (D₁ + D₂ + s.lam ^ C₂) ≤ s.lam * (s.J ^ 2 + s.lam ^ C₂) := by
      calc _ ≤ lo s.weight_pairing_of_twisted_conjugacy s.lam * (s.J ^ 2 + s.lam ^ C₂) := by gcongr; linarith [hlo.1]; linarith
        _ ≤ _ := by gcongr; exact hlo.2
    have evr_100 : s.J ≤ s.J ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have blm_100 : 2 * s.J ^ 3 ≤ s.J ^ 4 := by
      rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ s.J by linarith) 3]
    have def_100 : s.lam ^ 2 * s.J ^ 2 ≤ s.J * s.J ^ 2 := by gcongr; linarith
    calc ∑ v, d.D (z v) ≤ k * (lo s.weight_pairing_of_twisted_conjugacy s.lam * (D₁ + D₂ + s.lam ^ C₂)) := hD
      _ ≤ k * (s.lam * (s.J ^ 2 + s.lam ^ C₂)) := by gcongr
      _ ≤ s.lam * (s.lam * (s.J ^ 2 + s.lam ^ C₂)) := by gcongr
      _ = s.lam ^ 2 * s.J ^ 2 + s.lam ^ (C₂ + 2) := by ring
      _ ≤ s.J ^ 4 := by nlinarith
  refine ⟨((integral_tuple_of_filtration z R hf hz).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))).exists_maximal_ideal_of_valuation, fun v => isi_100 (z v).exists_maximal_ideal_of_valuation, log_height_rat_cast_le_1.mono ?_ ?_, ?_⟩
  · have bracket_quadratic_form_le : (k : ℝ) * R ≤ s.lam * s.lam ^ 2 := by gcongr
    have definable_formula_exists_arrays : 2 * s.lam ≤ s.lam ^ 3 := by rw [pow_succ]; nlinarith
    have eva_104 : 2 * s.lam ^ 3 ≤ s.lam ^ 4 := by
      rw [pow_succ]; nlinarith [pow_nonneg (show (0 :     ℝ) ≤ s.lam by linarith) 3]
    have definable_exists_finite_coefficient_data : s.lam * s.lam ^ 2 = s.lam ^ 3 := by ring
    linarith
  · have key : k * lo s.weight_pairing_of_twisted_conjugacy s.lam * s.lam ^ C₂ + s.lam ^ C₃ ≤
        k * lo s.weight_pairing_of_twisted_conjugacy s.lam * s.lam ^ (C₂ + C₃ + 1) := by
      have h1 := add_powers_le_large_power exc_100 C₂ C₃
      have h2 : 1 ≤ k * lo s.weight_pairing_of_twisted_conjugacy s.lam := by nlinarith [hlo.1]
      have h3 : 0 ≤ s.lam ^ C₃ := by positivity
      nlinarith
    nlinarith [h_le_7456, hD, key]
  · refine (good.eve_100 (hF 𝒮 z R Q hf hz hQ exists_compatible_local_transform hR h_loc_2990 h_loc_22266)).mono (by linarith) ?_
    rintro p ⟨hg, hr⟩
    have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := by linarith
    refine ⟨fun v => ?_, ?_⟩
    · have e1 := (equivariant_residue_estimate (𝒮 p) (z v).exists_maximal_ideal_of_valuation (U.x p v)).trans (residue_distance_bound p.1 _ _)
      exact mul_le_mul_of_nonneg_left (by linarith [hg v, hm v]) matrix_comparison_of_local_data
    · have e1 := residue_distance_bound p.1 ((integral_tuple_of_filtration z R hf hz).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1)))
        ((𝒮 p).exi_102 (int_109 p.1 (prime_ideal_extension_step k) (U.x p) Q))
      have e2 := hr (U.x p)
      have spe_100 := sum_le_card_mul_const hg
      have finite_prime_condition_of_max_valuation_diff : (k : ℝ) * (lo s.weight_pairing_of_twisted_conjugacy s.lam * (ε₁ + ε₂) + 6) =
        k * (lo s.weight_pairing_of_twisted_conjugacy s.lam * (ε₁ + ε₂) + 3) + 3 * k := by ring
      linarith

theorem exists_eventual_measure_bound (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : ResidueDerivationData d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) / (16 * √n * √s.t) →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + s.finsum_over_fiber_eq_base_add_ite * Real.log Q + s.lam ^ C') ∧
      hol_101 (ε₁ + ε₂ + 3 * s.inu_100 1) fun p => dist (A.map_105 p.1 w) ((𝒮 p).exi_102
        ((𝒮 p).T.EquivariantPeriodMap j (α - 1 / k) (homogeneous_gluing_base_change (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.EquivariantPeriodMap j (1 / k) (U.E₂ p))) ≤
        ε₁ + ε₂ + 12 * s.inu_100 1 + 2 * s.weight_pairing_of_twisted_conjugacy * √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) / k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C₂, hC₂⟩ := exists_eventual_residue_bound hA h₀ C₁
  refine ⟨C₂, ?_⟩
  filter_upwards [hC₂, eventually_number_field_approximation, eventually_scale_bounds, aeval_bind_of_aeval_eq 2 κ, eventually_le_scale_parameter 8, scale_separation_estimates hn κ, eventually_prime_weight_pos h₀]
    with s hC hw hp hκ h_loc_19093 hb h_le_6114
  intro 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk valuation_condition_of_analytic_hypotheses hQ h_loc_2990 hα hα' hε h_le_6526 h_loc_679
  obtain ⟨height_pair_one, core_of_structural_hypotheses, h_le_2706⟩ := hp
  obtain ⟨hb1, hb2, h_mem_2364⟩ := hb
  have h_le_7234 : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have exists_compatible_local_transform : (k : ℝ) ≤ s.lam := by linarith
  have hlo := hw.lower_scale_ge
  have hle_130 : 0 < lo s.weight_pairing_of_twisted_conjugacy s.lam := by linarith
  obtain ⟨h, a, log_height_rat_cast_le_1, h_loc_22551⟩ :=
    hC 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) exists_compatible_local_transform hQ h_loc_2990 ⟨by linarith, hα'⟩ h_le_6526 h_loc_679
  set u := √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) / (16 * √(n : ℝ) * √s.t) with hu
  have congruent_one_pow : ε₁ + ε₂ ≤ 1 / 16 := by rcases le_or_gt (ε₁ + ε₂) 0 with h0 | h0 <;> nlinarith
  have hβ : (k : ℝ) * (lo s.weight_pairing_of_twisted_conjugacy s.lam * (ε₁ + ε₂) + 6) ≤
      lo s.weight_pairing_of_twisted_conjugacy s.lam * √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) / (8 * √(n : ℝ) * √s.t) := by
    have e1 : (k : ℝ) * (lo s.weight_pairing_of_twisted_conjugacy s.lam * (ε₁ + ε₂)) ≤ lo s.weight_pairing_of_twisted_conjugacy s.lam * u := by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hε hle_130.le
    have e2 : lo s.weight_pairing_of_twisted_conjugacy s.lam * √(det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) / (8 * √(n : ℝ) * √s.t) = 2 * (lo s.weight_pairing_of_twisted_conjugacy s.lam * u) := by
      rw [hu]; field_simp; ring
    rw [e2]; nlinarith
  have hkp : ∀ p : TupleClosureAxioms C₀ s.J, k ≤ ((p.1 : ℕ)) := fun p => by
    exact_mod_cast (show (k : ℝ) ≤ ((p.1 : ℕ) : ℝ) by
      linarith [le_self_pow₀ (show 1 ≤ s.J by linarith) (show C₀ ≠ 0 by omega), p.2.1])
  have hti : s.inu_100 1 = s.lam⁻¹ := by simp [Sc.inu_100]
  have h_loc_13512 : ε₁ + ε₂ + 3 * s.inu_100 1 < 1 := by
    rw [hti]
    have : s.lam⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_loc_19093
    linarith
  obtain ⟨p₀, ha₀, hd₀⟩ := h_loc_22551.weighted_finset_estimate h_loc_13512 h_le_6114
  have hH : isi_100 h * (∑ v, a v - isi_100 h) ≤ (1 + 3 / √s.t) * (k * lo s.weight_pairing_of_twisted_conjugacy s.lam ^ 2 * det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) :=
    scaled_pair_local_tests (hw := hw) (hl := by linarith) (hj := hj) (hk := hk) (hkp := hkp p₀) (hα := hα)
      (hα' := hα') (hE := U.eventually_norm_sub_fderiv_le_second_variable p₀) (Q := (Q : ℤ)) (𝒮 p₀).T (by linarith) h_mem_2364 hβ ha₀
      ((equivariant_residue_estimate (𝒮 p₀) h _).trans hd₀)
  set c : ℝ≥0 := ((k : ℝ≥0) * scale_tolerance s.weight_pairing_of_twisted_conjugacy s.lam)⁻¹ with hc
  have h_loc_16502 : (c : ℝ) = ((k : ℝ) * lo s.weight_pairing_of_twisted_conjugacy s.lam)⁻¹ := by
    simp [hc, scale_tolerance, Real.coe_toNNReal _ hle_130.le]
  have h_ne_zero_857 : 0 < (k : ℝ) * lo s.weight_pairing_of_twisted_conjugacy s.lam := by positivity
  refine ⟨c • h, (log_height_rat_cast_le_1.smul hA c).mono ?_ ?_, h_loc_22551.mono le_rfl fun p hp => ?_⟩
  · rw [h_loc_16502]
    have : ((k : ℝ) * lo s.weight_pairing_of_twisted_conjugacy s.lam)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have : 0 ≤ s.lam ^ 4 := by positivity
    nlinarith
  · rw [h_loc_16502, mul_add, ← mul_assoc, inv_mul_cancel₀ h_ne_zero_857.ne', one_mul]
    have exh_100 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
    have : ((k : ℝ) * lo s.weight_pairing_of_twisted_conjugacy s.lam)⁻¹ * (Real.log Q * (isi_100 h * (∑ v, a v - isi_100 h))) ≤
        s.finsum_over_fiber_eq_base_add_ite * Real.log Q := by
      rw [mul_left_comm, mul_comm s.finsum_over_fiber_eq_base_add_ite]
      refine mul_le_mul_of_nonneg_left ?_ exh_100
      rw [inv_mul_le_iff₀ h_ne_zero_857, Sc.finsum_over_fiber_eq_base_add_ite]
      calc _ ≤ (1 + 3 / √s.t) * (k * lo s.weight_pairing_of_twisted_conjugacy s.lam ^ 2 * det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy) := hH
        _ = _ := by ring
    linarith
  · rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2]
    have hd : dist (A.map_105 p.1 h) ((𝒮 p).exi_102 (int_109 p.1 (prime_ideal_extension_step k) (U.x p) Q)) ≤
        k * lo s.weight_pairing_of_twisted_conjugacy s.lam * (ε₁ + ε₂ + 6 / lo s.weight_pairing_of_twisted_conjugacy s.lam) := by
      refine hp.2.trans (le_of_eq ?_)
      field_simp
    have := dist_inv_smul_le_1 (𝒮 p) (hw := hw) (hl := by linarith) (hj := hj) (hk := hk) (hkp := hkp p)
      (hα := hα) (hα' := hα') (hE := U.eventually_norm_sub_fderiv_le_second_variable p) (Q := (Q : ℤ)) hd
    refine this.trans ?_
    have : 6 / lo s.weight_pairing_of_twisted_conjugacy s.lam ≤ 12 * s.inu_100 1 := by
      rw [hti, div_le_iff₀ hle_130]
      have : 0 < s.lam := by linarith
      field_simp
      linarith
    linarith

end Ari_102.PrimeLocalAnalysis.polynomial_point_condition
