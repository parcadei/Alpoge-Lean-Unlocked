import P.AdmissibleScale_M54950
import P.FinitePolynomialSystemEstimate_M41081
import P.LiftedFiltrationMono_M80197

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

private theorem fin_cast_injective_of_le_char {p : ℕ} (K : Type*) [Ring K] [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ) + 1 : ℤ) : K) := fun v w h => by
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, add_left_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)

private theorem dist_cone_interpolate_le {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x y : X) : dist (cone_interpolate α x y) x ≤ α * dist y x := by
  have one : (1 - α).toNNReal + α.toNNReal = 1 := by
    rw [← Real.toNNReal_add (by linarith [hα.2]) hα.1, sub_add_cancel, Real.toNNReal_one]
  calc dist (cone_interpolate α x y) x
        = dist ((1 - α).toNNReal • x ⊞₂ α.toNNReal • y)
            ((1 - α).toNNReal • x ⊞₂ α.toNNReal • x) := by
        rw [smul_add_smul_same, one, one_smul, cone_interpolate]
    _ ≤ dist ((1 - α).toNNReal • x) ((1 - α).toNNReal • x) + dist (α.toNNReal • y)
        (α.toNNReal • x) :=
        dist_translate_scaled_sum _ _ _ _
    _ = α * dist y x := by rw [dist_self, zero_add, MetricCone.dist_smul_smul, Real.coe_toNNReal _ hα.1]

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {n j : ℕ} {t l η : ℝ}
  (T : Tow_100 W n l η) (hj : j < n)
  {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
include hj hE

private theorem branched_fiber_bound_and_projection (hl : 0 ≤ lo η l) (σ : ℤ) :
    isi_100 (exists_branched_fibers_and_pullback T j E₁ E₂ σ) = scale_weight_2 η l j ∧ (exists_branched_fibers_and_pullback T j E₁ E₂ σ).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have hL := polynomial_point_condition.uniformization_shear_3 hE σ
  have h₂ := (uniform_pair_iff.1 hE).2.1
  have sq := ScaledFiltrationCompatibility.squared_norm_gluing_identity (T.equivariant_filtration_of_le (j + 1) hj) (T.equivariant_filtration_of_le j hj.le).eqv hE σ
  rw [(T.norm_sq_and_integrability (j + 1) hj E₁ (uniform_pair_iff.1 hE).1).1, (T.norm_sq_and_integrability j hj.le E₂ h₂).1] at sq
  have hsq : isi_100 (T.G (j + 1) (homogeneous_gluing_base_change E₁ E₂ σ) ⊞₂ T.G j E₂) = √((2 * j + 1) * det_scaled_evaluations_eq_smul η) := by
    rw [show (2 * j + 1) * det_scaled_evaluations_eq_smul η = ((j + 1 : ℕ) : ℝ) * det_scaled_evaluations_eq_smul η + j * det_scaled_evaluations_eq_smul η by push_cast; ring, ← sq,
      Real.sqrt_sq (matrix_norm_nonneg _)]
  have outside_exceptional_primes : exists_branched_fibers_and_pullback T j E₁ E₂ σ = scale_tolerance η l • (T.G (j + 1) (homogeneous_gluing_base_change E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [exists_branched_fibers_and_pullback, polynomial_point_condition.scaled_pair_sum, polynomial_point_condition.period_map_at_one]
  refine ⟨by rw [outside_exceptional_primes, gauss_valuation_smul, scale_tolerance, Real.coe_toNNReal _ hl, hsq, scale_weight_2], ?_⟩
  rw [outside_exceptional_primes, Mri_100.residue_weight_eq_succ, Mri_100.filtration_sum_projection, polar_projection_eq_zero ((T.equivariant_filtration_of_le (j + 1) hj).preserved_under_nonneg_shift _ hL),
    polar_projection_eq_zero ((T.equivariant_filtration_of_le j hj.le).preserved_under_nonneg_shift _ h₂), add_zero, mul_zero]

private theorem theta_coordinate_products (log_terms_le_fractional_powers : FiniteMeasureScaleBounds p n t η l) :
    prime_sequence_bound W t η l (scale_weight_2 η l j) (exists_branched_fibers_and_pullback T j E₁ E₂) := by
  have hw := polynomial_point_condition.exists_group_factorization log_terms_le_fractional_powers.par.eta_pos log_terms_le_fractional_powers.par.eta_lt_quarter (by linarith [log_terms_le_fractional_powers.par.exists_square_decomposition_of_quartic])
  have exists_complex_extension_of_integral : 0 < lo η l := by linarith [hw.lower_scale_ge, log_terms_le_fractional_powers.par.exists_square_decomposition_of_quartic]
  have t1 : 1 ≤ t := by linarith [log_terms_le_fractional_powers.exi_138]
  have exi_119 : (3 : ℝ) ≤ l := by
    have : t ≤ t ^ 20 := le_self_pow₀ t1 (by norm_num)
    linarith [log_terms_le_fractional_powers.pow, log_terms_le_fractional_powers.exi_138]
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 3 ≤ ⌈l⌉₊ := by
    have : (3 : ℝ) ≤ ⌈l⌉₊ := exi_119.trans (Nat.le_ceil l)
    exact_mod_cast this
  have valuation_specialization_of_integral_generator : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [log_terms_le_fractional_powers.par.lp, log_terms_le_fractional_powers.par.exists_square_decomposition_of_quartic])
  have com_109 : (0 : ℝ) < ⌈l⌉₊ := by positivity
  intro σ
  obtain ⟨h_arg_10173, h_arg_6504⟩ := branched_fiber_bound_and_projection T hj hE exists_complex_extension_of_integral.le σ
  refine ⟨h_arg_10173, h_arg_6504, fun g hg => ?_⟩
  have hα : 2 * Real.exp (det_scaled_evaluations_eq_smul η) / ⌈l⌉₊ ≤ 1 := by
    rw [div_le_one com_109]
    have : (3 : ℝ) ≤ ⌈l⌉₊ := by exact_mod_cast ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    linarith [hw.exp_le_pow_mul_exp, hw.small]
  obtain ⟨norm, mab_100⟩ := T.homogeneous_elimination_estimate_2 j hj ⌈l⌉₊ (fun v => ((v : ℕ) : ℤ) + 1) σ 1 E₁ E₂ ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    (fin_cast_injective_of_le_char (ZMod p) valuation_specialization_of_integral_generator) hα le_rfl hE
  have h₁ : ∀ v : Fin ⌈l⌉₊, (⌈l⌉₊ * isi_100 (exists_branched_fibers_and_pullback T j E₁ E₂ (((v : ℕ) : ℤ) + 1))) ^ 2 - isi_100 g ^ 2 ≤
      2 * ⌈l⌉₊ * lo η l * (specialize_at_vanishing_parameter η l - lo η l) := by
    subst hg
    exact norm
  have h₂ : dist (((⌈l⌉₊ : ℝ≥0) * scale_tolerance η l)⁻¹ • g)
      (T.EquivariantPeriodMap j (1 - 1 / ⌈l⌉₊) (homogeneous_gluing_base_change E₁ E₂ σ) ⊞₂ T.EquivariantPeriodMap j (1 / ⌈l⌉₊) E₂) ≤ η * √(2 * det_scaled_evaluations_eq_smul η) / ⌈l⌉₊ := by
    subst hg
    exact mab_100
  refine ⟨?_, ?_⟩
  · have := h₁ ⟨0, by omega⟩
    rw [(branched_fiber_bound_and_projection T hj hE exists_complex_extension_of_integral.le _).1] at this
    rw [residue_scale_1]
    linarith
  have hL := polynomial_point_condition.uniformization_shear_3 hE σ
  have h_loc_11752 := (uniform_pair_iff.1 hE).2.1
  have det_pairing_change_frame : (1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one com_109).2 (by exact_mod_cast (show 1 ≤ ⌈l⌉₊ by omega))⟩
  have h_loc_16266 : (1 - 1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [det_pairing_change_frame.2], by linarith [det_pairing_change_frame.1]⟩
  have d₁ : dist (T.EquivariantPeriodMap j (1 - 1 / ⌈l⌉₊) (homogeneous_gluing_base_change E₁ E₂ σ)) (T.EquivariantPeriodMap j 1 (homogeneous_gluing_base_change E₁ E₂ σ)) =
      1 / ⌈l⌉₊ * √(det_scaled_evaluations_eq_smul η) := by
    rw [polynomial_point_condition.period_map_at_one, polynomial_point_condition.distance_to_next_period T hj h_loc_16266 hL, sub_sub_cancel]
  have step : dist (T.G (j + 1) E₂) (T.G j E₂) = √(det_scaled_evaluations_eq_smul η) := by
    have := polynomial_point_condition.distance_to_next_period T hj (α := 0) ⟨le_rfl, zero_le_one⟩ h_loc_11752
    rwa [show T.EquivariantPeriodMap j 0 E₂ = T.G j E₂ by simp [Tow_100.EquivariantPeriodMap, cone_interpolate], sub_zero, one_mul, dist_comm] at this
  have d₂ : dist (T.EquivariantPeriodMap j (1 / ⌈l⌉₊) E₂) (T.G j E₂) ≤ 1 / ⌈l⌉₊ * √(det_scaled_evaluations_eq_smul η) :=
    (dist_cone_interpolate_le det_pairing_change_frame _ _).trans_eq (by rw [step])
  set c : ℝ≥0 := (⌈l⌉₊ : ℝ≥0) * scale_tolerance η l with hc
  have deriv_variable_eq_neg_sum : (c : ℝ) = ⌈l⌉₊ * lo η l := by
    rw [hc, NNReal.coe_mul, scale_tolerance, Real.coe_toNNReal _ exists_complex_extension_of_integral.le]; rfl
  have c0 : c ≠ 0 := by
    intro h
    have := congrArg NNReal.toReal h
    rw [deriv_variable_eq_neg_sum, NNReal.coe_zero] at this
    exact (mul_pos com_109 exists_complex_extension_of_integral).ne' this
  have hq : (⌈l⌉₊ : ℝ≥0) • exists_branched_fibers_and_pullback T j E₁ E₂ σ = c • (T.EquivariantPeriodMap j 1 (homogeneous_gluing_base_change E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [exists_branched_fibers_and_pullback, polynomial_point_condition.scaled_pair_sum, smul_smul]
  have nonproportional_of_distinct_unit_residues : dist (c⁻¹ • g) (T.EquivariantPeriodMap j 1 (homogeneous_gluing_base_change E₁ E₂ σ) ⊞₂ T.G j E₂) ≤
      η * √(2 * det_scaled_evaluations_eq_smul η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(det_scaled_evaluations_eq_smul η) + 1 / ⌈l⌉₊ * √(det_scaled_evaluations_eq_smul η)) :=
    (dist_triangle _ _ _).trans (add_le_add h₂ ((dist_translate_scaled_sum _ _ _ _).trans (add_le_add d₁.le d₂)))
  have ope_100 : √(det_scaled_evaluations_eq_smul η) ≤ t⁻¹ := by
    rw [← Real.sqrt_sq (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ t)), ← log_terms_le_fractional_powers.width]
    exact Real.sqrt_le_sqrt hw.abs_entry_list_prod_le
  have h_le_1042 : 0 ≤ √(det_scaled_evaluations_eq_smul η) := Real.sqrt_nonneg _
  have r2 : √(2 * det_scaled_evaluations_eq_smul η) = √2 * √(det_scaled_evaluations_eq_smul η) := Real.sqrt_mul (by norm_num) _
  have s2 : √2 ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have ηs : η * √2 ≤ 1 := by nlinarith [hw.small, hw.pos, Real.sqrt_nonneg 2]
  calc dist g ((⌈l⌉₊ : ℝ≥0) • exists_branched_fibers_and_pullback T j E₁ E₂ σ)
        = dist (c • (c⁻¹ • g)) (c • (T.EquivariantPeriodMap j 1 (homogeneous_gluing_base_change E₁ E₂ σ) ⊞₂ T.G j E₂)) := by
        rw [hq, smul_smul, mul_inv_cancel₀ c0, one_smul]
    _ = c * dist (c⁻¹ • g) (T.EquivariantPeriodMap j 1 (homogeneous_gluing_base_change E₁ E₂ σ) ⊞₂ T.G j E₂) := MetricCone.dist_smul_smul _ _ _
    _ ≤ ⌈l⌉₊ * lo η l * (η * √(2 * det_scaled_evaluations_eq_smul η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(det_scaled_evaluations_eq_smul η) + 1 / ⌈l⌉₊ * √(det_scaled_evaluations_eq_smul η))) := by
        rw [← deriv_variable_eq_neg_sum]
        exact mul_le_mul_of_nonneg_left nonproportional_of_distinct_unit_residues c.coe_nonneg
    _ = lo η l * ((η * √2 + 2) * √(det_scaled_evaluations_eq_smul η)) := by
        rw [r2]
        field_simp
        ring
    _ ≤ l * (3 * t⁻¹) := by
        refine mul_le_mul hw.lo_le ?_ (mul_nonneg (by nlinarith [Real.sqrt_nonneg 2, hw.pos]) h_le_1042)
          (by linarith [log_terms_le_fractional_powers.par.exists_square_decomposition_of_quartic])
        nlinarith
    _ = 3 * l / t := by ring
end Tower

theorem exists_finite_coordinates_of_rel_prime : binary_value_condition_2 := by
  intro p _ _ OrbitChartFamily n j t η l S E₁ E₂ log_terms_le_fractional_powers hj hE
  have pro_100 := theta_coordinate_products S.T hj hE log_terms_le_fractional_powers
  refine ⟨pro_100, fun σ => ?_⟩
  obtain ⟨h_arg_10173, h_arg_6504, has_100⟩ := pro_100 σ
  refine ⟨by rw [(S.projection_preserves_invariants _).2, h_arg_10173], by rw [(S.projection_preserves_invariants _).1, h_arg_6504], fun g hg => ?_⟩
  have valuation_specialization_of_integral_generator : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [log_terms_le_fractional_powers.par.lp, log_terms_le_fractional_powers.par.exists_square_decomposition_of_quartic])
  obtain ⟨exi_138, mab_100⟩ := has_100 _ rfl
  rw [hg, ← S.map_interpolate_filtration_at_int (fin_cast_injective_of_le_char _ valuation_specialization_of_integral_generator), (S.projection_preserves_invariants _).2, ← S.map_nnreal_smul, S.dist_embedding_eq]
  exact ⟨exi_138, mab_100⟩

end w_arith.E.PrimeResidueEstimates

end

end

section

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Ari_102.PrimeLocalAnalysis.weighted_witt_coordinate_set_inclusion

namespace residue_class_compatibility
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ}

theorem con_101 (h : HomogeneousEliminationData p η l) (L : FiltrationBreakpoints D η l) (j : ℕ) :
    Le ((L.G j).up (j + 1)) (L.G (j + 1)) ∧ EquivariantFiltrationAssignment (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) ∧
      Le (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) fun E =>
          L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E := by
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hb := PrimeLinearModel.Lift.box (O := O) h hG hG' (O.exists_successor_lift h hG)
  exact ⟨(O.exists_successor_lift h hG).mono h hG hG' le_rfl fun _ _ => zero_le, hb.equivariant_filtration_assignment_of_approx,
    hb.mono h hG hb le_rfl fun _ _ => le_rfl⟩

end residue_class_compatibility

theorem residue_class_compatible : residue_class_compatibility := by
  intro p _ _ OrbitChartFamily n j η l S h ⟨D, L, hL⟩ hj
  have hj' : j + 1 ≤ n := Nat.succ_le_of_lt hj
  obtain ⟨le, equivariant_filtration_assignment_of_approx, flat⟩ := residue_class_compatibility.con_101 h L j
  have key : (L.G j).up n = ((L.G j).up (j + 1)).up n := (local_section_transport j.le_succ hj' (L.G j)).symm
  rw [hL j, hL (j + 1), key]
  refine ⟨lifted_filtration_mono hj' le, ?_, ?_⟩
  · exact equivariant_filtration_assignment_up (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' equivariant_filtration_assignment_of_approx
  · exact lifted_filtration_mono (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E)
      (y := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' flat

end w_arith.E.PrimeResidueEstimates

end

end

noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis

private theorem large_scale_power_lower_bound {u L : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000)
    (hL : 1 ≤ 2 * L * u ^ 40) :
    10 ^ 9 ≤ L * u ^ 30 := by
  by_contra h
  push Not at h
  have small : u ^ 10 ≤ (1 / 1000) ^ 10 := pow_le_pow_left₀ hu0.le hu 10
  have split : L * u ^ 40 = L * u ^ 30 * u ^ 10 := by ring
  have pos : 0 < u ^ 10 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h.le pos.le]

private theorem small_power_sum_le {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) :
    u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11 ≤ u := by
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have h3 : u ^ 3 ≤ (1 / 1000) ^ 3 := pow_le_pow_left₀ hu0.le hu 3
  have abv_100 : u ^ 6 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have hlo_156 : u ^ 10 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have sum : u ^ 3 + 4 * u ^ 6 + 4 * u ^ 10 ≤ 1 := by linarith
  have split : u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11 = u * (u ^ 3 + 4 * u ^ 6 + 4 * u ^ 10) := by ring
  rw [split]
  nlinarith [mul_le_mul_of_nonneg_left sum hu0.le]

private theorem ratio_error_le {u M D X ν : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hM : 0 ≤ M)
    (hD0 : 0 ≤ D)
    (hD : D ≤ (1 + u ^ 4) * M) (h_arg_11546 : 0 < ν - 1) (ratio : X - (ν - 1) ≤ 4 * u ^ 7 * (ν - 1)) :
    X * (D / (ν - 1)) ≤ (1 + u) * M := by
  have h1 : X / (ν - 1) ≤ 1 + 4 * u ^ 7 := by rw [div_le_iff₀ h_arg_11546]; linarith
  have h4 := mul_le_mul_of_nonneg_left (small_power_sum_le hu0 hu) hM
  calc X * (D / (ν - 1)) = D * (X / (ν - 1)) := by ring
    _ ≤ D * (1 + 4 * u ^ 7) := mul_le_mul_of_nonneg_left h1 hD0
    _ ≤ (1 + u ^ 4) * M * (1 + 4 * u ^ 7) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = M + M * (u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11) := by ring
    _ ≤ (1 + u) * M := by linarith

private theorem linear_error_product_le {u L M X e : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 0 ≤ L)
    (hX : X ≤ 3 * L * u)
    (he0 : 0 ≤ e) (he : e ≤ 3 * L * u ^ 10) (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (4 * e) ≤
        u / 2 * M := by
  have h_loc_7277 : u ^ 6 ≤ (1 / 1000) ^ 6 := pow_le_pow_left₀ hu0.le hu 6
  have h2 := mul_le_mul_of_nonneg_left h_loc_7277 (by positivity : 0 ≤ L ^ 2 * u ^ 5)
  have h0 : 0 ≤ L ^ 2 * u ^ 5 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 2)
  calc X * (4 * e) ≤ 3 * L * u * (4 * (3 * L * u ^ 10)) :=
        mul_le_mul hX (by linarith) (by positivity) (by positivity)
    _ = 36 * (L ^ 2 * u ^ 5 * u ^ 6) := by ring
    _ ≤ u / 2 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 2 * M := h3

private theorem quadratic_error_product_le {u L M X ν K e : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (h_loc_2383 : 0 < ν)
    (hX : X ≤ 2 * ν) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) (he0 : 0 ≤ e) (he : e ≤ 3 * L * u ^ 10)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (K * e ^ 2 / ν) ≤ u / 4 * M := by
  have h1 : X / ν ≤ 2 := by rw [div_le_iff₀ h_loc_2383]; linarith
  have h2 : e ^ 2 ≤ (3 * L * u ^ 10) ^ 2 := pow_le_pow_left₀ he0 he 2
  have h3 : K * e ^ 2 ≤ 18 * L ^ 2 * u ^ 6 :=
    calc K * e ^ 2 ≤ K * (3 * L * u ^ 10) ^ 2 := mul_le_mul_of_nonneg_left h2 hK0
      _ = 9 * L ^ 2 * u ^ 6 * (K * u ^ 14) := by ring
      _ ≤ 9 * L ^ 2 * u ^ 6 * 2 := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = 18 * L ^ 2 * u ^ 6 := by ring
  have h5 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 4)
  have abv_100 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ L ^ 2 * u ^ 5)
  have h0 : 0 ≤ L ^ 2 * u ^ 5 := by positivity
  calc X * (K * e ^ 2 / ν) = X / ν * (K * e ^ 2) := by ring
    _ ≤ 2 * (18 * L ^ 2 * u ^ 6) := mul_le_mul h1 h3 (by positivity) (by norm_num)
    _ = 36 * (L ^ 2 * u ^ 5 * u) := by ring
    _ ≤ u / 4 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 4 * M := h5

private theorem scaled_coefficient_error_le {u L M X K : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 0 ≤ L)
    (hX : X ≤ 3 * L * u) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) (exi_138 : 864 ≤ L * u ^ 18)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (9 * (K + 2)) ≤ u / 4 * M := by
  have pos : 0 < u ^ 14 := by positivity
  refine le_of_mul_le_mul_right ?_ pos
  have h_le_5758 : u ^ 14 ≤ 1 := pow_le_one₀ hu0.le (hu.trans (by norm_num))
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 4 * u ^ 14)
  have h4 : 864 * (L * u) ≤ L * u ^ 18 * (L * u) := mul_le_mul_of_nonneg_right exi_138 (by positivity)
  calc X * (9 * (K + 2)) * u ^ 14 = 9 * X * (K * u ^ 14 + 2 * u ^ 14) := by ring
    _ ≤ 9 * (3 * L * u) * 4 := mul_le_mul (by linarith) (by linarith) (by positivity)
        (by positivity)
    _ ≤ u / 4 * u ^ 14 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 4 * M * u ^ 14 := by linarith

private theorem combined_scale_estimate_1 {u L w ν e K D : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000)
    (hL : 1 ≤ 2 * L * u ^ 40)
    (hw : u ^ 4 / 2 ≤ w) (hD0 : 0 ≤ D) (hD : D ≤ (1 + u ^ 4) * (L ^ 2 * w))
    (h_loc_14326 : L * u ^ 2 / 2 ≤ ν)
    (h_le_6071 : ν ≤ 2 * L * u) (he0 : 0 ≤ e) (he : e ≤ 2 * L * u ^ 10 + 6) (hK0 : 0 ≤ K)
    (hK : K * u ^ 14 ≤ 2) :
    10 ≤ ν ∧ e ≤ ν / 5 ∧
      (ν + e + 14) * (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) ≤
          (1 + 3 * u) * (L ^ 2 * w) := by
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have exi_138 := large_scale_power_lower_bound hu0 hu hL
  have h_loc_19327 : 0 ≤ L := by
    by_contra h
    have : L * u ^ 30 < 0 := mul_neg_of_neg_of_pos (not_le.mp h) (by positivity)
    linarith
  have lower (k : ℕ) (hk : k ≤ 30) : 10 ^ 9 ≤ L * u ^ k :=
    exi_138.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu0.le u1 hk) h_loc_19327)
  have shift (k m : ℕ) : L * u ^ (k + m) ≤ L * u ^ k * (1 / 1000) ^ m := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu m) (by positivity)
  have p1 := lower 1 (by norm_num)
  have p2 := lower 2 (by norm_num)
  have h_loc_6805 := lower 9 (by norm_num)
  have h_loc_2733 := lower 10 (by norm_num)
  have h_loc_22269 := lower 18 (by norm_num)
  have s2 := shift 2 8
  have h_loc_2295 := shift 9 1
  have s1 := shift 1 9
  norm_num at s2 h_loc_2295 s1
  have spe_100 : e ≤ 3 * L * u ^ 10 := by linarith
  have e1 : e + 14 ≤ ν := by linarith
  have hν : 10 ≤ ν := by linarith
  refine ⟨hν, by linarith, ?_⟩
  have M0 : L ^ 2 * u ^ 4 / 2 ≤ L ^ 2 * w := by
    have := mul_le_mul_of_nonneg_left hw (sq_nonneg L)
    linarith
  have h_le_5293 : 0 ≤ L ^ 2 * w := le_trans (by positivity) M0
  have matrix_sequence_hom : 0 ≤ u * (L ^ 2 * w) := mul_nonneg hu0.le h_le_5293
  have sum_finite_place_le_height : ν + e + 14 ≤ 3 * L * u := by linarith
  have ratio : ν + e + 14 - (ν - 1) ≤ 4 * u ^ 7 * (ν - 1) := by
    have h1 := mul_le_mul_of_nonneg_left h_loc_14326 (by positivity : (0 : ℝ) ≤ 4 * u ^ 7)
    have h_le_7867 : u ^ 7 ≤ 1 := pow_le_one₀ hu0.le u1
    have h2 : 4 * u ^ 7 * (L * u ^ 2 / 2) = 2 * (L * u ^ 9) := by ring
    linarith
  have termA := ratio_error_le hu0 hu h_le_5293 hD0 hD (by linarith) ratio
  have termB := linear_error_product_le hu0 hu h_loc_19327 sum_finite_place_le_height he0 spe_100 M0
  have termC := quadratic_error_product_le (ν := ν) (X := ν + e + 14) hu0 hu (by linarith)
      (by linarith) hK0 hK he0 spe_100 M0
  have termD := scaled_coefficient_error_le (X := ν + e + 14) hu0 hu h_loc_19327 sum_finite_place_le_height hK0 hK (by linarith) M0
  have split : (ν + e + 14) * (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) =
      (ν + e + 14) * (D / (ν - 1)) + (ν + e + 14) * (4 * e) + (ν + e + 14) * (K * e ^ 2 / ν) +
        (ν + e + 14) * (9 * (K + 2)) := by ring
  rw [split]
  linarith

private theorem linear_coefficient_two_sided_bound {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) : 3 * η / 4 ≤
    det_scaled_evaluations_eq_smul η * (1 + η / 2) ∧ det_scaled_evaluations_eq_smul η ≤ η := by
  have a0 : 0 < 1 + η / 2 := by linarith
  have exi_122 : 0 < 1 - η / 4 := by linarith
  have q0 : 0 < (1 + η / 2) / (1 - η / 4) := div_pos a0 exi_122
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos q0
    rw [inv_div] at h
    have split : 1 - (1 - η / 4) / (1 + η / 2) = 3 * η / 4 / (1 + η / 2) := by field_simp; ring
    rw [split, div_le_iff₀ a0] at h
    exact h
  · have h := Real.log_le_sub_one_of_pos q0
    have h2 : (1 + η / 2) / (1 - η / 4) ≤ 1 + η := by rw [div_le_iff₀ exi_122]; nlinarith
    unfold det_scaled_evaluations_eq_smul
    linarith

private theorem pole_degree_le_of_mem {η l : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) (hl : 0 ≤ l) :
    residue_scale_1 η l ≤ (1 + η) * (lo η l ^ 2 * det_scaled_evaluations_eq_smul η) := by
  have exi_122 : 0 < 1 - η / 4 := by linarith
  have hw := (linear_coefficient_two_sided_bound h0 h1).1
  refine le_of_mul_le_mul_right ?_ exi_122
  have h_loc_19327 : 0 ≤ lo η l := by unfold lo; positivity
  have h2 := mul_le_mul_of_nonneg_left hw (sq_nonneg (lo η l))
  have h3 : 0 ≤ lo η l ^ 2 * det_scaled_evaluations_eq_smul η * (η / 4 - η ^ 2 / 4) := by
    have wei_121 : 0 ≤ det_scaled_evaluations_eq_smul η := by nlinarith
    have : 0 ≤ η / 4 - η ^ 2 / 4 := by nlinarith
    positivity
  calc residue_scale_1 η l * (1 - η / 4) = lo η l ^ 2 * (3 * η / 4) := by unfold residue_scale_1 lo specialize_at_vanishing_parameter; ring
    _ ≤ lo η l ^ 2 * (det_scaled_evaluations_eq_smul η * (1 + η / 2)) := h2
    _ ≤ (1 + η) * (lo η l ^ 2 * det_scaled_evaluations_eq_smul η) * (1 - η / 4) := by nlinarith

theorem prime_condition_of_meromorphic : prime_residue_hypothesis_8 := by
  intro p n j t η l ε log_terms_le_fractional_powers hj ε0 h_loc_22067
  have t0 : 0 < t := lt_of_lt_of_le (by norm_num) log_terms_le_fractional_powers.exi_138
  obtain ⟨s, hs⟩ : ∃ s, s = √t := ⟨_, rfl⟩
  have s2 : s ^ 2 = t := by rw [hs]; exact Real.sq_sqrt t0.le
  have h_le_2191 : 1000 ≤ s := by rw [hs, Real.le_sqrt (by norm_num) t0.le]; linarith [log_terms_le_fractional_powers.exi_138]
  have s0 : 0 < s := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = s⁻¹ := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have us : u * s = 1 := by rw [hu]; exact inv_mul_cancel₀ s0.ne'
  have h_le_4428 : u ≤ 1 / 1000 := by nlinarith [mul_le_mul_of_nonneg_left h_le_2191 u0.le]
  have hη : η = u ^ 4 := by rw [log_terms_le_fractional_powers.width, ← s2, hu]; ring
  have eta_pos := log_terms_le_fractional_powers.par.eta_pos
  have h_le_2666 := log_terms_le_fractional_powers.par.eta_lt_quarter
  have hl : 0 ≤ l := by linarith [log_terms_le_fractional_powers.par.exists_square_decomposition_of_quartic]
  have h_loc_19327 : 0 ≤ lo η l := by unfold lo; nlinarith
  have L2 : l / 2 ≤ lo η l := by unfold lo; nlinarith
  have residue_approximation_of_discrete_norm : t ^ 20 * u ^ 40 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
  have hL : 1 ≤ 2 * lo η l * u ^ 40 := by
    have := mul_le_mul_of_nonneg_right log_terms_le_fractional_powers.pow (by positivity : (0 : ℝ) ≤ u ^ 40)
    nlinarith [mul_le_mul_of_nonneg_right L2 (by positivity : (0 : ℝ) ≤ u ^ 40)]
  obtain ⟨hw1, exists_norm_reduction⟩ := linear_coefficient_two_sided_bound eta_pos h_le_2666
  have hw : u ^ 4 / 2 ≤ det_scaled_evaluations_eq_smul η := by rw [← hη]; nlinarith
  have hD := pole_degree_le_of_mem eta_pos h_le_2666 hl
  have finite_prime_condition_of_max_valuation_diff : 1 + η = 1 + u ^ 4 := by rw [hη]
  rw [finite_prime_condition_of_max_valuation_diff] at hD
  have hD0 : 0 ≤ residue_scale_1 η l := by
    have e : residue_scale_1 η l = lo η l * (l * (3 * η / 4)) := by unfold residue_scale_1 lo specialize_at_vanishing_parameter; ring
    rw [e]
    positivity
  have wei_121 : 0 ≤ det_scaled_evaluations_eq_smul η := le_trans (by positivity) hw
  have bound_succ_of_transfer : (j : ℝ) + 1 ≤ t := by
    have : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    push_cast at this
    linarith [log_terms_le_fractional_powers.order]
  have exists_preimage_of_local_period_chart : u ^ 2 / 2 ≤ √((2 * j + 1) * det_scaled_evaluations_eq_smul η) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have : det_scaled_evaluations_eq_smul η ≤ (2 * j + 1) * det_scaled_evaluations_eq_smul η := le_mul_of_one_le_left wei_121 (by linarith)
    nlinarith
  have specialized_root_bound : √((2 * j + 1) * det_scaled_evaluations_eq_smul η) ≤ 2 * u := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : (2 * j + 1) * det_scaled_evaluations_eq_smul η ≤ (2 * t) * η :=
      mul_le_mul (by linarith) exists_norm_reduction (by linarith) (by positivity)
    have h3 : 2 * t * η = 2 * u ^ 2 := by
      have e : s ^ 2 * u ^ 4 = u ^ 2 * (u * s) ^ 2 := by ring
      rw [hη, ← s2, mul_assoc, e, us]
      ring
    nlinarith
  have h_loc_14326 : lo η l * u ^ 2 / 2 ≤ scale_weight_2 η l j := by
    unfold scale_weight_2; nlinarith [mul_le_mul_of_nonneg_left exists_preimage_of_local_period_chart h_loc_19327]
  have h_le_6071 : scale_weight_2 η l j ≤ 2 * lo η l * u := by
    unfold scale_weight_2; nlinarith [mul_le_mul_of_nonneg_left specialized_root_bound h_loc_19327]
  have hε : ε ≤ 2 * u ^ 10 := by rw [← s2] at h_loc_22067; rw [hu]; convert h_loc_22067 using 1; ring
  have he : lo η l * ε + 6 ≤ 2 * lo η l * u ^ 10 + 6 := by
    nlinarith [mul_le_mul_of_nonneg_left hε h_loc_19327]
  have hK : (exists_balanced_sum_decomposition t : ℝ) * u ^ 14 ≤ 2 := by
    have h1 : (exists_balanced_sum_decomposition t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : t ^ 7 * u ^ 14 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
    have h3 : u ^ 14 ≤ 1 := pow_le_one₀ u0.le (h_le_4428.trans (by norm_num))
    nlinarith [mul_le_mul_of_nonneg_right h1.le (by positivity : (0 : ℝ) ≤ u ^ 14)]
  have key := combined_scale_estimate_1 u0 h_le_4428 hL hw hD0 hD h_loc_14326 h_le_6071 (by positivity) he (by positivity) hK
  refine ⟨key.1, key.2.1, ?_⟩
  have h3 : 3 / √t = 3 * u := by rw [← hs, hu]; ring
  have denominator_ne_zero_and_spec : 0 < scale_weight_2 η l j - 1 := by linarith [key.1]
  have is_compatible_lie_extension : 0 ≤ residue_scale_1 η l / (scale_weight_2 η l j - 1) + 4 * (lo η l * ε + 6) +
      (exists_balanced_sum_decomposition t : ℝ) * (lo η l * ε + 6) ^ 2 / scale_weight_2 η l j + 9 * ((exists_balanced_sum_decomposition t : ℝ) + 2) := by
    have h1 := div_nonneg hD0 denominator_ne_zero_and_spec.le
    have h2 : 0 ≤ (exists_balanced_sum_decomposition t : ℝ) * (lo η l * ε + 6) ^ 2 / scale_weight_2 η l j :=
      div_nonneg (by positivity) (by linarith [key.1])
    have h4 : 0 ≤ lo η l * ε := by positivity
    have h5 : 0 ≤ (exists_balanced_sum_decomposition t : ℝ) := by positivity
    linarith
  unfold prime_weight_parameter
  rw [h3, mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) is_compatible_lie_extension) key.2.2

end w_arith.E.PrimeResidueEstimates

end

noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem prime_residue_statement : finite_measure_bounds_of_admissible_scale := by
  intro K n s _ _ w p
  have ok := w.ok
  have ht : (10 : ℝ) ^ 6 ≤ w_arith.Pri_100.hom_200 s := (w_arith.Pri_100.le_threshold_of_le_million le_rfl).trans ok.1
  have core_of_structural_hypotheses : w_arith.Pri_100.hom_200 s ≤ s.lam := by
    simpa using ok.pow_le_lambda (a := 1) (by have := w.exponent; omega)
  have h_le_2706 : s.lam ≤ s.J := by simpa using ok.lambda_pow_le_scale (a := 1) (by have := K.exponent_lower_bound; omega)
  have blo_104 : 2 ≤ s.J := by linarith
  have h_loc_20167 : 2 * s.J ≤ s.J ^ 10 := by
    have : s.J ≤ s.J ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have hp : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) := p.2.1
  have h0 : 0 < w_arith.Pri_100.hom_200 s := by linarith
  refine ⟨⟨?_, by rw [w_arith.Pri_100.weight_pairing_of_twisted_conjugacy]; positivity, ?_, by linarith, by linarith⟩, rfl, ht,
    (w_arith.Pri_100.le_family_threshold (n : ℝ)).trans ok.1, ok.pow_le_lambda w.exponent⟩
  · exact_mod_cast (show (7 : ℝ) ≤ ((p.1 : ℕ) : ℝ) by linarith)
  · rw [w_arith.Pri_100.weight_pairing_of_twisted_conjugacy, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
    nlinarith

end w_arith.E.PrimeResidueEstimates

end
