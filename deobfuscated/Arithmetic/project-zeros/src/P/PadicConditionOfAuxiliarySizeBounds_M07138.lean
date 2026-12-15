module

public import P.RationalBoxApproximation_M51188
public import P.DetOneFamilyEstimate_M26220
public import P.WeightedFiberEstimateAdd_M61051
public import P.LogHeightCoordinateBound_M77814
public import P.LocusMeasureMono_M58155
public import P.UniformizationRight_M92513
public import P.LargeDegreePowerBounds_M13696
public import P.ConstantSquareCornerBounds_M88703
public import P.DistResidueMapLe_M30227
public import P.PadicCoefficientProj_M06874
import P.ExistsUniformWeightPowerBound_M00188

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.endpoint_order_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def lifted_residue (e : endpoint_order_condition Unit Empty σ) {Q : σ → ℕ} (a : ℕ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a Q)) : ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e.up ())) :=
  X' (e.up ())

theorem padic_coefficients_of_auxiliary_bounds (e : endpoint_order_condition Unit Empty σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (ha : e.AuxiliarySizeBounds a Q) : padic_coefficient_condition (e.lifted_residue (Q := Q) a) := by
  exact PrimeResidues_9.padic_coefficient_proj (Q := e.skew_adjoint_of_hermitian_contraction a Q) (e.up ())

def box_lower_residue (e : endpoint_order_condition Unit Empty σ) {Q : σ → ℕ} (a : ℕ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a Q)) : ZMod (Q (e.lo ())) :=
  ((e.box_place_index a X' () : ℕ) : ZMod (Q (e.lo ())))

theorem padic_condition_of_auxiliary_size_bounds (e : endpoint_order_condition Unit Empty σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (ha : e.AuxiliarySizeBounds a Q) : padic_coefficient_condition (e.box_lower_residue (Q := Q) a) := by
  exact PrimeResidues_9.padic_condition_of_size_bounds e ha ()

set_option maxHeartbeats 800000 in
open Classical in
theorem exists_endpoint_bound_constant : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} (e : endpoint_order_condition Unit Empty σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (ha : e.AuxiliarySizeBounds a Q), a ≤ 2 →
    ∀ {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) → ∀ {Hn : ℝ},
    (∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn) → ∀ wi : ℤ, 0 ≤ wi → (wi : ℝ) ≤ Hn →
    (∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) → Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ) →
    Hn * sc.T ^ 4 * Q (e.lo ()) ≤ Q (e.up ()) → ∀ t : ℝ≥0, 1 ≤ t → ((t : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → ∀ R : ℕ, (t : ℝ) * (2 * sc.G + 1) + 4 ≤ R →
    ∀ {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {X Y : ℕ → ℝ → ℝ≥0}
      (power_series_ideal : w.InvariantPairApproximation sc (e.skew_adjoint_of_hermitian_contraction a Q (e.up ())) X) (h_loc_19163 : w.InvariantPairApproximation sc (Q (e.lo ())) Y) (δ₀ : ℝ),
    sc.ω.hol_101 (1 / 8) (fun P =>
      ∀ E₁ E₂ : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 (exi_114 E₁ E₂) →
        (Function.Injective fun v => ((ν v : ℤ) : prime_field_alg_closure P)) → ((a : ℕ) : prime_field_alg_closure P) ≠ 0 →
        (∀ v, (((a : ℤ) * (wi - ν v) + 1 : ℤ) : prime_field_alg_closure P) ≠ 0) →
        ∀ z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F,
          (∀ v, z (((ν v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) =
            t • (w.con_100 P sc.n (st (e.up ())) (fun ω => E₁ ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) ⊞₂
              w.con_100 P sc.n (st (e.lo ())) E₂)) →
          dist (((k : ℝ≥0) * t)⁻¹ • finite_point_modification (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) z
              ((((wi : ℤ) : prime_field_alg_closure P) + ((a : ℕ) : prime_field_alg_closure P)⁻¹ : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)))
            (w.con_100 P sc.n X (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
                (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.con_100 P sc.n Y E₂) ≤ δ₀) →
    sc.e ≤ (sc.T ^ c)⁻¹ →
      SquareCornerBounds (exi_108 (e.ex a wi) (e.extended_padic_condition ha wi)
          (has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
            exi_108 (e.finite_polynomial_system_estimate (ν v)) (e.prime_system_estimate (ν v)) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100)))
        (add (exi_108 (e.lifted_residue a) (e.padic_coefficients_of_auxiliary_bounds ha) power_series_ideal.toEquivariantApproximation.toInv_100)
          (exi_108 (e.box_lower_residue a) (e.padic_condition_of_auxiliary_size_bounds ha) h_loc_19163.toEquivariantApproximation.toInv_100))
        (δ₀ + sc.T ^ (-((1 / 3 : ℝ) ^ 5)) + 30 / t) := by
  refine ⟨1000, ?_⟩
  intro w sc e Q _ a _ ha polynomial_differentiation k ν hν prime_measure_eq_4 h_mem_1543 Hn h_arg_2908 wi hw0 hwH hoff h_le_6254 hQ t ht hΛ R hR st J product_mem_shifted_level sY power_series_ideal h_loc_19163 δ₀
    hyp he X' hX'
  open PrimeConfiguration in
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have adj_101 : 0 < sc.T := by linarith
  have he0 : 0 < sc.e := sc.ramification_index_pos
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h_lt_269 : 0 < t := lt_of_lt_of_le one_pos ht
  have matrix_comparison_of_local_data : 0 < k := by omega
  have harnack_imaginary_part : 1 ≤ a := ha.1
  have hle_101 : 1 ≤ Hn := le_trans (by exact_mod_cast (h_arg_2908 ⟨0, matrix_comparison_of_local_data⟩).1) (h_arg_2908 ⟨0, matrix_comparison_of_local_data⟩).2
  have h_loc_22993 : sc.T ^ 2 ≤ sc.T ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have intertwine_transformed_operator : sc.e ≤ (sc.T ^ 2)⁻¹ := he.trans (inv_anti₀ (by positivity) h_loc_22993)
  obtain ⟨h_le_1925, -, -, h_loc_22505⟩ := large_degree_power_bounds hT hle_120 mem_base_of_mem_dvr_localizations hΛ
  set complex_vector_action : characteristic_locus → Box Q := fun o => e.ex a wi (X' o) with h_arg_13436
  have h_loc_5661 : siegel_uniformization_1 complex_vector_action := uniformization_comp_1 (e.extended_padic_condition ha wi) X' hX'
  obtain ⟨h_arg_3558, hei_109, h_loc_1740, h_exists_185⟩ := single_endpoint_weight_bound e ha polynomial_differentiation hw0 hle_101 hwH (T := sc.T) (by linarith) hQ hX'
  set z : Fin k → Inv_100 w (Box Q) := fun v =>
    exi_108 (e.finite_polynomial_system_estimate (ν v)) (e.prime_system_estimate (ν v)) (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) with h_arg_1171
  set pt : ℤ × ℤ := ((a : ℤ) * wi + 1, (a : ℤ)) with h_arg_6087
  have exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt :=
    ⟨Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -wi, by simp [h_arg_6087]; ring⟩,
      fun v h => hoff v (by simp only [h_arg_6087] at h; linear_combination h)⟩
  set S₁ : ℝ := sc.G * sc.T ^ 2 with hS₁
  have h_le_3064 : sc.T ^ 3 ≤ S₁ := by rw [hS₁, pow_succ']; nlinarith [pow_pos adj_101 2]
  have h_le_914 : 100 ≤ S₁ := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 3]
  have h_le_8260 : sc.G ≤ S₁ := by rw [hS₁]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 2]
  set R₁ : ℝ := sc.G + sc.G + 1 / S₁ with hR₁
  set D₁ : ℝ := sc.G + sc.G + 10 ^ 4 * (sc.G + sc.G + 1) * Real.log S₁ with h_le_6526
  set o : ℝ := sc.e + sc.e + 1 / S₁ with ho
  have h_loc_15574 : ∀ {h_loc_10924 h_loc_682 : ℕ} [NeZero h_loc_10924] [NeZero h_loc_682] {a' c' : ℕ → ℝ → ℝ≥0} (ExtendedLieSubalgebraData : w.InvariantPairApproximation sc h_loc_10924 a')
      (real_coordinate_matrix_1 : w.InvariantPairApproximation sc h_loc_682 c') {B : characteristic_locus → ZMod h_loc_10924} {V : characteristic_locus → ZMod h_loc_682}, siegel_uniformization_1 B → siegel_uniformization_1 V →
      w.WeightedFiberEstimate (ExtendedLieSubalgebraData.Y B ⊞₂ real_coordinate_matrix_1.Y V) R₁ D₁ o := by
    intro h_loc_10924 h_loc_682 _ _ a' c' ExtendedLieSubalgebraData real_coordinate_matrix_1 B V hB hV
    exact weighted_fiber_estimate_add sc.ω h_le_914 h_le_8260 h_le_8260 h_le_8260 h_le_8260 (h_le_1925.trans' (by rw [hS₁])) (ExtendedLieSubalgebraData.approx _ hB) (real_coordinate_matrix_1.approx _ hV)
  have outside_exceptional_primes : ∀ X : characteristic_locus → Box Q, siegel_uniformization_1 X → ∀ v, w.WeightedFiberEstimate ((z v).Y X) R₁ D₁ o := by
    intro X hX v
    rw [h_arg_1171, weighted_product_prime_estimate e J (ν v) X]
    exact h_loc_15574 (J _) (J _) (uniformization_row_sum (uniformization_comp_1 (e.prime_system_estimate (ν v)) X hX) _)
      (uniformization_row_sum hX _)
  have h_lt_628 : 0 < S₁ := by linarith
  have h_le_4368 : 1 / S₁ ≤ (sc.T ^ 2)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by positivity) (by rw [hS₁]; exact le_mul_of_one_le_left (by positivity) (by linarith))
  have h_le_8837 : (sc.T ^ 2)⁻¹ ≤ 1 / 10000 := by
    rw [one_div]; refine inv_anti₀ (by norm_num) ?_
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 2; norm_num at this ⊢; linarith
  have h_le_2603 : 0 ≤ 1 / S₁ := by positivity
  have h_le_1001 : 0 ≤ o := by rw [ho]; linarith
  have h_le_1253 : o ≤ 3 * (sc.T ^ 2)⁻¹ := by rw [ho]; linarith
  have h_le_1058 : o ≤ 1 := by linarith
  have h_le_6925 : 1 ≤ R₁ := by rw [hR₁]; linarith
  have h_le_7489 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have h_le_7410 : 0 ≤ D₁ := by
    rw [h_le_6526]; have : 0 ≤ 10 ^ 4 * (sc.G + sc.G + 1) * Real.log S₁ := mul_nonneg (by linarith) h_le_7489
    linarith
  have h_le_7500 : R₁ + o ≤ 2 * sc.G + 1 := by
    have h1 : sc.e ≤ 1 / 100 := sc.linear_count_le_log_cube.trans (by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT)
    rw [hR₁, ho]; linarith
  set R₀ : ℕ := ⌈(t : ℝ) * (R₁ + o) + 4⌉₊ with hR₀
  have h_loc_12370 : (t : ℝ) * (R₁ + o) + 4 ≤ R₀ := Nat.le_ceil _
  have h_loc_688 : (R₀ : ℝ) ≤ t * (R₁ + o) + 5 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (t : ℝ) * (R₁ + o) + 4); linarith
  have h_le_7068 : R₀ ≤ R := by
    apply Nat.ceil_le.2
    have : (t : ℝ) * (R₁ + o) ≤ t * (2 * sc.G + 1) := mul_le_mul_of_nonneg_left h_le_7500 (by positivity)
    linarith
  have h_loc_1031 : ∀ v, wit_102 (z v) ((R₀ : ℝ) / t) o := by
    intro v Z int_109
    obtain ⟨u, hu, hdu⟩ := outside_exceptional_primes Z int_109 v
    refine ⟨u, filtration_level_condition.mono hu.range ?_, hdu⟩
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < t)]
    have h1 : (0 : ℝ) ≤ t * o := mul_nonneg (by positivity) h_le_1001
    linarith
  have h_loc_81 := invariant_family_complexity hν exists_ad_nilpotent_eigenvector_of_row_pairings matrix_comparison_of_local_data h_lt_269 h_le_7068 z h_loc_1031 complex_vector_action h_loc_5661
  set u : ℝ := sc.T ^ (1 / 100 : ℝ) with hu
  have hu3 : 3 ≤ u := le_trans (by exact_mod_cast prime_measure_eq_4) h_mem_1543
  have h_le_7587 : u ^ (100 : ℕ) = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
  have h_loc_10554 : (100 : ℝ) ≤ u ^ (99 : ℕ) := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hu3 99)
  have h_loc_23 : 100 * u ≤ sc.T := by
    rw [← h_le_7587, show (100 : ℕ) = 99 + 1 from rfl, pow_succ]
    have := mul_le_mul_of_nonneg_right h_loc_10554 (by linarith : (0 : ℝ) ≤ u); linarith
  have h_loc_19041 : (k : ℝ) ≤ sc.T := by linarith
  set binary_cubic_covariant : ℝ := 3 * Hn with h_le_447
  have h_le_1558 : 1 ≤ binary_cubic_covariant := by rw [h_le_447]; linarith
  have h_loc_14237 : ∀ v, |(ν v : ℝ)| ≤ binary_cubic_covariant := fun v => by
    have h0 : (0 : ℝ) ≤ ν v := by exact_mod_cast (by linarith [(h_arg_2908 v).1] : (0 : ℤ) ≤ ν v)
    rw [abs_of_nonneg h0, h_le_447]; linarith [(h_arg_2908 v).2]
  have h_le_2791 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h_le_3711 : Real.log binary_cubic_covariant ≤ sc.T := by
    rw [h_le_447, Real.log_mul (by norm_num) (by linarith)]; linarith
  have h_loc_12455 : (0 : ℝ) ≤ wi := by exact_mod_cast hw0
  have h_le_3927 : (1 : ℝ) ≤ a := by exact_mod_cast harnack_imaginary_part
  have h_loc_25168 : (a : ℝ) ≤ 2 := by exact_mod_cast polynomial_differentiation
  have h_loc_24970 : |(pt.1 : ℝ)| ≤ binary_cubic_covariant ∧ |(pt.2 : ℝ)| ≤ binary_cubic_covariant := by
    have h_loc_8966 : (0 : ℝ) ≤ a * wi := mul_nonneg (by linarith) h_loc_12455
    have h_loc_2803 : (a : ℝ) * wi ≤ 2 * Hn := (mul_le_mul_of_nonneg_right h_loc_25168 h_loc_12455).trans (by linarith)
    show |((((a : ℤ) * wi + 1 : ℤ)) : ℝ)| ≤ 3 * Hn ∧ |(((a : ℤ)) : ℝ)| ≤ 3 * Hn
    push_cast
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨r, h_arg_12964, hr1, rea_104⟩ := log_height_coordinate_bound (w := w) (sc := sc) (Γ := Box Q) matrix_comparison_of_local_data h_loc_19041 hν h_le_1558 h_loc_14237
    h_le_3711 exists_ad_nilpotent_eigenvector_of_row_pairings h_loc_24970 ht h_le_6925 h_le_7410 h_le_1001 h_le_1058 h_loc_12370 h_loc_688 (large_degree_power_bounds hT hle_120 mem_base_of_mem_dvr_localizations hΛ).2.1 z complex_vector_action h_loc_5661 (outside_exceptional_primes complex_vector_action h_loc_5661)
  have hUp : siegel_uniformization_1 fun o => e.lifted_residue a (X' o) := uniformization_comp_1 (e.padic_coefficients_of_auxiliary_bounds ha) X' hX'
  have h_le_2504 : siegel_uniformization_1 fun o => e.box_lower_residue a (X' o) := uniformization_comp_1 (e.padic_condition_of_auxiliary_size_bounds ha) X' hX'
  set tgt := power_series_ideal.Y (fun o => e.lifted_residue a (X' o)) ⊞₂ h_loc_19163.Y (fun o => e.box_lower_residue a (X' o)) with h_loc_176
  have h_loc_9022 : w.WeightedFiberEstimate tgt R₁ D₁ o := h_loc_15574 power_series_ideal h_loc_19163 hUp h_le_2504
  have h_loc_18409 : (fun o => e.box_lower_residue a (X' o)) = fun o => complex_vector_action o (e.lo ()) := funext fun o => hei_109 o
  have hB : ∀ v, siegel_uniformization_1 fun o => e.finite_polynomial_system_estimate (ν v) (complex_vector_action o) (e.up ()) := fun v =>
    uniformization_row_sum (uniformization_comp_1 (e.prime_system_estimate (ν v)) complex_vector_action h_loc_5661) _
  have h_loc_6733 : siegel_uniformization_1 fun o => complex_vector_action o (e.lo ()) := uniformization_row_sum h_loc_5661 _
  have h_loc_24619 := sc.ω.holds_outside_small_exception_finset Finset.univ (fun _ => 3 / sc.T) _ (fun v _ =>
    invariant_pair_uniformization_estimate intertwine_transformed_operator (J (e.up ())) (J (e.lo ())) (hB v) h_loc_6733)
  have h_loc_6215 := invariant_pair_uniformization_estimate intertwine_transformed_operator power_series_ideal h_loc_19163 hUp h_le_2504
  have h_loc_12930 := fresh_integer_coordinate sc.ω hν hle_101 h_arg_2908 harnack_imaginary_part polynomial_differentiation hw0 hwH hoff
  have hτ : sc.τ ≤ (sc.T ^ 4)⁻¹ / 16 := by
    have h_le_1539 : sc.e ≤ 1 / 2 := sc.linear_count_le_log_cube.trans (by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (by linarith))
    have h1 : sc.e / sc.T ≤ 1 / (2 * sc.T) := by
      rw [div_le_div_iff₀ adj_101 (by positivity)]; nlinarith only [h_le_1539, adj_101]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_eq_1
      _ ≤ (1 / (2 * sc.T)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = (sc.T ^ 4)⁻¹ / 16 := by field_simp; ring
  have integral_base_eq : 0 ≤ (sc.T ^ 4)⁻¹ := by positivity
  haveI : Nonempty (Fin k) := ⟨⟨0, matrix_comparison_of_local_data⟩⟩
  have h_loc_21951 := indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω
      (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω rea_104 hyp) h_loc_24619) h_loc_6215) h_loc_12930) le_rfl (Q' := fun P =>
      dist (w.A.map_105 P r) (w.A.map_105 P tgt) ≤ 15 / sc.T + o + 10 / t + δ₀) (by
    rintro P h_loc_14536 ⟨⟨⟨⟨hP1, hP2⟩, h_loc_4302⟩, h_le_3288⟩, hinj, h_loc_18871, h_loc_9894⟩
    obtain ⟨E₁, E₂, hE, h_loc_9427, h_loc_11752⟩ := exists_prime_uniformization_events e J h_loc_5661 h_loc_14536
    have h_loc_7787 : siegel_uniformization_1 E₂ := uniformization_right hE
    set y : Fin k → (w.A.res P).M.F := fun v =>
      w.con_100 P sc.n (st (e.up ())) (fun ω => E₁ ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) ⊞₂
        w.con_100 P sc.n (st (e.lo ())) E₂ with hy
    have hyv : ∀ v, dist (w.A.map_105 P ((z v).Y complex_vector_action)) (y v) ≤ 5 / sc.T := by
      intro v
      have h_loc_4552 := weighted_product_prime_estimate e J (ν v) complex_vector_action
      rw [show (z v).Y complex_vector_action = _ from h_loc_4552]
      refine h_loc_4302 v (Finset.mem_univ _) _ E₂ ?_ h_loc_7787 ?_ (h_loc_11752.trans (by linarith))
      · have := siegel_uniformization_linear_combination hE (c₁ := 1) ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) isUnit_one
        simpa only [one_mul] using this
      · have h1 := residue_disagreement_union_bound (M := (P : ℕ) ^ sc.n) (E₁ := E₁) (E₂ := E₂) (V₁ := exists_uniform_adjoint_residual_bound fun o => complex_vector_action o (e.up ()))
          (V₂ := exists_uniform_adjoint_residual_bound fun o => complex_vector_action o (e.lo ())) (W := exists_uniform_adjoint_residual_bound fun o => e.finite_polynomial_system_estimate (ν v) (complex_vector_action o) (e.up ())) 1 (ν v)
        have h3 : thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => e.finite_polynomial_system_estimate (ν v) (complex_vector_action o) (e.up ())) o ≠
            1 * exists_uniform_adjoint_residual_bound (fun o => complex_vector_action o (e.up ())) o + ν v * exists_uniform_adjoint_residual_bound (fun o => complex_vector_action o (e.lo ())) o) ≤ (sc.T ^ 4)⁻¹ := by
          simp only [one_mul]
          exact h_exists_185 (ν v) (by linarith [(h_arg_2908 v).1]) (h_arg_2908 v).2
        simp only [Int.cast_one, one_mul] at h1 h3
        linarith
    have h_loc_21451 : ∀ v, |(y v).mul_volume_ball_le_lintegral_of_circle_average| ≤ 5 / sc.T := by
      intro v
      have h0 : (w.A.map_105 P ((z v).Y complex_vector_action)).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
        rw [PrimeResidues_9.residue_map_preserves_projection]; exact (z v).mean complex_vector_action h_loc_5661
      have := Mri_100.abs_sub_le_dist_of_normalized (L := (w.A.res P).M.Sub Unit) (by exact (w.A.res P).mass)
        (w.A.map_105 P ((z v).Y complex_vector_action)) (y v)
      rw [h0, zero_sub, abs_neg] at this
      exact this.trans (hyv v)
    have h_inj_67 : Function.Injective fun v : Fin k => (((ν v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) :=
      fun v v' h => hinj (OnePoint.coe_injective h)
    set z' : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F := fun p =>
      t • y (Function.invFun (fun v : Fin k => (((ν v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) p) with hz'
    have h_loc_8416 : ∀ v, z' (((ν v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) = t • y v := fun v =>
      congrArg (fun x => t • y x) (Function.leftInverse_invFun h_inj_67 v)
    set s : prime_field_alg_closure P := ((wi : ℤ) : prime_field_alg_closure P) + ((a : ℕ) : prime_field_alg_closure P)⁻¹ with hs
    have h_le_951 : ∀ v, s ≠ ((ν v : ℤ) : prime_field_alg_closure P) := by
      intro v h
      apply h_loc_9894 v
      push_cast
      rw [← h, hs]
      field_simp
      ring
    have h_loc_4987 : s * (pt.2 : prime_field_alg_closure P) = (pt.1 : prime_field_alg_closure P) := by
      rw [h_arg_6087, hs]; push_cast; field_simp
    have hA := hP1 hinj s h_le_951 h_loc_4987 y z' h_loc_8416
    have hH := hP2 E₁ E₂ hE hinj h_loc_18871 h_loc_9894 z' h_loc_8416
    have hunit : IsUnit ((a : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := by
      have hnd : ¬ (P : ℕ) ∣ a := fun hd => h_loc_18871 ((CharP.cast_eq_zero_iff (prime_field_alg_closure P) (P : ℕ) a).2 hd)
      have hcop : Nat.Coprime a ((P : ℕ) ^ sc.n) :=
        Nat.Coprime.pow_right sc.n ((Nat.Prime.coprime_iff_not_dvd P.2).2 hnd).symm
      rw [Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime a _).2 hcop
    have h_loc_16937 : siegel_uniformization_1 fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
        (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω := by
      have := siegel_uniformization_linear_combination hE (((a : ℤ) * wi + 1 : ℤ) : ZMod ((P : ℕ) ^ sc.n)) hunit
      convert this using 2 with ω
      push_cast; ring
    have h_loc_12301 : thi_100 (fun o => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
        (E₁ o + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ o) + E₂ o ≠
          derivation_residue_set _ (exists_uniform_adjoint_residual_bound fun o => e.lifted_residue a (X' o)) o) ≤ 3 * (sc.T ^ 4)⁻¹ := by
      have h1 := residue_disagreement_union_bound (M := (P : ℕ) ^ sc.n) (E₁ := E₁) (E₂ := E₂) (V₁ := exists_uniform_adjoint_residual_bound fun o => complex_vector_action o (e.up ()))
        (V₂ := exists_uniform_adjoint_residual_bound fun o => complex_vector_action o (e.lo ())) (W := exists_uniform_adjoint_residual_bound fun o => e.lifted_residue a (X' o)) (a : ℤ) ((a : ℤ) * wi + 1)
      have h3 : thi_100 (fun o => exists_uniform_adjoint_residual_bound (fun o => e.lifted_residue a (X' o)) o ≠ (a : ℤ) * exists_uniform_adjoint_residual_bound (fun o => complex_vector_action o (e.up ())) o +
          ((a : ℤ) * wi + 1) * exists_uniform_adjoint_residual_bound (fun o => complex_vector_action o (e.lo ())) o) ≤ 2 * (sc.T ^ 4)⁻¹ := by
        refine le_of_eq_of_le ?_ h_loc_1740
        congr 1; funext o; congr 1; simp only [exists_uniform_adjoint_residual_bound, endpoint_order_condition.lifted_residue]; ring
      have h2 : thi_100 (fun o => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
          (E₁ o + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ o) + E₂ o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound fun o => e.lifted_residue a (X' o)) o) =
          thi_100 (fun o => ((a : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₁ o +
            (((a : ℤ) * wi + 1 : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound fun o => e.lifted_residue a (X' o)) o) := by
        congr 1; funext o; congr 1; push_cast; ring
      rw [h2]; linarith
    have h_loc_11302 : thi_100 (fun o => E₂ o ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound fun o => e.box_lower_residue a (X' o)) o) ≤ 3 * (sc.T ^ 4)⁻¹ := by
      rw [h_loc_18409]; linarith
    have hT' := h_le_3288 _ E₂ h_loc_16937 h_loc_7787 h_loc_12301 h_loc_11302
    have hsum : (∑ v, (dist (w.A.map_105 P ((z v).Y complex_vector_action)) (y v) + |(y v).mul_volume_ball_le_lintegral_of_circle_average|)) / k ≤ 10 / sc.T := by
      have h_le_331 : (0 : ℝ) < k := by exact_mod_cast matrix_comparison_of_local_data
      rw [div_le_iff₀ h_le_331]
      calc (∑ v, (dist (w.A.map_105 P ((z v).Y complex_vector_action)) (y v) + |(y v).mul_volume_ball_le_lintegral_of_circle_average|)) ≤ ∑ _v : Fin k, 10 / sc.T :=
            Finset.sum_le_sum fun v _ => (add_le_add (hyv v) (h_loc_21451 v)).trans_eq (by ring)
        _ = 10 / sc.T * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc dist (w.A.map_105 P r) (w.A.map_105 P tgt)
        ≤ dist (w.A.map_105 P r) (((k : ℝ≥0) * t)⁻¹ • finite_point_modification (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) z' (s : OnePoint (prime_field_alg_closure P))) +
            dist (((k : ℝ≥0) * t)⁻¹ • finite_point_modification (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) z' (s : OnePoint (prime_field_alg_closure P)))
              (w.con_100 P sc.n product_mem_shifted_level (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
                (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.con_100 P sc.n sY E₂) +
            dist (w.con_100 P sc.n product_mem_shifted_level (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
                (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.con_100 P sc.n sY E₂)
              (w.A.map_105 P tgt) := dist_triangle4 _ _ _ _
      _ ≤ (10 / sc.T + o + 10 / t) + δ₀ + 5 / sc.T := by
          rw [dist_comm _ (w.A.map_105 P tgt)]
          gcongr
          exact hA.trans (by linarith)
      _ = 15 / sc.T + o + 10 / t + δ₀ := by ring)
  have h_le_3902 : 0 < sc.ω.Λ := by have abv_100 := pow_pos adj_101 6; linarith
  have h_loc_13512 : 1 / sc.T + 1 / 8 + ∑ _v : Fin k, 3 / sc.T + 3 / sc.T +
      ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) / sc.ω.Λ ≤ 1 / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : 1 / sc.T ≤ 1 / 100 := by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT
    have h2 : (k : ℝ) * (3 / sc.T) ≤ 3 / 100 := by
      have h_loc_9334 : (k : ℝ) * 100 ≤ sc.T := by linarith only [h_mem_1543, h_loc_23]
      rw [mul_div_assoc', div_le_div_iff₀ adj_101 (by norm_num)]; linarith only [h_loc_9334]
    have h_loc_3459 : Real.log (6 * Hn) ≤ sc.T := by
      rw [Real.log_mul (by norm_num) (by linarith only [hle_101])]
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6), h_le_6254, h_loc_23, hu3]
    have h_le_5368 : 0 ≤ Real.log (6 * Hn) := Real.log_nonneg (by linarith only [hle_101])
    have h3 : ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) ≤ sc.ω.Λ / 100 := by
      have val_151 : ((k : ℝ) + 1) ^ 2 ≤ (2 * sc.T) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [h_mem_1543, h_loc_23, hT, hu3]) 2
      have h_loc_24111 : (4 : ℝ) ≤ sc.T ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3; norm_num at this; linarith
      have combined_bound_eq : 4 * sc.T ^ 3 ≤ sc.T ^ 6 := by
        calc 4 * sc.T ^ 3 ≤ sc.T ^ 3 * sc.T ^ 3 := mul_le_mul_of_nonneg_right h_loc_24111 (by positivity)
          _ = sc.T ^ 6 := by ring
      calc ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) ≤ (2 * sc.T) ^ 2 * sc.T := by gcongr
        _ = 4 * sc.T ^ 3 := by ring
        _ ≤ sc.ω.Λ / 100 := combined_bound_eq.trans h_loc_22505
    have h4 : ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) / sc.ω.Λ ≤ 1 / 100 := by
      rw [div_le_iff₀ h_le_3902]; linarith only [h3]
    have h5 : 3 / sc.T ≤ 3 / 100 := by rw [div_le_div_iff₀ adj_101 (by norm_num)]; linarith only [hT]
    calc _ ≤ (1 / 100 + 1 / 8 + 3 / 100 + 3 / 100 + 1 / 100 : ℝ) := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have h_loc_15499 : R₁ + o + 10 + 2 * (1 / sc.T) ≤ 3 * sc.G := by
    have : 1 / sc.T ≤ 1 / 100 := by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT
    have h1 : 1 / S₁ ≤ 1 := by linarith only [h_le_4368, h_le_8837]
    have h2 : sc.e ≤ 1 := sc.linear_count_le_log_cube.trans (by linarith only [this])
    rw [hR₁, ho]; linarith only [this, h1, h2, hT, hle_120]
  have hSt : R₁ + 2 * (1 / sc.T) ≤ 3 * sc.G := by linarith only [h_loc_15499, h_le_1001]
  have hfin := com_125.FlatUltrafilterModel.weighted_fiber_comparison (w := w) (x := r) (x' := tgt) (e := 0) ⟨r, h_arg_12964, (dist_self r).le⟩ h_loc_9022
    (one_div_pos.2 adj_101) h_loc_15499 hSt
    (inv_pos.2 (mul_pos (mul_pos (by norm_num) (by linarith only [hT, hle_120])) (pow_pos adj_101 2)))
    sc.ω h_loc_21951 ((add_le_add h_loc_13512 (large_degree_power_bounds hT hle_120 mem_base_of_mem_dvr_localizations hΛ).2.2.1).trans_lt (by norm_num))
  have h_loc_18931 : sc.G ≠ 0 := by linarith only [hT, hle_120]
  have h_ne_zero_192 : sc.T ≠ 0 := adj_101.ne'
  have hsq : Real.sqrt (8 * (3 * sc.G) * (8 * (3 * sc.G) * sc.T ^ 2)⁻¹) = 1 / sc.T := by
    rw [show 8 * (3 * sc.G) * (8 * (3 * sc.G) * sc.T ^ 2)⁻¹ = (1 / sc.T) ^ 2 by field_simp]
    exact Real.sqrt_sq (one_div_pos.2 adj_101).le
  rw [hsq] at hfin
  have h_loc_18716 := ultrascale_error_bounds hT
  have h_loc_7491 : 8 * o ≤ 6 / sc.T := by
    have h4 : (sc.T ^ 2)⁻¹ ≤ (4 * sc.T)⁻¹ :=
      inv_anti₀ (by positivity) (by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) adj_101.le)
    have abv_100 : (24 : ℝ) * (4 * sc.T)⁻¹ = 6 / sc.T := by field_simp; ring
    linarith only [h_le_1253, h4, abv_100]
  have h_loc_5144 : 24 / (t : ℝ) ≤ 30 / t := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  show dist ((has_100 hν pt t R z).Y complex_vector_action) tgt ≤ _
  calc dist ((has_100 hν pt t R z).Y complex_vector_action) tgt
      ≤ dist ((has_100 hν pt t R z).Y complex_vector_action) ((has_100 hν pt t R₀ z).Y complex_vector_action) + dist ((has_100 hν pt t R₀ z).Y complex_vector_action) r +
          dist r tgt := dist_triangle4 _ _ _ _
    _ ≤ (4 * o + 4 / t) + (o + 10 / t) + (15 / sc.T + o + 10 / t + δ₀ + 2 * (0 + o + 4 * (1 / sc.T)) + 1 / sc.T) := by
        rw [dist_comm, dist_comm _ r]
        gcongr
    _ ≤ δ₀ + sc.T ^ (-((1 / 3 : ℝ) ^ 5)) + 30 / t := by
        have : 24 / (t : ℝ) = 4 / t + 10 / t + 10 / t := by ring
        have h2 : 24 / sc.T + 8 * o ≤ 30 / sc.T := by
          have h7 : (24 : ℝ) / sc.T + 6 / sc.T = 30 / sc.T := by ring
          linarith only [h_loc_7491, h7]
        have h3 : 15 / sc.T + 8 * (1 / sc.T) + 1 / sc.T = 24 / sc.T := by ring
        linarith only [this, h2, h3, h_loc_18716, h_loc_5144]

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.endpoint_order_condition
