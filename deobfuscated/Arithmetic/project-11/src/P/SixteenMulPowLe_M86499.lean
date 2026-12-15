import P.AbsPowerBound_M23956
import P.SiegelFamilyBounds_M63113
import P.ExistsTensorPowerBoundOfMonotone_M58324

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone

def prime_scale_condition_1 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : SubspaceScaleData d n)
  (j : Fin n) (z : ℝ), W.prime_family_weight_1 ^ 2 ≤ z → z ≤ 2 * W.scale →
  ∃ (y : A.M.F) (reduction_of_canonical_height_hypotheses : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y ⌊W.prime_family_weight_1 ^ (W.index_2 + 5)⌋₊) ∧
    PrimeSumParameters d W.combined_degree_bound_4 W.index_2 W.prime_index W.scale
      (exists_integral_lift_of_integer W.scale W.prime_window_values) W.exists_nonsingular_derivative_matrix j z (PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0) y reduction_of_canonical_height_hypotheses err

def prime_finset_estimate_7 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : SubspaceScaleData d n)
  (j : Fin n) (z : ℝ), W.prime_family_weight_1 ^ 2 ≤ z → z ≤ 2 * W.scale →
  ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y W.characteristic_vector ∧
    d.D y ≤ (1 + W.finite_prime_scale) * ((j : ℕ) + 1) * exists_integral_lift_of_integer W.scale W.prime_window_values * z + W.prime_sum_constant_1 ∧
    (B.card : ℝ) ≤ 2 * W.prime_family_weight_1⁻¹ ^ 3 * finite_place_sum_bound W.scale + 2 * W.scale ^ 4 ∧
    ∀ P ∈ prime_window_1 W.scale, P ∉ B →
      ∃ E, modular_event_bound ((P : ℕ) ^ n) (fun _ : Unit => PrimeLocalAnalysis.sized_of_auxiliary_bounds z 0) E (W.scale⁻¹ ^ 4) ∧
        dist (A.map_105 P y) (W.exists_nonsingular_derivative_matrix P E (Pi.single ((), j) 1)) ≤ W.prime_quadratic_power_scale

def prime_sum_condition_2 : Prop := prime_scale_condition_1 → prime_finset_estimate_7

namespace SubspaceScaleData
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (W : SubspaceScaleData d n)

private theorem linear_le_log_scale : 11 * (n : ℝ) + 20 ≤ Real.log W.scale := W.fil_101.parameter_bounds_1.2.1

private theorem twenty_le_log_scale : 20 ≤ Real.log W.scale := by
  linarith [W.linear_le_log_scale, (n.cast_nonneg : (0 : ℝ) ≤ n)]

end SubspaceScaleData

theorem prime_set_bound_2 : prime_scale_condition_1 := by
  intro A d n W j z hz hz'
  have ht := W.twenty_le_log_scale
  have hC : (W.prime_index : ℝ) * Real.log W.scale ≤ z :=
    (mul_le_mul_of_nonneg_right W.fil_101.parameter_bounds_1.1 (by linarith)).trans (by rw [← sq]; exact hz)
  exact W.residue_weight_bounds_2.exists_bounded_filtration_of_box_bounds W.uniform_box_bounds_1 j hC hz'
    (PrimeLocalAnalysis.exp_satisfies_measure_bound (by linarith [W.fil_101.twenty_le_index])
      (le_trans (sq_nonneg _) hz) 0)

private theorem sixteen_mul_pow_le_1 {t J : ℝ} {b : ℕ} (ht : 20 ≤ t) (blo_104 : t ^ (10 * (b + 30)) ≤ J)
    (k : ℕ) (hk : k + 4 ≤ 10 * (b + 30)) : 16 * t ^ k ≤ J := by
  have h_lt_382 : (16 : ℝ) ≤ t ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 4]
  calc 16 * t ^ k ≤ t ^ 4 * t ^ k := by gcongr
    _ = t ^ (k + 4) := by ring
    _ ≤ J := (pow_le_pow_right₀ (by linarith) hk).trans blo_104

private theorem finite_scale_estimate_2 {J t : ℝ} {b : ℕ} {Λ : Finset ℝ}
    (hη : 0 < weight_pairing_of_twisted_conjugacy J ∧ weight_pairing_of_twisted_conjugacy J < 1 / 4) (hmem : ∀ l ∈ Λ, 0 < l ∧ PrimeLocalAnalysis.specialize_at_vanishing_parameter (weight_pairing_of_twisted_conjugacy J) l ≤ t ^ b)
    (hcard : (Λ.card : ℝ) ≤ 2 * t ^ 2) :
    0 ≤ exists_integral_lift_of_integer J Λ ∧ exists_integral_lift_of_integer J Λ ≤ 2 * t ^ 2 * t ^ (2 * b) := by
  obtain ⟨hlt_103, h_le_3447⟩ := hη
  have hlo : ∀ l ∈ Λ, 0 ≤ PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l ∧ PrimeLocalAnalysis.lo (weight_pairing_of_twisted_conjugacy J) l ≤ t ^ b := by
    intro l hl
    obtain ⟨h0, h1⟩ := hmem l hl
    unfold PrimeLocalAnalysis.specialize_at_vanishing_parameter at h1
    unfold PrimeLocalAnalysis.lo
    exact ⟨mul_nonneg h0.le (by linarith), le_trans (by gcongr; linarith) h1⟩
  have h_loc_18223 : 0 ≤ PrimeLocalAnalysis.det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy J) ∧ PrimeLocalAnalysis.det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy J) ≤ 1 := by
    unfold PrimeLocalAnalysis.det_scaled_evaluations_eq_smul
    have hpos : 0 < 1 - weight_pairing_of_twisted_conjugacy J / 4 := by linarith
    have hr : 0 < (1 + weight_pairing_of_twisted_conjugacy J / 2) / (1 - weight_pairing_of_twisted_conjugacy J / 4) := by positivity
    refine ⟨Real.log_nonneg ((one_le_div hpos).2 (by linarith)), ?_⟩
    have h2 : (1 + weight_pairing_of_twisted_conjugacy J / 2) / (1 - weight_pairing_of_twisted_conjugacy J / 4) ≤ 2 := (div_le_iff₀ hpos).2 (by linarith)
    linarith [Real.log_le_sub_one_of_pos hr]
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) h_loc_18223.1, ?_⟩
  calc exists_integral_lift_of_integer J Λ ≤ Λ.card • (t ^ b) ^ 2 := Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        (mul_le_of_le_one_right (sq_nonneg _) h_loc_18223.2).trans
          (pow_le_pow_left₀ (hlo l hl).1 (hlo l hl).2 2)
    _ = (Λ.card : ℝ) * (t ^ b) ^ 2 := nsmul_eq_mul _ _
    _ ≤ 2 * t ^ 2 * (t ^ b) ^ 2 := by gcongr
    _ = 2 * t ^ 2 * t ^ (2 * b) := by ring

private theorem logarithmic_error_bound_2 {t J κ z c x : ℝ} {b C : ℕ} (ht : 20 ≤ t) (blo_104 : 20 ≤ J)
    (h_loc_8439 : 0 ≤ z) (hz : z ≤ 2 * J) (h_loc_8506 : 0 ≤ κ) (hκ : κ ≤ 2 * t ^ 2 * t ^ (2 * b)) (hx0 : 0 ≤ x)
    (hx : x + 1 ≤ t) (hc : c ≤ t ^ 2) (hC : t ^ C ≤ J) (hb : t ^ (10 * (b + 30)) ≤ J) :
    (1 + 3 / √t) * (x + 1) * κ * z +
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤ J ^ 2 := by
  have h3 : 3 / √t ≤ 1 := by
    rw [div_le_one (by positivity), show (3 : ℝ) = √(3 ^ 2) by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have e1 : (1 + 3 / √t) * (x + 1) * κ * z ≤ 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) := by
    gcongr
    linarith
  have e2 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) := by
    gcongr
  have shifted_commutator_sandwich_eq_zero := sixteen_mul_pow_le_1 ht hb (2 * b + 3) (by omega)
  have mul_106 := sixteen_mul_pow_le_1 ht hb (b + 2) (by omega)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := sixteen_mul_pow_le_1 ht hb (2 * b + 14) (by omega)
  have ist_101 : 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) = 8 * t ^ (2 * b + 3) * J := by ring
  have ite_101 : 2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) =
      2 * t ^ (b + 2) * J + 4 * t ^ (2 * b + 14) := by ring
  nlinarith

private theorem prime_power_div_exp_le {J z : ℝ} {n p : ℕ} (blo_104 : 20 ≤ J)
    (ht : 11 * (n : ℝ) + 20 ≤ Real.log J) (hz : Real.log J ^ 2 ≤ z) (hp : (p : ℝ) ≤ 2 * J ^ 10) :
    2 * ((p ^ n : ℕ) : ℝ) / Real.exp z ≤ J⁻¹ ^ 4 := by
  have h_loc_16021 : 0 < J := by linarith
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := n.cast_nonneg
  have hp' : ((p ^ n : ℕ) : ℝ) ≤ J ^ (11 * n) := by
    rw [Nat.cast_pow, pow_mul]
    gcongr
    calc (p : ℝ) ≤ 2 * J ^ 10 := hp
      _ ≤ J * J ^ 10 := by gcongr; linarith
      _ = J ^ 11 := by ring
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : J ^ (11 * n + 5) ≤ Real.exp z := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h_loc_16021, Real.exp_le_exp]
    push_cast
    nlinarith
  rw [div_le_iff₀ (Real.exp_pos z), ← div_le_iff₀' (by positivity), div_eq_mul_inv, inv_pow,
    inv_inv]
  calc 2 * ((p ^ n : ℕ) : ℝ) * J ^ 4 ≤ J * J ^ (11 * n) * J ^ 4 := by gcongr; linarith
    _ = J ^ (11 * n + 5) := by ring
    _ ≤ Real.exp z := parabolic_lie_automorphism_exp_of_nilpotent_ad

private theorem sqrt_error_bound_of_large_denominator {t J e : ℝ} {b : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b)
    (blo_104 : t ^ (10 * (b + 30)) ≤ J) (he0 : 0 ≤ e) (he : e ≤ J⁻¹ ^ 2) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * e)) ≤
      2 * t ^ 2 * (3 + 2 * t ^ (b - 5)) := by
  have h_le_8493 : t ^ b * (2 * t⁻¹ ^ 5) = 2 * t ^ (b - 5) := by
    rw [← Nat.sub_add_cancel (show 5 ≤ b by omega), pow_add, Nat.add_sub_cancel]
    field_simp
  have k := sixteen_mul_pow_le_1 ht blo_104 (b + 5) (by omega)
  have hJ1 : 1 ≤ J := by nlinarith [one_le_pow₀ (M₀ := ℝ) (a := t) (n := b + 5) (by linarith)]
  have hs : 8 * t ^ (b + 5) * e ≤ 1 :=
    calc 8 * t ^ (b + 5) * e ≤ J ^ 2 * J⁻¹ ^ 2 := by gcongr; nlinarith
      _ = 1 := by field_simp
  have := Real.sqrt_le_one.mpr hs
  rw [h_le_8493]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem card_filter_mul_threshold_le (S : Finset Nat.Primes) {f : Nat.Primes → ℝ}
    (hf : ∀ P, 0 ≤ f P) {T ε : ℝ} (h : ∑ P ∈ S, f P * Real.log (P : ℕ) ≤ T) :
    ((S.filter fun P => ε < f P).card : ℝ) * ε ≤ 2 * T := by
  have exh_100 : ∀ P : Nat.Primes, 0 ≤ Real.log (P : ℕ) := fun P => Real.log_natCast_nonneg _
  calc ((S.filter fun P => ε < f P).card : ℝ) * ε
      = 2 * ((S.filter fun P => ε < f P).card • (ε * (1 / 2))) := by rw [nsmul_eq_mul]; ring
    _ ≤ 2 * ∑ P ∈ S.filter (fun P => ε < f P), f P * Real.log (P : ℕ) := by
        gcongr
        exact Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (prime_interval_estimate.half_le_log_prime P.2) (by norm_num) (hf P)
    _ ≤ 2 * T := by
        gcongr
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun P _ _ => mul_nonneg (hf P) (exh_100 P)).trans h

private theorem prime_window_bounds_2 {J : ℝ} {P : Nat.Primes}
    (hP : P ∈ prime_window_1 J) : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem prime_set_selection : prime_sum_condition_2 := by
  intro hL A d n W j z hz hz'
  obtain ⟨y, reduction_of_canonical_height_hypotheses, err, ⟨fin, scaled_pair_sum⟩, sl⟩ := hL W j z hz hz'
  have hl := W.fil_101
  have ht := W.twenty_le_log_scale
  simp only [SubspaceScaleData.finite_prime_scale, SubspaceScaleData.prime_sum_constant_1, SubspaceScaleData.prime_quadratic_power_scale,
    SubspaceScaleData.prime_family_weight_1] at hz ⊢
  have h_loc_16021 : 0 < W.scale := by linarith [hl.twenty_le_index]
  have h_loc_8439 : 0 ≤ z := by nlinarith
  have hκ : 0 ≤ exists_integral_lift_of_integer W.scale W.prime_window_values ∧ _ :=
    finite_scale_estimate_2 (weight_pairing_bounds W.residue_weight_bounds_2.fil_101) W.residue_weight_bounds_2.mem W.residue_weight_bounds_2.card
  have hj : ((j : ℕ) : ℝ) + 1 ≤ Real.log W.scale := by
    have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    linarith [W.linear_le_log_scale]
  have hH := logarithmic_error_bound_2 ht hl.twenty_le_index h_loc_8439 hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj
    hl.parameter_bounds_1.2.2 hl.pow_le_budget hl.scale_pow_le_3
  have hsum := card_filter_mul_threshold_le (prime_window_1 W.scale) sl.error_bound_nonneg
    (T := W.scale ^ 2) (ε := W.scale⁻¹ ^ 2)
    (by linarith [sl.height (prime_window_1 W.scale), d.degree_nonneg_of_rank_zero fin])
  have h_loc_16619 : (((prime_window_1 W.scale).filter fun P => W.scale⁻¹ ^ 2 < err P).card : ℝ) ≤
      2 * W.scale ^ 4 :=
    calc _ = (((prime_window_1 W.scale).filter fun P => W.scale⁻¹ ^ 2 < err P).card : ℝ) *
          W.scale⁻¹ ^ 2 * W.scale ^ 2 := by field_simp
      _ ≤ 2 * W.scale ^ 2 * W.scale ^ 2 := by gcongr
      _ = 2 * W.scale ^ 4 := by ring
  have h_loc_9509 : (((prime_window_1 W.scale).filter fun P : Nat.Primes => P.1 ∈ reduction_of_canonical_height_hypotheses).card : ℝ) ≤
      reduction_of_canonical_height_hypotheses.card := by
    exact_mod_cast Finset.card_le_card_of_injOn Subtype.val
      (fun P hP => (Finset.mem_filter.1 hP).2) Subtype.val_injective.injOn
  refine ⟨y, (prime_window_1 W.scale).filter fun P => P.1 ∈ reduction_of_canonical_height_hypotheses ∨ W.scale⁻¹ ^ 2 < err P, fin, scaled_pair_sum,
    ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    convert h0 using 3
    ring
  · rw [Finset.filter_or]
    exact (Nat.cast_le.2 (Finset.card_union_le _ _)).trans
      (by push_cast; exact add_le_add (h_loc_9509.trans sl.card_le_inverse_cube) h_loc_16619)
  · intro P hP h_loc_24806
    simp only [Finset.mem_filter, hP, true_and, not_or, not_lt] at h_loc_24806
    obtain ⟨h1, h2⟩ := prime_window_bounds_2 hP
    obtain ⟨E, hE, h_loc_16582⟩ := residue_count_le_exp_div z ((P : ℕ) ^ n)
    have hat := (h_loc_16582 h_loc_8439).trans (prime_power_div_exp_le hl.twenty_le_index W.linear_le_log_scale hz h2)
    exact ⟨E, ⟨hE, hat⟩, (sl.red P h1 h2 h_loc_24806.1 E hE hat).trans
      (sqrt_error_bound_of_large_denominator ht hl.twenty_le_base hl.scale_pow_le_3 (sl.error_bound_nonneg P) h_loc_24806.2)⟩

end ExplicitBounds_1
