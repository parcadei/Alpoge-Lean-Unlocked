module

public import P.IntegralBlockFormInjective_M84051
public import P.Core_M77016

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.PrimeResidues_4

theorem cone_distance_bound_of_pairing {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] {h u z : X} {k : ℕ} (hk : 0 < k) {r e δ : ℝ}
    (hh : MetricCone.isi_100 h ≤ k * r) (hz : MetricCone.isi_100 z = r) (matrix_family_bilinear_form : k * r ^ 2 - e ≤ MetricCone.matrix_family_bilinear_form h z) (mab_100 : dist u h ≤ δ) :
    k * r ^ 2 - e - δ * r ≤ MetricCone.matrix_family_bilinear_form u z ∧ dist ((k : ℝ≥0)⁻¹ • u) z ≤ δ / k + √(2 * e / k) := by
  have hr : 0 ≤ r := hz ▸ MetricCone.matrix_norm_nonneg z
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have cc : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 / k := by simp
  have exists_eval_growth_lipschitz := MetricCone.pairing_sub_profile_bound z h u
  rw [hz, MetricCone.matrix_family_pairing_comm z h, MetricCone.matrix_family_pairing_comm z u] at exists_eval_growth_lipschitz
  have hd : dist h u ≤ δ := by rwa [dist_comm]
  refine ⟨by nlinarith [(abs_le.1 exists_eval_growth_lipschitz).2, mul_le_mul_of_nonneg_left hd hr], ?_⟩
  have d1 : dist ((k : ℝ≥0)⁻¹ • u) ((k : ℝ≥0)⁻¹ • h) ≤ δ / k := by
    rw [MetricCone.dist_smul_smul, cc]
    calc 1 / (k : ℝ) * dist u h = dist u h / k := by ring
      _ ≤ δ / k := by gcongr
  have d2 : dist ((k : ℝ≥0)⁻¹ • h) z ^ 2 ≤ 2 * e / k := by
    have abs_root_pairing_le_one := MetricCone.bilinear_form_smul_invariant (k : ℝ≥0)⁻¹ 1 h z
    rw [one_smul, NNReal.coe_one, mul_one] at abs_root_pairing_le_one
    rw [MetricCone.dist_sq_eq_symm_integral, MetricCone.gauss_valuation_smul, abs_root_pairing_le_one, hz, cc]
    have a0 : 0 ≤ 1 / (k : ℝ) * MetricCone.isi_100 h := mul_nonneg (by positivity) (MetricCone.matrix_norm_nonneg h)
    have a1 : 1 / (k : ℝ) * MetricCone.isi_100 h ≤ r := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hk']
      linarith [mul_comm (k : ℝ) r]
    have a2 := pow_le_pow_left₀ a0 a1 2
    have a3 := mul_le_mul_of_nonneg_left matrix_family_bilinear_form (show (0 : ℝ) ≤ 1 / k by positivity)
    have le_one_sub_inv_mul : 1 / (k : ℝ) * (k * r ^ 2 - e) = r ^ 2 - e / k := by field_simp
    linarith [show 2 * e / k = 2 * (e / k) by ring]
  have d3 : dist ((k : ℝ≥0)⁻¹ • h) z ≤ √(2 * e / k) :=
    (le_abs_self _).trans (Real.abs_le_sqrt d2)
  exact (dist_triangle _ ((k : ℝ≥0)⁻¹ • h) _).trans (add_le_add d1 d3)

abbrev prime_ideal_extension_step (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -N; 0, 1]

theorem linear_fraction_pair_apply {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ} (D : weighted_atlas_transform.Data_1 M k) {v : Fin k} {N : ℤ}
    (hg : D.g v = cast_int_matrix K (prime_ideal_extension_step N)) (s₁ s₂ : ℤ) : D.polynomial_expression_bound_map_of_monomials v (s₁, s₂) = (s₁ - N * s₂ : ℤ) := by
  rw [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hg]
  simp [cast_int_matrix, prime_ideal_extension_step]
  ring

section Field
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n k : ℕ}

theorem reduce_mod_prime_int_cast (hn : 0 < n) (x : ℤ) : reduce_mod_prime (x : ZMod (p ^ n)) = (x : ZMod p) := by
  rw [reduce_mod_prime, ← ZMod.cast_eq_val, ZMod.cast_intCast (dvd_pow_self p hn.ne')]

omit [NeZero p] in
theorem injective_of_injective_mod : Function.Injective (residue_point_over_closure (p := p)) := by
  intro a b h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

theorem metric_cone_of_uniformizations {ζ : IndependentSum W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : IndependentSumAdditivity ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E E' : σ → characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 fun ω α => E α ω) (hle_121 : siegel_uniformization_1 fun ω α => E' α ω) (a) :
    MetricCone.isi_100 (ζ E a) = MetricCone.isi_100 (ζ E' a) := by
  have h1 := h.gram E a a hE
  have h2 := h.gram E' a a hle_121
  rw [← h2] at h1
  simp only [MetricCone.matrix_family_bilinear_form, dist_self] at h1
  have n1 : 0 ≤ MetricCone.isi_100 (ζ E a) := dist_nonneg
  have power_growth_estimate_of_le_pow : 0 ≤ MetricCone.isi_100 (ζ E' a) := dist_nonneg
  nlinarith [sq_nonneg (MetricCone.isi_100 (ζ E a) - MetricCone.isi_100 (ζ E' a)),
    sq_nonneg (MetricCone.isi_100 (ζ E a) + MetricCone.isi_100 (ζ E' a))]

omit [NeZero p] in
theorem finite_fiber_of_polynomial_criterion (D : weighted_atlas_transform.Data_1 W.M k) {N : Fin k → ℤ} (hg : ∀ v, D.g v = cast_int_matrix _ (prime_ideal_extension_step (N v)))
    (hN : Function.Injective fun v => (N v : ZMod p)) {s₁ s₂ : ℤ} (h₂ : (s₂ : ZMod p) ≠ 0) (off : D.uniform_polynomial_criterion (s₁, s₂)) :
    D.exi_113 (s₁, s₂) = perfect_field_interpolant p (fun v => residue_point_over_closure (N v : ZMod p)) D.z (residue_point_over_closure ((s₁ : ZMod p) / s₂)) := by
  have hnd : Function.Injective fun v => residue_point_over_closure (p := p) (N v : ZMod p) := injective_of_injective_mod.comp hN
  rw [← weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion D off, perfect_field_interpolant, PrimeLocalAnalysis.finite_point_modification_eq_data p _ _ _ D (fun v => residue_point_over_closure (N v : ZMod p))
    (fun w => by simp) (fun v => ?lin) (fun v => (hnd.extend_apply _ _ v).symm)]
  case lin =>
    rw [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, hg]
    simp [cast_int_matrix, prime_ideal_extension_step, residue_point_over_closure, weighted_atlas_transform.field_range_le_of_ratios_generate]
  have hc : (s₂ : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rw [← map_intCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))]
    exact (map_ne_zero _).2 h₂
  have key := weighted_atlas_transform.data_reindex_shift D D (Function.Embedding.refl _) 0 (fun v => ⟨1, by simp⟩)
    (fun v => by simp [Mri_100.scalar_action_zero]) (by simp) (weighted_atlas_transform.field_range_le_of_ratios_generate (residue_point_over_closure ((s₁ : ZMod p) / s₂))) _ hc
  simp only [Pi.zero_apply, Int.cast_zero, Finset.sum_const_zero, Mri_100.scalar_action_zero] at key
  rw [← key]
  congr 1
  simp only [residue_point_over_closure, map_div₀, map_intCast]
  simp [weighted_atlas_transform.field_range_le_of_ratios_generate, Prod.smul_mk, mul_div_cancel₀ _ hc]

end Field

theorem residue_specialization_bound {A : DenseRationalPlaceSystem} {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k) {N : Fin k → ℤ} (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = prime_ideal_extension_step (N v))
    (P : Nat.Primes) {s₁ s₂ : ℤ} {b : ℝ}
    (weierstrass_polynomial : ∀ E', E.IsValuationRingSpecialization P E' → E'.uniform_polynomial_criterion (s₁, s₂) → dist (A.map_105 P (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (s₁, s₂)))) (E'.exi_113 (s₁, s₂)) ^ 2 ≤ b)
    (hN : Function.Injective fun v => (N v : ZMod P)) (h₂ : (s₂ : ZMod P) ≠ 0)
    (h₁ : ∀ v, ((s₁ - N v * s₂ : ℤ) : ZMod P) ≠ 0) :
    dist (A.map_105 P (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (s₁, s₂)))) (perfect_field_interpolant (K := AlgebraicClosure (ZMod P)) P (fun v => residue_point_over_closure (N v : ZMod P))
      (fun v => A.map_105 P (E.z v)) (residue_point_over_closure ((s₁ : ZMod P) / s₂))) ^ 2 ≤ b := by
  have exists_uniform_valuation_bound_of_is_algebraic : Pairwise fun v w =>
      ¬((P : ℕ) : ℤ) ∣ E.exists_factorial_unit_threshold_of_std v 0 0 * E.exists_factorial_unit_threshold_of_std w 0 1 - E.exists_factorial_unit_threshold_of_std v 0 1 * E.exists_factorial_unit_threshold_of_std w 0 0 := by
    intro v w hvw hd
    apply hvw (hN _)
    rw [hg, hg] at hd
    simp [prime_ideal_extension_step] at hd
    show ((N v : ℤ) : ZMod P) = N w
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ?_
    rw [show N w - N v = -(-N w + N v) by ring]
    exact dvd_neg.2 hd
  obtain ⟨E', hle_121⟩ := E.exists_valuation_ring_specialization P exists_uniform_valuation_bound_of_is_algebraic
  have h_loc_5158 : ∀ v, E'.g v = cast_int_matrix _ (prime_ideal_extension_step (N v)) := fun v => by rw [hle_121.1 v, hg]
  have off : E'.uniform_polynomial_criterion ((s₁ : prime_field_alg_closure P), (s₂ : prime_field_alg_closure P)) := by
    refine ⟨fun h0 => h₂ ?_, fun v => ?_⟩
    · have h' : algebraMap (ZMod P) (prime_field_alg_closure P) (s₂ : ZMod P) = 0 := by
        rw [map_intCast]
        simpa using congrArg Prod.snd h0
      exact (map_eq_zero _).1 h'
    · rw [linear_fraction_pair_apply E' (h_loc_5158 v)]
      rw [← map_intCast (algebraMap (ZMod P) (prime_field_alg_closure P))]
      exact (map_ne_zero _).2 (h₁ v)
  have key := weierstrass_polynomial E' hle_121 off
  rwa [finite_fiber_of_polynomial_criterion (W := A.res P) E' h_loc_5158 hN h₂ off, show E'.z = _ from funext hle_121.2.1] at key

end Ari_102.number_field_zeta_condition.PrimeResidues_4
