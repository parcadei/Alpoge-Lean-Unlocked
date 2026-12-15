module

public import P.DyadicCertificatesOfScale_M94363
public import P.RationalBoxApproximationBound_M56952
public import P.AuxiliaryLogEstimate_M99822
public import P.CubicErrorLeNegativePower_M56410
public import P.UltrascaleModularBounds_M00699
public import P.LocalBoundOfParityAndScale_M43779
public import P.ResidueConditionMono_M52460
public import P.ExistsUniformPrimeConstants_M96343
public import P.ExistsGaloisFamilyConstants_M44972
public import P.ExistsFiniteRationalRepresentatives_M90396
public import P.NumberFieldApproximationData_M04769

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem card_admissible_scale_product {Φ : Type} [Fintype Φ] [DecidableEq Φ] (β : ℝ) (r h₀ N₂ : ℕ) :
    (Fintype.card ((Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) : ℝ) =
      2 ^ h₀ * Fintype.card (AdmissibleScale Φ β r × Fin N₂) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  simp only [AdmissibleScale, Fintype.card_prod, Fintype.card_fin, LatticeSpanningWitness.exists_finite_rational_representatives]
  push_cast
  ring

theorem card_representative_indices {Φ : Type} [Fintype Φ] [DecidableEq Φ] (β : ℝ) (r h₀ N₂ N₃ N₄ : ℕ) :
    (Fintype.card ((Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1)) : ℝ) =
      N₄ * Fintype.card (((Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

theorem combined_error_estimate {h N₃ N₄ rational_matrix_bound CompatibleLieCongruences E₁ K n L X : ℝ} (hh : 0 ≤ h) (hN₃ : 1 ≤ N₃) (h_arg_8395 : 1 ≤ N₄) (h_loc_13571 : 1 ≤ rational_matrix_bound)
    (hK : 0 ≤ K) (hE : 0 ≤ E₁) (hn : 2 ≤ n) (hX : X ≤ N₃ * (h * CompatibleLieCongruences * L + h * rational_matrix_bound * (E₁ + K * n ^ 2))) :
    N₄ * X + h ≤ h * (N₃ * N₄ * CompatibleLieCongruences * L) + h * (N₄ * (rational_matrix_bound * N₃)) * ((K + 1) * (E₁ + n ^ 2)) := by
  have h1 : N₄ * X ≤ N₄ * (N₃ * (h * CompatibleLieCongruences * L + h * rational_matrix_bound * (E₁ + K * n ^ 2))) :=
    mul_le_mul_of_nonneg_left hX (by linarith)
  have hQ : 1 ≤ N₄ * (rational_matrix_bound * N₃) := one_le_mul_of_one_le_of_one_le h_arg_8395 (one_le_mul_of_one_le_of_one_le h_loc_13571 hN₃)
  have hq : 1 ≤ N₄ * (rational_matrix_bound * N₃) * (K * E₁ + n ^ 2) :=
    one_le_mul_of_one_le_of_one_le hQ (by nlinarith [mul_nonneg hK hE])
  have h2 : h ≤ h * (N₄ * (rational_matrix_bound * N₃) * (K * E₁ + n ^ 2)) := le_mul_of_one_le_right hh hq
  have e : h * (N₃ * N₄ * CompatibleLieCongruences * L) + h * (N₄ * (rational_matrix_bound * N₃)) * ((K + 1) * (E₁ + n ^ 2)) =
      N₄ * (N₃ * (h * CompatibleLieCongruences * L + h * rational_matrix_bound * (E₁ + K * n ^ 2))) + h * (N₄ * (rational_matrix_bound * N₃) * (K * E₁ + n ^ 2)) := by ring
  rw [e]
  linarith

set_option maxHeartbeats 800000 in
theorem exists_uniform_log_scale_constants (hH : galois_field_measure_condition) : ∃ h_arg_3977 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ,
    ∀ {B x h_arg_11094 Θ : ℝ} {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      [Nonempty Φ] {k₀ : ℤ} {h₀ N₂ N₃ N₄ eA h_arg_765 G' : ℕ} {E₁ D R o ε : ℝ},
    1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η (Fintype.card (AdmissibleScale Φ β r × Fin N₂)) → FiniteScaleParameters h η β r k₀ →
    r ≤ sc.n → 1 ≤ N₂ → (2 : ℝ) ^ h₀ ≤ Θ → (r * eA : ℝ) ≤ 2 ^ h₀ →
    100 * (h₀ + 1) * Real.log (h * sc.T) ≤ sc.n →
    Θ ^ 300 ≤ N₃ → (N₃ : ℝ) ≤ Θ ^ 301 → Θ ^ 700 ≤ N₄ → (N₄ : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (100 * Real.log sc.T) ^ 2 ≤ sc.n →
    h_arg_765 + (G' + 1) * r + 3 * sc.n ≤ eA → 3 * sc.n * Real.log sc.Y + sc.n ≤ eA * Real.log 2 →
    (eA : ℝ) * Real.log 2 ≤ h_arg_11094 → 5 * sc.n ≤ h_arg_765 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(3 / 5 : ℝ)) → 0 ≤ E₁ →
    D ≤ h * (∑ p : AdmissibleScale Φ β r × Fin N₂, RootEnumerationCertificate.wt (root_certificate_of_scale_2 (β := β) h η p.1) η r 0 (matrix_sequence_bound_1.integer_scale η)) * (eA * Real.log 2) +
      h * Fintype.card (AdmissibleScale Φ β r × Fin N₂) * E₁ →
    0 ≤ ε → 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀) ≤ 1 / 2 →
    (2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀)) * sc.n * ((eA : ℝ) * Real.log 2) ^ 2 ≤ (sc.n : ℝ) ^ 2 →
    RationalBoxApproximation w sc h η (fun p : AdmissibleScale Φ β r × Fin N₂ => root_certificate_of_scale_2 (β := β) h η p.1) (fun _ => 2 ^ eA) D R o ε →
    Nonempty (matrix_sequence_bound_1.ultrascale_encoding w sc h η r (Λ := Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄))
      (fun α => LatticeSpanningWitness.integer_scale_index η β r h₀ α.1) (fun s => h_arg_765 + (G' + 1) * s) (C * (E₁ + sc.n ^ 2)) sc.n
      (Θ ^ 100 * Real.sqrt (N₃ * N₄) * (o + sc.T ^ (-(9 / 10 : ℝ))))
      (2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀) + 3 * η)) := by
  obtain ⟨h_arg_9433, h_arg_10669, hS⟩ := root_family_estimate hH
  obtain ⟨h_arg_5780, h_arg_602, CompatibleRealComplexCoordinates, projective_scalar_extension, hR⟩ := exists_uniform_prime_constants hH
  obtain ⟨h_arg_8369, h_arg_3316, CC, -, hC⟩ := exists_galois_family_constants hH
  obtain ⟨h_arg_4546, hF⟩ := ultrascale_modular_bounds 1
  refine ⟨h_arg_9433 + h_arg_5780 + h_arg_8369 + h_arg_4546, h_arg_10669 + h_arg_602 + h_arg_3316 + 1, 4 + 2 * CompatibleRealComplexCoordinates, by linarith, fun ce hce => ?_⟩
  obtain ⟨cS, hS'⟩ := hS ce (by omega)
  obtain ⟨nat_matrix_to_real, hR'⟩ := hR ce (by omega)
  obtain ⟨tot_100, hC'⟩ := hC ce (by omega)
  obtain ⟨cF, hF'⟩ := hF ce (by omega)
  refine ⟨cS * 3 + nat_matrix_to_real * 12 + tot_100 * 350 + cF + 602000 + ⌈CompatibleRealComplexCoordinates⌉₊, ?_⟩
  intro B x h_arg_11094 Θ w sc h η β r Φ _ _ _ k₀ h₀ N₂ N₃ N₄ eA h_arg_765 G' E₁ D R o ε hx hst hN hrn hN₂ h_le_5903 h_arg_10739 exh_100
    hN₃ h_arg_11455 h_arg_8395 h_arg_14529 h_le_2366 he h_loc_24771 h_loc_17068 he₀ hlo_118 h_loc_5105 hD0 h_loc_10102 h_le_1001 ho h_loc_9427 h_loc_2549 hε0 hs hsn s0
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans hst.exists_normal_closure_valuations.scale_pow_le_2
  have hΘ : (100 : ℝ) ≤ Θ := hst.step.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have hlt_103 : 0 < η := hst.inv_sq_pos
  have h_loc_23530 : η ≤ 1 / 10000 := hst.step.error_le_inv_two_pow
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hst.step.measure_eq_of_bound
  have theta_pow_le_scale_1 : Θ ^ 602000 ≤ sc.T := (pow_le_pow_right₀ h_le_5806 (by omega)).trans hst.step.pow_le
  have hcard : (Fintype.card (AdmissibleScale Φ β r × Fin N₂) : ℝ) ≤ Θ := hst.step.names
  have hle_101 : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  obtain ⟨-, -, h_loc_2794, h_arg_13534, h_le_6472, -⟩ := hF' hx (hst.mono hx (by omega) (by omega) le_rfl)
  have h_loc_2689 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have h_le_2736 : 1 ≤ Real.log (h * sc.T) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have h_loc_1916 : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left h_loc_2689 (Nat.cast_nonneg (α := ℝ) sc.n)
    linarith [hst.log_growth_bound_1, hst.theta_lower_bound]
  have uniform_point_valuation_bound : ((cS * 3 + nat_matrix_to_real * 12 + tot_100 * 350 + cF + 602000 + ⌈CompatibleRealComplexCoordinates⌉₊ : ℕ) : ℝ) ≤ sc.n := by
    have := hst.mul_log_height_le_dim
    have h0 : (0 : ℝ) ≤ ((cS * 3 + nat_matrix_to_real * 12 + tot_100 * 350 + cF + 602000 + ⌈CompatibleRealComplexCoordinates⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    exact (le_mul_of_one_le_right h0 h_le_2736).trans this
  have h_le_3533 : CompatibleRealComplexCoordinates ≤ Θ := by
    have h1 : CompatibleRealComplexCoordinates ≤ (⌈CompatibleRealComplexCoordinates⌉₊ : ℝ) := Nat.le_ceil CompatibleRealComplexCoordinates
    have h2 : (⌈CompatibleRealComplexCoordinates⌉₊ : ℝ) ≤ ((cS * 3 + nat_matrix_to_real * 12 + tot_100 * 350 + cF + 602000 + ⌈CompatibleRealComplexCoordinates⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ⌈CompatibleRealComplexCoordinates⌉₊ ≤ cS * 3 + nat_matrix_to_real * 12 + tot_100 * 350 + cF + 602000 + ⌈CompatibleRealComplexCoordinates⌉₊)
    linarith
  have : NeZero N₂ := ⟨by omega⟩
  have : NeZero (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) := ⟨by unfold LatticeSpanningWitness.exists_finite_rational_representatives; positivity⟩
  have h_loc_22532 : (1 : ℝ) ≤ N₃ := le_trans (one_le_pow₀ h_le_5806) hN₃
  have h_loc_16246 : (1 : ℝ) ≤ N₄ := le_trans (one_le_pow₀ h_le_5806) h_arg_8395
  have : NeZero N₃ := ⟨by intro h0; rw [h0] at h_loc_22532; norm_num at h_loc_22532⟩
  obtain ⟨h_le_1058, h_arg_1393, h_loc_17390, h_le_1253⟩ := WeightCutoffs.cubic_error_le_negative_power hT hΘ theta_pow_le_scale_1 h_le_1001 ho h_loc_22532 h_arg_11455 h_loc_16246
  have h_loc_1949 : ScaleStepHypotheses ce cS h_arg_10669 B x h_arg_11094 (Θ ^ 3) sc h η (2 ^ (h₀ + 1) * Fintype.card (AdmissibleScale Φ β r × Fin N₂)) := by
    refine ScaleStepHypotheses.pow hx (by norm_num) ?_ (hst.mono hx (by omega) (by omega) le_rfl)
    push_cast
    have h2 : (2 : ℝ) ^ (h₀ + 1) ≤ 2 * Θ := by rw [pow_succ]; linarith
    calc (2 : ℝ) ^ (h₀ + 1) * (Fintype.card (AdmissibleScale Φ β r × Fin N₂) : ℝ) ≤ (2 * Θ) * Θ :=
          mul_le_mul h2 hcard (Nat.cast_nonneg _) (by linarith)
      _ ≤ Θ * Θ * Θ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by linarith)
      _ = Θ ^ 3 := by ring
  have congruent_one_pow : ε ≤ 1 / 2 := by
    have hs1 : (2 : ℝ) ^ h₀ * ε ≤ 1 / 2 := by
      have := Real.sqrt_nonneg ((sc.n : ℝ) / 2 ^ h₀)
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ h₀) hlt_103.le
      have := mul_add ((2 : ℝ) ^ h₀) ε η
      linarith
    exact (le_mul_of_one_le_left hε0 hle_101).trans hs1
  have hU := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ sc.T) (1 / 1000 : ℝ)
  have h7 : 7 * sc.n ≤ eA := by omega
  obtain ⟨e', h_le_734, h_arg_11524, s1, -⟩ := hS' (P := fun p : AdmissibleScale Φ β r × Fin N₂ => root_certificate_of_scale_2 (β := β) h η p.1) (m := r)
    (U := sc.T ^ (1 / 1000 : ℝ) / 2) hx h_loc_1949 (fun α => root_certificate_of_admissible_scale hN α.1) hrn (by linarith) le_rfl hlo_118
    (h_loc_5105.trans (le_self_pow₀ h_le_5806 (by norm_num))) hD0
    (h_loc_10102.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ h_le_5806 (by norm_num)) (by linarith))) h_le_1001
    (ho.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))) hε0 (by linarith) h_loc_17068 h7 exh_100 s0
  obtain ⟨s1'⟩ := WeightCutoffs.admissible_scale_certificates hN s1
  have h_loc_24311 : (e' : ℝ) ≤ eA := by exact_mod_cast h_le_734
  have h_loc_5285 : (eA : ℝ) ≤ e' + sc.n := by exact_mod_cast h_arg_11524
  have exc_100 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h_le_6659 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_le_1908 := card_admissible_scale_product (Φ := Φ) β r h₀ N₂
  have h_loc_18126 : (Fintype.card ((Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) : ℝ) ≤ Θ ^ 2 := by
    rw [h_le_1908, sq]; exact mul_le_mul h_le_5903 hcard (Nat.cast_nonneg _) (by linarith)
  have minor_function_star_ring : ScaleStepHypotheses ce nat_matrix_to_real h_arg_602 B x h_arg_11094 (Θ ^ 12) sc h η
      (Fintype.card ((Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1))) :=
    ScaleStepHypotheses.pow hx (by norm_num) (h_loc_18126.trans (pow_le_pow_right₀ h_le_5806 (by norm_num)))
      (hst.mono hx (by omega) (by omega) le_rfl)
  have h_loc_17854 : 2 ^ h₀ * (D + h) ≤ h * Θ ^ 12 := by
    calc (2 : ℝ) ^ h₀ * (D + h) ≤ Θ * (2 * h * Θ) :=
          mul_le_mul h_le_5903 (by have := mul_le_mul_of_nonneg_left h_le_5806 (by linarith : (0 : ℝ) ≤ h); linarith)
            (by linarith) (by linarith)
      _ = h * (2 * Θ ^ 2) := by ring
      _ ≤ h * Θ ^ 12 := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        calc 2 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = Θ ^ 3 := by ring
          _ ≤ Θ ^ 12 := pow_le_pow_right₀ h_le_5806 (by norm_num)
  have h_le_8561 : 0 ≤ Θ ^ 3 * o + sc.T ^ (-(9 / 10 : ℝ)) :=
    add_nonneg (mul_nonneg (by positivity) h_le_1001) (Real.rpow_nonneg (by linarith) _)
  have h_le_4119 : 0 ≤ 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀) :=
    add_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.sqrt_nonneg _)
  have h_loc_2073 : ∀ α : (Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
      5 * sc.n ≤ h_arg_765 + (G' + 1) * (α.2 : ℕ) := fun α => he₀.trans (Nat.le_add_right _ _)
  have hfe : ∀ α : (Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
      h_arg_765 + (G' + 1) * (α.2 : ℕ) + 2 * sc.n ≤ e' := by
    intro α
    have := Nat.mul_le_mul_left (G' + 1) (Nat.lt_succ_iff.1 α.2.2)
    omega
  have h_le_1351 := mul_le_mul_of_nonneg_left exc_100.le (Nat.cast_nonneg (α := ℝ) sc.n)
  have h_loc_23350 := mul_le_mul_of_nonneg_right h_loc_5285 h_le_6659.le
  obtain ⟨s2⟩ := hR' (P := matrix_sequence_bound_1.indexed_root_certificate r fun t : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂) => LatticeSpanningWitness.integer_scale_index η β r h₀ t.1)
    (m := r) (f := fun α => h_arg_765 + (G' + 1) * (α.2 : ℕ)) N₃ hx minor_function_star_ring (by positivity) (le_of_eq (by ring))
    (mul_nonneg (by positivity) (by linarith)) h_loc_17854 h_le_8561 h_le_1058 hrn
    ((mul_le_mul_of_nonneg_right h_loc_24311 h_le_6659.le).trans h_loc_17068) (by linarith) h_le_4119 hs
    (fun α => (WeightCutoffs.integer_scale_index_apply hN α).1) h_loc_2073 hfe
    (by calc (Θ ^ 12) ^ 25 = Θ ^ 300 := by ring
          _ ≤ _ := hN₃) h_arg_1393 s1'
  have hwt := fun α : (Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1) => WeightCutoffs.integer_scale_index_apply (h₀ := h₀) (N₂ := N₂) hN α
  set directional_polynomial_function_condition : ℝ := ∑ α : (Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), RootEnumerationCertificate.wt (matrix_sequence_bound_1.indexed_root_certificate r (fun t : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂) => LatticeSpanningWitness.integer_scale_index η β r h₀ t.1) α) η r 0 (matrix_sequence_bound_1.integer_scale η) with hWr
  set CompatibleLieCongruences : ℝ := ∑ α : (Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), RootEnumerationCertificate.wt (matrix_sequence_bound_1.indexed_root_certificate r (fun t : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂) => LatticeSpanningWitness.integer_scale_index η β r h₀ t.1) α) η r 0 (matrix_sequence_bound_1.integer_scale η) * ((h_arg_765 + (G' + 1) * (α.2 : ℕ) : ℕ) : ℝ)
    with h_loc_18103
  have hsum : ∑ α : (Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), RootEnumerationCertificate.wt (matrix_sequence_bound_1.indexed_root_certificate r (fun t : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂) => LatticeSpanningWitness.integer_scale_index η β r h₀ t.1) α) η r 0 (matrix_sequence_bound_1.integer_scale η) *
      ((e' : ℝ) - ((h_arg_765 + (G' + 1) * (α.2 : ℕ) : ℕ) : ℝ)) = e' * directional_polynomial_function_condition - CompatibleLieCongruences := by
    rw [hWr, h_loc_18103, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  have h_loc_7801 : (1 : ℝ) ≤ Fintype.card (AdmissibleScale Φ β r × Fin N₂) := by exact_mod_cast Fintype.card_pos
  have h_le_7311 : 0 ≤ directional_polynomial_function_condition := Finset.sum_nonneg fun α _ => (hwt α).2.1
  have h_le_6471 : directional_polynomial_function_condition ≤ r * (2 ^ h₀ * Fintype.card (AdmissibleScale Φ β r × Fin N₂)) := by
    rw [← h_le_1908, hWr]
    calc _ ≤ ∑ _α : (Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), (r : ℝ) := Finset.sum_le_sum fun α _ => (hwt α).2.2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_le_1141 : CompatibleLieCongruences ≤ e' * directional_polynomial_function_condition := by
    rw [h_loc_18103, hWr, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [mul_comm (e' : ℝ)]
    have hle : h_arg_765 + (G' + 1) * (α.2 : ℕ) ≤ e' := by have := hfe α; omega
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (hwt α).2.1
  have hW := WeightCutoffs.sum_admissible_scale_weights (Φ := Φ) (h₀ := h₀) (N₂ := N₂) hN
  obtain ⟨analytic_norm_bound_eq, h_arg_11014⟩ := WeightCutoffs.auxiliary_log_estimate (h := h) (n := sc.n) (r := r) (eA := eA) (e' := e') (H := 2 ^ h₀)
    (M₀ := Fintype.card (AdmissibleScale Φ β r × Fin N₂)) (N₃ := N₃) (directional_polynomial_function_condition := directional_polynomial_function_condition) (CompatibleLieCongruences := CompatibleLieCongruences) (E₁ := E₁) (D := D)
    (ε₁ := 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀)) (C₂ := CompatibleRealComplexCoordinates) (Θ := Θ)
    h_le_3732 hn2 (Nat.cast_nonneg _) (by exact_mod_cast hrn) h_loc_9427 h_loc_22532 h_loc_7801 hle_101 (by linarith) (by linarith) h_loc_24311
    (Nat.cast_nonneg _) h_le_4119 hsn h_loc_2549 hW h_arg_10739 h_le_7311 h_le_6471 h_le_1141 hΘ h_loc_10102 h_le_5903 hcard h_arg_11455 h_loc_1916 h_le_3533
  rw [← h_le_1908, ← hsum] at h_arg_11014 analytic_norm_bound_eq
  obtain ⟨s2', -⟩ := RationalBoxApproximation.mono (le_max_left _ (0 : ℝ)) le_rfl le_rfl le_rfl s2
  have h_mem_1640 : (Fintype.card (((Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) : ℝ) ≤ Θ ^ 350 := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    calc _ ≤ Θ ^ 2 * Θ ^ 301 := mul_le_mul h_loc_18126 h_arg_11455 (Nat.cast_nonneg _) (by positivity)
      _ = Θ ^ 303 := by ring
      _ ≤ Θ ^ 350 := pow_le_pow_right₀ h_le_5806 (by norm_num)
  have h_loc_5307 : ScaleStepHypotheses ce tot_100 h_arg_3316 B x h_arg_11094 (Θ ^ 350) sc h η (Fintype.card (((Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃)) :=
    ScaleStepHypotheses.pow hx (by norm_num) h_mem_1640 (hst.mono hx (by omega) (by omega) le_rfl)
  have hsq : Real.sqrt N₃ ≤ Θ ^ 151 := by
    rw [show Θ ^ 151 = Real.sqrt ((Θ ^ 151) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt (h_arg_11455.trans ?_)
    rw [← pow_mul]; exact pow_le_pow_right₀ h_le_5806 (by norm_num)
  have h_le_389 : (Θ ^ 12) ^ 13 * Real.sqrt N₃ ≤ Θ ^ 350 := by
    calc _ ≤ (Θ ^ 12) ^ 13 * Θ ^ 151 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = Θ ^ 307 := by ring
      _ ≤ Θ ^ 350 := pow_le_pow_right₀ h_le_5806 (by norm_num)
  have hfA : ∀ p : ((Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃, ((h_arg_765 + (G' + 1) * (p.1.2 : ℕ) : ℕ) : ℝ) * Real.log 2 ≤ h_arg_11094 := fun p => by
    have hle : h_arg_765 + (G' + 1) * (p.1.2 : ℕ) ≤ eA := by have := hfe p.1; omega
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) h_le_6659.le).trans h_loc_17068
  have h_le_6525 : 0 ≤ N₃ * (h * CompatibleLieCongruences * Real.log 2 + h * (Fintype.card ((Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) : ℝ) *
      (E₁ + (3 + 2 * CompatibleRealComplexCoordinates) * sc.n ^ 2)) := by
    have h_le_437 : 0 ≤ CompatibleLieCongruences := Finset.sum_nonneg fun α _ => mul_nonneg (hwt α).2.1 (Nat.cast_nonneg _)
    have hK0 : 0 ≤ (3 + 2 * CompatibleRealComplexCoordinates) * (sc.n : ℝ) ^ 2 := mul_nonneg (by linarith) (by positivity)
    exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg (mul_nonneg (by linarith) h_le_437) h_le_6659.le)
      (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith)))
  obtain ⟨mul_vec_eq_zero_of_det_ne_zero⟩ := hC' (P := fun p : ((Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃ => matrix_sequence_bound_1.indexed_root_certificate r (fun t : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂) => LatticeSpanningWitness.integer_scale_index η β r h₀ t.1) p.1) (m := r)
    (f := fun p : ((Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃ => h_arg_765 + (G' + 1) * (p.1.2 : ℕ)) N₄ hx h_loc_5307 (by positivity) h_le_389
    (le_max_right _ _) (max_le h_arg_11014 (by positivity))
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) h_le_8561) (Real.rpow_nonneg (by linarith) _)) h_loc_17390 hrn hfA
    (by linarith) (by linarith) (fun p => (hwt p.1).1) (fun p => h_loc_2073 p.1)
    (by calc (Θ ^ 350) ^ 2 = Θ ^ 700 := by ring
          _ ≤ _ := h_arg_8395) h_arg_14529 h_le_2366 s2'
  obtain ⟨determinant_product_equations_of_pos⟩ := WeightCutoffs.rational_box_approximation_bound (fun s => h_arg_765 + (G' + 1) * s) mul_vec_eq_zero_of_det_ne_zero
  refine ⟨(RationalBoxApproximation.mono ?_ ?_ ?_ ?_ determinant_product_equations_of_pos).choose⟩
  · have hS : ∑ α : (Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1), RootEnumerationCertificate.wt (matrix_sequence_bound_1.indexed_root_certificate r (fun t : Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => LatticeSpanningWitness.integer_scale_index η β r h₀ t.1) α) η r 0 (matrix_sequence_bound_1.integer_scale η) *
        ((h_arg_765 + (G' + 1) * (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 = N₃ * N₄ * CompatibleLieCongruences * Real.log 2 := by
      rw [← Finset.sum_mul, h_loc_18103]
      congr 1
      exact WeightCutoffs.sum_rational_box_indices (fun s => h_arg_765 + (G' + 1) * s)
    have h_loc_13571 : (1 : ℝ) ≤ Fintype.card ((Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) := by
      rw [h_le_1908]; exact one_le_mul_of_one_le_of_one_le hle_101 h_loc_7801
    have hc3 : (Fintype.card (((Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) : ℝ) = Fintype.card ((Fin (LatticeSpanningWitness.exists_finite_rational_representatives β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) * N₃ := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    simp only [matrix_sequence_bound_1.weighted_count_estimate]
    rw [hS, card_representative_indices β r h₀ N₂ N₃ N₄, hc3]
    refine (combined_error_estimate (h := h) (CompatibleLieCongruences := CompatibleLieCongruences) (K := 3 + 2 * CompatibleRealComplexCoordinates) (L := Real.log 2) (by linarith) h_loc_22532 h_loc_16246 h_loc_13571 (by linarith) h_loc_9427 hn2
      ?_).trans (le_of_eq ?_)
    · exact max_le analytic_norm_bound_eq h_le_6525
    · ring
  · rw [card_representative_indices β r h₀ N₂ N₃ N₄]
  · exact h_le_1253
  · exact le_of_eq (by ring)

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1
