module

public import P.UltrascaleParameterBounds_M71440
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ExistsResidueCellWithMomentBounds_M18009
public import P.SquareCornerBoundsOfResidueCell_M94480
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.InvariantSiegelFamilyExt_M89178

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteCardinality_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSpaces_1

variable {w : com_125.FlatUltrafilterModel}

theorem invariant_family_smul_smul {Γ : Type} [Fintype Γ] (a b : ℝ≥0) (y : Inv_100 w Γ) :
    Inv_100.smul a (Inv_100.smul b y) = Inv_100.smul (a * b) y := by
  apply invariant_siegel_family_ext_1
  funext X
  simp only [Inv_100.smul, smul_smul]

theorem invariant_family_one_smul {Γ : Type} [Fintype Γ] (y : Inv_100 w Γ) : Inv_100.smul 1 y = y := by
  apply invariant_siegel_family_ext_1
  funext X
  simp only [Inv_100.smul, one_smul]

theorem replicate_siegel_family_error_bound {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) {q : ℕ} [NeZero q]
    {y y' : Inv_100 w (Box fun _ : σ => q)} {e : ℝ} (he : 0 ≤ e) (h : SquareCornerBounds y y' e) :
    SquareCornerBounds (replicate_siegel_family r y) (replicate_siegel_family r y') (r * Real.sqrt (r + 1) * e) := by
  unfold replicate_siegel_family
  refine square_corner_bounds_mono_1 (SquareCornerBounds.exi_108 _ (SquareCornerBounds.wei_100 fun l : Fin (r + 1) => SquareCornerBounds.smul _ h)) ?_
  have hl : ∀ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * e) ^ 2 ≤ ((r : ℝ) * e) ^ 2 := by
    intro l
    have h1 : (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) ≤ r := by
      rw [NNReal.coe_natCast]
      exact_mod_cast Nat.sub_le r l
    have h0 : 0 ≤ (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * e := mul_nonneg (NNReal.coe_nonneg _) he
    exact pow_le_pow_left₀ h0 (mul_le_mul_of_nonneg_right h1 he) 2
  calc Real.sqrt (∑ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * e) ^ 2)
      ≤ Real.sqrt (∑ _l : Fin (r + 1), ((r : ℝ) * e) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ => hl l)
    _ = r * Real.sqrt (r + 1) * e := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg r) he)]
        push_cast
        ring

theorem root_enumeration_log_bound {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {h η : ℝ} {P : σ → RootEnumerationCertificate}
    {q Q : ℕ} [NeZero q] [NeZero Q] {D R o ε : ℝ} (st : RationalBoxApproximation w sc h η P (fun _ => q) D R o ε)
    (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (h_loc_17165 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ)) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (h_le_6736 : ∀ a, w.InvariantPairApproximation sc Q ((P a).concatenate_intervals h η))
    (J : ∀ a, w.InvariantPairApproximation sc q ((P a).concatenate_intervals h η)) :
    SquareCornerBounds st.y (Inv_100.wei_100 fun a => (J a).toEquivariantApproximation.toInv_100)
      (ε * Real.sqrt (Fintype.card σ) + 2 / sc.T * Real.sqrt (Fintype.card σ)) := by
  have hc : ∀ a, SquareCornerBounds (st.ζ a).toInv_100 (J a).toEquivariantApproximation.toInv_100 (2 / sc.T) := by
    intro a
    obtain ⟨ζ, hζ, -⟩ := prime_power_residue_family_condition.exists_residue_cell_with_moment_bounds hT h_loc_17165 (J a)
    have h1 := prime_power_residue_family_condition.square_corner_bounds_of_residue_cell hQ h_loc_21966 (h_le_6736 a) (st.ζ a) ζ
    rw [hζ] at h1
    exact h1
  refine valuation_sub_mul_lt_of_close st.mab_100 (square_corner_bounds_mono_1 (SquareCornerBounds.wei_100 hc) (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (div_nonneg (by norm_num) (le_trans (by norm_num) sc.hundred_le_thirtieth_power))]
  ring


theorem mem_integer_scale_of_exp_bounds {η : ℝ} (hη : 0 < η) {k : ℤ}
    (hk : 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) : 0 ≤ k ∧ k < integer_scale η := by
  obtain ⟨h1, h2⟩ := hk
  constructor
  · by_contra hneg
    push_neg at hneg
    have h3 : (k : ℝ) * η < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hneg) hη
    have h4 : Real.exp (k * η) < 1 := by
      have h5 := Real.exp_lt_exp.mpr h3
      rwa [Real.exp_zero] at h5
    linarith
  · have h3 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
      rw [← Real.log_exp (((k : ℝ) + 1) * η)]
      exact Real.log_le_log (Real.exp_pos _) h2
    have h4 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
    have h5 : (k : ℝ) + 1 < Real.log 1.8 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have abv_100 : Real.log 1.8 / η ≤ (integer_scale η : ℝ) := by
      unfold integer_scale
      exact Int.le_ceil _
    have h7 : (k : ℝ) + 1 < (integer_scale η : ℝ) := lt_of_lt_of_le h5 abv_100
    have h_loc_9582 : k + 1 < integer_scale η := by exact_mod_cast h7
    omega

theorem exists_refined_affine_relation {η : ℝ} (hη : 0 < η) {m : ℕ} {g : ℤ → ℕ} (hgm : ∀ k, g k ≤ m)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) :
    (RootEnumerationCertificate.exists_refined_invariant_approximation g).AffineRelationSystem m 0 (integer_scale η) := by
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]
    by_cases h1 : j < g k <;> by_cases h2 : j' < g k <;> simp [h1, h2] <;> omega
  · simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]
    split_ifs <;> simp
  · simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]
    have := hgm k
    rw [if_neg (by omega)]
  · simp only [RootEnumerationCertificate.exists_refined_invariant_approximation] at eva_108
    split_ifs at eva_108 with h1
    · exact mem_integer_scale_of_exp_bounds hη (hg k (by omega))
    · exact absurd rfl eva_108

theorem affine_relation_root_enumeration {η : ℝ} (hη : 0 < η) {m r : ℕ} (hr : 1 ≤ r) {g : ℤ → ℕ} (hgm : ∀ k, g k ≤ m)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (l : ℕ) :
    (root_enumeration_certificate_of_multiplicities r g l).AffineRelationSystem m 0 (integer_scale η) := by
  have hpos : (0 : ℝ≥0) < 10 * r := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · simp only [root_enumeration_certificate_of_multiplicities]
    by_cases h2 : j' < g k
    · have h1 : j < g k := lt_of_le_of_lt hjj' h2
      rw [if_pos h2, if_pos h1]
      apply (div_le_div_iff_of_pos_right hpos).mpr
      have hN : 5 * r + (r - (l + j')) - (l + j' + 1 - g k) ≤ 5 * r + (r - (l + j)) - (l + j + 1 - g k) := by
        omega
      exact_mod_cast hN
    · rw [if_neg h2]
      exact zero_le'
  · simp only [root_enumeration_certificate_of_multiplicities]
    split_ifs
    · rw [div_le_one hpos]
      have hN : 5 * r + (r - (l + j)) - (l + j + 1 - g k) ≤ 10 * r := by omega
      exact_mod_cast hN
    · exact zero_le_one
  · simp only [root_enumeration_certificate_of_multiplicities]
    have := hgm k
    rw [if_neg (by omega)]
  · simp only [root_enumeration_certificate_of_multiplicities] at eva_108
    split_ifs at eva_108 with h1
    · exact mem_integer_scale_of_exp_bounds hη (hg k (by omega))
    · exact absurd rfl eva_108

theorem fac_100 {r C C₄ ε o h T s t u v v₁ τ : ℝ} (hr : 1 ≤ r) (h_loc_13704 : 1 ≤ C₄) (hC : 2 * C₄ ≤ C)
    (hε : 0 ≤ ε) (ho : 0 ≤ o) (hs : 1 ≤ s) (ht : 1 ≤ t) (hT : 0 < T) (hh : 0 < h) (hu : u ≤ τ)
    (h_mem_1886 : 1 / T ≤ τ) (h_le_2889 : 1 / h ≤ τ) (hτ : 100 * τ ≤ v) (hv₁ : 100 * v₁ ≤ v) (h_ne_zero_528 : 0 ≤ v₁) :
    (10 * r)⁻¹ * (3 * (4 * (C₄ * r ^ 2 * o + u) + 4 / (2 / 5 * h)) +
        3 * (4 * (r * t * (ε * s + 2 / T * s)) + 2 / (2 / 5 * h)) + v₁ * (s * t)) ≤
      (C * ε + C * r ^ 2 * o + v) * (s * t) := by
  have hr0 : 0 < r := by linarith
  have hP : 1 ≤ s * t := one_le_mul_of_one_le_of_one_le hs ht
  have h_le_4907 : 0 ≤ τ := le_trans (by positivity) h_mem_1886
  have h_le_3732 : 4 / (2 / 5 * h) = 10 * (1 / h) := by field_simp <;> ring
  have h_loc_110 : 2 / (2 / 5 * h) = 5 * (1 / h) := by field_simp <;> ring
  have polynomial_relation_iff : 2 / T * s = 2 * (1 / T) * s := by ring
  rw [h_le_3732, h_loc_110, polynomial_relation_iff, inv_mul_le_iff₀ (by positivity)]
  have analytic_geometry : 0 ≤ C := by linarith
  have h_loc_1410 : 0 ≤ s * t := by linarith
  have hx1 : 12 * (C₄ * r ^ 2 * o) ≤ 10 * r * (C * r ^ 2 * o) * (s * t) := by
    have h_le_8729 : C ≤ r * C := le_mul_of_one_le_left analytic_geometry hr
    have h1b : r * C ≤ r * C * (s * t) := le_mul_of_one_le_right (by positivity) hP
    have h1 : 12 * C₄ ≤ 10 * r * C * (s * t) := by nlinarith
    have h2 : 0 ≤ r ^ 2 * o := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) h2]
  have hx2 : 12 * r * t * ε * s ≤ 10 * r * (C * ε) * (s * t) := by
    have h1 : 0 ≤ r * ε * (s * t) := by positivity
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 10 * C - 12 by linarith) h1]
  have hx3 : 24 * r * t * (1 / T) * s ≤ 24 * r * τ * (s * t) := by
    have h1 : 0 ≤ r * (s * t) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr h_mem_1886) h1]
  have h_le_4468 : 12 * u + 30 * (1 / h) + 15 * (1 / h) ≤ 57 * τ := by linarith
  have height_cons_one_le_sum : 0 ≤ v := by linarith
  have h_loc_6051 : 57 * τ + 24 * r * τ * (s * t) + v₁ * (s * t) ≤ 10 * r * v * (s * t) := by
    have h3 : 0 ≤ r * (s * t) := by positivity
    have h4 : 1 ≤ r * (s * t) := one_le_mul_of_one_le_of_one_le hr hP
    have h1 : 57 * τ ≤ 57 * r * τ * (s * t) := by nlinarith [mul_nonneg h_le_4907 (sub_nonneg.mpr h4)]
    have h2 : v₁ * (s * t) ≤ r * v₁ * (s * t) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg h_ne_zero_528 h_loc_1410)]
    nlinarith [mul_nonneg h3 (sub_nonneg.mpr hτ), mul_nonneg h3 (sub_nonneg.mpr hv₁), mul_nonneg h3 height_cons_one_le_sum]
  nlinarith [hx1, hx2, hx3, h_le_4468, h_loc_6051]

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteCardinality_1
