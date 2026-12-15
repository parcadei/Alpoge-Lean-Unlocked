module

public import P.FiberDegreeCompatibility_M54965

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal NNRat BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.weighted_order_bound
open MetricCone Had_100 weighted_atlas_transform EquivariantVectorCovectorFamily
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {G P Q R Y : EquivariantVectorCovectorFamily a}

theorem exists_nnrat_between {x y : ℝ≥0} (h : x < y) : ∃ r : ℚ≥0, x < r ∧ (r : ℝ≥0) < y := by
  obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have h₀ : 0 ≤ r := by exact_mod_cast x.2.trans h₁.le
  lift r to ℚ≥0 using h₀
  exact ⟨r, by exact_mod_cast h₁, by exact_mod_cast h₂⟩

def equivariant_pair_bounds (P R : EquivariantVectorCovectorFamily a) (θ σ : ℝ≥0) : Prop :=
  ∀ (G : EquivariantVectorCovectorFamily a) (c : ℝ≥0), Le G (c • R) → theta_transformation_law P G → θ * has_line_deriv_at_pairing P G ≤ σ * has_line_deriv_at_pairing R G

theorem equivariant_pair_bounds.mono {θ σ θ' σ' : ℝ≥0} (h : equivariant_pair_bounds P R θ σ) (hθ : θ' ≤ θ) (hσ : σ ≤ σ') : equivariant_pair_bounds P R θ' σ' :=
  fun G c hG hP => calc
    (θ' : ℝ) * has_line_deriv_at_pairing P G ≤ θ * has_line_deriv_at_pairing P G := mul_le_mul_of_nonneg_right hθ hP.line_derivative_pairing_nonnegative
    _ ≤ σ * has_line_deriv_at_pairing R G := h G c hG hP
    _ ≤ σ' * has_line_deriv_at_pairing R G := mul_le_mul_of_nonneg_right hσ (theta_law_of_le_smul hG).symm.line_derivative_pairing_nonnegative

def IsSaturated_1 (P R : EquivariantVectorCovectorFamily a) : Prop :=
  ∀ s t : ℚ≥0, ∃ Y Q : EquivariantVectorCovectorFamily a, ScalarRetractionFamily ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ CompatibleThetaPair Y Q ∧ theta_transformation_law P Q ∧ theta_transformation_law R Q

variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1)
include hM

theorem prime_measure_bound_of_scale (hR : R.equivariant_pair_condition) (hP : P.equivariant_pair_condition) (h : theta_transformation_law P R) {θ σ : ℝ≥0}
    (hle : Le (θ • P) R) (h₁ : θ ≤ σ) (h₂ : 2 ≤ σ + p * θ) : equivariant_pair_bounds P R θ σ := fun G c hG hPG => by
  have h_loc_22470 := (theta_law_of_le_smul hG).symm
  have hr := h_loc_22470.line_derivative_pairing_nonnegative
  have h_loc_3117 := pairing_half_le_compatibility hM hR hP h hG
  have h_loc_16003 := compatibility_triangle (h.smul (θ * 2) 2) (R.theta_transformation_refl.smul 2 (θ * ((p : ℝ≥0) + 1)))
    (h.smul (θ * 2) (θ * ((p : ℝ≥0) + 1))) G
  rw [compatible_distance_smul h_loc_22470, ← EquivariantVectorCovectorFamily.smul_smul_1, ← EquivariantVectorCovectorFamily.smul_smul_1, cone_quantity_smul, EquivariantVectorCovectorFamily.smul_smul_1, mul_comm θ 2,
    ← EquivariantVectorCovectorFamily.smul_smul_1, cone_quantity_smul, compatible_submonoid_comm (θ • P), compatible_value_eq_half_sub hle (theta_transformation_smul_left hPG _) h_loc_22470,
    line_deriv_pairing_smul_left] at h_loc_16003
  push_cast at h_loc_16003
  have habs : |(2 : ℝ) - θ * (p + 1)| ≤ 2 * σ - 2 + θ * (p - 1) := by
    have h₁' : (θ : ℝ) ≤ σ := h₁
    have h₂' : (2 : ℝ) ≤ σ + p * θ := by exact_mod_cast h₂
    rw [abs_le]
    constructor <;> linarith
  have h₃ := mul_le_mul_of_nonneg_right habs hr
  have h₄ := mul_le_mul_of_nonneg_left h_loc_3117 θ.2
  change (θ : ℝ) * _ ≤ (θ : ℝ) * _ at h₄
  linarith

theorem theta_pairing_difference_bound {ε θ σ t : ℝ≥0} (h : theta_transformation_law P R) (hle : Le (θ • P) R) (hd : equivariant_pair_bounds P R θ σ)
    (hY : ScalarRetractionFamily ((ε * θ) • P) (t • R) Y) (hQ : CompatibleThetaPair Y Q) (hPQ : theta_transformation_law P Q) (matrix_submodule_condition_23 : theta_transformation_law R Q) :
    θ * (has_line_deriv_at_pairing Q P - has_line_deriv_at_pairing Y P) ≤ σ * (has_line_deriv_at_pairing Q R - has_line_deriv_at_pairing Y R) := by
  have h_loc_12612 : theta_transformation_law Y P := hY.local_sections_of_radial_contraction (theta_transformation_smul_left P.theta_transformation_refl _) (theta_transformation_smul_left h.symm _)
  have h_loc_7534 : theta_transformation_law Y R := hY.local_sections_of_radial_contraction (theta_transformation_smul_left h _) (theta_transformation_smul_left R.theta_transformation_refl _)
  obtain ⟨⟨G, hG⟩, h_loc_23769⟩ := hQ.le hM
  have h_loc_7162 : theta_transformation_law G P := hG.theta_law_of_scalar_retraction_1 h_loc_12612 hPQ.symm
  have h_loc_24413 : theta_transformation_law G R := hG.theta_law_of_scalar_retraction_1 h_loc_7534 matrix_submodule_condition_23.symm
  have h₁ : Le Y ((ε + t) • R) := lintegral_le_of_exceptional_set hY (scalar_retraction_add R ε t) (by simpa only [EquivariantVectorCovectorFamily.smul_smul_1] using hle.smul ε)
  have h₂ : Le G ((p : ℝ≥0) • Y) := (le_of_scalar_retraction hG.symm).trans h_loc_23769 (theta_transformation_smul hG.1.symm _)
  have h₃ : Le G (((p : ℝ≥0) * (ε + t)) • R) :=
    h₂.trans (by simpa only [EquivariantVectorCovectorFamily.smul_smul_1] using h₁.smul p) (theta_transformation_smul h_loc_24413 _)
  have h₄ := hd G _ h₃ h_loc_7162.symm
  rw [hG.has_line_deriv_at_pairing h_loc_12612 h_loc_7162, hG.has_line_deriv_at_pairing h_loc_7534 h_loc_24413, pairing_comm_1 G, pairing_comm_1 G]
  simpa only [add_sub_cancel_left] using h₄

theorem theta_pair_comparison {ε θ σ t : ℝ≥0} (hR : R.equivariant_pair_condition) (h : theta_transformation_law P R) (hle : Le (θ • P) R) (hd : equivariant_pair_bounds P R θ σ)
    (hε : 0 < ε) (ht : ε * σ + t = 1) (hY : ScalarRetractionFamily ((ε * θ) • P) (t • R) Y) (hQ : CompatibleThetaPair Y Q) (hPQ : theta_transformation_law P Q)
    (matrix_submodule_condition_23 : theta_transformation_law R Q) : 2 * (p - 1) * compatible_submonoid (θ • P) (σ • R) R ≤ (p - 1) * (σ * has_line_deriv_at_pairing R R - θ * has_line_deriv_at_pairing P R) +
      ε * ((2 + (p + 1) / 2) * (σ ^ 2 * has_line_deriv_at_pairing R R - 2 * σ * θ * has_line_deriv_at_pairing P R + θ ^ 2 * has_line_deriv_at_pairing P P)) := by
  have h_loc_12612 : theta_transformation_law Y P := hY.local_sections_of_radial_contraction (theta_transformation_smul_left P.theta_transformation_refl _) (theta_transformation_smul_left h.symm _)
  have h_loc_7534 : theta_transformation_law Y R := hY.local_sections_of_radial_contraction (theta_transformation_smul_left h _) (theta_transformation_smul_left R.theta_transformation_refl _)
  have ht' : (t : ℝ) = 1 - ε * σ := by
    have : (ε : ℝ) * σ + t = 1 := by exact_mod_cast ht
    linarith
  have e : ∀ Z, theta_transformation_law P Z → theta_transformation_law R Z → has_line_deriv_at_pairing Y Z = ε * θ * has_line_deriv_at_pairing P Z + (1 - ε * σ) * has_line_deriv_at_pairing R Z := fun Z hP hR => by
    rw [hY.has_line_deriv_at_pairing (theta_transformation_smul_left hP _) (theta_transformation_smul_left hR _), line_deriv_pairing_smul_left, line_deriv_pairing_smul_left, ht', NNReal.coe_mul]
  have hN : compatible_submonoid Y R R = ε * compatible_submonoid (θ • P) (σ • R) R := by
    have hsum := scalar_retraction_add R (ε * σ) t
    rw [ht, EquivariantVectorCovectorFamily.one_smul_family] at hsum
    rw [compatible_submonoid_congr hY hsum (h.smul _ _), ← EquivariantVectorCovectorFamily.smul_smul_1, ← EquivariantVectorCovectorFamily.smul_smul_1, cone_quantity_smul]
  have h₁ := theta_pairing_difference_bound hM h hle hd hY hQ hPQ matrix_submodule_condition_23
  have h₂ := infinity_distance_square_bound hR h_loc_7534
  have h₃ : R.S ^ 2 ≤ field_tower_derivation_property_of_uniformity R Q ^ 2 := pow_le_pow_left₀ (matrix_norm_nonneg _) (torsion_subspace_bound hM R hQ.place_outside) 2
  rw [hQ.eq, pairing_quadratic_formula hQ.compat, mul_pow, pairing_polarization h_loc_7534, hN, ← tendsto_self_pairing] at h₂
  rw [pairing_quadratic_formula matrix_submodule_condition_23, ← tendsto_self_pairing] at h₃
  rw [e Y h_loc_12612.symm h_loc_7534.symm, pairing_comm_1 P Y, pairing_comm_1 R Y, e Q hPQ matrix_submodule_condition_23] at h₂
  rw [pairing_comm_1 Q, pairing_comm_1 Q] at h₁
  rw [e P P.theta_transformation_refl h.symm, e R h R.theta_transformation_refl, pairing_comm_1 R P] at h₁ h₂
  have hk : (0 : ℝ) < (p + 1) * ε := by positivity
  refine le_of_mul_le_mul_left ?_ hk
  have h₄ := mul_le_mul_of_nonneg_left h₁ hk.le
  linarith

theorem scaled_le_of_measure_bound {θ σ : ℚ≥0} (hR : R.equivariant_pair_condition) (h : theta_transformation_law P R) (sat : IsSaturated_1 P R) (hle : Le ((θ : ℝ≥0) • P) R)
    (hd : equivariant_pair_bounds P R θ σ) : Le ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) := by
  refine le_of_half_gap_bound hle (h.smul _ _) (theta_transformation_smul_left R.theta_transformation_refl _) ?_
  have hp : (0 : ℝ) < p - 1 := by linarith [two_le_prime_real (p := p)]
  rw [compatible_submonoid_comm, line_deriv_pairing_smul_left, line_deriv_pairing_smul_left, le_div_iff₀ two_pos]
  refine le_of_mul_le_mul_left ?_ hp
  set D : ℝ := (2 + (p + 1) / 2) * (((σ : ℝ≥0) : ℝ) ^ 2 * has_line_deriv_at_pairing R R - 2 * (σ : ℝ≥0) * (θ : ℝ≥0) * has_line_deriv_at_pairing P R +
    ((θ : ℝ≥0) : ℝ) ^ 2 * has_line_deriv_at_pairing P P) with hD
  have hlim : Tendsto (fun n : ℕ => (p - 1) * ((σ : ℝ≥0) * has_line_deriv_at_pairing R R - (θ : ℝ≥0) * has_line_deriv_at_pairing P R) + 1 / ((n : ℝ) + 1) * D)
      atTop (𝓝 ((p - 1) * ((σ : ℝ≥0) * has_line_deriv_at_pairing R R - (θ : ℝ≥0) * has_line_deriv_at_pairing P R))) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const D).const_add _
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop ⌈σ⌉₊] with n hn
  have hε : 1 / ((n : ℚ≥0) + 1) * σ ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact (Nat.ceil_le.1 hn).trans le_self_add
  obtain ⟨Y, Q, hY, hQ, hPQ, matrix_submodule_condition_23⟩ := sat (1 / ((n : ℚ≥0) + 1) * θ) (1 - 1 / ((n : ℚ≥0) + 1) * σ)
  rw [NNRat.cast_mul] at hY
  have h₁ := theta_pair_comparison hM hR h hle hd (by positivity) (by exact_mod_cast add_tsub_cancel_of_le hε) hY hQ hPQ matrix_submodule_condition_23
  rw [← hD] at h₁
  have h₂ : (((1 / ((n : ℚ≥0) + 1) : ℚ≥0) : ℝ≥0) : ℝ) = 1 / ((n : ℝ) + 1) := by simp
  rw [h₂] at h₁
  linarith

theorem closed_set_polynomial_condition (hR : R.equivariant_pair_condition) (hP : P.equivariant_pair_condition) (h : theta_transformation_law P R) (sat : IsSaturated_1 P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (h_loc_10794 : θ < 1) (hle : Le (θ • P) R) : ∃ θ' > θ, Le (θ' • P) R := by
  have h0 : θ ≠ 0 := by rintro rfl; simp at hθ
  have h2 : 2 - p * θ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub_def, max_lt_iff]
    have : (1 : ℝ) < p * θ := by exact_mod_cast hθ
    exact ⟨by push_cast; linarith, by simp⟩
  obtain ⟨σ, hσ, hσ'⟩ := exists_nnrat_between (max_lt h_loc_10794 h2)
  rw [max_lt_iff] at hσ
  have h_le_6533 : (σ : ℝ≥0) ≠ 0 := (pos_of_gt hσ.1).ne'
  obtain ⟨τ, hτ, hτ'⟩ := exists_nnrat_between (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) hσ')
  have hd : equivariant_pair_bounds P R τ σ :=
    (prime_measure_bound_of_scale hM hR hP h hle hσ.1.le (tsub_le_iff_right.1 hσ.2.le)).mono hτ'.le le_rfl
  have h₁ := (scaled_le_of_measure_bound hM hR h sat ((le_smul P hτ'.le).trans hle (theta_transformation_smul_left h _)) hd).smul (σ : ℝ≥0)⁻¹
  rw [inv_smul_smul_family h_le_6533, EquivariantVectorCovectorFamily.smul_smul_1] at h₁
  exact ⟨_, (lt_inv_mul_iff₀ (pos_iff_ne_zero.2 h_le_6533)).2 hτ, h₁⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM in
theorem scaled_le_of_tendsto (h : theta_transformation_law P R) {u : ℕ → ℝ≥0} {θ : ℝ≥0} (hu : Tendsto u atTop (𝓝 θ))
    (hle : ∀ n, Le (u n • P) R) : Le (θ • P) R := by
  have hc : ∀ z : M.F, Tendsto (fun n => u n • z) atTop (𝓝 (θ • z)) := fun z =>
    (MetricCone.continuous_smul_apply.tendsto (θ, z)).comp (hu.prodMk_nhds tendsto_const_nhds)
  exact Le.equivariant_family_limit (Y := fun _ => R) hle (fun _ _ => P.theta_transformation_refl.smul _ _) (fun _ _ => theta_transformation_smul_left h _)
    (fun _ _ => R.theta_transformation_refl) ⟨hc _, hc _⟩ ⟨tendsto_const_nhds, tendsto_const_nhds⟩

theorem theta_comparison_of_scale (hR : R.equivariant_pair_condition) (hP : P.equivariant_pair_condition) (h : theta_transformation_law P R) (sat : IsSaturated_1 P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R := by
  have down : ∀ {s t : ℝ≥0}, s ≤ t → Le (t • P) R → Le (s • P) R := fun hst ht =>
    (le_smul P hst).trans ht (theta_transformation_smul_left h _)
  set A : Set ℝ≥0 := {t | t ≤ 1 ∧ Le (t • P) R}
  have noe_100 : BddAbove A := ⟨1, fun t ht => ht.1⟩
  have hmem : ∀ {t : ℝ≥0}, Le (t • P) R → min t 1 ∈ A := fun ht => ⟨min_le_right _ _, down (min_le_left _ _) ht⟩
  obtain ⟨u, -, hu, h_le_5357⟩ := exists_seq_tendsto_sSup ⟨_, hmem hle⟩ noe_100
  have hsup : Le (sSup A • P) R := scaled_le_of_tendsto h hu fun n => (h_le_5357 n).2
  by_cases h1 : 1 ≤ sSup A
  · simpa only [EquivariantVectorCovectorFamily.one_smul_family] using down h1 hsup
  rw [not_le] at h1
  have h_loc_5377 : θ ≤ sSup A := (min_le_iff.1 (le_csSup noe_100 (hmem hle))).resolve_right h1.not_ge
  obtain ⟨θ', h_loc_10794, hle'⟩ := closed_set_polynomial_condition hM hR hP h sat (hθ.trans_le (by gcongr)) h1 hsup
  exact absurd (le_csSup noe_100 (hmem hle')) (lt_min h_loc_10794 h1).not_ge

end Ari_102.PrimeLocalAnalysis.weighted_order_bound
