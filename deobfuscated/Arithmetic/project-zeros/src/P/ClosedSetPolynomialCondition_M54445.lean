module

public import P.FiberDegreeCompatibility_M54965

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal NNRat BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.weighted_order_bound
open MetricCone Had_100 weighted_atlas_transform EquivariantVectorCovectorFamily
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {G P Q R Y : EquivariantVectorCovectorFamily a}
theorem exists_nnrat_between {x y : ℝ≥0} (h : x < y) : ∃ r : ℚ≥0, x < r ∧ (r : ℝ≥0) < y := by
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast x.2.trans h₁.le
  have e : (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = q := by
    rw [show (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = ((q.toNNRat : ℚ≥0) : ℝ) from
      map_nnratCast NNReal.toRealHom _, ← Rat.cast_nnratCast, Rat.coe_toNNRat q hq]
  refine ⟨q.toNNRat, ?_, ?_⟩ <;> rw [← NNReal.coe_lt_coe, e] <;> assumption
def equivariant_pair_bounds (P R : EquivariantVectorCovectorFamily a) (θ σ : ℝ≥0) : Prop :=
  ∀ (G : EquivariantVectorCovectorFamily a) (c : ℝ≥0), Le G (c • R) → theta_transformation_law P G → θ * has_line_deriv_at_pairing P G ≤ σ * has_line_deriv_at_pairing R G
theorem equivariant_pair_bounds.mono {θ σ θ' σ' : ℝ≥0} (h : equivariant_pair_bounds P R θ σ) (hθ : θ' ≤ θ) (hσ : σ ≤ σ') :
    equivariant_pair_bounds P R θ' σ' := by
  intro G c hG hPG
  nlinarith [h G c hG hPG, hPG.line_derivative_pairing_nonnegative, (theta_law_of_le_smul hG).symm.line_derivative_pairing_nonnegative,
    NNReal.coe_le_coe.2 hθ, NNReal.coe_le_coe.2 hσ]
def IsSaturated_1 (P R : EquivariantVectorCovectorFamily a) : Prop :=
  ∀ s t : ℚ≥0, ∃ Y Q : EquivariantVectorCovectorFamily a,
    ScalarRetractionFamily ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ CompatibleThetaPair Y Q ∧ theta_transformation_law P Q ∧ theta_transformation_law R Q
variable [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1)
include hM
theorem prime_measure_bound_of_scale (hR : R.equivariant_pair_condition) (hP : P.equivariant_pair_condition) (h : theta_transformation_law P R) {θ σ : ℝ≥0}
    (hle : Le (θ • P) R) (h₁ : θ ≤ σ) (h₂ : 2 ≤ σ + p * θ) : equivariant_pair_bounds P R θ σ := by
  intro G c hG hPG
  have h_loc_22470 := (theta_law_of_le_smul hG).symm
  have ha := pairing_half_le_compatibility hM hR hP h hG
  have hT := compatibility_triangle (A := (θ * 2) • P) (B := (2 : ℝ≥0) • R) (C := (θ * ((p : ℝ≥0) + 1)) • R)
    (h.smul _ _) (R.theta_transformation_refl.smul _ _) (h.smul _ _) G
  have e : compatible_submonoid (θ • (2 : ℝ≥0) • P) ((2 : ℝ≥0) • R) G = 2 * compatible_submonoid (θ • P) R G := by
    rw [EquivariantVectorCovectorFamily.smul_smul_1, mul_comm, ← EquivariantVectorCovectorFamily.smul_smul_1, cone_quantity_smul]; norm_num
  rw [← EquivariantVectorCovectorFamily.smul_smul_1 θ, ← EquivariantVectorCovectorFamily.smul_smul_1 θ, cone_quantity_smul, e, compatible_submonoid_comm (θ • P),
    compatible_value_eq_half_sub hle (theta_transformation_smul_left hPG θ) h_loc_22470, line_deriv_pairing_smul_left,
    EquivariantVectorCovectorFamily.smul_smul_1 θ, compatible_distance_smul h_loc_22470] at hT
  have h_le_8483 : (θ : ℝ) ≤ σ := h₁
  have h2 : (2 : ℝ) ≤ σ + p * θ := by exact_mod_cast h₂
  have hmul := mul_le_mul_of_nonneg_left ha θ.2
  push_cast at hT hmul
  rcases le_total (2 : ℝ) (θ * (p + 1)) with hk | hk
  · rw [abs_of_nonpos (by linarith)] at hT
    nlinarith [mul_le_mul_of_nonneg_right h_le_8483 h_loc_22470.line_derivative_pairing_nonnegative, hPG.line_derivative_pairing_nonnegative]
  · rw [abs_of_nonneg (by linarith)] at hT
    nlinarith [mul_le_mul_of_nonneg_right h2 h_loc_22470.line_derivative_pairing_nonnegative, hPG.line_derivative_pairing_nonnegative]
theorem theta_pairing_difference_bound {ε θ σ t : ℝ≥0} (h : theta_transformation_law P R) (hle : Le (θ • P) R) (hd : equivariant_pair_bounds P R θ σ)
    (hY : ScalarRetractionFamily ((ε * θ) • P) (t • R) Y) (hQ : CompatibleThetaPair Y Q) (hPQ : theta_transformation_law P Q) (matrix_submodule_condition_23 : theta_transformation_law R Q) :
    θ * (has_line_deriv_at_pairing Q P - has_line_deriv_at_pairing Y P) ≤ σ * (has_line_deriv_at_pairing Q R - has_line_deriv_at_pairing Y R) := by
  have h_loc_7534 := lintegral_le_of_exceptional_set hY (scalar_retraction_add R ε t) (by rw [← EquivariantVectorCovectorFamily.smul_smul_1]; exact hle.smul ε)
  have h_loc_12612 := hY.local_sections_of_radial_contraction (theta_transformation_smul_left P.theta_transformation_refl _) (theta_transformation_smul_left h.symm _)
  have h_loc_7846 := theta_law_of_le_smul h_loc_7534
  obtain ⟨⟨G, hG⟩, h_loc_23769⟩ := CompatibleThetaPair.le hM hQ
  have h_loc_24413 := hG.theta_law_of_scalar_retraction_1 h_loc_7846 matrix_submodule_condition_23.symm
  have h_loc_7162 := hG.theta_law_of_scalar_retraction_1 h_loc_12612 hPQ.symm
  have hco_100 : Le G (((p : ℝ≥0) * (ε + t)) • R) := by
    rw [← EquivariantVectorCovectorFamily.smul_smul_1]
    exact ((le_of_scalar_retraction hG.symm).trans h_loc_23769 (theta_transformation_smul hG.1.symm _)).trans (h_loc_7534.smul _)
      (theta_transformation_smul (theta_transformation_smul h_loc_24413 _) _)
  have hD := hd G _ hco_100 h_loc_7162.symm
  rw [hG.has_line_deriv_at_pairing h_loc_12612 h_loc_7162, hG.has_line_deriv_at_pairing h_loc_7846 h_loc_24413, pairing_comm_1 G P, pairing_comm_1 G R]
  simpa using hD
theorem theta_pair_comparison {ε θ σ t : ℝ≥0} (hR : R.equivariant_pair_condition) (h : theta_transformation_law P R) (hle : Le (θ • P) R)
    (hd : equivariant_pair_bounds P R θ σ) (hε : 0 < ε) (ht : ε * σ + t = 1) (hY : ScalarRetractionFamily ((ε * θ) • P) (t • R) Y)
    (hQ : CompatibleThetaPair Y Q) (hPQ : theta_transformation_law P Q) (matrix_submodule_condition_23 : theta_transformation_law R Q) :
    2 * (p - 1) * compatible_submonoid (θ • P) (σ • R) R ≤ (p - 1) * (σ * has_line_deriv_at_pairing R R - θ * has_line_deriv_at_pairing P R) +
      ε * ((2 + (p + 1) / 2) * (σ ^ 2 * has_line_deriv_at_pairing R R - 2 * σ * θ * has_line_deriv_at_pairing P R + θ ^ 2 * has_line_deriv_at_pairing P P)) := by
  have h_loc_8984 := theta_transformation_smul_left h (ε * θ)
  have h_loc_6735 := theta_transformation_smul_left R.theta_transformation_refl t
  have hPP' := theta_transformation_smul_left P.theta_transformation_refl (ε * θ)
  have h_lt_561 := theta_transformation_smul_left h.symm t
  have h_loc_7534 := hY.local_sections_of_radial_contraction h_loc_8984 h_loc_6735
  have h_loc_12612 := hY.local_sections_of_radial_contraction hPP' h_lt_561
  have iR := hY.has_line_deriv_at_pairing h_loc_8984 h_loc_6735
  have h_loc_9411 := hY.has_line_deriv_at_pairing hPP' h_lt_561
  have polynomial_size_bound_of_real_parameter := hY.has_line_deriv_at_pairing (theta_transformation_smul_left hPQ _) (theta_transformation_smul_left matrix_submodule_condition_23 _)
  have iY := hY.has_line_deriv_at_pairing (theta_transformation_smul_left h_loc_12612.symm _) (theta_transformation_smul_left h_loc_7534.symm _)
  simp only [line_deriv_pairing_smul_left] at iR h_loc_9411 polynomial_size_bound_of_real_parameter iY
  rw [pairing_comm_1 R P] at h_loc_9411
  rw [pairing_comm_1 P Q, pairing_comm_1 R Q] at polynomial_size_bound_of_real_parameter
  rw [pairing_comm_1 P Y, h_loc_9411, pairing_comm_1 R Y, iR] at iY
  have hD := theta_pairing_difference_bound hM h hle hd hY hQ hPQ matrix_submodule_condition_23
  have hb := infinity_distance_square_bound hR h_loc_7534
  rw [mul_pow, pairing_polarization h_loc_7534, hQ.eq, pairing_quadratic_formula hQ.compat] at hb
  have hRS : R.S ^ 2 ≤ field_tower_derivation_property_of_uniformity R Q ^ 2 := pow_le_pow_left₀ (matrix_norm_nonneg _) (torsion_subspace_bound hM R hQ.place_outside) 2
  rw [pairing_quadratic_formula matrix_submodule_condition_23, pairing_comm_1 R Q] at hRS
  simp only [← tendsto_self_pairing] at hb hRS
  have h_mem_1901 : ScalarRetractionFamily ((ε * σ) • R) (t • R) R := by
    simpa only [ht, EquivariantVectorCovectorFamily.one_smul_family] using scalar_retraction_add R (ε * σ) t
  have hN : compatible_submonoid Y R R = ε * compatible_submonoid (θ • P) (σ • R) R := by
    rw [compatible_submonoid_congr hY h_mem_1901 (h.smul _ _), ← EquivariantVectorCovectorFamily.smul_smul_1, ← EquivariantVectorCovectorFamily.smul_smul_1, cone_quantity_smul]
  rw [hN] at hb
  have ht' : (t : ℝ) = 1 - ε * σ := by rw [← NNReal.coe_one, ← ht]; push_cast; ring
  push_cast at iR h_loc_9411 polynomial_size_bound_of_real_parameter iY hD hb
  rw [ht'] at iR h_loc_9411 polynomial_size_bound_of_real_parameter iY
  rw [iR, h_loc_9411] at hD
  rw [iR, polynomial_size_bound_of_real_parameter, iY] at hb
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (p + 1) * ε)
  nlinarith [mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 * (p + 1) * ε), hb, hRS]
theorem scaled_le_of_measure_bound {θ σ : ℚ≥0} (hR : R.equivariant_pair_condition) (h : theta_transformation_law P R) (sat : IsSaturated_1 P R)
    (hle : Le ((θ : ℝ≥0) • P) R) (hd : equivariant_pair_bounds P R θ σ) : Le ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) := by
  set C : ℝ := (2 + (p + 1) / 2) * ((σ : ℝ≥0) ^ 2 * has_line_deriv_at_pairing R R - 2 * (σ : ℝ≥0) * (θ : ℝ≥0) * has_line_deriv_at_pairing P R +
    (θ : ℝ≥0) ^ 2 * has_line_deriv_at_pairing P P)
  have key : ∀ ε : ℚ≥0, 0 < ε → ε * σ ≤ 1 → 2 * (p - 1) * compatible_submonoid ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) R ≤
      (p - 1) * ((σ : ℝ≥0) * has_line_deriv_at_pairing R R - (θ : ℝ≥0) * has_line_deriv_at_pairing P R) + (ε : ℝ≥0) * C := by
    intro ε hε h_le_8027
    obtain ⟨Y, Q, hY, hQ, hPQ, matrix_submodule_condition_23⟩ := sat (ε * θ) (1 - ε * σ)
    rw [NNRat.cast_mul] at hY
    refine theta_pair_comparison hM hR h hle hd (by exact_mod_cast hε) ?_ hY hQ hPQ matrix_submodule_condition_23
    rw [← NNRat.cast_mul, ← NNRat.cast_add, add_tsub_cancel_of_le h_le_8027, NNRat.cast_one]
  have hp : (1 : ℝ) ≤ p - 1 := by
    linarith [show (2 : ℝ) ≤ p by exact_mod_cast (Fact.out : p.Prime).two_le]
  have hlim : 2 * (p - 1) * compatible_submonoid ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) R ≤
      (p - 1) * ((σ : ℝ≥0) * has_line_deriv_at_pairing R R - (θ : ℝ≥0) * has_line_deriv_at_pairing P R) := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (max (σ : ℝ) (|C| / δ))
    have h_loc_5199 : (σ : ℝ) < n := (le_max_left _ _).trans_lt hn
    have form_nonneg_of_mem : (0 : ℝ) < n := (σ.cast_nonneg).trans_lt h_loc_5199
    have hk := key (1 / n) (one_div_pos.2 (by exact_mod_cast form_nonneg_of_mem)) (by
      rw [one_div, inv_mul_le_iff₀ (by exact_mod_cast form_nonneg_of_mem), mul_one]; exact_mod_cast h_loc_5199.le)
    have h_le_1542 : (((1 / n : ℚ≥0) : ℝ≥0) : ℝ) * C ≤ |C| / n := by
      push_cast; rw [one_div_mul_eq_div]; gcongr; exact le_abs_self C
    have h3 : |C| / n < δ := by
      rw [div_lt_iff₀ form_nonneg_of_mem]; linarith [(div_lt_iff₀ hδ).1 ((le_max_right _ _).trans_lt hn)]
    linarith
  refine le_of_half_gap_bound hle (h.smul _ _) (theta_transformation_smul_left R.theta_transformation_refl _) ?_
  rw [compatible_submonoid_comm, line_deriv_pairing_smul_left, line_deriv_pairing_smul_left]
  nlinarith
theorem closed_set_polynomial_condition (hR : R.equivariant_pair_condition) (hP : P.equivariant_pair_condition) (h : theta_transformation_law P R) (sat : IsSaturated_1 P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (h_loc_10794 : θ < 1) (hle : Le (θ • P) R) : ∃ θ' > θ, Le (θ' • P) R := by
  have h2 : 2 - p * θ < 1 := by
    rcases le_total ((p : ℝ≥0) * θ) 2 with h' | h'
    · rw [tsub_lt_iff_right h', show (2 : ℝ≥0) = 1 + 1 by norm_num]; exact add_lt_add_right hθ 1
    · rw [tsub_eq_zero_of_le h']; exact zero_lt_one
  obtain ⟨σ, h_loc_6297, h_lt_1193⟩ := exists_nnrat_between (max_lt h_loc_10794 h2)
  have h_ne_zero_1249 : 0 < θ := pos_of_ne_zero fun h0 => by simp [h0] at hθ
  obtain ⟨τ, hτ₁, hτ₂⟩ := exists_nnrat_between (mul_lt_of_lt_one_left h_ne_zero_1249 h_lt_1193 : (σ : ℝ≥0) * θ < θ)
  have h_le_8483 : θ ≤ σ := (le_max_left _ _).trans h_loc_6297.le
  have hd := (prime_measure_bound_of_scale hM hR hP h hle h_le_8483
    (tsub_le_iff_right.1 ((le_max_right _ _).trans h_loc_6297.le))).mono hτ₂.le le_rfl
  have h_loc_21455 := scaled_le_of_measure_bound hM hR h sat ((le_smul P hτ₂.le).trans hle (theta_transformation_smul_left h _)) hd
  have h_le_6533 : (σ : ℝ≥0) ≠ 0 := (h_ne_zero_1249.trans_le h_le_8483).ne'
  refine ⟨(σ : ℝ≥0)⁻¹ * τ, ?_, ?_⟩
  · rwa [gt_iff_lt, lt_inv_mul_iff₀ (pos_iff_ne_zero.2 h_le_6533)]
  · simpa only [EquivariantVectorCovectorFamily.smul_smul_1, inv_smul_smul_family h_le_6533] using h_loc_21455.smul (σ : ℝ≥0)⁻¹
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM in
theorem scaled_le_of_tendsto (h : theta_transformation_law P R) {u : ℕ → ℝ≥0} {θ : ℝ≥0} (hu : Tendsto u atTop (𝓝 θ))
    (hle : ∀ n, Le (u n • P) R) : Le (θ • P) R :=
  Le.equivariant_family_limit hle (fun _ _ => P.theta_transformation_refl.smul _ _) (fun _ _ => theta_transformation_smul_left h _)
    (fun _ _ => R.theta_transformation_refl)
    ⟨(MetricCone.continuous_smul_apply.tendsto (θ, P.f 0)).comp (hu.prodMk_nhds tendsto_const_nhds),
      (MetricCone.continuous_smul_apply.tendsto (θ, P.h 0)).comp (hu.prodMk_nhds tendsto_const_nhds)⟩
    ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem theta_comparison_of_scale (hR : R.equivariant_pair_condition) (hP : P.equivariant_pair_condition) (h : theta_transformation_law P R) (sat : IsSaturated_1 P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R := by
  rcases le_or_gt 1 θ with h1 | h1
  · exact (by simpa only [EquivariantVectorCovectorFamily.one_smul_family] using le_smul P h1 : Le P (θ • P)).trans hle h
  set S : Set ℝ≥0 := {x | θ ≤ x ∧ x ≤ 1 ∧ Le (x • P) R}
  have hS : IsClosed S := IsSeqClosed.isClosed fun {u x} hu hx =>
    ⟨ge_of_tendsto' hx fun n => (hu n).1, le_of_tendsto' hx fun n => (hu n).2.1,
      scaled_le_of_tendsto h hx fun n => (hu n).2.2⟩
  have hbdd : BddAbove S := ⟨1, fun x hx => hx.2.1⟩
  obtain ⟨hT₁, hT₂, hT₃⟩ := hS.csSup_mem ⟨θ, le_rfl, h1.le, hle⟩ hbdd
  rcases hT₂.lt_or_eq with hT | hT
  · obtain ⟨θ', h_loc_10794, hle'⟩ := closed_set_polynomial_condition hM hR hP h sat (hθ.trans_le (by gcongr)) hT hT₃
    exact absurd (le_csSup hbdd ⟨le_min (hT₁.trans h_loc_10794.le) h1.le, min_le_right _ _,
      (le_smul P (min_le_left _ _)).trans hle' (theta_transformation_smul_left h _)⟩) (lt_min h_loc_10794 hT).not_ge
  · simpa only [hT, EquivariantVectorCovectorFamily.one_smul_family] using hT₃

end Ari_102.PrimeLocalAnalysis.weighted_order_bound
