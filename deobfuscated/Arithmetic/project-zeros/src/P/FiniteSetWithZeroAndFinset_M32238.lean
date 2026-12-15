module

public import P.ExistsThresholdForLogBound_M45441
public import P.AlgebraicIndependentOfAdjoinEqTop_M78089
public import P.DistNormalizeLeOfZero_M88122

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace coprime_power_twist_height_bound

section Lattice
variable {L : Type} [CompleteValuedLattice L] {δ : ℝ}

def lower_rescaled_filtration (hδ : 0 < δ) (w : Mri_100 L) : Mri_100 L := ((1 / 2 : ℝ≥0) • w).modular_transition δ 0 hδ
def upper_rescaled_filtration (hδ : 0 < δ) (w : Mri_100 L) : Mri_100 L :=
  (((1 / 2 : ℝ≥0) • w).represents_ultralimit_scalar_action (δ / 2)).modular_transition δ 0 hδ

theorem even_filtration_step (hδ : 0 < δ) (w : Mri_100 L) (a : ℝ) :
    (lower_rescaled_filtration hδ w).step a = w.step ((2 * ⌈a / δ⌉ : ℤ) * δ) := by
  rw [lower_rescaled_filtration, Mri_100.rounded_filtration_step, Mri_100.smul_step_bounds (by norm_num)]
  simp only [sub_zero, zero_add]
  push_cast
  ring_nf
theorem odd_filtration_step (hδ : 0 < δ) (w : Mri_100 L) (a : ℝ) :
    (upper_rescaled_filtration hδ w).step a = w.step ((2 * ⌈a / δ⌉ - 1 : ℤ) * δ) := by
  rw [upper_rescaled_filtration, Mri_100.rounded_filtration_step, Mri_100.shift_step, Mri_100.smul_step_bounds (by norm_num)]
  simp only [sub_zero, zero_add]
  push_cast
  ring_nf
theorem ceil_mul_div_cancel (hδ : 0 < δ) (i : ℤ) : ⌈(i * δ) / δ⌉ = i := by
  rw [mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]
theorem scale_radius_of_step_eq (hδ : 0 < δ) {r : ℕ} {w y : Mri_100 L} (hw : scale_radius_condition_1 w δ (r * δ + r * δ))
    {j : ℤ} (h₀ : 0 ≤ j) (h₁ : j ≤ 1) (hy : ∀ a, y.step a = w.step ((2 * ⌈a / δ⌉ - j : ℤ) * δ)) :
    scale_radius_condition_1 y δ (r * δ) := by
  have j₀ : (0 : ℝ) ≤ j := by exact_mod_cast h₀
  have j₁ : (j : ℝ) ≤ 1 := by exact_mod_cast h₁
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [hy, hy, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [hy, neg_div, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_neg, Int.floor_natCast]
    refine top_le_iff.1 (hw.2.1.ge.trans (w.anti ?_))
    push_cast
    nlinarith
  · rw [hy]
    have hc : (r : ℤ) + 1 ≤ ⌈a / δ⌉ := Int.lt_ceil.2 (by push_cast; rwa [lt_div_iff₀ hδ])
    have hc' : (r : ℝ) + 1 ≤ (⌈a / δ⌉ : ℝ) := by exact_mod_cast hc
    refine hw.2.2 _ ?_
    push_cast
    nlinarith
theorem scale_radius_even_filtration (hδ : 0 < δ) {r : ℕ} {w : Mri_100 L} (hw : scale_radius_condition_1 w δ (r * δ + r * δ)) :
    scale_radius_condition_1 (lower_rescaled_filtration hδ w) δ (r * δ) :=
  scale_radius_of_step_eq hδ hw (j := 0) le_rfl zero_le_one fun a => by rw [even_filtration_step, sub_zero]
theorem scale_radius_odd_filtration (hδ : 0 < δ) {r : ℕ} {w : Mri_100 L} (hw : scale_radius_condition_1 w δ (r * δ + r * δ)) :
    scale_radius_condition_1 (upper_rescaled_filtration hδ w) δ (r * δ) :=
  scale_radius_of_step_eq hδ hw (j := 1) zero_le_one le_rfl (odd_filtration_step hδ w)
theorem sum_even_add_odd_eq_sum (f : ℤ → ℝ) (r : ℕ) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i - 1) =
      ∑ i ∈ Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : ℤ => Even i) f]
  congr 1
  · refine Finset.sum_nbij' (2 * ·) (· / 2) ?_ ?_ ?_ ?_ ?_ <;> intro i hi <;>
      simp_all [Int.even_iff] <;> omega
  · refine Finset.sum_nbij' (2 * · - 1) ((· + 1) / 2) ?_ ?_ ?_ ?_ ?_ <;> intro i hi <;>
      simp_all [Int.even_iff] <;> omega
theorem integral_step_split (hδ : 0 < δ) {r : ℕ} {w : Mri_100 L} (hw : scale_radius_condition_1 w δ (r * δ + r * δ))
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    (∫ a, χ ((lower_rescaled_filtration hδ w).step a)) + ∫ a, χ ((upper_rescaled_filtration hδ w).step a) = ∫ a, χ (w.step a) := by
  have e := sum_even_add_odd_eq_sum (fun i : ℤ => χ (w.step (i * δ))) r
  rw [(scale_radius_even_filtration hδ hw).integral_step_eq_sum_1 hδ χ h₀ h₁ le_rfl,
    (scale_radius_odd_filtration hδ hw).integral_step_eq_sum_1 hδ χ h₀ h₁ le_rfl,
    hw.integral_step_eq_sum_1 hδ χ h₀ h₁ (r := 2 * r) (le_of_eq (by push_cast; ring)), ← e, mul_add]
  congr 2 <;> refine Finset.sum_congr rfl fun i _ => ?_
  · rw [even_filtration_step, ceil_mul_div_cancel hδ]
  · rw [odd_filtration_step, ceil_mul_div_cancel hδ]
theorem half_smul_sum_eq_mid (y z : Mri_100 L) : (1 / 2 : ℝ≥0) • (y ⊞₂ z) = mid y z := by
  rw [box, smul_smul]
  norm_num
variable (hm : paired_integrals_eq_diagonal L = 1)
include hm

theorem filtration_norm_le_add_delta (hδ : 0 < δ) (x : Mri_100 L) : isi_100 (x.modular_transition δ 0 hδ).exists_maximal_ideal_of_valuation ≤ isi_100 x.exists_maximal_ideal_of_valuation + δ := by
  have h₁ := Mri_100.dist_normalize_le_of_zero hm (x.modular_transition δ 0 hδ) x
  have h₂ := Mri_100.dist_discretization_le hδ x (θ := 0)
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at h₂
  have h₃ := dist_triangle (x.modular_transition δ 0 hδ).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation 0
  simp only [isi_100]
  linarith
theorem norm_le_of_filtration {y : Mri_100 L} {R : ℝ} (hR : 0 ≤ R) (hy : scale_radius_condition_1 y δ R) : isi_100 y.exists_maximal_ideal_of_valuation ≤ R :=
  (Mri_100.size_le_of_bounded_filtration hm y).trans <| (sq_le_sq₀ (matrix_norm_nonneg y) hR).1 <| by
    simpa [hm] using Mri_100.filtration_square_le hy.2.1 hy.2.2
theorem filtration_norm_sq_bound {y z u : Mri_100 L} {R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R)
    (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R) (hu : isi_100 u.exists_maximal_ideal_of_valuation ≤ isi_100 (mid y z).exists_maximal_ideal_of_valuation + δ) :
    isi_100 u.exists_maximal_ideal_of_valuation ^ 2 ≤ (isi_100 y.exists_maximal_ideal_of_valuation ^ 2 + isi_100 z.exists_maximal_ideal_of_valuation ^ 2) / 2 - dist y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation ^ 2 / 4 + 3 * R * δ := by
  have hc := Mri_100.midpoint_squared_distance_bound hm y z
  have ny := norm_le_of_filtration hm (hδ.le.trans hR) hy
  have nz := norm_le_of_filtration hm (hδ.le.trans hR) hz
  have u₀ := matrix_norm_nonneg u.exists_maximal_ideal_of_valuation
  have mem_theta_addition_law_iff : isi_100 (mid y z).exists_maximal_ideal_of_valuation ≤ R := (sq_le_sq₀ (matrix_norm_nonneg _) (hδ.le.trans hR)).1 (by
    nlinarith [sq_nonneg (dist y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation), matrix_norm_nonneg y.exists_maximal_ideal_of_valuation, matrix_norm_nonneg z.exists_maximal_ideal_of_valuation])
  nlinarith [mul_le_mul hu hu u₀ (u₀.trans hu), mul_le_mul_of_nonneg_right mem_theta_addition_law_iff hδ.le,
    mul_le_mul_of_nonneg_right hR hδ.le]
theorem midpoint_upper_approximation (hδ : 0 < δ) (y z : Mri_100 L) :
    isi_100 (lower_rescaled_filtration hδ (y ⊞₂ z)).exists_maximal_ideal_of_valuation ≤ isi_100 (mid y z).exists_maximal_ideal_of_valuation + δ := by
  rw [lower_rescaled_filtration, half_smul_sum_eq_mid]
  exact filtration_norm_le_add_delta hm hδ _
theorem midpoint_lower_approximation (hδ : 0 < δ) (y z : Mri_100 L) :
    isi_100 (upper_rescaled_filtration hδ (y ⊞₂ z)).exists_maximal_ideal_of_valuation ≤ isi_100 (mid y z).exists_maximal_ideal_of_valuation + δ := by
  rw [upper_rescaled_filtration, half_smul_sum_eq_mid]
  simpa only [Mri_100.scalar_action_preserves_valuation hm] using filtration_norm_le_add_delta hm hδ ((mid y z).represents_ultralimit_scalar_action (δ / 2))
end Lattice

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (ν : A.LocalDivisorSpaces)

def FiniteSetWithZeroAndFinset (A : DenseRationalPlaceSystem) (δ R : ℝ) : Set A.M.F := {y | A.type_a_weight_parity_condition y ∧ scale_radius_condition_1 y δ R}

def exists_bounded_degree_map (Λ : ℝ) (y : A.M.F) : ℝ := -d.local_divisor_weight ν y - Λ / 2 * isi_100 y.exists_maximal_ideal_of_valuation ^ 2

theorem pairing_singleton_eq_integral (A : DenseRationalPlaceSystem) : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.mass
theorem weight_parity_even_filtration {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (witt_linear_map : A.type_a_weight_parity_condition w) : A.type_a_weight_parity_condition (lower_rescaled_filtration hδ w) :=
  (witt_linear_map.smul _).modular_transition 0 hδ
theorem weight_parity_odd_filtration {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (witt_linear_map : A.type_a_weight_parity_condition w) : A.type_a_weight_parity_condition (upper_rescaled_filtration hδ w) :=
  ((witt_linear_map.smul _).represents_ultralimit_scalar_action _).modular_transition 0 hδ
theorem local_divisor_weight_split {δ : ℝ} (hδ : 0 < δ) {r : ℕ} {w : A.M.F} (witt_linear_map : A.type_a_weight_parity_condition w)
    (hw : scale_radius_condition_1 w δ (r * δ + r * δ)) :
    d.local_divisor_weight ν (lower_rescaled_filtration hδ w) + d.local_divisor_weight ν (upper_rescaled_filtration hδ w) = d.local_divisor_weight ν w := by
  have h := integral_step_split hδ hw (d.local_divisor_weight_1 ν) (d.local_divisor_weight_bot ν) (d.local_divisor_weight_top ν)
  rw [d.local_divisor_weight_eq_neg_integral ν (weight_parity_even_filtration hδ witt_linear_map), d.local_divisor_weight_eq_neg_integral ν (weight_parity_odd_filtration hδ witt_linear_map),
    d.local_divisor_weight_eq_neg_integral ν witt_linear_map]
  linarith
theorem exists_finite_ball_approximation {C δ Λ : ℝ} (hC : d.measure_bound_condition C) (hδ : 0 < δ) (hΛ : 0 ≤ Λ) {r : ℕ}
    (hr : δ ≤ r * δ) {y z : A.M.F} (hy : y ∈ FiniteSetWithZeroAndFinset A δ (r * δ)) (hz : z ∈ FiniteSetWithZeroAndFinset A δ (r * δ)) :
    ∃ u ∈ FiniteSetWithZeroAndFinset A δ (r * δ), (exists_bounded_degree_map d ν Λ y + exists_bounded_degree_map d ν Λ z) / 2 + Λ * dist y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation ^ 2 / 8 -
      (C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ) ≤ exists_bounded_degree_map d ν Λ u := by
  obtain ⟨exists_map_of_commuting_action, my⟩ := hy
  obtain ⟨finite_of_separating_valuations, prime_ideal_matrix_lift⟩ := hz
  have hm := pairing_singleton_eq_integral A
  have witt_linear_map := exists_map_of_commuting_action.box finite_of_separating_valuations
  have monodromy_sup := my.box hδ prime_ideal_matrix_lift
  have hb := d.local_divisor_weight_add_le ν hC hδ hr exists_map_of_commuting_action finite_of_separating_valuations my prime_ideal_matrix_lift
  have hs := local_divisor_weight_split d ν hδ witt_linear_map monodromy_sup
  have ne := mul_le_mul_of_nonneg_left
    (filtration_norm_sq_bound hm hδ hr my prime_ideal_matrix_lift (midpoint_upper_approximation hm hδ y z)) hΛ
  have no := mul_le_mul_of_nonneg_left
    (filtration_norm_sq_bound hm hδ hr my prime_ideal_matrix_lift (midpoint_lower_approximation hm hδ y z)) hΛ
  by_cases h : exists_bounded_degree_map d ν Λ (upper_rescaled_filtration hδ (y ⊞₂ z)) ≤ exists_bounded_degree_map d ν Λ (lower_rescaled_filtration hδ (y ⊞₂ z))
  · refine ⟨_, ⟨weight_parity_even_filtration hδ witt_linear_map, scale_radius_even_filtration hδ monodromy_sup⟩, ?_⟩
    simp only [exists_bounded_degree_map] at h ⊢
    linarith
  · refine ⟨_, ⟨weight_parity_odd_filtration hδ witt_linear_map, scale_radius_odd_filtration hδ monodromy_sup⟩, ?_⟩
    simp only [exists_bounded_degree_map] at h ⊢
    linarith
end coprime_power_twist_height_bound
end Ari_102
