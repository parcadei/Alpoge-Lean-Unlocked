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
def upper_rescaled_filtration (hδ : 0 < δ) (w : Mri_100 L) : Mri_100 L := (((1 / 2 : ℝ≥0) • w).represents_ultralimit_scalar_action (δ / 2)).modular_transition δ 0 hδ

theorem even_filtration_step (hδ : 0 < δ) (w : Mri_100 L) (a : ℝ) :
    (lower_rescaled_filtration hδ w).step a = w.step ((2 * ⌈a / δ⌉ : ℤ) * δ) := by
  rw [lower_rescaled_filtration, Mri_100.rounded_filtration_step, Mri_100.smul_step_bounds (by norm_num), sub_zero]
  congr 1; push_cast; ring

theorem odd_filtration_step (hδ : 0 < δ) (w : Mri_100 L) (a : ℝ) :
    (upper_rescaled_filtration hδ w).step a = w.step ((2 * ⌈a / δ⌉ - 1 : ℤ) * δ) := by
  rw [upper_rescaled_filtration, Mri_100.rounded_filtration_step, Mri_100.shift_step, Mri_100.smul_step_bounds (by norm_num), sub_zero]
  congr 1; push_cast; ring

theorem ceil_mul_div_cancel (hδ : 0 < δ) (i : ℤ) : ⌈(i * δ) / δ⌉ = i := by
  rw [mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]

theorem scale_radius_of_step_eq (hδ : 0 < δ) {r : ℕ} {w y : Mri_100 L} (hw : scale_radius_condition_1 w δ (r * δ + r * δ)) {j : ℤ} (h₀ : 0 ≤ j)
    (h₁ : j ≤ 1) (hy : ∀ a, y.step a = w.step ((2 * ⌈a / δ⌉ - j : ℤ) * δ)) : scale_radius_condition_1 y δ (r * δ) := by
  have j₀ : (0 : ℝ) ≤ j := by exact_mod_cast h₀
  have j₁ : (j : ℝ) ≤ 1 := by exact_mod_cast h₁
  refine ⟨fun a => by rw [hy, hy, mul_comm δ, ceil_mul_div_cancel hδ], ?_, fun a ha => ?_⟩
  · rw [hy, show -(r * δ) = ((-r : ℤ) : ℝ) * δ by push_cast; ring, ceil_mul_div_cancel hδ, eq_top_iff, ← hw.2.1]
    refine w.anti ?_
    push_cast
    nlinarith
  · have lt : (r : ℤ) < ⌈a / δ⌉ := Int.lt_ceil.2 (by rw [lt_div_iff₀ hδ]; exact_mod_cast ha)
    have le : (r : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast lt
    rw [hy]
    refine hw.2.2 _ ?_
    push_cast
    nlinarith

theorem scale_radius_even_filtration (hδ : 0 < δ) {r : ℕ} {w : Mri_100 L} (hw : scale_radius_condition_1 w δ (r * δ + r * δ)) :
    scale_radius_condition_1 (lower_rescaled_filtration hδ w) δ (r * δ) :=
  scale_radius_of_step_eq hδ hw le_rfl zero_le_one fun a => by rw [even_filtration_step, sub_zero]

theorem scale_radius_odd_filtration (hδ : 0 < δ) {r : ℕ} {w : Mri_100 L} (hw : scale_radius_condition_1 w δ (r * δ + r * δ)) :
    scale_radius_condition_1 (upper_rescaled_filtration hδ w) δ (r * δ) :=
  scale_radius_of_step_eq hδ hw zero_le_one le_rfl (odd_filtration_step hδ w)

theorem sum_even_add_odd_eq_sum (f : ℤ → ℝ) (r : ℕ) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i - 1) =
      ∑ i ∈ Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ)) (fun i => i % 2 = 0)]
  congr 1
  · refine Finset.sum_bij' (fun i _ => 2 * i) (fun i _ => i / 2) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
      simp only [Finset.mem_filter, Finset.mem_Ioc] <;> omega
  · refine Finset.sum_bij' (fun i _ => 2 * i - 1) (fun i _ => (i + 1) / 2) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
      simp only [Finset.mem_filter, Finset.mem_Ioc] <;> omega

theorem integral_step_split (hδ : 0 < δ) {r : ℕ} {w : Mri_100 L} (hw : scale_radius_condition_1 w δ (r * δ + r * δ)) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    (∫ a, χ ((lower_rescaled_filtration hδ w).step a)) + ∫ a, χ ((upper_rescaled_filtration hδ w).step a) = ∫ a, χ (w.step a) := by
  rw [(scale_radius_even_filtration hδ hw).integral_step_eq_sum_1 hδ χ h₀ h₁ le_rfl, (scale_radius_odd_filtration hδ hw).integral_step_eq_sum_1 hδ χ h₀ h₁ le_rfl,
    hw.integral_step_eq_sum_1 hδ χ h₀ h₁ (r := 2 * r) (by push_cast; linarith), ← mul_add,
    ← sum_even_add_odd_eq_sum (fun i => χ (w.step (i * δ))) r]
  simp only [even_filtration_step, odd_filtration_step, ceil_mul_div_cancel hδ]

theorem half_smul_sum_eq_mid (y z : Mri_100 L) : (1 / 2 : ℝ≥0) • (y ⊞₂ z) = mid y z := by
  rw [box, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]

variable (hm : paired_integrals_eq_diagonal L = 1)
include hm

theorem filtration_norm_le_add_delta (hδ : 0 < δ) (x : Mri_100 L) : isi_100 (x.modular_transition δ 0 hδ).exists_maximal_ideal_of_valuation ≤ isi_100 x.exists_maximal_ideal_of_valuation + δ := by
  have mab_100 := (Mri_100.dist_normalize_le_of_zero hm _ _).trans (Mri_100.dist_discretization_le (θ := 0) hδ x)
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at mab_100
  linarith [dist_triangle (x.modular_transition δ 0 hδ).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation 0, show isi_100 x.exists_maximal_ideal_of_valuation = dist x.exists_maximal_ideal_of_valuation 0 from rfl,
    show isi_100 (x.modular_transition δ 0 hδ).exists_maximal_ideal_of_valuation = dist (x.modular_transition δ 0 hδ).exists_maximal_ideal_of_valuation 0 from rfl]

theorem norm_le_of_filtration {y : Mri_100 L} {R : ℝ} (hR : 0 ≤ R) (hy : scale_radius_condition_1 y δ R) : isi_100 y.exists_maximal_ideal_of_valuation ≤ R := by
  have := Mri_100.filtration_square_le hy.2.1 hy.2.2
  rw [hm, mul_one] at this
  exact (Mri_100.size_le_of_bounded_filtration hm y).trans (abs_le_of_sq_le_sq' this hR).2

theorem filtration_norm_sq_bound {y z u : Mri_100 L} {R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R) (hy : scale_radius_condition_1 y δ R) (hz : scale_radius_condition_1 z δ R)
    (hu : isi_100 u.exists_maximal_ideal_of_valuation ≤ isi_100 (mid y z).exists_maximal_ideal_of_valuation + δ) :
    isi_100 u.exists_maximal_ideal_of_valuation ^ 2 ≤ (isi_100 y.exists_maximal_ideal_of_valuation ^ 2 + isi_100 z.exists_maximal_ideal_of_valuation ^ 2) / 2 - dist y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation ^ 2 / 4 + 3 * R * δ := by
  have local_pair_relation : 0 ≤ R := hδ.le.trans hR
  have cn := Mri_100.midpoint_squared_distance_bound hm y z
  have ry := pow_le_pow_left₀ (matrix_norm_nonneg _) (norm_le_of_filtration hm local_pair_relation hy) 2
  have sum_mul_vec_smul := pow_le_pow_left₀ (matrix_norm_nonneg _) (norm_le_of_filtration hm local_pair_relation hz) 2
  have matrix_map_mul_1 : isi_100 (mid y z).exists_maximal_ideal_of_valuation ≤ R :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (dist y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation)]) local_pair_relation).2
  have := pow_le_pow_left₀ (matrix_norm_nonneg _) hu 2
  nlinarith

theorem midpoint_upper_approximation (hδ : 0 < δ) (y z : Mri_100 L) : isi_100 (lower_rescaled_filtration hδ (y ⊞₂ z)).exists_maximal_ideal_of_valuation ≤ isi_100 (mid y z).exists_maximal_ideal_of_valuation + δ := by
  rw [lower_rescaled_filtration, half_smul_sum_eq_mid]; exact filtration_norm_le_add_delta hm hδ _

theorem midpoint_lower_approximation (hδ : 0 < δ) (y z : Mri_100 L) : isi_100 (upper_rescaled_filtration hδ (y ⊞₂ z)).exists_maximal_ideal_of_valuation ≤ isi_100 (mid y z).exists_maximal_ideal_of_valuation + δ := by
  rw [upper_rescaled_filtration, half_smul_sum_eq_mid, ← Mri_100.scalar_action_preserves_valuation hm (mid y z) (δ / 2)]; exact filtration_norm_le_add_delta hm hδ _
end Lattice

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (ν : A.LocalDivisorSpaces)

def FiniteSetWithZeroAndFinset (A : DenseRationalPlaceSystem) (δ R : ℝ) : Set A.M.F := {y | A.type_a_weight_parity_condition y ∧ scale_radius_condition_1 y δ R}

def exists_bounded_degree_map (Λ : ℝ) (y : A.M.F) : ℝ := -d.local_divisor_weight ν y - Λ / 2 * isi_100 y.exists_maximal_ideal_of_valuation ^ 2

theorem pairing_singleton_eq_integral (A : DenseRationalPlaceSystem) : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.mass

theorem weight_parity_even_filtration {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (witt_linear_map : A.type_a_weight_parity_condition w) : A.type_a_weight_parity_condition (lower_rescaled_filtration hδ w) :=
  (witt_linear_map.smul _).modular_transition 0 hδ

theorem weight_parity_odd_filtration {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (witt_linear_map : A.type_a_weight_parity_condition w) : A.type_a_weight_parity_condition (upper_rescaled_filtration hδ w) :=
  ((witt_linear_map.smul _).represents_ultralimit_scalar_action _).modular_transition 0 hδ

theorem local_divisor_weight_split {δ : ℝ} (hδ : 0 < δ) {r : ℕ} {w : A.M.F} (witt_linear_map : A.type_a_weight_parity_condition w) (hw : scale_radius_condition_1 w δ (r * δ + r * δ)) :
    d.local_divisor_weight ν (lower_rescaled_filtration hδ w) + d.local_divisor_weight ν (upper_rescaled_filtration hδ w) = d.local_divisor_weight ν w := by
  rw [d.local_divisor_weight_eq_neg_integral ν witt_linear_map, d.local_divisor_weight_eq_neg_integral ν (weight_parity_even_filtration hδ witt_linear_map), d.local_divisor_weight_eq_neg_integral ν (weight_parity_odd_filtration hδ witt_linear_map),
    ← integral_step_split hδ hw (d.local_divisor_weight_1 ν) (d.local_divisor_weight_bot ν) (d.local_divisor_weight_top ν), neg_add]

theorem exists_finite_ball_approximation {C δ Λ : ℝ} (hC : d.measure_bound_condition C) (hδ : 0 < δ) (hΛ : 0 ≤ Λ) {r : ℕ} (hr : δ ≤ r * δ)
    {y z : A.M.F} (hy : y ∈ FiniteSetWithZeroAndFinset A δ (r * δ)) (hz : z ∈ FiniteSetWithZeroAndFinset A δ (r * δ)) :
    ∃ u ∈ FiniteSetWithZeroAndFinset A δ (r * δ), (exists_bounded_degree_map d ν Λ y + exists_bounded_degree_map d ν Λ z) / 2 + Λ * dist y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation ^ 2 / 8 -
      (C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ) ≤ exists_bounded_degree_map d ν Λ u := by
  have witt_linear_map := hy.1.box hz.1
  have hw := scale_radius_condition_1.box hδ hy.2 hz.2
  have box := d.local_divisor_weight_add_le ν hC hδ hr hy.1 hz.1 hy.2 hz.2
  have exists_balanced_sum_decomposition := local_divisor_weight_split d ν hδ witt_linear_map hw
  have even := mul_le_mul_of_nonneg_left
    (filtration_norm_sq_bound (pairing_singleton_eq_integral A) hδ hr hy.2 hz.2 (midpoint_upper_approximation (pairing_singleton_eq_integral A) hδ y z)) hΛ
  have odd := mul_le_mul_of_nonneg_left
    (filtration_norm_sq_bound (pairing_singleton_eq_integral A) hδ hr hy.2 hz.2 (midpoint_lower_approximation (pairing_singleton_eq_integral A) hδ y z)) hΛ
  rcases le_total (d.local_divisor_weight ν (lower_rescaled_filtration hδ (y ⊞₂ z))) (d.local_divisor_weight ν (upper_rescaled_filtration hδ (y ⊞₂ z))) with le | le
  · refine ⟨_, ⟨weight_parity_even_filtration hδ witt_linear_map, scale_radius_even_filtration hδ hw⟩, ?_⟩
    simp only [exists_bounded_degree_map]
    linarith
  · refine ⟨_, ⟨weight_parity_odd_filtration hδ witt_linear_map, scale_radius_odd_filtration hδ hw⟩, ?_⟩
    simp only [exists_bounded_degree_map]
    linarith

end coprime_power_twist_height_bound
end Ari_102
