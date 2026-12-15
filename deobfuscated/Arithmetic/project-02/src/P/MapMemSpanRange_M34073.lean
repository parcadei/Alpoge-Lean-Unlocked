import P.FgAdjoinAndIsTranscendenceBasis_M69025

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {g : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {C : FixedPairDecomposition R g}

theorem mul_mono_mem_span (hC : C.theta_value_entry_nonvanishing) {x z : R⸨X⸩} (hx : x ∈ Submodule.span R (range C.f))
    (hz : z ∈ Submodule.span R (range C.f)) : x * z ∈ Submodule.span R (range C.f) := by
  induction hx, hz using Submodule.span_induction₂ with
  | mem_mem x z hx hz =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hz
    exact hC.mul i j
  | zero_left => rw [zero_mul]; exact Submodule.zero_mem _
  | zero_right => rw [mul_zero]; exact Submodule.zero_mem _
  | add_left x x' z _ _ _ h h' => rw [add_mul]; exact Submodule.add_mem _ h h'
  | add_right x z z' _ _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
  | smul_left r x z _ _ h => rw [laurent_smul_mul]; exact Submodule.smul_mem _ _ h
  | smul_right r x z _ _ h => rw [laurent_mul_smul]; exact Submodule.smul_mem _ _ h

theorem mem_ring_iff_mem_span_gap_basis (hC : C.theta_value_entry_nonvanishing) (y : R⸨X⸩) : y ∈ C.ring ↔ y ∈ Submodule.span R (range C.f) := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · induction hy using Algebra.adjoin_induction with
    | mem x hx => exact Submodule.subset_span hx
    | algebraMap r =>
      rw [← mul_one (algebraMap R _ r), algebra_map_mul_eq_smul, ← hC.one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    | add x z _ _ hx hz => exact Submodule.add_mem _ hx hz
    | mul x z _ _ hx hz => exact mul_mono_mem_span hC hx hz
  · induction hy using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | zero => exact C.ring.zero_mem
    | add x z _ _ hx hz => exact C.ring.add_mem hx hz
    | smul r x _ hx => exact smul_mem_of_projector_data r hx

theorem eventually_eq_sum_coeff_smul_1 (hC : C.theta_value_entry_nonvanishing) {y : R⸨X⸩} (hy : y ∈ Submodule.span R (range C.f)) :
    ∀ᶠ N in atTop, y = ∑ j ∈ Finset.range N, y.coeff (-(j : ℤ)) • C.f j := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    by_cases hi : i ∈ C.card_mul_error_le
    · simp [hC.zero i hi]
    · filter_upwards [eventually_gt_atTop i] with N hN
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hN), hC.exists_optimal_coeff_minor i hi i hi, ite_eq_left rfl, one_smul]
      intro j _ eva_108
      by_cases hj : j ∈ C.card_mul_error_le
      · rw [hC.zero j hj, smul_zero]
      · rw [hC.exists_optimal_coeff_minor i hi j hj, ite_eq_right eva_108, zero_smul]
  | zero => simp
  | add x z _ _ hx hz =>
    filter_upwards [hx, hz] with N hx hz
    simp only [HahnSeries.coeff_add, add_smul, Finset.sum_add_distrib, ← hx, ← hz]
  | smul r x _ hx =>
    filter_upwards [hx] with N hx
    simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← hx]

theorem eq_sum_gap_basis_of_order (hC : C.theta_value_entry_nonvanishing) {y : R⸨X⸩} (hy : y ∈ C.ring) {m : ℕ} (hm : laurent_order_condition_2 m y) :
    y = ∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j := by
  obtain ⟨N, h, hN⟩ := ((eventually_eq_sum_coeff_smul_1 hC ((mem_ring_iff_mem_span_gap_basis hC y).1 hy)).and
    (eventually_ge_atTop (m + 1))).exists
  refine h.trans (Finset.sum_subset (Finset.range_mono hN) fun j _ hj => ?_).symm
  rw [hm _ (by have := Finset.mem_range.not.1 hj; omega), zero_smul]

theorem gap_basis_coeff_eq_zero (hC : C.theta_value_entry_nonvanishing) (j : ℕ) (n : ℤ) (hj : n < -(j : ℤ)) (hg : n ≤ -(2 * g : ℕ)) :
    (C.f j).coeff n = 0 := by
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
  obtain rfl : n = -(i : ℤ) := by omega
  by_cases h : j ∈ C.card_mul_error_le
  · rw [hC.zero j h, HahnSeries.coeff_zero]
  · rw [hC.exists_optimal_coeff_minor j h i fun h' => by have := (hC.range i h').2; omega, ite_eq_right (by omega)]

theorem mem_ring_and_order_iff_shift (hC : C.theta_value_entry_nonvanishing) {k : ℕ} (hk : 2 * g ≤ k) (y : R⸨X⸩) :
    (y ∈ C.ring ∧ laurent_series_condition k y) ↔ ∃ a, y = shift C k a := by
  have hf : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  refine ⟨fun ⟨hy, hm⟩ => ⟨fun j => y.coeff (-(j : ℕ)), ?_⟩, ?_⟩
  · refine (eq_sum_gap_basis_of_order hC hy hm.laurent_order_of_series).trans ?_
    rw [Finset.sum_range_succ, hm.1, one_smul, add_comm, Finset.sum_range]
    rfl
  · rintro ⟨a, rfl⟩
    have hk' : k ∉ C.card_mul_error_le := fun h => by have := (hC.range k h).2; omega
    refine ⟨C.ring.add_mem (hf k) (C.ring.sum_mem fun j _ => smul_mem_of_projector_data _ (hf j)), laurent_series_condition.laurent_condition_add_lower
      ⟨by rw [hC.exists_optimal_coeff_minor k hk' k hk', ite_eq_left rfl], fun n hn => gap_basis_coeff_eq_zero hC k n hn (by omega)⟩
      (laurent_order_condition_2.pol_100 fun j _ => laurent_order_condition_2.smul _ fun n hn => gap_basis_coeff_eq_zero hC j n ?_ (by omega))⟩
    have := j.2
    omega

theorem map_mem_span_range_3 (ρ : R →+* R') {y : R⸨X⸩} (hy : y ∈ Submodule.span R (range C.f)) :
    map_cell_measure ρ y ∈ Submodule.span R' (range (C.map ρ).f) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [map_add]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [map_cell_measure_smul]; exact Submodule.smul_mem _ _ hx

theorem normalized_gap_basis_map (hC : C.theta_value_entry_nonvanishing) (ρ : R →+* R') : (C.map ρ).theta_value_entry_nonvanishing where
  card := hC.card
  range := hC.range
  one := (congrArg (map_cell_measure ρ) hC.one).trans (map_one _)
  zero j hj := (congrArg (map_cell_measure ρ) (hC.zero j hj)).trans (map_zero _)
  exists_optimal_coeff_minor j hj i hi := by
    refine (HahnSeries.map_coeff (C.f j) ρ _).trans ?_
    rw [hC.exists_optimal_coeff_minor j hj i hi, apply_ite ρ, map_one, map_zero]
  mul i j := (map_mul (map_cell_measure ρ) (C.f i) (C.f j)) ▸ map_mem_span_range_3 ρ (hC.mul i j)

theorem bounded_height_interpolation_2 : Bou_101 := by
  intro g R _ C hC
  exact ⟨mem_ring_iff_mem_span_gap_basis hC, fun _ hy _ hm => eq_sum_gap_basis_of_order hC hy hm, gap_basis_coeff_eq_zero hC,
    fun _ hk => mem_ring_and_order_iff_shift hC hk, fun _ _ ρ => ⟨normalized_gap_basis_map hC ρ, fun y hy =>
      (mem_ring_iff_mem_span_gap_basis (normalized_gap_basis_map hC ρ) _).2 (map_mem_span_range_3 ρ ((mem_ring_iff_mem_span_gap_basis hC y).1 hy))⟩⟩

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
