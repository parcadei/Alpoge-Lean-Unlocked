module

public import P.ExistsValuationAdaptedCoordinates_M29566
public import P.HalfSupportIntegralEqRange_M85615

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteConfigurations_2
open Flat (half_support_integral)
variable {E : Finset ℝ}

structure FiltrationBreakpoints (E : Finset ℝ) (n : ℕ) (e : Fin (n + 1) → ℝ) : Prop where
  mono : StrictMono e
  zero : e 0 = 0
  image : (univ.image fun α : Fin n => e α.succ) = E

theorem exists_additive_lp_isometry (hE : ∀ a ∈ E, 0 < a) : ∃ n e, FiltrationBreakpoints E n e :=
  ⟨E.card, Fin.cons 0 (E.orderEmbOfFin rfl),
    Fin.strictMono_cons.2
      ⟨fun j => hE _ (E.orderEmbOfFin_mem rfl j), (E.orderEmbOfFin rfl).strictMono⟩,
    Fin.cons_zero _ _, by simpa using E.image_orderEmbOfFin_univ rfl⟩

namespace FiltrationBreakpoints
variable {n : ℕ} {e : Fin (n + 1) → ℝ} (h : FiltrationBreakpoints E n e)
include h

theorem exists_coordinate_representative {a : ℝ} (ha : a ∈ E) : ∃ α : Fin n, e α.succ = a := by
  rw [← h.image] at ha
  simpa using ha

theorem nonneg_of_invariant_approximation (k : Fin (n + 1)) : 0 ≤ e k :=
  h.zero.symm.trans_le (h.mono.monotone (Fin.zero_le _))

theorem localized_indicator_weight_sub_eq (a : ℝ) (ha : a ∈ E) : 0 < a := by
  obtain ⟨α, rfl⟩ := h.exists_coordinate_representative ha
  exact h.zero.symm.trans_lt (h.mono (Fin.succ_pos α))

theorem le_last_of_mem_1 (a : ℝ) (ha : a ∈ E) : a ≤ e (Fin.last n) := by
  obtain ⟨α, rfl⟩ := h.exists_coordinate_representative ha
  exact h.mono.monotone (Fin.le_last _)

theorem entry_eq_zero_or_mem (k : Fin (n + 1)) : e k = 0 ∨ e k ∈ E := by
  refine Fin.cases (.inl h.zero) (fun α => .inr ?_) k
  exact h.image ▸ mem_image_of_mem _ (mem_univ α)

theorem bounded_filtration_square_formula : ∑ α : Fin n, (e α.succ - e α.castSucc) = e (Fin.last n) := by
  rw [sum_sub_distrib]
  linarith [Fin.sum_univ_succ e, Fin.sum_univ_castSucc e, h.zero]

theorem abel (l : Fin (n + 2) → ℝ) (hl : l (Fin.last _) = 0) :
    ∑ k : Fin (n + 1), e k * (l k.castSucc - l k.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * l α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [h.zero, zero_mul, zero_add, Fin.succ_last, hl, mul_zero, add_zero, Fin.succ_castSucc]

end FiltrationBreakpoints

open Classical in
def sharp_mordell_with_iff (E : Finset ℝ) (y : ℝ) : Finset (real_matrix_index E) :=
  {p | ∀ a, p = .inr a → (a : ℝ) ≤ y}

theorem left_flag_mem {y : ℝ} (b : Bool) : .inl b ∈ sharp_mordell_with_iff E y := by
  simp [sharp_mordell_with_iff]

theorem inr_mem_cutoff_iff {y : ℝ} {a : E} : .inr a ∈ sharp_mordell_with_iff E y ↔ (a : ℝ) ≤ y := by
  simp only [sharp_mordell_with_iff, mem_filter, mem_univ, true_and, Sum.inr.injEq]
  exact ⟨fun h => h a rfl, fun h b hb => hb ▸ h⟩

theorem fiber_relations_eq_zero_level (hE : ∀ a ∈ E, 0 < a) : level_seven_fiber_relations E = sharp_mordell_with_iff E 0 := by
  ext ((_ | _) | a) <;> simp [level_seven_fiber_relations, left_flag_mem, inr_mem_cutoff_iff, hE]

theorem etale_system_eq_limit_system {y : ℝ} (hy : ∀ a ∈ E, a ≤ y) : univ = sharp_mordell_with_iff E y := by
  ext ((_ | _) | a) <;> simp [left_flag_mem, inr_mem_cutoff_iff, hy]

theorem linear_coeff_bound_nonneg (j : ℕ) : 0 ≤ det_scaled_evaluations_eq_smul j := Real.sqrt_nonneg _

private theorem scaled_pair_mem_segment {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) (w : ℝ) :
    (!₂[a * w, 0] : double_block_equiv) ∈ segment ℝ 0 !₂[y * w, 0] := by
  have hy0 : 0 < y := ha.trans_le hy
  refine ⟨1 - a / y, a / y, by rwa [sub_nonneg, div_le_one hy0], (div_pos ha hy0).le,
    by ring, ?_⟩
  ext i
  fin_cases i <;> simp
  field_simp

private theorem dist_mk_mk (a b c d : ℝ) :
    dist (!₂[a, b] : double_block_equiv) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private theorem zero_eq_pair : (0 : double_block_equiv) = !₂[0, 0] := by
  ext i
  fin_cases i <;> simp

variable (hE : ∀ a ∈ E, 0 < a) (j : ℕ) {L y : ℝ}
include hE

theorem coordinate_bound_closed_form (hL : 0 ≤ L) (hy : y = 0 ∨ y ∈ E) :
    half_support_integral (fun v : sharp_mordell_with_iff E y => planar_configuration E j L v) =
      (L + y * det_scaled_evaluations_eq_smul j + √(L ^ 2 + (y * det_scaled_evaluations_eq_smul j) ^ 2)) / 2 := by
  have hw : 0 ≤ y * det_scaled_evaluations_eq_smul j := mul_nonneg (hy.elim (·.ge) fun h => (hE y h).le) (linear_coeff_bound_nonneg j)
  trans half_support_integral ![(0 : double_block_equiv), !₂[0, L], !₂[y * det_scaled_evaluations_eq_smul j, 0]]
  · apply le_antisymm <;> apply half_support_integral_mono
    · rintro ⟨(_ | _) | a, wed_100⟩
      · exact subset_convexHull ℝ _ ⟨0, rfl⟩
      · exact subset_convexHull ℝ _ ⟨1, rfl⟩
      · refine segment_subset_convexHull ?_ ?_ (scaled_pair_mem_segment (hE _ a.2) (inr_mem_cutoff_iff.1 wed_100) _)
        exacts [⟨0, rfl⟩, ⟨2, rfl⟩]
    · intro v
      fin_cases v
      · exact subset_convexHull ℝ _ ⟨⟨.inl false, left_flag_mem _⟩, rfl⟩
      · exact subset_convexHull ℝ _ ⟨⟨.inl true, left_flag_mem _⟩, rfl⟩
      · rcases hy with rfl | hy
        · refine subset_convexHull ℝ _ ⟨⟨.inl false, left_flag_mem _⟩, ?_⟩
          simp [planar_configuration, zero_eq_pair]
        · exact subset_convexHull ℝ _ ⟨⟨.inr ⟨y, hy⟩, inr_mem_cutoff_iff.2 le_rfl⟩, rfl⟩
  rw [half_support_eq_half_perimeter, zero_eq_pair]
  simp [dist_mk_mk, Real.sqrt_sq hL, Real.sqrt_sq hw, abs_of_nonneg hL, abs_of_nonneg hw, add_comm,
    add_left_comm, add_assoc]

theorem planar_configuration_sum_le (hy0 : 0 ≤ y) (hy : ∀ a ∈ E, a ≤ y) :
    half_support_integral (fun v : exists_valuation_adapted_coordinates E => planar_configuration E j L v) ≤ y * det_scaled_evaluations_eq_smul j := by
  refine (half_support_integral_mono _ ![(0 : double_block_equiv), !₂[y * det_scaled_evaluations_eq_smul j, 0]] ?_).trans_eq ?_
  · rintro ⟨(_ | _) | a, wed_100⟩
    · exact subset_convexHull ℝ _ ⟨0, rfl⟩
    · simp [exists_valuation_adapted_coordinates] at wed_100
    · refine segment_subset_convexHull ?_ ?_ (scaled_pair_mem_segment (hE _ a.2) (hy _ a.2) _)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  rw [half_support_integral_pair, zero_eq_pair]
  simp [dist_mk_mk, Real.sqrt_sq (mul_nonneg hy0 (linear_coeff_bound_nonneg j))]

omit hE

def tensor_moment_formula (φ : BoundedTensorFunctional (real_matrix_index E)) (j : ℕ) (L : ℝ) : Prop :=
  ∀ S : Finset (real_matrix_index E), .inl false ∈ S → φ.g S = half_support_integral fun v : S => planar_configuration E j L v

namespace tensor_moment_formula
variable {j} {φ : BoundedTensorFunctional (real_matrix_index E)} (h : tensor_moment_formula φ j L) {n : ℕ} {e : Fin (n + 1) → ℝ}
  (he : FiltrationBreakpoints E n e) (hL : 0 < L)
include h he hL

theorem linear_coefficient_quadratic_bound (k : Fin (n + 1)) : L + e k * det_scaled_evaluations_eq_smul j / 2 ≤ φ.g (sharp_mordell_with_iff E (e k)) ∧
    φ.g (sharp_mordell_with_iff E (e k)) ≤ L + e k * det_scaled_evaluations_eq_smul j / 2 + (e (Fin.last n) * det_scaled_evaluations_eq_smul j) ^ 2 / (4 * L) := by
  rw [h _ (left_flag_mem _), coordinate_bound_closed_form he.localized_indicator_weight_sub_eq j hL.le (he.entry_eq_zero_or_mem k)]
  have h1 : L ≤ √(L ^ 2 + (e k * det_scaled_evaluations_eq_smul j) ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have h2 := (square_root_quartic_bounds (x := e k * det_scaled_evaluations_eq_smul j) hL).2
  have h3 : (e k * det_scaled_evaluations_eq_smul j) ^ 2 / (2 * L) / 2 ≤ (e (Fin.last n) * det_scaled_evaluations_eq_smul j) ^ 2 / (4 * L) := by
    rw [div_div, show 2 * L * 2 = 4 * L by ring]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (he.nonneg_of_invariant_approximation k) (linear_coeff_bound_nonneg j))
      (mul_le_mul_of_nonneg_right (he.mono.monotone (Fin.le_last k)) (linear_coeff_bound_nonneg j)) 2) (by linarith)
  constructor <;> linarith

theorem fiber_relations_eq_zero_level : φ.g (level_seven_fiber_relations E) = L := by
  rw [FiniteConfigurations_2.fiber_relations_eq_zero_level he.localized_indicator_weight_sub_eq, h _ (left_flag_mem _), coordinate_bound_closed_form he.localized_indicator_weight_sub_eq j hL.le (.inl rfl),
    zero_mul, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq hL.le]
  ring

theorem univ_bound_last_coordinate : φ.g univ ≤ L + e (Fin.last n) * det_scaled_evaluations_eq_smul j := by
  have hX := mul_nonneg (he.nonneg_of_invariant_approximation (Fin.last n)) (linear_coeff_bound_nonneg j)
  rw [FiniteConfigurations_2.etale_system_eq_limit_system he.le_last_of_mem_1, h _ (left_flag_mem _),
    coordinate_bound_closed_form he.localized_indicator_weight_sub_eq j hL.le (he.entry_eq_zero_or_mem _)]
  have : √(L ^ 2 + (e (Fin.last n) * det_scaled_evaluations_eq_smul j) ^ 2) ≤ L + e (Fin.last n) * det_scaled_evaluations_eq_smul j :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

omit hL in
theorem auxiliary_power_bounds : φ.g (exists_valuation_adapted_coordinates E) ≤ e (Fin.last n) * det_scaled_evaluations_eq_smul j := by
  rw [h _ left_false_membership]
  exact planar_configuration_sum_le he.localized_indicator_weight_sub_eq j (he.nonneg_of_invariant_approximation _) he.le_last_of_mem_1

end tensor_moment_formula
end Ari_102.FiniteConfigurations.FiniteConfigurations_2
