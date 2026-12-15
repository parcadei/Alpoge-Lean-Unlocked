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

theorem exists_additive_lp_isometry (hE : ∀ a ∈ E, 0 < a) : ∃ n e, FiltrationBreakpoints E n e := by
  refine ⟨#E, Fin.cons 0 (E.orderEmbOfFin rfl), Fin.strictMono_cons.2 ⟨fun _ => hE _ (by simp), ?_⟩, rfl, ?_⟩
  · exact (E.orderEmbOfFin rfl).strictMono
  · simp

namespace FiltrationBreakpoints
variable {n : ℕ} {e : Fin (n + 1) → ℝ} (h : FiltrationBreakpoints E n e)
include h

theorem exists_coordinate_representative {a : ℝ} (ha : a ∈ E) : ∃ α : Fin n, e α.succ = a := by simpa [← h.image] using ha

theorem nonneg_of_invariant_approximation (k : Fin (n + 1)) : 0 ≤ e k := h.zero ▸ h.mono.monotone (Fin.zero_le k)

theorem localized_indicator_weight_sub_eq (a : ℝ) (ha : a ∈ E) : 0 < a := by
  obtain ⟨α, rfl⟩ := h.exists_coordinate_representative ha
  exact h.zero ▸ h.mono (Fin.succ_pos α)

theorem le_last_of_mem_1 (a : ℝ) (ha : a ∈ E) : a ≤ e (Fin.last n) := by
  obtain ⟨α, rfl⟩ := h.exists_coordinate_representative ha
  exact h.mono.monotone (Fin.le_last _)

theorem entry_eq_zero_or_mem (k : Fin (n + 1)) : e k = 0 ∨ e k ∈ E := by
  cases k using Fin.cases with
  | zero => exact .inl h.zero
  | succ α => exact .inr (h.image ▸ mem_image_of_mem _ (mem_univ α))

theorem bounded_filtration_square_formula : ∑ α : Fin n, (e α.succ - e α.castSucc) = e (Fin.last n) := by
  have h1 := Fin.sum_univ_succ e
  have h2 := Fin.sum_univ_castSucc e
  rw [sum_sub_distrib]
  linarith [h.zero]

theorem abel (l : Fin (n + 2) → ℝ) (hl : l (Fin.last _) = 0) :
    ∑ k : Fin (n + 1), e k * (l k.castSucc - l k.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * l α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc fun k => e k * l k.succ, h.zero, Fin.succ_last, hl]
  simp only [zero_mul, mul_zero, zero_add, add_zero, Fin.succ_castSucc]

end FiltrationBreakpoints

open Classical in
def sharp_mordell_with_iff (E : Finset ℝ) (y : ℝ) : Finset (real_matrix_index E) := {p | ∀ a, p = .inr a → (a : ℝ) ≤ y}

theorem left_flag_mem {y : ℝ} (b : Bool) : .inl b ∈ sharp_mordell_with_iff E y := by simp [sharp_mordell_with_iff]

theorem inr_mem_cutoff_iff {y : ℝ} {a : E} : .inr a ∈ sharp_mordell_with_iff E y ↔ (a : ℝ) ≤ y := by
  simp only [sharp_mordell_with_iff, mem_filter, mem_univ, true_and, Sum.inr.injEq, forall_eq']

theorem fiber_relations_eq_zero_level (hE : ∀ a ∈ E, 0 < a) : level_seven_fiber_relations E = sharp_mordell_with_iff E 0 := by
  ext (b | a)
  · cases b <;> simp [level_seven_fiber_relations, left_flag_mem]
  · simp [level_seven_fiber_relations, inr_mem_cutoff_iff, hE a a.2]

theorem etale_system_eq_limit_system {y : ℝ} (hy : ∀ a ∈ E, a ≤ y) : univ = sharp_mordell_with_iff E y := by
  ext (b | a)
  · simp [left_flag_mem]
  · simp [inr_mem_cutoff_iff, hy a a.2]

theorem linear_coeff_bound_nonneg (j : ℕ) : 0 ≤ det_scaled_evaluations_eq_smul j := Real.sqrt_nonneg _

private theorem scaled_pair_mem_segment {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) (w : ℝ) :
    (!₂[a * w, 0] : double_block_equiv) ∈ segment ℝ 0 !₂[y * w, 0] := by
  have h0 : 0 < y := ha.trans_le hy
  refine ⟨1 - a / y, a / y, sub_nonneg.2 ((div_le_one h0).2 hy), by positivity, by ring, ?_⟩
  ext i
  fin_cases i
  · simp
    field_simp
  · simp

private theorem dist_mk_mk (a b c d : ℝ) : dist (!₂[a, b] : double_block_equiv) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Real.dist_eq]

private theorem zero_eq_pair : (0 : double_block_equiv) = !₂[0, 0] := by
  ext i
  fin_cases i <;> rfl

variable (hE : ∀ a ∈ E, 0 < a) (j : ℕ) {L y : ℝ}
include hE

theorem coordinate_bound_closed_form (hL : 0 ≤ L) (hy : y = 0 ∨ y ∈ E) :
    half_support_integral (fun v : sharp_mordell_with_iff E y => planar_configuration E j L v) = (L + y * det_scaled_evaluations_eq_smul j + √(L ^ 2 + (y * det_scaled_evaluations_eq_smul j) ^ 2)) / 2 := by
  have hy0 : 0 ≤ y * det_scaled_evaluations_eq_smul j := mul_nonneg (hy.elim ge_of_eq fun h => (hE y h).le) (linear_coeff_bound_nonneg j)
  have h1 : half_support_integral (fun v : sharp_mordell_with_iff E y => planar_configuration E j L v) = half_support_integral ![0, !₂[0, L], !₂[y * det_scaled_evaluations_eq_smul j, 0]] := by
    refine le_antisymm (half_support_integral_mono _ _ ?_) (half_support_integral_mono _ _ fun v => subset_convexHull _ _ ?_)
    · rintro ⟨(_ | _) | a, wed_100⟩
      · exact subset_convexHull _ _ ⟨0, rfl⟩
      · exact subset_convexHull _ _ ⟨1, rfl⟩
      · exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 2)
          (scaled_pair_mem_segment (hE a a.2) (inr_mem_cutoff_iff.1 wed_100) _)
    · fin_cases v
      · exact ⟨⟨_, left_flag_mem false⟩, rfl⟩
      · exact ⟨⟨_, left_flag_mem true⟩, rfl⟩
      · rcases hy with rfl | hy
        · exact ⟨⟨_, left_flag_mem false⟩, by simpa [planar_configuration] using zero_eq_pair⟩
        · exact ⟨⟨.inr ⟨y, hy⟩, inr_mem_cutoff_iff.2 le_rfl⟩, rfl⟩
  rw [h1, half_support_eq_half_perimeter, zero_eq_pair, dist_mk_mk, dist_mk_mk, dist_mk_mk]
  simp only [sub_self, zero_sub, sub_zero, even_two, Even.neg_pow, zero_pow two_ne_zero, zero_add, add_zero]
  rw [Real.sqrt_sq hL, Real.sqrt_sq hy0, add_comm (_ ^ 2)]
  ring

theorem planar_configuration_sum_le (hy0 : 0 ≤ y) (hy : ∀ a ∈ E, a ≤ y) :
    half_support_integral (fun v : exists_valuation_adapted_coordinates E => planar_configuration E j L v) ≤ y * det_scaled_evaluations_eq_smul j := by
  refine (half_support_integral_mono _ ![0, !₂[y * det_scaled_evaluations_eq_smul j, 0]] ?_).trans_eq ?_
  · rintro ⟨(_ | _) | a, wed_100⟩
    · exact subset_convexHull _ _ ⟨0, rfl⟩
    · simp [exists_valuation_adapted_coordinates] at wed_100
    · exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 1)
        (scaled_pair_mem_segment (hE a a.2) (hy a a.2) _)
  · rw [half_support_integral_pair, zero_eq_pair, dist_mk_mk]
    simpa using Real.sqrt_sq (mul_nonneg hy0 (linear_coeff_bound_nonneg j))

omit hE

def tensor_moment_formula (φ : BoundedTensorFunctional (real_matrix_index E)) (j : ℕ) (L : ℝ) : Prop :=
  ∀ S : Finset (real_matrix_index E), .inl false ∈ S → φ.g S = half_support_integral fun v : S => planar_configuration E j L v

namespace tensor_moment_formula
variable {j} {φ : BoundedTensorFunctional (real_matrix_index E)} (h : tensor_moment_formula φ j L) {n : ℕ} {e : Fin (n + 1) → ℝ} (he : FiltrationBreakpoints E n e) (hL : 0 < L)
include h he hL

theorem linear_coefficient_quadratic_bound (k : Fin (n + 1)) : L + e k * det_scaled_evaluations_eq_smul j / 2 ≤ φ.g (sharp_mordell_with_iff E (e k)) ∧
    φ.g (sharp_mordell_with_iff E (e k)) ≤ L + e k * det_scaled_evaluations_eq_smul j / 2 + (e (Fin.last n) * det_scaled_evaluations_eq_smul j) ^ 2 / (4 * L) := by
  rw [h _ (left_flag_mem _), coordinate_bound_closed_form he.localized_indicator_weight_sub_eq j hL.le (he.entry_eq_zero_or_mem k)]
  have h1 : L ≤ √(L ^ 2 + (e k * det_scaled_evaluations_eq_smul j) ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (e k * det_scaled_evaluations_eq_smul j)])
  have h2 := (square_root_quartic_bounds (x := e k * det_scaled_evaluations_eq_smul j) hL).2
  have h3 : (e k * det_scaled_evaluations_eq_smul j) ^ 2 / (2 * L) ≤ (e (Fin.last n) * det_scaled_evaluations_eq_smul j) ^ 2 / (2 * L) := by
    have := he.nonneg_of_invariant_approximation k
    have := linear_coeff_bound_nonneg j
    have := he.mono.monotone (Fin.le_last k)
    gcongr
  have h4 : (e (Fin.last n) * det_scaled_evaluations_eq_smul j) ^ 2 / (2 * L) = 2 * ((e (Fin.last n) * det_scaled_evaluations_eq_smul j) ^ 2 / (4 * L)) := by
    field_simp
    ring
  constructor <;> linarith

theorem fiber_relations_eq_zero_level : φ.g (level_seven_fiber_relations E) = L := by
  rw [FiniteConfigurations_2.fiber_relations_eq_zero_level he.localized_indicator_weight_sub_eq, h _ (left_flag_mem _), coordinate_bound_closed_form he.localized_indicator_weight_sub_eq j hL.le (.inl rfl)]
  simp [Real.sqrt_sq hL.le]

theorem univ_bound_last_coordinate : φ.g univ ≤ L + e (Fin.last n) * det_scaled_evaluations_eq_smul j := by
  rw [etale_system_eq_limit_system he.le_last_of_mem_1, h _ (left_flag_mem _), coordinate_bound_closed_form he.localized_indicator_weight_sub_eq j hL.le (he.entry_eq_zero_or_mem _)]
  have h0 := mul_nonneg (he.nonneg_of_invariant_approximation (Fin.last n)) (linear_coeff_bound_nonneg j)
  have : √(L ^ 2 + (e (Fin.last n) * det_scaled_evaluations_eq_smul j) ^ 2) ≤ L + e (Fin.last n) * det_scaled_evaluations_eq_smul j :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  linarith

omit hL in
theorem auxiliary_power_bounds : φ.g (exists_valuation_adapted_coordinates E) ≤ e (Fin.last n) * det_scaled_evaluations_eq_smul j :=
  (h _ left_false_membership).trans_le (planar_configuration_sum_le he.localized_indicator_weight_sub_eq j (he.nonneg_of_invariant_approximation _) he.le_last_of_mem_1)

end tensor_moment_formula
end Ari_102.FiniteConfigurations.FiniteConfigurations_2
