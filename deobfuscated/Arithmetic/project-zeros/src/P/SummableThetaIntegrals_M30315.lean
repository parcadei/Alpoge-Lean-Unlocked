import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsAevalCompatibleSpecialization_M00242
import P.RealPlaceFactor_M01772
import P.ThetaSeriesLatticeTerm_M92631
import P.SpecializationEqThetaTsum_M64632
import P.ThetaSeriesTermNormBound_M23078
import P.LogPlaceCoordinateOfNe_M47694

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma countable_number_field : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

omit [NumberField K] in
open scoped Classical in
private lemma tsum_ite_zero_eq_subtype {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (T : Set K) (f : K → α) :
    ∑' a : T, (if (a : K) = 0 then 0 else f a) = ∑' b : {b : K // b ∈ T ∧ b ≠ 0}, f b := by
  rw [← (Equiv.subtypeSubtypeEquivSubtypeInter (fun x : K ↦ x ∈ T) (fun x : K ↦ x ≠ 0)).tsum_eq
    (fun b ↦ f b)]
  have h1 : ∀ a : T, (if (a : K) = 0 then 0 else f a) =
      ({a : T | (a : K) ≠ 0}).indicator (fun a : T ↦ f a) a := by
    intro a
    by_cases h : (a : K) = 0 <;> simp [Set.indicator_apply, h]
  simp_rw [h1]
  exact (tsum_subtype _ _).symm

omit [NumberField K] in
open scoped Classical in
private lemma tsum_eq_zero_add_tsum_ne {α : Type*} [AddCommMonoid α] [TopologicalSpace α] [T2Space α]
    [ContinuousAdd α] (T : Set K) (h0 : (0 : K) ∈ T) (f : K → α)
    (hs : Summable (Function.update (fun a : T ↦ f a) ⟨0, h0⟩ 0)) :
    ∑' a : T, f a = f 0 + ∑' b : {b : K // b ∈ T ∧ b ≠ 0}, f b := by
  refine (Summable.tsum_eq_add_tsum_ite' (⟨0, h0⟩ : T) hs).trans ?_
  refine congrArg (f 0 + ·) ((tsum_congr fun a ↦ ?_).trans (tsum_ite_zero_eq_subtype T f))
  rcases a with ⟨a, ha⟩
  by_cases h : a = 0
  · subst h
    simp
  · simp [h]

open scoped Classical in
private lemma volume_log_region_lt_top : volume (log_space_region K) < ⊤ := by
  exact Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded _)

open scoped Classical in
private lemma theta_term_at_zero (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : logSpace K) (Y : InfinitePlace K → ℝ) :
    w 0 * (split_index_polynomial A y * theta_series_lattice_term A (0 : K) Y) = if A = ∅ then w 0 else 0 := by
  by_cases hA : A = ∅
  · subst hA
    simp [split_index_polynomial, theta_series_lattice_term]
  · obtain ⟨v, wed_100⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    simp only [theta_series_lattice_term, hA, ite_false]
    rw [Finset.prod_eq_zero wed_100 (by simp)]
    simp

private lemma theta_term_log_coordinate (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (t : ℝ) (a : K) :
    Continuous fun y : logSpace K ↦
      w a * (split_index_polynomial A y * theta_series_lattice_term A a (fun v ↦ t * log_place_coordinate y v)) := by
  have hc : ∀ v, Continuous fun y : logSpace K ↦ log_place_coordinate_1 y v := continuous_log_place_coordinate
  unfold split_index_polynomial theta_series_lattice_term log_place_coordinate
  fun_prop

open scoped Classical in
theorem summable_theta_integrals (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (t : ℝ)
    (ht : 0 < t)
    (hfin : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y in log_space_region K,
      ‖w b * (split_index_polynomial A y * theta_series_lattice_term A (b : K) (fun v ↦ t * log_place_coordinate y v))‖ₑ ≠ ⊤) :
    weighted_archimedean_sum (S : Set K) w A t - real_place_factor_1 K w A =
      ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y in log_space_region K,
        w b * (split_index_polynomial A y * theta_series_lattice_term A (b : K) (fun v ↦ t * log_place_coordinate y v)) := by
  have := countable_number_field (K := K)
  set F : K → logSpace K → ℂ := fun a y ↦
    w a * (split_index_polynomial A y * theta_series_lattice_term A a (fun v ↦ t * log_place_coordinate y v)) with hF
  set μ := volume.restrict (log_space_region K) with hμ
  have h_loc_19071 : (0 : K) ∈ (S : Set K) := S.zero_mem
  have hint : weighted_archimedean_sum (S : Set K) w A t = ∫ y in log_space_region K, ∑' a : (S : Set K), F a y := by
    unfold weighted_archimedean_sum
    congr 1
    funext y
    rw [specialization_eq_theta_tsum, ← tsum_mul_left]
    congr 1
    funext a
    simp only [hF, split_index_polynomial]
    ring
  have hz : ∀ y, F 0 y = if A = ∅ then w 0 else 0 := fun y ↦ theta_term_at_zero w A y _
  have h_lt_325 : ∫⁻ y in log_space_region K, ‖F 0 y‖ₑ ≠ ⊤ := by
    simp only [hz]
    rw [lintegral_const]
    exact ENNReal.mul_ne_top enorm_ne_top (by
      rw [Measure.restrict_apply_univ]; exact (volume_log_region_lt_top (K := K)).ne)
  have h_loc_2737 : ∑' a : (S : Set K), ∫⁻ y in log_space_region K, ‖F a y‖ₑ ≠ ⊤ := by
    rw [tsum_eq_zero_add_tsum_ne (S : Set K) h_loc_19071 (fun a ↦ ∫⁻ y in log_space_region K, ‖F a y‖ₑ)
      ENNReal.summable]
    exact ENNReal.add_ne_top.mpr ⟨h_lt_325, hfin⟩
  rw [hint, integral_tsum (f := fun (a : (S : Set K)) (y : logSpace K) ↦ F a y)
    (fun a ↦ (theta_term_log_coordinate w A t a).aestronglyMeasurable) h_loc_2737]
  have hsum : Summable fun a : (S : Set K) ↦ ∫ y in log_space_region K, F a y := by
    refine Summable.of_norm_bounded (ENNReal.summable_toReal h_loc_2737) (fun a ↦ ?_)
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top h_loc_2737 (ENNReal.le_tsum (f := fun a : (S : Set K) ↦ ∫⁻ y in log_space_region K, ‖F a y‖ₑ) a))
      (enorm_integral_le_lintegral_enorm _)
  have hI0 : ∫ y in log_space_region K, F 0 y = real_place_factor_1 K w A := by
    simp only [hz, integral_const, measureReal_restrict_apply_univ, real_place_factor_1]
    by_cases hA : A = ∅ <;> simp [hA, Measure.real, mul_comm]
  rw [tsum_eq_zero_add_tsum_ne (S : Set K) h_loc_19071 (fun a ↦ ∫ y in log_space_region K, F a y) (hsum.update _ 0), hI0]
  rw [add_sub_cancel_left]
  rfl

end graded_family_bound_2

end Deduction_1
