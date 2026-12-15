module
public import P.ArithmeticFunctionFamily_M65123
public import P.LocalComponentLifting_M51577
public import P.PrimePowerSumEqSumComponents_M87564
public import P.EventuallyNormSubFderivLeSecondVariabl_M49789
public import P.EventFunctionalMono_M01722
import P.ExistsUniformTraceBound_M17797

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace FlatUltrafilterModel.PrimeIndexedIdealData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ : ℝ}
  (T : w.PrimeIndexedIdealData ω Y ζ)

def exists_germ_action_hom (P : Nat.Primes) : 𝓞 L := T.H + (T.m₀ : 𝓞 L) * T.u P

def exists_integral_lift_of_integer (P : Nat.Primes) (n : ℕ) : ZMod ((P : ℕ) ^ (n + 1)) :=
  (((w.pow_100 P (n + 1) (T.exists_germ_action_hom P)).val / (P : ℕ) : ℕ) : ZMod ((P : ℕ) ^ (n + 1)))

def transfer_derivation_bounds (P : Nat.Primes) (n : ℕ) : ZMod ((P : ℕ) ^ (n + 1)) := w.pow_100 P (n + 1) T.H

def height_estimate_of_quartic_duplication (P : Nat.Primes) (n : ℕ) (l : Bool × 𝓞 L) : ℤ :=
  (((T.exists_integral_lift_of_integer P n)⁻¹ * w.pow_100 P (n + 1) (T.prime_ideal_extension_step l)).val : ℤ)

def pri_110 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (P : Nat.Primes) (n : ℕ) :
    characteristic_locus → ZMod ((P : ℕ) ^ (n + 1)) := fun o =>
  T.exists_integral_lift_of_integer P n * (T.transfer_derivation_bounds P n)⁻¹ * w.pow_100 P (n + 1) (T.U' β N' o - T.U β N' o)

def residue_observable_transform (P : Nat.Primes) (n : ℕ) (E : characteristic_locus → ZMod ((P : ℕ) ^ n)) : characteristic_locus → ZMod ((P : ℕ) ^ n) := fun o =>
  ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.exists_integral_lift_of_integer P n * (T.transfer_derivation_bounds P n)⁻¹) * E o

def prime_characteristic_coefficients (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (P : Nat.Primes) (n : ℕ) : Fin 2 → characteristic_locus → ℤ :=
  ![fun o => ((w.pow_100 P (n + 1) (T.U β N' o)).val : ℤ), fun o => ((T.pri_110 β N' P n o).val : ℤ)]

variable {P : Nat.Primes} {n : ℕ}

theorem coefficients_supported_on_prime_window (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') (i : Fin 2) :
    DependsOn (T.prime_characteristic_coefficients β N' P n i) (w.prime_index_window_1 Y N' : Set prime_measure_index) := by
  have hM : observable_relation (T.prime_characteristic_coefficients β N' P n i) (fin_110 (w.prime_index_window_1 Y N')) := by
    intro a b hab
    have h0 : a (sum_sq_norm_inner_matrix_mul_vec_eq Y 0) = b (sum_sq_norm_inner_matrix_mul_vec_eq Y 0) := congrFun hab ⟨sum_sq_norm_inner_matrix_mul_vec_eq Y 0, by simp [FlatUltrafilterModel.prime_index_window_1, com_125.prime_index_window]⟩
    have h1 : a (sum_sq_norm_inner_matrix_mul_vec_eq (w.integral_size_bound Y N') 1) = b (sum_sq_norm_inner_matrix_mul_vec_eq (w.integral_size_bound Y N') 1) :=
      congrFun hab ⟨sum_sq_norm_inner_matrix_mul_vec_eq (w.integral_size_bound Y N') 1, by simp [FlatUltrafilterModel.prime_index_window_1, com_125.prime_index_window]⟩
    have h2 : a (sum_sq_norm_inner_matrix_mul_vec_eq (w.integral_size_bound Y N') 2) = b (sum_sq_norm_inner_matrix_mul_vec_eq (w.integral_size_bound Y N') 2) :=
      congrFun hab ⟨sum_sq_norm_inner_matrix_mul_vec_eq (w.integral_size_bound Y N') 2, by simp [FlatUltrafilterModel.prime_index_window_1, com_125.prime_index_window]⟩
    have hU : T.galois_coordinate_lift β N' a = T.galois_coordinate_lift β N' b := by simp only [galois_coordinate_lift, exists_geometric_bound_of_generators, h0, h1]
    have hU' : T.galois_residue_coordinates β N' a = T.galois_residue_coordinates β N' b := by simp only [galois_residue_coordinates, exists_geometric_bound_of_generators, h0, h2]
    have log_104 : T.U β N' a = T.U β N' b := by simp only [U, conjugate_integer_family, hU]
    have h_loc_3652 : T.U' β N' a = T.U' β N' b := by simp only [U', conjugate_integer_family, hU']
    fin_cases i
    · simp [prime_characteristic_coefficients, log_104]
    · simp [prime_characteristic_coefficients, pri_110, log_104, h_loc_3652]
  exact FiniteMeasureModels.depends_on_of_observable (FiniteMeasureModels.finite_coordinate_projection_depends_on _) hM

theorem residue_extension_step (l : Bool × 𝓞 L) :
    ((T.height_estimate_of_quartic_duplication P n l : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) = (T.exists_integral_lift_of_integer P n)⁻¹ * w.pow_100 P (n + 1) (T.prime_ideal_extension_step l) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  simp only [height_estimate_of_quartic_duplication, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem scaled_quadruple_eq_sub (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (o : characteristic_locus) :
    T.H * T.upper_half_plane_quadruple β N' o = (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) := by
  have hmem : T.U' β N' o - T.U β N' o ∈ T.𝔞 :=
    ((T.smooth_chart_lift β N').choose_spec (exists_geometric_bound_of_generators Y 0 o) (exists_geometric_bound_of_generators Y 0 o) (exists_geometric_bound_of_generators (w.integral_size_bound Y N') 2 o)
      (exists_geometric_bound_of_generators (w.integral_size_bound Y N') 1 o)).2 rfl
  have hd := T.dvd _ hmem
  simp only [upper_half_plane_quadruple, dif_pos hd]
  exact hd.choose_spec.symm

theorem integral_coordinate_sub_scaled (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) (o : characteristic_locus) :
    T.H * (T.galois_integral_coordinate β N' l o - T.U β N' o) = T.prime_ideal_extension_step l * (T.U' β N' o - T.U β N' o) := by
  have hY := T.scaled_quadruple_eq_sub β N' o
  rcases l with ⟨b, u⟩
  cases b
  · show T.H * (T.U β N' o + u * T.upper_half_plane_quadruple β N' o - T.U β N' o) = (T.m₀ : 𝓞 L) * u * (T.U' β N' o - T.U β N' o)
    linear_combination u * hY
  · show T.H * (T.U' β N' o + u * T.upper_half_plane_quadruple β N' o - T.U β N' o) =
      (T.H + (T.m₀ : 𝓞 L) * u) * (T.U' β N' o - T.U β N' o)
    linear_combination u * hY

theorem integral_lift_mul_prime (hIn : w.GeneratedFunctionAlgebra ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) :
    IsUnit (T.exists_integral_lift_of_integer P n) ∧ w.pow_100 P (n + 1) (T.exists_germ_action_hom P) = ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) * T.exists_integral_lift_of_integer P n := by
  have hS : P ∈ w.GermExpressionBound := hIn hP
  have hp := P.2
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 := w.power_basis_bound_compatibility hS (show 1 ≤ n + 1 by omega) (T.exists_germ_action_hom P)
  have h2 := w.power_basis_bound_compatibility hS (show 2 ≤ n + 1 by omega) (T.exists_germ_action_hom P)
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1 h2
  have e1 : w.pow_100 P 1 (T.exists_germ_action_hom P) = 0 := T.exists_derivative_multiple_lt_degree P hP
  have e2 : w.pow_100 P 2 (T.exists_germ_action_hom P) ≠ 0 := T.eq_zero_of_derivative_relation P hP
  rw [← h1, ZMod.natCast_eq_zero_iff, pow_one] at e1
  rw [← h2, Ne, ZMod.natCast_eq_zero_iff] at e2
  obtain ⟨k, hk⟩ := e1
  have h_le_3296 : (w.pow_100 P (n + 1) (T.exists_germ_action_hom P)).val / (P : ℕ) = k := by
    rw [hk]; exact Nat.mul_div_cancel_left k hp.pos
  have h_le_4696 : T.exists_integral_lift_of_integer P n = (k : ZMod ((P : ℕ) ^ (n + 1))) := by
    unfold exists_integral_lift_of_integer; rw [h_le_3296]
  refine ⟨?_, ?_⟩
  · rw [h_le_4696, ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 ?_))
    rintro ⟨j, rfl⟩
    apply e2
    rw [hk]
    exact ⟨j, by ring⟩
  · rw [h_le_4696, ← ZMod.natCast_zmod_val (w.pow_100 P (n + 1) (T.exists_germ_action_hom P)), hk, Nat.cast_mul]

theorem is_unit_transfer_derivation (hIn : w.GeneratedFunctionAlgebra ω) (hP : P ∈ ω.S) : IsUnit (T.transfer_derivation_bounds P n) := by
  have hS : P ∈ w.GermExpressionBound := hIn hP
  have hp := P.2
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 := w.power_basis_bound_compatibility hS (show 1 ≤ n + 1 by omega) T.H
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
  have hu := T.unit P hP
  rw [← h1, Ne, ZMod.natCast_eq_zero_iff, pow_one] at hu
  unfold transfer_derivation_bounds
  rw [← ZMod.natCast_zmod_val (w.pow_100 P (n + 1) T.H), ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hu))

theorem residue_successor_expansion (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hIn : w.GeneratedFunctionAlgebra ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    (l : Bool × 𝓞 L) (o : characteristic_locus) :
    w.pow_100 P (n + 1) (T.galois_integral_coordinate β N' l o) =
      w.pow_100 P (n + 1) (T.U β N' o) + ((T.height_estimate_of_quartic_duplication P n l : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) * T.pri_110 β N' P n o := by
  have hS : P ∈ w.GermExpressionBound := hIn hP
  have e1 := ZMod.inv_mul_of_unit _ (T.integral_lift_mul_prime hIn hP hn).1
  have e2 := ZMod.inv_mul_of_unit _ (T.is_unit_transfer_derivation (n := n) hIn hP)
  have hL := congrArg (w.prime_power_reduction P hS (n + 1)) (T.integral_coordinate_sub_scaled β N' l o)
  simp only [map_mul, map_sub] at hL
  rw [T.residue_extension_step]
  simp only [pri_110, transfer_derivation_bounds, w.prime_power_sum_eq_sum_components hS, map_sub] at e2 ⊢
  linear_combination
    (-(w.prime_power_reduction P hS (n + 1) (T.galois_integral_coordinate β N' l o) - w.prime_power_reduction P hS (n + 1) (T.U β N' o)) *
        (w.prime_power_reduction P hS (n + 1) T.H)⁻¹ * w.prime_power_reduction P hS (n + 1) T.H) * e1 +
      (-(w.prime_power_reduction P hS (n + 1) (T.galois_integral_coordinate β N' l o) - w.prime_power_reduction P hS (n + 1) (T.U β N' o))) * e2 +
      ((T.exists_integral_lift_of_integer P n)⁻¹ * T.exists_integral_lift_of_integer P n * (w.prime_power_reduction P hS (n + 1) T.H)⁻¹) * hL

theorem prime_extension_step_shift (u : 𝓞 L) : T.prime_ideal_extension_step (true, u + T.u P) = T.prime_ideal_extension_step (false, u) + T.exists_germ_action_hom P := by
  show T.H + (T.m₀ : 𝓞 L) * (u + T.u P) = (T.m₀ : 𝓞 L) * u + (T.H + (T.m₀ : 𝓞 L) * T.u P)
  ring

theorem prime_power_digit_expansion (hIn : w.GeneratedFunctionAlgebra ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (u : 𝓞 L) :
    ((T.height_estimate_of_quartic_duplication P n (true, u + T.u P) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) =
      ((T.height_estimate_of_quartic_duplication P n (false, u) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) := by
  have e1 := ZMod.inv_mul_of_unit _ (T.integral_lift_mul_prime hIn hP hn).1
  rw [T.residue_extension_step, T.residue_extension_step, T.prime_extension_step_shift, map_add, (T.integral_lift_mul_prime hIn hP hn).2]
  linear_combination ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) * e1

theorem power_basis_cast_succ (hS : P ∈ w.GermExpressionBound) (a : 𝓞 L) :
    w.ι P hS a = ZMod.castHom (dvd_pow_self (P : ℕ) (Nat.succ_ne_zero n)) (prime_field_alg_closure P) (w.pow_100 P (n + 1) a) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h1 := w.power_basis_bound_compatibility hS (show 1 ≤ n + 1 by omega) a
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
  rw [w.residue_embedding_eq_cast_1 P hS a, ← w.prime_power_sum_eq_sum_components hS, ← h1, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, pow_one,
    ← CharP.cast_eq_mod (prime_field_alg_closure P) (P : ℕ)]

theorem quartic_height_cast_product (hIn : w.GeneratedFunctionAlgebra ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (l : Bool × 𝓞 L) :
    w.ι P (hIn hP) (T.prime_ideal_extension_step l) = (((T.exists_integral_lift_of_integer P n).val : ℕ) : prime_field_alg_closure P) * ((T.height_estimate_of_quartic_duplication P n l : ℤ) : prime_field_alg_closure P) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have e1 := ZMod.mul_inv_of_unit _ (T.integral_lift_mul_prime hIn hP hn).1
  have hsplit : w.pow_100 P (n + 1) (T.prime_ideal_extension_step l) =
      T.exists_integral_lift_of_integer P n * ((T.exists_integral_lift_of_integer P n)⁻¹ * w.pow_100 P (n + 1) (T.prime_ideal_extension_step l)) := by
    linear_combination (-(w.pow_100 P (n + 1) (T.prime_ideal_extension_step l))) * e1
  rw [power_basis_cast_succ (n := n) (hIn hP), hsplit, map_mul, ZMod.castHom_apply, ZMod.castHom_apply,
    ZMod.cast_eq_val, ZMod.cast_eq_val, height_estimate_of_quartic_duplication, Int.cast_natCast]

theorem prime_power_residue_transfer (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] [NeZero ((P : ℕ) ^ n)] (hIn : w.GeneratedFunctionAlgebra ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {τ : ℝ} {E : Fin 2 → characteristic_locus → ZMod ((P : ℕ) ^ n)}
    (hE : w.prime_power_residue_condition_1 P n τ E (T.V β N')) :
    com_125.prime_power_residue_condition_1 τ ![E 0, T.residue_observable_transform P n (E 1)] (T.prime_characteristic_coefficients β N' P n) := by
  have hS : P ∈ w.GermExpressionBound := hIn hP
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hk := (T.integral_lift_mul_prime hIn hP hn).1
  have hh := T.is_unit_transfer_derivation (n := n) hIn hP
  have hcu : IsUnit (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))
      (T.exists_integral_lift_of_integer P n * (T.transfer_derivation_bounds P n)⁻¹)) :=
    (hk.mul ⟨⟨(T.transfer_derivation_bounds P n)⁻¹, T.transfer_derivation_bounds P n, ZMod.inv_mul_of_unit _ hh, ZMod.mul_inv_of_unit _ hh⟩, rfl⟩).map
      (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)))
  have hcomp : ∀ a : 𝓞 L, (((w.pow_100 P (n + 1) a).val : ℤ) : ZMod ((P : ℕ) ^ n)) = w.pow_100 P n a := by
    intro a
    rw [Int.cast_natCast, w.prime_power_sum_eq_sum_components hS, w.prime_power_sum_eq_sum_components hS, w.prime_power_residue_data P hS n a]
  have hy : ∀ o, (((T.pri_110 β N' P n o).val : ℤ) : ZMod ((P : ℕ) ^ n)) =
      ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.exists_integral_lift_of_integer P n * (T.transfer_derivation_bounds P n)⁻¹) *
        w.pow_100 P n (T.U' β N' o - T.U β N' o) := by
    intro o
    rw [Int.cast_natCast, ← ZMod.cast_eq_val, ← ZMod.castHom_apply (h := pow_dvd_pow (P : ℕ) (Nat.le_succ n))]
    simp only [pri_110, map_mul]
    rw [w.power_basis_bound_compatibility hS (Nat.le_succ n)]
  refine ⟨siegel_uniformization_1.siegel_uniformization_of_ker_eq hE.1 fun o o' => ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, residue_observable_transform]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0, by rw [h1]⟩
    · rintro ⟨h0, h1⟩
      exact ⟨h0, hcu.mul_left_cancel h1⟩
  · refine le_trans (Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono ?_) (hE.2 0)
    intro o ho h0
    apply ho
    show E 0 o = (((w.pow_100 P (n + 1) (T.U β N' o)).val : ℤ) : ZMod ((P : ℕ) ^ n))
    rw [hcomp, h0]
    rfl
  · refine le_trans (Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono ?_) (hE.2 1)
    intro o ho h1
    apply ho
    show ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.exists_integral_lift_of_integer P n * (T.transfer_derivation_bounds P n)⁻¹) *
        E 1 o = (((T.pri_110 β N' P n o).val : ℤ) : ZMod ((P : ℕ) ^ n))
    rw [hy, h1]
    rfl

end FlatUltrafilterModel.PrimeIndexedIdealData

end com_125.Field.Quantitative_1
