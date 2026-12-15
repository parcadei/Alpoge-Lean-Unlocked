module
public import P.PrimePowerFiberScaling_M78551
public import P.UpperHalfPlaneValueNeZero_M43155
public import P.TorsionCoordinateFourierExpansion_M29212
public import P.FgAdjoinAndIsTranscendenceBasis_M91905
public import P.PlaneInterpolationBound_M76427
public import P.InverseDiscriminantExpansion_M56969
public import P.PowFinrankMulLePlaceProd_M42481
public import P.InvPowMemPrimeComplexSubring_M73662
public import P.FourTupleCongr_M27045

@[expose] public section

namespace Corollaries_1.IterateUpperBound

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private lemma mem_map_range_of_coeff_mem_1 {S : Subring ℂ} {φ : PowerSeries ℂ}
    (h : ∀ n, PowerSeries.coeff n φ ∈ S) : φ ∈ (PowerSeries.map S.subtype).range :=
  ⟨PowerSeries.mk fun n => ⟨PowerSeries.coeff n φ, h n⟩, by ext n; simp [PowerSeries.coeff_map]⟩

private lemma coeff_mem_of_mem_map_range {S : Subring ℂ} {φ : PowerSeries ℂ}
    (h : φ ∈ (PowerSeries.map S.subtype).range) (n : ℕ) : PowerSeries.coeff n φ ∈ S := by
  obtain ⟨ψ, rfl⟩ := h
  rw [PowerSeries.coeff_map]
  exact (PowerSeries.coeff n ψ).2

theorem exists_integral_pair_expansion (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ (β : PowerSeries ℂ) (r m : ℕ) (y : ℂ),
      (∀ n, PowerSeries.coeff n β ∈ prime_complex_subring p) ∧
      has_modular_expansion p (2 * p) (fun τ => (p : ℂ) ^ 24 * residue_pair_modular_value p a b τ) β ∧
      y ∈ prime_complex_subring p ∧ (∀ N < r, PowerSeries.coeff N β = 0) ∧
      PowerSeries.coeff r β * y = (p : ℂ) ^ m := by
  have hp : 0 < p := (prime_power_fiber_scaling_of_one_lt p).pos
  set c : ℂ := -(4 * (π : ℂ) ^ 2) with h_arg_3144
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  have hc : c ≠ 0 := neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ))
  set D := residue_pair_series p a - residue_pair_series p b with h_arg_7868
  obtain ⟨d, has_matrix_derivative_at_ratio, hd⟩ := inverse_discriminant_expansion p hp
  set exists_continuous_polynomial_divided_difference := PowerSeries.map (Int.castRingHom ℂ) d with h_arg_11110
  have hS := ((modular_torsion_value_expansion p a ha).fg_adjoin_and_is_transcendence_basis (modular_torsion_value_expansion p b hb)).expansion_const_mul ((p : ℂ) ^ 2 / c)
  have h_loc_12097 : PowerSeries.C ((p : ℂ) ^ 2 / c) *
      (PowerSeries.C c * residue_pair_series p a - PowerSeries.C c * residue_pair_series p b) =
      PowerSeries.C ((p : ℂ) ^ 2) * D := by
    rw [h_arg_7868, ← mul_sub, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hc]
  rw [h_loc_12097] at hS
  have hT := (hS.pow hp 12).mul hp (hd.mul hp hd)
  refine ⟨(PowerSeries.C ((p : ℂ) ^ 2) * D) ^ 12 * (exists_continuous_polynomial_divided_difference * exists_continuous_polynomial_divided_difference), ?_⟩
  obtain ⟨r, m, y, hy, -, hz, hlead⟩ := residue_series_difference_leading_term p a b ha hb hab hab'
  obtain ⟨D', hD'⟩ := (PowerSeries.X_pow_dvd_iff (n := r) (φ := D)).2 hz
  have h_loc_8320 : PowerSeries.coeff r D = PowerSeries.constantCoeff D' := by
    rw [hD', ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_X_pow_mul D' r 0,
      zero_add]
  have h_loc_4993 : PowerSeries.constantCoeff exists_continuous_polynomial_divided_difference = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h_arg_11110, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, has_matrix_derivative_at_ratio, map_one]
  set G := (PowerSeries.C ((p : ℂ) ^ 2) * D') ^ 12 * (exists_continuous_polynomial_divided_difference * exists_continuous_polynomial_divided_difference) with h_arg_8043
  have hβ : (PowerSeries.C ((p : ℂ) ^ 2) * D) ^ 12 * (exists_continuous_polynomial_divided_difference * exists_continuous_polynomial_divided_difference) = PowerSeries.X ^ (12 * r) * G := by
    rw [hD', h_arg_8043]
    ring
  have h_mem_576 : exists_continuous_polynomial_divided_difference ∈ (PowerSeries.map (prime_complex_subring p).subtype).range :=
    mem_map_range_of_coeff_mem_1 fun n => by
      rw [h_arg_11110, PowerSeries.coeff_map]
      exact intCast_mem _ _
  have h_loc_21388 :
      PowerSeries.C ((p : ℂ) ^ 2) * D ∈ (PowerSeries.map (prime_complex_subring p).subtype).range :=
    mem_map_range_of_coeff_mem_1 fun n => by
      rw [PowerSeries.coeff_C_mul]
      exact prime_sq_mul_coeff_residue_pair_sub_mem p a b ha hb n
  refine ⟨12 * r, 24 + 12 * m, y ^ 12,
    coeff_mem_of_mem_map_range (mul_mem (pow_mem h_loc_21388 12) (mul_mem h_mem_576 h_mem_576)), ?_,
    pow_mem hy 12, fun N hN => ?_, ?_⟩
  · convert hT using 2
    · ring
    · rename_i τ
      have hΔ := ModularForm.discriminant_ne_zero τ
      simp only [residue_pair_modular_value, upper_half_plane_value_eq_discriminant, h_arg_3144]
      field_simp
      ring
  · rw [hβ, PowerSeries.coeff_X_pow_mul']
    simp [show ¬12 * r ≤ N by omega]
  · have hX := PowerSeries.coeff_X_pow_mul G (12 * r) 0
    rw [zero_add] at hX
    rw [hβ, hX, PowerSeries.coeff_zero_eq_constantCoeff_apply, h_arg_8043]
    simp only [map_mul, map_pow, PowerSeries.constantCoeff_C, h_loc_4993, mul_one, ← h_loc_8320]
    calc _ = ((p : ℂ) ^ 2 * (PowerSeries.coeff r D * y)) ^ 12 := by ring
      _ = _ := by rw [show PowerSeries.coeff r D * y = (p : ℂ) ^ m from hlead]; ring

end Corollaries_1.IterateUpperBound
