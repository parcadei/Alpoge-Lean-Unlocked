module
public import P.RationalUltrascale_M24752
public import P.DistResidueMapLe_M30227
public import P.ModularEstimateOfDomination_M58996
public import P.BoundedParameterSetOfLoc_M68071

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable (w : FlatUltrafilterModel)

theorem frame_matrix_mul_apply_mono {A B : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω) : thi_100 A ≤ thi_100 B := by
  unfold thi_100
  exact measureReal_mono (fun ω hω => h ω hω) (measure_ne_top _ _)

theorem FlatUltrafilterModel.uniform_translate_of_indep {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (harnack_imaginary_part : ∀ m μ, a m μ ≤ 1)
    (P : Nat.Primes) {Δ : Type} {V : characteristic_locus → Δ} (hV : Loc V) {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E)
    (hi : Indep E V) (κ : Δ → ZMod ((P : ℕ) ^ n)) :
    w.con_100 P n a (fun ω => E ω + κ (V ω)) ⊞₂ witt_lift_matrix_condition (w.A.res P) V = w.con_100 P n a E ⊞₂ witt_lift_matrix_condition (w.A.res P) V := by
  unfold FlatUltrafilterModel.con_100
  split_ifs with h7
  · rw [← (w.core P).map_valuation_matrix_of_loc hV, ← (w.core P).map_pair_add, ← (w.core P).map_pair_add]
    congr 1
    have h := Cone.filtration_shift_eq (w.sys P h7) κ ha (ϱ := 1) (fun μ _ => harnack_imaginary_part 0 μ) hE hi
    simpa only [one_smul] using h
  · rfl

theorem FlatUltrafilterModel.polynomial_exception_bound {x x' : w.A.M.F} {R R' B B' e e' δ S K : ℝ} (hx : w.WeightedFiberEstimate x R B e)
    (hx' : w.WeightedFiberEstimate x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : indexed_polynomial_family_parameter_condition) :
    ω.hol_101 ((B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ)) fun P =>
      dist (w.A.map_105 P (x ⊞₂ x')) (w.A.map_105 P x ⊞₂ w.A.map_105 P x') ≤ 2 * (e + e' + 4 * δ) + √(8 * S * K) := by
  obtain ⟨y, z, hy, hz, -, -, -, h_loc_22551⟩ := w.exists_nearby_pair hx hx' hδ hS hS'
  refine (h_loc_22551 ω K hK).mono ω le_rfl fun P _ hP => ?_
  have h1 : dist (w.A.map_105 P (x ⊞₂ x')) (w.A.map_105 P (y ⊞₂ z)) ≤ e + e' + 4 * δ := by
    refine (w.dist_residue_map_le_1 P _ _).trans ((dist_translate_scaled_sum _ _ _ _).trans ?_)
    rw [dist_comm x y, dist_comm x' z]
    linarith
  have h2 : dist (w.A.map_105 P (y ⊞₂ z)) (w.A.map_105 P y ⊞₂ w.A.map_105 P z) ≤ √(8 * S * K) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hP.1)
  have h3 : dist (w.A.map_105 P y ⊞₂ w.A.map_105 P z) (w.A.map_105 P x ⊞₂ w.A.map_105 P x') ≤ e + e' + 4 * δ := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    have := w.dist_residue_map_le_1 P y x
    have := w.dist_residue_map_le_1 P z x'
    linarith
  calc _ ≤ _ := dist_triangle4 _ (w.A.map_105 P (y ⊞₂ z)) (w.A.map_105 P y ⊞₂ w.A.map_105 P z) _
    _ ≤ _ := by linarith

theorem ratio_le_one_tenth {X Λ A : ℝ} (hX : 10 ^ 4 ≤ X) (hA : A ≤ 10 ^ 13 * X ^ 9) (hΛ : X ^ 20 ≤ Λ) :
    A / Λ ≤ 1 / 10 := by
  have h_loc_24386 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (pow_pos h_loc_24386 20) hΛ
  have h_loc_5274 : (10 : ℝ) ^ 14 ≤ X ^ 11 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hX 11)
  rw [div_le_iff₀ h_le_3902]
  have : 10 * A ≤ X ^ 20 := by
    calc 10 * A ≤ 10 * (10 ^ 13 * X ^ 9) := by linarith
      _ = 10 ^ 14 * X ^ 9 := by ring
      _ ≤ X ^ 11 * X ^ 9 := mul_le_mul_of_nonneg_right h_loc_5274 (by positivity)
      _ = X ^ 20 := by ring
  linarith

end com_125
