module
public import P.LocusMeasureMono_M27128
public import P.GaloisCoordinateApply_M07334
public import P.TraceBoundObservableOfProjection_M48425
public import P.ResidueBasisLifts_M63130
public import P.CardCoordinateExtension_M32419

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace moment_bound_condition
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem house_sub_le_3 (a b : L) : NumberField.house (a - b) ≤ NumberField.house a + NumberField.house b := by
  rw [sub_eq_add_neg]
  calc NumberField.house (a + -b) ≤ NumberField.house a + NumberField.house (-b) := NumberField.house_add_le _ _
    _ = NumberField.house a + NumberField.house b := by
        rw [show NumberField.house (-b) = NumberField.house b by simp [NumberField.house]]

theorem cast_add_of_modular_equality {m k : ℕ} (hd : m ∣ k) {a b : ℤ} {c : ℕ}
    (h : ((a : ℤ) : ZMod k) = ((b : ℤ) : ZMod k) + (c : ZMod k)) :
    ((a : ℤ) : ZMod m) = ((b : ℤ) : ZMod m) + (c : ZMod m) := by
  have := congrArg (ZMod.castHom hd (ZMod m)) h
  simpa [map_add, map_intCast, map_natCast] using this

theorem house_indexed_integer_le (w : FlatUltrafilterModel L) (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') :
    NumberField.house ((w.galois_indexed_integer β j : 𝓞 L) : L) ≤ w.extension_set_of_finset * Fintype.card w.D * ((H' + 1 : ℕ) : ℝ) := by
  have hx : w.galois_indexed_integer β j = exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (fun c => (((j c : ℕ) + 1 : ℕ) : ZMod (H' + 1))) := by
    unfold FlatUltrafilterModel.galois_indexed_integer exists_uniform_adjoint_residual_bound
    refine Finset.sum_congr rfl fun c _ => ?_
    have hlt : (j c : ℕ) + 1 < H' + 1 := by have := (j c).isLt; omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [hx]
  exact w.house_basis_sum_le β _

end moment_bound_condition

namespace FlatUltrafilterModel.PrimeIndexedIdealData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ : ℝ}
  (T : w.PrimeIndexedIdealData ω Y ζ)

theorem galois_index_estimate (β : L ≃ₐ[ℚ] L) {S : ℝ} {P : Nat.Primes} (hP : P ∈ ω.S) (hS : 100 ≤ S)
    (hc1 : 100 ≤ w.extension_set_of_finset) (hd : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset) (hζ : ζ ≤ S⁻¹ ^ 300) (h_le_7456 : 1 ≤ w.galois_degree_bound Y S)
    (j : w.D → Fin (w.galois_degree_bound Y S)) :
    NumberField.house ((w.galois_indexed_integer β j : 𝓞 L) : L) ≤ 3 * w.extension_set_of_finset ^ 2 * w.galois_degree_bound Y S ∧
      NumberField.house ((w.galois_indexed_integer β j - T.u P : 𝓞 L) : L) ≤ 3 * w.extension_set_of_finset ^ 2 * w.galois_degree_bound Y S := by
  have hr : 0 ≤ w.card_root_scale Y := by unfold FlatUltrafilterModel.card_root_scale; positivity
  have hfl : w.card_root_scale Y * S⁻¹ ^ 200 < (w.galois_degree_bound Y S : ℝ) + 1 := by
    unfold FlatUltrafilterModel.galois_degree_bound; exact Nat.lt_floor_add_one _
  have hle_101 : (1 : ℝ) ≤ w.galois_degree_bound Y S := by exact_mod_cast h_le_7456
  have h_loc_23816 : 0 ≤ S⁻¹ := inv_nonneg.mpr (by linarith)
  have h_integrable_3 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h_mem_1862 : S⁻¹ ^ 300 ≤ S⁻¹ ^ 200 := pow_le_pow_of_le_one h_loc_23816 h_integrable_3 (by norm_num)
  have hu : NumberField.house ((T.u P : 𝓞 L) : L) ≤ 2 * w.galois_degree_bound Y S := by
    calc NumberField.house ((T.u P : 𝓞 L) : L) ≤ ζ * w.card_root_scale Y := T.house_le_scaled_bound P hP
      _ ≤ S⁻¹ ^ 300 * w.card_root_scale Y := mul_le_mul_of_nonneg_right hζ hr
      _ ≤ S⁻¹ ^ 200 * w.card_root_scale Y := mul_le_mul_of_nonneg_right h_mem_1862 hr
      _ ≤ (w.galois_degree_bound Y S : ℝ) + 1 := by rw [mul_comm]; exact hfl.le
      _ ≤ 2 * w.galois_degree_bound Y S := by linarith
  have blo_104 := moment_bound_condition.house_indexed_integer_le w β j
  push_cast at blo_104
  have hc0 : 0 ≤ w.extension_set_of_finset := by linarith
  have hcd : w.extension_set_of_finset * Fintype.card w.D ≤ w.extension_set_of_finset * w.extension_set_of_finset := mul_le_mul_of_nonneg_left hd hc0
  have hJ2 : NumberField.house ((w.galois_indexed_integer β j : 𝓞 L) : L) ≤ 2 * w.extension_set_of_finset ^ 2 * w.galois_degree_bound Y S := by
    calc NumberField.house ((w.galois_indexed_integer β j : 𝓞 L) : L) ≤ w.extension_set_of_finset * Fintype.card w.D * ((w.galois_degree_bound Y S : ℝ) + 1) := blo_104
      _ ≤ (w.extension_set_of_finset * w.extension_set_of_finset) * (2 * w.galois_degree_bound Y S) :=
          mul_le_mul hcd (by linarith) (by linarith) (by positivity)
      _ = 2 * w.extension_set_of_finset ^ 2 * w.galois_degree_bound Y S := by ring
  have nor_101 : 2 ≤ w.extension_set_of_finset ^ 2 := by nlinarith
  have h_mem_1800 : 2 * (w.galois_degree_bound Y S : ℝ) ≤ w.extension_set_of_finset ^ 2 * w.galois_degree_bound Y S :=
    mul_le_mul_of_nonneg_right nor_101 (by linarith)
  have h_le_8313 : 0 ≤ w.extension_set_of_finset ^ 2 * (w.galois_degree_bound Y S : ℝ) := by positivity
  refine ⟨by linarith, ?_⟩
  have hsub : ((w.galois_indexed_integer β j - T.u P : 𝓞 L) : L) = ((w.galois_indexed_integer β j : 𝓞 L) : L) - ((T.u P : 𝓞 L) : L) := by push_cast; rfl
  rw [hsub]
  have := moment_bound_condition.house_sub_le_3 ((w.galois_indexed_integer β j : 𝓞 L) : L) ((T.u P : 𝓞 L) : L)
  linarith

theorem prime_window_power_estimate (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ} {P : Nat.Primes} {n k : ℕ}
    (hIn : w.GeneratedFunctionAlgebra ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_loc_12612 : Y < (P : ℕ))
    (h_loc_19448 : (P : ℕ) ≤ 2 * Y) (hQ : (P : ℕ) ^ (n + 1) ≤ Y * N') (hS : 100 ≤ S) (hc : w.extension_set_of_finset ^ 10 ≤ S)
    (hc1 : 100 ≤ w.extension_set_of_finset) (hd : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset) (hζ : ζ ≤ S⁻¹ ^ 300)
    {E : Fin 2 → characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : w.prime_power_residue_condition_1 P n (LogarithmicScaleBounds_1.hypersurface_stabilizer_condition P n N') E (T.V β N'))
    (hτ : w.galois_error_bound_1 S P n Y N' ≤ 1) (h_le_7456 : 1 ≤ w.galois_degree_bound Y S) (h3 : 3 * w.extension_set_of_finset ^ 2 * w.galois_degree_bound Y S ≤ w.card_root_scale Y)
    (h_le_6846 : (2 * w.extension_set_of_finset ^ 3 * w.galois_degree_bound Y S) ^ Fintype.card w.D < P)
    (hk : 2 * w.galois_degree_bound Y S ^ Fintype.card w.D + k ≤ (P : ℕ))
    (h_loc_6445 : Real.sqrt (2 * Real.log ((Y : ℝ) * w.integral_size_bound Y N')) ≤ S) :
    GeneralPosition_1.ResidueBasisLifts (w.core P).W' n (E 0) (T.residue_observable_transform P n (E 1)) (w.prime_index_window_1 Y N') (T.indexed_galois_residue_set β P n (w.galois_degree_bound Y S) k)
      (w.galois_error_bound S P n Y N') (w.galois_growth_bound Y S) (1 / (w.galois_degree_bound Y S : ℝ)) S
      (w.encode_integral_pair β (H' := w.galois_degree_bound Y S)) (w.galois_integral_label β (H' := w.galois_degree_bound Y S)) (T.prime_conjugate_data β P (H' := w.galois_degree_bound Y S))
      (T.height_estimate_of_quartic_duplication P n) (T.Ari_100 β N') := by
  have h0 : 0 < w.galois_degree_bound Y S := h_le_7456
  have hdP : (P : ℕ) ∣ (P : ℕ) ^ (n + 1) := dvd_pow_self _ (by omega)
  have h_loc_1230 : (P : ℕ) ^ n ∣ (P : ℕ) ^ (n + 1) := pow_dvd_pow _ (Nat.le_succ n)
  have h_le_937 := fun (u : 𝓞 L) (hu : NumberField.house (u : L) ≤ 3 * w.extension_set_of_finset ^ 2 * w.galois_degree_bound Y S) =>
    T.dyadic_prime_coordinate_estimate β hIn hP hn hY hN h_loc_12612 h_loc_19448 hQ hS hc hζ hE hτ hu
  have exists_bounded_automorphy_factor_1 : ∀ u : 𝓞 L, ((T.height_estimate_of_quartic_duplication P n (true, u) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) =
      ((T.height_estimate_of_quartic_duplication P n (false, u - T.u P) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) := by
    intro u
    have e := T.prime_power_digit_expansion hIn hP hn (u - T.u P)
    rwa [sub_add_cancel] at e
  have h_loc_6470 : ∀ u : 𝓞 L, ((T.height_estimate_of_quartic_duplication P n (true, u) : ℤ) : ZMod (P : ℕ)) =
      ((T.height_estimate_of_quartic_duplication P n (false, u - T.u P) : ℤ) : ZMod (P : ℕ)) := by
    intro u
    have e := moment_bound_condition.cast_add_of_modular_equality hdP (exists_bounded_automorphy_factor_1 u)
    rwa [ZMod.natCast_self, add_zero] at e
  have h_loc_6904 : ∀ u : 𝓞 L, ((T.height_estimate_of_quartic_duplication P n (true, u) : ℤ) : ZMod ((P : ℕ) ^ n)) =
      ((T.height_estimate_of_quartic_duplication P n (false, u - T.u P) + (P : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro u
    have e := moment_bound_condition.cast_add_of_modular_equality h_loc_1230 (exists_bounded_automorphy_factor_1 u)
    push_cast
    exact e
  have h_loc_13794 : ∀ j : w.D → Fin (w.galois_degree_bound Y S), Nonempty (FiniteResidueIndex (w.core P).W' n
      (T.height_estimate_of_quartic_duplication P n (false, w.galois_indexed_integer β j - T.u P)) (E 0) (T.residue_observable_transform P n (E 1)) (w.prime_index_window_1 Y N')
      (T.Ari_100 β N' (false, w.galois_indexed_integer β j - T.u P)) (T.Ari_100 β N' (true, w.galois_indexed_integer β j)) (w.galois_error_bound S P n Y N')) := by
    intro j
    have e := h_le_937 _ (T.galois_index_estimate β hP hS hc1 hd hζ h_le_7456 j).2
    rwa [sub_add_cancel] at e
  refine
    { parameter_nonempty := ⟨(false, fun _ => ⟨0, h0⟩)⟩
      index_nonempty_1 := ⟨fun _ => ⟨0, h0⟩⟩
      sta_101 := ?_, edge := ?_, level_seven_fiber_relations := ?_, law := ?_, atom := ?_, off := ?_, valuation_matrix_bound_2 := ?_, exists_integer_coordinates := ?_ }
  · intro j
    have e := h_loc_6470 (w.galois_indexed_integer β j + T.u P)
    rw [add_sub_cancel_right] at e
    exact e
  · intro j
    exact h_le_937 _ (T.galois_index_estimate β hP hS hc1 hd hζ h_le_7456 j).1
  · rintro ⟨b, j⟩
    cases b with
    | false =>
      exact ⟨T.height_estimate_of_quartic_duplication P n (false, w.galois_indexed_integer β j), T.Ari_100 β N' (true, w.galois_indexed_integer β j + T.u P), rfl,
        Or.inl (h_le_937 _ (T.galois_index_estimate β hP hS hc1 hd hζ h_le_7456 j).1)⟩
    | true =>
      exact ⟨T.height_estimate_of_quartic_duplication P n (false, w.galois_indexed_integer β j - T.u P), T.Ari_100 β N' (false, w.galois_indexed_integer β j - T.u P),
        (h_loc_6470 (w.galois_indexed_integer β j)).symm, Or.inr (h_loc_13794 j)⟩
  · intro f C hf
    exact T.bounded_signed_sum_le β hIn hP hS hc hζ h_le_7456 f C hf
  · intro c
    exact T.residue_fiber_card_le β hIn hP hn h_le_7456 (by linarith) h_le_6846 c
  · intro θ
    exact (T.duplicated_residue_not_mem β P n (w.galois_degree_bound Y S) k hk).2 θ
  · intro l
    exact (T.arithmetic_family_norm_le (w.core P).W' β hY hN l).trans h_loc_6445
  · rintro ⟨b, j⟩
    cases b with
    | false =>
      exact ⟨T.height_estimate_of_quartic_duplication P n (false, w.galois_indexed_integer β j), T.Ari_100 β N' (true, w.galois_indexed_integer β j + T.u P),
        Or.inl ⟨rfl, h_le_937 _ (T.galois_index_estimate β hP hS hc1 hd hζ h_le_7456 j).1⟩⟩
    | true =>
      exact ⟨T.height_estimate_of_quartic_duplication P n (false, w.galois_indexed_integer β j - T.u P), T.Ari_100 β N' (false, w.galois_indexed_integer β j - T.u P),
        Or.inr ⟨(h_loc_6904 (w.galois_indexed_integer β j)).symm, h_loc_13794 j⟩⟩

end FlatUltrafilterModel.PrimeIndexedIdealData

end com_125.Field.Quantitative_1
