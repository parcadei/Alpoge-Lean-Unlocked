module
public import P.TraceBoundObservableOfProjection_M48425
public import P.DifferentialCoverTransform_M59972
public import P.UniformizationCoord_M01095
public import P.MeasureOrLeAdd_M95603

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.FieldProductMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone com_125.Field

theorem shifted_coordinate_escape_bound {q : ℕ} [NeZero q] {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) {s : characteristic_locus → ℤ} {a : ℝ} (ha : 0 ≤ a)
    {Q : ℕ} (hQ : 0 < Q) (hs : ∀ o, (|s o| : ℝ) ≤ a) :
    thi_100 (fun o => ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < ((q / Q * Q : ℕ) : ℤ))) ≤
      (2 * a + Q) / q := by
  classical
  set M := q / Q * Q
  set c := ⌈a⌉₊
  set f := ⌊a⌋₊
  have hfl : ((f : ℕ) : ℤ) = ⌊a⌋ := Int.natCast_floor_eq_floor ha
  have hsub : ∀ o, ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < (M : ℤ)) →
      (X o).val < c ∨ M ≤ (X o).val + f := by
    intro o h
    have hso := hs o
    have h1 : (s o : ℝ) ≤ a := le_trans (le_abs_self _) hso
    have h2 : -(s o : ℝ) ≤ a := le_trans (neg_le_abs _) hso
    by_cases h0 : 0 ≤ ((X o).val : ℤ) + s o
    · right
      have hlt : ¬ (((X o).val : ℤ) + s o < (M : ℤ)) := fun hh => h ⟨h0, hh⟩
      have finite_place_sum_of_projective_image : s o ≤ ⌊a⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
      rw [← hfl] at finite_place_sum_of_projective_image
      omega
    · left
      have hneg : (((X o).val : ℤ) : ℝ) + (s o : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge h0)
      have hx : ((X o).val : ℝ) < a := by push_cast at hneg; linarith
      exact Nat.lt_ceil.mpr hx
  have hA : thi_100 (fun o => (X o).val < c) ≤ (c : ℝ) / q := by
    rw [com_125.ResidueMeasures_2.expect_shift_eq_interval_average hX (· < c)]
    gcongr
    calc ((Finset.range q).filter (· < c)).card ≤ (Finset.range c).card :=
          Finset.card_le_card (fun v wed_100 => by simp only [Finset.mem_filter] at wed_100; simpa using wed_100.2)
      _ = c := by simp
  have hB : thi_100 (fun o => M ≤ (X o).val + f) ≤ ((q - (M - f) : ℕ) : ℝ) / q := by
    rw [com_125.ResidueMeasures_2.expect_shift_eq_interval_average hX (fun v => M ≤ v + f)]
    gcongr
    calc ((Finset.range q).filter (fun v => M ≤ v + f)).card ≤ (Finset.Ico (M - f) q).card :=
          Finset.card_le_card (fun v wed_100 => by
            simp only [Finset.mem_filter, Finset.mem_range] at wed_100
            simp only [Finset.mem_Ico]
            omega)
      _ = q - (M - f) := by simp
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have orbit_height : q % Q + M = q := Nat.mod_add_div' q Q
  have hmodlt : q % Q < Q := Nat.mod_lt q hQ
  have h_loc_18314 : ((q - (M - f) : ℕ) : ℝ) ≤ (Q : ℝ) - 1 + f := by
    have : q - (M - f) ≤ Q - 1 + f := by omega
    calc ((q - (M - f) : ℕ) : ℝ) ≤ ((Q - 1 + f : ℕ) : ℝ) := by exact_mod_cast this
      _ = (Q : ℝ) - 1 + f := by
          rw [Nat.cast_add, Nat.cast_sub (by omega)]
          simp
  have nonvanishing_on_closed_ball_of_frequently : (c : ℝ) < a + 1 := Nat.ceil_lt_add_one ha
  have period_pairing_add_left_1 : (f : ℝ) ≤ a := Nat.floor_le ha
  calc thi_100 (fun o => ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < ((M : ℕ) : ℤ)))
      ≤ thi_100 (fun o => (X o).val < c ∨ M ≤ (X o).val + f) := by
        unfold thi_100
        exact measureReal_mono (fun o ho => hsub o ho)
    _ ≤ thi_100 (fun o => (X o).val < c) + thi_100 (fun o => M ≤ (X o).val + f) := by
        unfold thi_100
        rw [Set.setOf_or]
        exact measureReal_union_le _ _
    _ ≤ (c : ℝ) / q + ((q - (M - f) : ℕ) : ℝ) / q := add_le_add hA hB
    _ ≤ (2 * a + Q) / q := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hq.le

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ : ℝ}

theorem quadruple_basis_coefficient_bound (T : w.PrimeIndexedIdealData ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') {Q : ℕ} (hQ : 0 < Q) (hQq : Q ≤ Y * N') {t : ℝ} {u u' : 𝓞 L}
    (hb : ∀ o j, (|(w.is_transcendence_basis_sum_elim β).repr (u * T.upper_half_plane_quadruple β N' o) j| : ℝ) ≤ t * ((Y : ℝ) * N') ∧
      (|(w.is_transcendence_basis_sum_elim β).repr (u' * T.upper_half_plane_quadruple β N' o) j| : ℝ) ≤ t * ((Y : ℝ) * N')) :
    thi_100 (fun o => ¬ ∀ j, (0 ≤ (w.is_transcendence_basis_sum_elim β).repr (T.galois_integral_coordinate β N' (false, u) o) j ∧
             (w.is_transcendence_basis_sum_elim β).repr (T.galois_integral_coordinate β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ)) ∧
      (0 ≤ (w.is_transcendence_basis_sum_elim β).repr (T.galois_integral_coordinate β N' (true, u') o) j ∧
        (w.is_transcendence_basis_sum_elim β).repr (T.galois_integral_coordinate β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ≤
      2 * Fintype.card w.D * (2 * t + Q / ((Y : ℝ) * N')) := by
  classical
  have h_lt_1171 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have h_le_1119 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have hq : (0 : ℝ) < (Y : ℝ) * N' := mul_pos h_lt_1171 h_le_1119
  rcases lt_or_ge t 0 with ht | ht
  · by_cases hD : IsEmpty w.D
    · have h0 : thi_100 (fun o => ¬ ∀ j, (0 ≤ (w.is_transcendence_basis_sum_elim β).repr (T.galois_integral_coordinate β N' (false, u) o) j ∧
          (w.is_transcendence_basis_sum_elim β).repr (T.galois_integral_coordinate β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ)) ∧
          (0 ≤ (w.is_transcendence_basis_sum_elim β).repr (T.galois_integral_coordinate β N' (true, u') o) j ∧
          (w.is_transcendence_basis_sum_elim β).repr (T.galois_integral_coordinate β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) = 0 := by
        unfold thi_100
        simp [IsEmpty.forall_iff]
      rw [h0, Fintype.card_eq_zero]
      simp
    · exfalso
      obtain ⟨j⟩ := not_isEmpty_iff.mp hD
      obtain ⟨o⟩ := nonempty_of_isProbabilityMeasure (IntegralFieldRealization)
      have h1 := (hb o j).1
      have h2 : t * ((Y : ℝ) * N') < 0 := mul_neg_of_neg_of_pos ht hq
      linarith [abs_nonneg ((((w.is_transcendence_basis_sum_elim β).repr (u * T.upper_half_plane_quadruple β N' o) j : ℤ)) : ℝ)]
  · set a := t * ((Y : ℝ) * N') with h_arg_1638
    have ha : 0 ≤ a := mul_nonneg ht hq.le
    have h_loc_22476 : ∀ o j, (w.is_transcendence_basis_sum_elim β).repr (T.galois_integral_coordinate β N' (false, u) o) j =
        ((T.galois_coordinate_lift β N' o j).val : ℤ) + (w.is_transcendence_basis_sum_elim β).repr (u * T.upper_half_plane_quadruple β N' o) j := by
      intro o j
      change (w.is_transcendence_basis_sum_elim β).repr (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (T.galois_coordinate_lift β N' o) + u * T.upper_half_plane_quadruple β N' o) j = _
      rw [map_add, Finsupp.add_apply, repr_lift_apply]
    have h_loc_9955 : ∀ o j, (w.is_transcendence_basis_sum_elim β).repr (T.galois_integral_coordinate β N' (true, u') o) j =
        ((T.galois_residue_coordinates β N' o j).val : ℤ) + (w.is_transcendence_basis_sum_elim β).repr (u' * T.upper_half_plane_quadruple β N' o) j := by
      intro o j
      change (w.is_transcendence_basis_sum_elim β).repr (exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (T.galois_residue_coordinates β N' o) + u' * T.upper_half_plane_quadruple β N' o) j = _
      rw [map_add, Finsupp.add_apply, repr_lift_apply]
    have hcast : (((Y * N' : ℕ) : ℝ)) = (Y : ℝ) * N' := by push_cast; ring
    have h_loc_518 : ∀ j, thi_100 (fun o => ¬ (0 ≤ (w.is_transcendence_basis_sum_elim β).repr (T.galois_integral_coordinate β N' (false, u) o) j ∧
        (w.is_transcendence_basis_sum_elim β).repr (T.galois_integral_coordinate β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ≤
        (2 * a + Q) / ((Y : ℝ) * N') := by
      intro j
      simp only [h_loc_22476]
      have hX : siegel_uniformization_1 (fun o => T.galois_coordinate_lift β N' o j) :=
        com_125.uniformization_coord (E := fun j o => T.galois_coordinate_lift β N' o j) (T.siegel_uniformization_galois_lift β hY hN) j
      have := shifted_coordinate_escape_bound (q := Y * N') hX (s := fun o => (w.is_transcendence_basis_sum_elim β).repr (u * T.upper_half_plane_quadruple β N' o) j) ha hQ
        (fun o => (hb o j).1)
      rwa [hcast] at this
    have h_loc_15606 : ∀ j, thi_100 (fun o => ¬ (0 ≤ (w.is_transcendence_basis_sum_elim β).repr (T.galois_integral_coordinate β N' (true, u') o) j ∧
        (w.is_transcendence_basis_sum_elim β).repr (T.galois_integral_coordinate β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ≤
        (2 * a + Q) / ((Y : ℝ) * N') := by
      intro j
      simp only [h_loc_9955]
      have hX : siegel_uniformization_1 (fun o => T.galois_residue_coordinates β N' o j) :=
        com_125.uniformization_coord (E := fun j o => T.galois_residue_coordinates β N' o j) (T.uniform_galois_residue_coordinates β hY hN) j
      have := shifted_coordinate_escape_bound (q := Y * N') hX (s := fun o => (w.is_transcendence_basis_sum_elim β).repr (u' * T.upper_half_plane_quadruple β N' o) j) ha hQ
        (fun o => (hb o j).2)
      rwa [hcast] at this
    calc _ ≤ thi_100 (fun o => ∃ j ∈ (Finset.univ : Finset w.D),
          (¬ (0 ≤ (w.is_transcendence_basis_sum_elim β).repr (T.galois_integral_coordinate β N' (false, u) o) j ∧
            (w.is_transcendence_basis_sum_elim β).repr (T.galois_integral_coordinate β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ∨
          (¬ (0 ≤ (w.is_transcendence_basis_sum_elim β).repr (T.galois_integral_coordinate β N' (true, u') o) j ∧
            (w.is_transcendence_basis_sum_elim β).repr (T.galois_integral_coordinate β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ)))) := by
          unfold thi_100
          refine measureReal_mono (fun o ho => ?_)
          obtain ⟨j, hj⟩ := not_forall.mp ho
          exact ⟨j, Finset.mem_univ _, not_and_or.mp hj⟩
      _ ≤ ∑ j ∈ (Finset.univ : Finset w.D), thi_100 (fun o =>
          (¬ (0 ≤ (w.is_transcendence_basis_sum_elim β).repr (T.galois_integral_coordinate β N' (false, u) o) j ∧
            (w.is_transcendence_basis_sum_elim β).repr (T.galois_integral_coordinate β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ∨
          (¬ (0 ≤ (w.is_transcendence_basis_sum_elim β).repr (T.galois_integral_coordinate β N' (true, u') o) j ∧
            (w.is_transcendence_basis_sum_elim β).repr (T.galois_integral_coordinate β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ)))) := by
          unfold thi_100
          refine (measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
          obtain ⟨j, hj, hB⟩ := ho
          exact Set.mem_biUnion hj hB
      _ ≤ ∑ _j ∈ (Finset.univ : Finset w.D), 2 * ((2 * a + Q) / ((Y : ℝ) * N')) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have exists_linear_derivation_matrix : ∀ A B : characteristic_locus → Prop, thi_100 (fun o => A o ∨ B o) ≤ thi_100 A + thi_100 B := by
            intro A B
            unfold thi_100
            rw [Set.setOf_or]
            exact measureReal_union_le _ _
          refine (exists_linear_derivation_matrix _ _).trans ?_
          linarith [h_loc_518 j, h_loc_15606 j]
      _ = 2 * Fintype.card w.D * (2 * t + Q / ((Y : ℝ) * N')) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_arg_1638]
          field_simp

end com_125.Field.Quantitative_1.FieldProductMeasure
