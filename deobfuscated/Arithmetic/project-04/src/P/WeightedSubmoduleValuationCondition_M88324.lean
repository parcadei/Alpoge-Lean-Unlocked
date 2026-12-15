import Mathlib
import P.ShiftedMatrixEntry_M56058
import P.CurvePointBound_M13907
import P.ModularRingConditionHolds_M22680
import P.DerivationInverse_M53064

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.L.WeierstrassValuations

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem map_ring_inverse_1 {E B : Type} [Field E] [CommRing B] (α : B →+* E) (u : B) (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  have h := congrArg α (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

theorem affine_point_congr_2 {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {a b c d : E}
    {h : W.Nonsingular a b} {h' : W.Nonsingular c d} (e1 : a = c) (e2 : b = d) :
    Point.some a b h = Point.some c d h' := by
  subst e1; subst e2; rfl

theorem affine_point_eq_of_equal_coordinates {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {a b c d : E}
    (h' : W.Nonsingular c d) (e1 : a = c) (e2 : b = d) :
    ∃ hi : W.Nonsingular a b, Point.some a b hi = Point.some c d h' := by
  subst e1; subst e2; exact ⟨h', rfl⟩

theorem valuation_factors_eq_one_1 {L : Type} [Field L] (O : ValuationSubring L) (a b : L)
    (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) (h : O.valuation (a * b) = 1) :
    O.valuation a = 1 ∧ O.valuation b = 1 := by
  rw [map_mul] at h
  have h1 : O.valuation a * O.valuation b ≤ O.valuation a * 1 := mul_le_mul' (le_refl _) hb
  have h2 : O.valuation a * O.valuation b ≤ 1 * O.valuation b := mul_le_mul' ha (le_refl _)
  rw [h, mul_one] at h1
  rw [h, one_mul] at h2
  exact ⟨le_antisymm ha h1, le_antisymm hb h2⟩

section h_arg_8017

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 mixed_anticommutator_eq_scaled_delta : L) (hx : x1 ∈ O) (hy : mixed_anticommutator_eq_scaled_delta ∈ O)

def weighted_ring_hom : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy →+* L := (algebraMap O L).comp (scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy)

theorem map_term_eval (p : MvPolynomial (Fin 2) O) :
    scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy (algebraMap _ (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) p) = is_term_eval O x1 mixed_anticommutator_eq_scaled_delta hx hy p := by
  unfold scaling_eq_zero_of_mul_vec_eq_zero; exact IsLocalization.lift_eq _ _

theorem recover_weighted_coordinate : weighted_ring_hom O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) = x1 := by
  simp [weighted_ring_hom, weighted_polynomial_element, map_term_eval, is_term_eval]

theorem weierstrass_shift_valuation : weighted_ring_hom O x1 mixed_anticommutator_eq_scaled_delta hx hy (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) = mixed_anticommutator_eq_scaled_delta := by
  simp [weighted_ring_hom, shi_101, map_term_eval, is_term_eval]

theorem is_unit_of_scaling_is_unit (a : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (h : IsUnit (scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy a)) : IsUnit a := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy).primeCompl a
  have hspec := IsLocalization.mk'_spec (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) p s
  have hs : IsUnit (is_term_eval O x1 mixed_anticommutator_eq_scaled_delta hx hy s) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => s.2 (RingHom.mem_ker.2 h0)
  have hp : IsUnit (is_term_eval O x1 mixed_anticommutator_eq_scaled_delta hx hy p) := by
    have := congrArg (scaling_eq_zero_of_mul_vec_eq_zero O x1 mixed_anticommutator_eq_scaled_delta hx hy) hspec
    rw [map_mul, map_term_eval, map_term_eval] at this
    rw [← this]; exact h.mul hs
  have hpc : p ∈ (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy).primeCompl := fun hm => by
    have h0 := RingHom.mem_ker.1 (show p ∈ RingHom.ker _ from hm)
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hp h0
  exact (IsLocalization.AtPrime.isUnit_mk'_iff (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy) p s).2 hpc

theorem is_unit_of_local_value_one (a : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (h : O.valuation (weighted_ring_hom O x1 mixed_anticommutator_eq_scaled_delta hx hy a) = 1) : IsUnit a :=
  is_unit_of_scaling_is_unit O x1 mixed_anticommutator_eq_scaled_delta hx hy a ((ValuationSubring.valuation_eq_one_iff O _).2 h)

theorem shifted_entry_sq (hw : IsUnit (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy * (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy - 1))) :
    shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy ^ 2 = weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy ^ 3 - (1 + legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) * weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy ^ 2 +
      legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy * weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy := by
  have h := Ring.mul_inverse_cancel _ hw
  unfold legendre_parameter
  linear_combination (-(shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy ^ 2)) * h

theorem legendre_parameter_identity (u : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) :
    transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy u = 3 * u ^ 2 - 2 * (1 + legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) * u + legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy := by
  simp [transform_weighted_polynomial, definable_relation_of_terms]; ring

theorem weighted_polynomial_mul_identity {E : Type} [Field E] (α : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy →+* E) (l' : E)
    (hl : α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) = l') (h_loc_21959 : IsUnit (2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy))
    (hw : IsUnit (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy * (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy - 1))) :
    (MarkedLabel l').toAffine.Nonsingular (α (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (α (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)) := by
  rw [nonsingular_iff']
  refine ⟨?_, Or.inr ?_⟩
  · rw [equation_iff]
    have := congrArg α (shifted_entry_sq O x1 mixed_anticommutator_eq_scaled_delta hx hy hw)
    simp only [map_add, map_sub, map_mul, map_pow, map_one, hl] at this
    simp only [MarkedLabel, exists_adjoin_generator_smul_sq]
    linear_combination this
  · have := (h_loc_21959.map α).ne_zero
    rw [map_mul, map_ofNat] at this
    simpa [MarkedLabel] using this

theorem marked_label_nonsingular_transfer {E : Type} [Field E] [DecidableEq E] (α : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy →+* E) (l' : E)
    (hl : α (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) = l') (h_loc_21959 : IsUnit (2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy))
    (h1 : (MarkedLabel l').toAffine.Nonsingular (α (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (α (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy))) :
    ∀ n : ℕ, (∀ j, 2 ≤ j → j ≤ n + 1 → IsUnit ((weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy j).1 - weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)) →
      ∃ hi : (MarkedLabel l').toAffine.Nonsingular (α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).1)
          (α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).2),
        Point.some _ _ hi = (n + 2) • Point.some _ _ h1 := by
  have hay : α (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) ≠ (MarkedLabel l').toAffine.negY (α (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (α (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)) := by
    have h0 := (h_loc_21959.map α).ne_zero
    rw [map_mul, map_ofNat] at h0
    simp only [negY, MarkedLabel]
    intro h; apply h0; linear_combination h
  intro n
  induction n with
  | zero =>
    intro _
    show ∃ hi : (MarkedLabel l').toAffine.Nonsingular (α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy 2).1) (α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy 2).2),
        Point.some _ _ hi = 2 • Point.some _ _ h1
    rw [two_nsmul, Point.add_self_of_Y_ne hay]
    have exists_bounded_automorphy_factor_1 := slope_of_Y_ne (W := (MarkedLabel l').toAffine) rfl hay
    apply affine_point_eq_of_equal_coordinates
    · show α ((legendre_curve (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)).toAffine.addX (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)
        (transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) * Ring.inverse (2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy))) = _
      rw [exists_bounded_automorphy_factor_1, legendre_parameter_identity]
      simp only [addX, negY, legendre_curve, MarkedLabel, exists_adjoin_generator_smul_sq, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_ofNat, map_zero, map_ring_inverse_1 α _ h_loc_21959, hl]
      ring
    · show α ((legendre_curve (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)).toAffine.addY (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)
        (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)
        (transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) * Ring.inverse (2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy))) = _
      rw [exists_bounded_automorphy_factor_1, legendre_parameter_identity]
      simp only [addY, negAddY, addX, negY, legendre_curve, MarkedLabel, exists_adjoin_generator_smul_sq, map_add, map_sub, map_mul, map_pow,
        map_neg, map_one, map_ofNat, map_zero, map_ring_inverse_1 α _ h_loc_21959, hl]
      ring
  | succ n ih =>
    intro hu
    obtain ⟨hi, hP⟩ := ih (fun j hj hjn => hu j hj (by omega))
    show ∃ hi : (MarkedLabel l').toAffine.Nonsingular (α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 3)).1)
        (α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 3)).2), Point.some _ _ hi = (n + 2 + 1) • Point.some _ _ h1
    have hu2 := hu (n + 2) (by omega) (by omega)
    have eva_108 : α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).1 ≠ α (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) := by
      have h0 := (hu2.map α).ne_zero
      rw [map_sub] at h0
      exact sub_ne_zero.1 h0
    rw [succ_nsmul, ← hP, Point.add_of_X_ne eva_108]
    have exists_bounded_automorphy_factor_1 := slope_of_X_ne (W := (MarkedLabel l').toAffine) (y₁ := α (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).2)
      (y₂ := α (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)) eva_108
    apply affine_point_eq_of_equal_coordinates
    · show α ((legendre_curve (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)).toAffine.addX (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).1 (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)
        (((weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).2 - shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) *
          Ring.inverse ((weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).1 - weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy))) = _
      rw [exists_bounded_automorphy_factor_1]
      simp only [addX, legendre_curve, MarkedLabel, exists_adjoin_generator_smul_sq, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_zero, map_ring_inverse_1 α _ hu2, hl]
      ring
    · show α ((legendre_curve (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)).toAffine.addY (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).1 (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)
        (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).2
        (((weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).2 - shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) *
          Ring.inverse ((weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).1 - weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy))) = _
      rw [exists_bounded_automorphy_factor_1]
      simp only [addY, negAddY, addX, negY, legendre_curve, MarkedLabel, exists_adjoin_generator_smul_sq, map_add, map_sub, map_mul, map_pow,
        map_neg, map_one, map_zero, map_ring_inverse_1 α _ hu2, hl]
      ring

end h_arg_8017

end

end residue_matrix_condition_6.L.WeierstrassValuations

namespace residue_matrix_condition_6.L.WeierstrassValuations

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Main

variable {L : Type} [Field L]

theorem valuation_subring_nat_cast_le_one (O : ValuationSubring L) (n : ℕ) : O.valuation (n : L) ≤ 1 :=
  (ValuationSubring.valuation_le_one_iff O _).2 (natCast_mem O n)

theorem valuation_two_and_nat_eq_one_of_mul (O : ValuationSubring L) (N : ℕ) (h_arg_10956 : O.valuation (2 * (N : L)) = 1) :
    O.valuation (2 : L) = 1 ∧ O.valuation (N : L) = 1 :=
  valuation_factors_eq_one_1 O 2 N (by exact_mod_cast valuation_subring_nat_cast_le_one O 2) (valuation_subring_nat_cast_le_one O N) h_arg_10956

theorem neg_point_zero_ordinate {l a : L} (h : (MarkedLabel l).toAffine.Nonsingular a 0) :
    -Point.some a 0 h = Point.some a 0 h := by
  rw [Point.neg_some]; exact affine_point_congr_2 rfl (by simp [negY, MarkedLabel])

variable [DecidableEq L]

theorem even_smul_point_zero_ordinate {l a : L} (h : (MarkedLabel l).toAffine.Nonsingular a 0) (n : ℕ) :
    (2 * n) • Point.some a 0 h = 0 := by
  have h2 : Point.some a 0 h + Point.some a 0 h = 0 := by
    nth_rw 2 [← neg_point_zero_ordinate h]; exact add_neg_cancel _
  rw [mul_nsmul, two_nsmul, h2, smul_zero]

variable [CharZero L]

theorem weierstrass_integrality_condition_8 (hint : residue_matrix_condition_6.C.weierstrass_number_field_condition_14) (analytic_at_of_local_condition x1 mixed_anticommutator_eq_scaled_delta : L) (h : (MarkedLabel analytic_at_of_local_condition).toAffine.Nonsingular x1 mixed_anticommutator_eq_scaled_delta) (N : ℕ)
    (O : ValuationSubring L) (hN : 5 ≤ N) (h_loc_11950 : addOrderOf (Point.some x1 mixed_anticommutator_eq_scaled_delta h) = N)
    (hU : valuation_subring_power_condition O analytic_at_of_local_condition N) : x1 ∈ O ∧ mixed_anticommutator_eq_scaled_delta ∈ O := by
  obtain ⟨h_arg_10956, -, h_ne_zero_17, h_arg_1983⟩ := hU
  have h_loc_86 : N • Point.some x1 mixed_anticommutator_eq_scaled_delta h = 0 := h_loc_11950 ▸ addOrderOf_nsmul_eq_zero _
  have hP0 : Point.some x1 mixed_anticommutator_eq_scaled_delta h ≠ 0 := by simp
  obtain ⟨h1, h2⟩ := hint L O analytic_at_of_local_condition N (by omega) h_arg_10956 h_ne_zero_17 h_arg_1983 _ h_loc_86 hP0
  exact ⟨(O.valuation_le_one_iff x1).1 h1, (O.valuation_le_one_iff mixed_anticommutator_eq_scaled_delta).1 h2⟩

theorem torsion_order_valuation_bound (h_loc_99 : residue_matrix_condition_6.C.torsion_point_valuation_eq_one) (hdiff : residue_matrix_condition_6.C.torsion_difference_valuation_eq_one) (analytic_at_of_local_condition x1 mixed_anticommutator_eq_scaled_delta : L)
    (h : (MarkedLabel analytic_at_of_local_condition).toAffine.Nonsingular x1 mixed_anticommutator_eq_scaled_delta) (N : ℕ) (O : ValuationSubring L) (hN : 5 ≤ N)
    (h_loc_11950 : addOrderOf (Point.some x1 mixed_anticommutator_eq_scaled_delta h) = N) (hU : valuation_subring_power_condition O analytic_at_of_local_condition N) (hx : x1 ∈ O) (hy : mixed_anticommutator_eq_scaled_delta ∈ O) :
    O.valuation x1 = 1 ∧ O.valuation (x1 - 1) = 1 ∧ O.valuation mixed_anticommutator_eq_scaled_delta = 1 ∧
      IsUnit (2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) ∧ IsUnit (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy * (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy - 1)) ∧
      weighted_ring_hom O x1 mixed_anticommutator_eq_scaled_delta hx hy (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) = analytic_at_of_local_condition ∧
      ∀ i : ℕ, 2 ≤ i → i ≤ N - 2 → IsUnit ((weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy i).1 - weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) := by
  obtain ⟨P, h_loc_20177⟩ : ∃ P, P = Point.some x1 mixed_anticommutator_eq_scaled_delta h := ⟨_, rfl⟩
  rw [← h_loc_20177] at h_loc_11950
  obtain ⟨h_arg_10956, -, h_ne_zero_17, h_arg_1983⟩ := hU
  have hlo_200 : analytic_at_of_local_condition ≠ 0 := by rintro rfl; simp at h_ne_zero_17
  have level_ne_one : analytic_at_of_local_condition ≠ 1 := by rintro rfl; simp at h_arg_1983
  have h_le_1119 : 0 < N := by omega
  have h_loc_86 : N • P = 0 := h_loc_11950 ▸ addOrderOf_nsmul_eq_zero _
  have eval2_smul_of_is_homogeneous : ∀ i, 0 < i → i < N → i • P ≠ 0 := fun i h0 hi =>
    nsmul_ne_zero_of_lt_addOrderOf (by omega) (h_loc_11950 ▸ hi)
  have hP0 : P ≠ 0 := by simpa using eval2_smul_of_is_homogeneous 1 one_pos (by omega)
  obtain ⟨polynomial_span_condition_holds, -⟩ := valuation_two_and_nat_eq_one_of_mul O N h_arg_10956
  have hyv : O.valuation mixed_anticommutator_eq_scaled_delta = 1 := by
    have := h_loc_99 L O analytic_at_of_local_condition N h_le_1119 h_arg_10956 h_ne_zero_17 h_arg_1983 P h_loc_86 hP0 (eval2_smul_of_is_homogeneous 2 (by norm_num) (by omega))
    rw [h_loc_20177] at this; exact this
  have h_loc_5681 : O.valuation (2 * (((2 * N : ℕ)) : L)) = 1 := by
    push_cast; rw [map_mul, polynomial_span_condition_holds, h_arg_10956, one_mul]
  have h_diff_58 : ∀ (a : L) (ha : (MarkedLabel analytic_at_of_local_condition).toAffine.Nonsingular a 0), O.valuation (x1 - a) = 1 := by
    intro a ha
    have hQ := even_smul_point_zero_ordinate ha N
    have h_loc_3705 : 2 • Point.some a 0 ha = 0 := by simpa using even_smul_point_zero_ordinate ha 1
    have eva_108 : P ≠ Point.some a 0 ha := fun he => eval2_smul_of_is_homogeneous 2 (by norm_num) (by omega) (by rw [he]; exact h_loc_3705)
    have hne' : P ≠ -Point.some a 0 ha := by rw [neg_point_zero_ordinate]; exact eva_108
    have h_ne_zero_368 : Point.some a 0 ha ≠ 0 := by intro h0; cases h0
    have h_loc_14952 : (2 * N) • P = 0 := by rw [mul_nsmul', h_loc_86, smul_zero]
    have := hdiff L O analytic_at_of_local_condition (2 * N) (by omega) h_loc_5681 h_ne_zero_17 h_arg_1983 _ _ h_loc_14952 hQ hP0 h_ne_zero_368 eva_108 hne'
    rw [h_loc_20177] at this; exact this
  have hvx : O.valuation x1 = 1 := by simpa using h_diff_58 0 (origin_nonsingular hlo_200)
  have he1 : (MarkedLabel analytic_at_of_local_condition).toAffine.Nonsingular 1 0 := by
    rw [nonsingular_iff']
    refine ⟨by rw [equation_iff]; simp only [MarkedLabel, exists_adjoin_generator_smul_sq]; ring, Or.inl ?_⟩
    simp only [MarkedLabel, exists_adjoin_generator_smul_sq]
    intro hc; apply level_ne_one; linear_combination hc
  have h_loc_21671 : O.valuation (x1 - 1) = 1 := h_diff_58 1 he1
  have h_loc_21959 : IsUnit (2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) := is_unit_of_local_value_one O x1 mixed_anticommutator_eq_scaled_delta hx hy _
    (by rw [map_mul, map_ofNat, weierstrass_shift_valuation, map_mul, polynomial_span_condition_holds, hyv, one_mul])
  have hw : IsUnit (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy * (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy - 1)) := is_unit_of_local_value_one O x1 mixed_anticommutator_eq_scaled_delta hx hy _
    (by rw [map_mul, map_sub, map_one, recover_weighted_coordinate, map_mul, hvx, h_loc_21671, one_mul])
  have hl : weighted_ring_hom O x1 mixed_anticommutator_eq_scaled_delta hx hy (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) = analytic_at_of_local_condition := by
    have hx0 : x1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hvx; exact zero_ne_one hvx
    have h_ne_zero_906 : x1 - 1 ≠ 0 := fun h0 => by rw [h0, map_zero] at h_loc_21671; exact zero_ne_one h_loc_21671
    have he : mixed_anticommutator_eq_scaled_delta ^ 2 = x1 ^ 3 - (1 + analytic_at_of_local_condition) * x1 ^ 2 + analytic_at_of_local_condition * x1 := by
      have := (equation_iff x1 mixed_anticommutator_eq_scaled_delta).1 h.1
      simp only [MarkedLabel, exists_adjoin_generator_smul_sq] at this; linear_combination this
    unfold legendre_parameter
    rw [map_sub, map_mul, map_pow, map_ring_inverse_1 _ _ hw, map_mul, map_sub, map_one, recover_weighted_coordinate, weierstrass_shift_valuation, he]
    field_simp
    ring
  have h_loc_21736 := weighted_polynomial_mul_identity O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_ring_hom O x1 mixed_anticommutator_eq_scaled_delta hx hy) analytic_at_of_local_condition hl h_loc_21959 hw
  have h_loc_18133 : Point.some _ _ h_loc_21736 = P := by rw [h_loc_20177]; exact affine_point_congr_2 (recover_weighted_coordinate ..) (weierstrass_shift_valuation ..)
  refine ⟨hvx, h_loc_21671, hyv, h_loc_21959, hw, hl, ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
    intro norm_inv_two_mul_i_le_one nonnegative_scale_3
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    obtain ⟨hi, hPi⟩ := marked_label_nonsingular_transfer O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_ring_hom O x1 mixed_anticommutator_eq_scaled_delta hx hy) analytic_at_of_local_condition hl h_loc_21959 h_loc_21736 j
      (fun j' hj' h_ne_53 => IH j' (by omega) hj' (by omega))
    rw [h_loc_18133] at hPi
    have hS : definable_exists_of_reindexing ((j + 2) • P) = weighted_ring_hom O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (j + 2)).1 := by
      rw [← hPi]; rfl
    have h_le_7064 : N • ((j + 2) • P) = 0 := by rw [smul_comm, h_loc_86, smul_zero]
    have hS0 := eval2_smul_of_is_homogeneous (j + 2) (by omega) (by omega)
    have hST : (j + 2) • P ≠ P := fun he => eval2_smul_of_is_homogeneous (j + 1) (by omega) (by omega)
      (by rw [show j + 2 = (j + 1) + 1 from rfl, succ_nsmul] at he; exact add_eq_right.mp he)
    have h_ne_10 : (j + 2) • P ≠ -P := fun he => eval2_smul_of_is_homogeneous (j + 3) (by omega) (by omega)
      (by rw [show j + 3 = (j + 2) + 1 from rfl, succ_nsmul, he, neg_add_cancel])
    have wed_100 := hdiff L O analytic_at_of_local_condition N h_le_1119 h_arg_10956 h_ne_zero_17 h_arg_1983 _ _ h_le_7064 h_loc_86 hS0 hP0 hST h_ne_10
    rw [hS, h_loc_20177] at wed_100
    apply is_unit_of_local_value_one
    rw [map_sub, recover_weighted_coordinate]; exact wed_100

end Main

end

end residue_matrix_condition_6.L.WeierstrassValuations

namespace residue_matrix_condition_6.L

open WeierstrassCurve.Affine

theorem valuation_field_transfer_1 (hint : residue_matrix_condition_6.C.weierstrass_number_field_condition_14) (h_loc_99 : residue_matrix_condition_6.C.torsion_point_valuation_eq_one) (hdiff : residue_matrix_condition_6.C.torsion_difference_valuation_eq_one) : residue_matrix_condition_6.L.weierstrass_integrality_condition_2 := by
  intro L _ _ _ analytic_at_of_local_condition x1 mixed_anticommutator_eq_scaled_delta h N O hN h_loc_11950 hU
  obtain ⟨hx, hy⟩ := WeierstrassValuations.weierstrass_integrality_condition_8 hint analytic_at_of_local_condition x1 mixed_anticommutator_eq_scaled_delta h N O hN h_loc_11950 hU
  obtain ⟨hvx, h_loc_21671, -, h_loc_21959, hw, hl, hu⟩ := WeierstrassValuations.torsion_order_valuation_bound h_loc_99 hdiff analytic_at_of_local_condition x1 mixed_anticommutator_eq_scaled_delta h N O hN h_loc_11950 hU hx hy
  refine ⟨hx, hy, hvx, h_loc_21671, h_loc_21959, hu, hw, hl, ?_⟩
  intro E _ _ α i mul_vec_mem_kernel nonnegative_scale_3
  have h1 := WeierstrassValuations.weighted_polynomial_mul_identity O x1 mixed_anticommutator_eq_scaled_delta hx hy α _ rfl h_loc_21959 hw
  refine ⟨h1, ?_⟩
  rcases i with _ | _ | j
  · omega
  · exact ⟨h1, (one_nsmul _).symm⟩
  · exact WeierstrassValuations.marked_label_nonsingular_transfer O x1 mixed_anticommutator_eq_scaled_delta hx hy α _ rfl h_loc_21959 h1 j (fun j' hj' h_ne_53 => hu j' hj' (by omega))

end residue_matrix_condition_6.L

namespace residue_matrix_condition_6.L.WeierstrassValuations

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Deriv

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 mixed_anticommutator_eq_scaled_delta : L) (hx : x1 ∈ O) (hy : mixed_anticommutator_eq_scaled_delta ∈ O)

theorem weighted_submodule_valuation_condition (hw : IsUnit (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy * (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy - 1))) :
    ∃ d : Derivation ℤ (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy), integral_derivation_condition_2 (O := O) d ∧
      d (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) = 2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy ∧
      d (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) = transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) := by
  let W : MvPolynomial (Fin 2) O := MvPolynomial.X 0 * (MvPolynomial.X 0 - 1)
  let padic_field_derivation : Derivation O (MvPolynomial (Fin 2) O) (MvPolynomial (Fin 2) O) :=
    MvPolynomial.mkDerivation O ![2 * MvPolynomial.X 1 * W,
      W * (3 * MvPolynomial.X 0 ^ 2 - 2 * MvPolynomial.X 0) +
        (1 - 2 * MvPolynomial.X 0) * (MvPolynomial.X 0 * W - MvPolynomial.X 1 ^ 2)]
  obtain ⟨D', hD', -⟩ := residue_matrix_condition_6.G.modular_ring_condition_holds ℤ (MvPolynomial (Fin 2) O) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy)
    (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy).primeCompl (padic_field_derivation.restrictScalars ℤ)
  have hR : ∀ p, (padic_field_derivation.restrictScalars ℤ) p = padic_field_derivation p := fun _ => rfl
  have h_loc_24386 : algebraMap (MvPolynomial (Fin 2) O) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (MvPolynomial.X 0) = weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy := rfl
  have hX1 : algebraMap (MvPolynomial (Fin 2) O) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (MvPolynomial.X 1) = shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy := rfl
  have h := Ring.mul_inverse_cancel _ hw
  refine ⟨Ring.inverse (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy * (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy - 1)) • D', ?_, ?_, ?_⟩
  · intro c
    have : IsScalarTower O (MvPolynomial (Fin 2) O) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) :=
      inferInstanceAs (IsScalarTower O _ (Localization.AtPrime (matrix_tuple_value O x1 mixed_anticommutator_eq_scaled_delta hx hy)))
    rw [Derivation.smul_apply, IsScalarTower.algebraMap_apply O (MvPolynomial (Fin 2) O) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy), hD',
      hR, Derivation.map_algebraMap, map_zero, smul_zero]
  · rw [Derivation.smul_apply, ← h_loc_24386, hD', hR]
    simp only [padic_field_derivation, W, MvPolynomial.mkDerivation_X, Matrix.cons_val_zero, map_mul, map_sub, map_ofNat,
      map_one, h_loc_24386, hX1, smul_eq_mul]
    linear_combination (2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) * h
  · rw [Derivation.smul_apply, ← hX1, hD', hR]
    simp only [padic_field_derivation, W, MvPolynomial.mkDerivation_X, Matrix.cons_val_one, Matrix.cons_val_zero,
      map_mul, map_sub, map_ofNat, map_one, map_pow, map_add, h_loc_24386, hX1, smul_eq_mul]
    rw [legendre_parameter_identity]
    unfold legendre_parameter
    linear_combination (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy ^ 2 - weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) * h

theorem shifted_coordinate_identity (d : Derivation ℤ (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (hw : IsUnit (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy * (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy - 1)))
    (hdx : d (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) = 2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)
    (hdy : d (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) = transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)) :
    d (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) = 0 := by
  have h := Ring.mul_inverse_cancel _ hw
  have h_loc_24226 : d (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy * (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy - 1)) =
      (2 * weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy - 1) * (2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) := by
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, hdx]; simp only [smul_eq_mul]; ring
  have hdu := derivation_inverse d _ _ h
  rw [h_loc_24226] at hdu
  rw [legendre_parameter_identity] at hdy
  unfold legendre_parameter at hdy ⊢
  rw [map_sub, Derivation.leibniz, hdu, pow_two, Derivation.leibniz, hdx, hdy]
  simp only [smul_eq_mul]
  linear_combination (-2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) * h

theorem derivation_shifted_relation (d : Derivation ℤ (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) (weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy)) (h_loc_21959 : IsUnit (2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy))
    (hw : IsUnit (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy * (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy - 1)))
    (hdx : d (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) = 2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)
    (hdy : d (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) = 3 * weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy ^ 2 - 2 * (1 + legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) * weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy +
      legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)
    (hdl : d (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) = 0) :
    ∀ n : ℕ, (∀ j, 2 ≤ j → j ≤ n + 1 → IsUnit ((weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy j).1 - weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)) →
      d (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).1 = 2 * ((n + 2 : ℕ) : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) * (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).2 ∧
      d (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).2 = ((n + 2 : ℕ) : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) *
        (3 * (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).1 ^ 2 - 2 * (1 + legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) * (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).1 +
          legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) ∧
      (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).2 ^ 2 = (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).1 ^ 3 -
        (1 + legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) * (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).1 ^ 2 +
          legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy * (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).1 := by
  intro n
  induction n with
  | zero =>
    intro _
    have hx2 : (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy 2).1 =
        (transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) * Ring.inverse (2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)) ^ 2 +
          (1 + legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) - weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy - weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy := by
      show (legendre_curve (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)).toAffine.addX (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)
        (transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) * Ring.inverse (2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)) = _
      simp only [addX, legendre_curve]; ring
    have hy2 : (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy 2).2 =
        -((transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) * Ring.inverse (2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)) *
          ((weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy 2).1 - weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) + shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) := by
      rw [show (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy 2).2 = (legendre_curve (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)).toAffine.addY (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)
          (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)
          (transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) * Ring.inverse (2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)) from rfl,
        show (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy 2).1 = (legendre_curve (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)).toAffine.addX (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)
          (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)
          (transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) * Ring.inverse (2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)) from rfl]
      simp only [addY, negAddY, negY, addX, legendre_curve]; ring
    have key := legendre_derivation_identity d (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)
      (Ring.inverse (2 * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy)) _ _ _ (shifted_entry_sq O x1 mixed_anticommutator_eq_scaled_delta hx hy hw)
      (Ring.mul_inverse_cancel _ h_loc_21959) hdx hdy hdl (by rw [legendre_parameter_identity]) hx2 hy2
    show d (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy 2).1 = 2 * ((2 : ℕ) : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) * (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy 2).2 ∧ _
    push_cast
    exact key
  | succ n ih =>
    intro hu
    obtain ⟨h1, h2, h3⟩ := ih (fun j hj hjn => hu j hj (by omega))
    have ht := Ring.mul_inverse_cancel _ (hu (n + 2) (by omega) (by omega))
    have hx3 : (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 3)).1 =
        (((weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).2 - shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) *
          Ring.inverse ((weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).1 - weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)) ^ 2 +
          (1 + legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) - (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).1 - weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy := by
      show (legendre_curve (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)).toAffine.addX (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).1 (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)
        (((weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).2 - shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) *
          Ring.inverse ((weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).1 - weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)) = _
      simp only [addX, legendre_curve]; ring
    have h_loc_18248 : (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 3)).2 =
        -((((weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).2 - shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) *
          Ring.inverse ((weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).1 - weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)) *
          ((weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 3)).1 - (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).1) + (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).2) := by
      rw [show (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 3)).2 = (legendre_curve (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)).toAffine.addY
          (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).1 (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).2
          (((weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).2 - shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) *
            Ring.inverse ((weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).1 - weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)) from rfl,
        show (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 3)).1 = (legendre_curve (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy)).toAffine.addX
          (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).1 (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)
          (((weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).2 - shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) *
            Ring.inverse ((weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (n + 2)).1 - weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)) from rfl]
      simp only [addY, negAddY, negY, addX, legendre_curve]; ring
    have key := derivation_curve_reciprocal d (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) (legendre_parameter O x1 mixed_anticommutator_eq_scaled_delta hx hy) _ _ _
      ((n + 2 : ℕ) : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) _ _ _ (shifted_entry_sq O x1 mixed_anticommutator_eq_scaled_delta hx hy hw) h3 ht hdx hdy hdl h1 h2 rfl hx3 h_loc_18248
    have hk : ((n + 1 + 2 : ℕ) : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) = ((n + 2 : ℕ) : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) + 1 := by push_cast; ring
    rw [hk]
    exact key

end Deriv

end

end residue_matrix_condition_6.L.WeierstrassValuations

namespace residue_matrix_condition_6.L

open WeierstrassCurve.Affine

theorem valuation_field_comparison_1 (h_loc_99 : residue_matrix_condition_6.C.torsion_point_valuation_eq_one) (hdiff : residue_matrix_condition_6.C.torsion_difference_valuation_eq_one) : residue_matrix_condition_6.L.weierstrass_reduction_property := by
  intro L _ _ _ analytic_at_of_local_condition x1 mixed_anticommutator_eq_scaled_delta h N O hN h_loc_11950 hU hx hy
  obtain ⟨hvx, h_loc_21671, hyv, h_loc_21959, hw, hl, hu⟩ :=
    WeierstrassValuations.torsion_order_valuation_bound h_loc_99 hdiff analytic_at_of_local_condition x1 mixed_anticommutator_eq_scaled_delta h N O hN h_loc_11950 hU hx hy
  obtain ⟨d, h_mem_1949, hdx, hdy⟩ := WeierstrassValuations.weighted_submodule_valuation_condition O x1 mixed_anticommutator_eq_scaled_delta hx hy hw
  have hdl := WeierstrassValuations.shifted_coordinate_identity O x1 mixed_anticommutator_eq_scaled_delta hx hy d hw hdx hdy
  have h_mem_548 := hdy
  rw [WeierstrassValuations.legendre_parameter_identity] at h_mem_548
  have h_mem_1423 := WeierstrassValuations.derivation_shifted_relation O x1 mixed_anticommutator_eq_scaled_delta hx hy d h_loc_21959 hw hdx h_mem_548 hdl
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  have h_loc_21736 := WeierstrassValuations.weighted_polynomial_mul_identity O x1 mixed_anticommutator_eq_scaled_delta hx hy (WeierstrassValuations.weighted_ring_hom O x1 mixed_anticommutator_eq_scaled_delta hx hy) analytic_at_of_local_condition hl h_loc_21959 hw
  have h_loc_18133 : Point.some _ _ h_loc_21736 = Point.some x1 mixed_anticommutator_eq_scaled_delta h :=
    WeierstrassValuations.affine_point_congr_2 (WeierstrassValuations.recover_weighted_coordinate ..) (WeierstrassValuations.weierstrass_shift_valuation ..)
  obtain ⟨hi, hPi⟩ := WeierstrassValuations.marked_label_nonsingular_transfer O x1 mixed_anticommutator_eq_scaled_delta hx hy (WeierstrassValuations.weighted_ring_hom O x1 mixed_anticommutator_eq_scaled_delta hx hy) analytic_at_of_local_condition hl h_loc_21959 h_loc_21736 m
    (fun j hj hjm => hu j hj (by omega))
  have h_loc_86 : (m + 3) • Point.some x1 mixed_anticommutator_eq_scaled_delta h = 0 := h_loc_11950 ▸ addOrderOf_nsmul_eq_zero _
  have hneg : (m + 2) • Point.some x1 mixed_anticommutator_eq_scaled_delta h = -Point.some x1 mixed_anticommutator_eq_scaled_delta h := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul]; exact h_loc_86
  rw [h_loc_18133, hneg, Point.neg_some] at hPi
  obtain ⟨hX, hY⟩ := Point.some.inj hPi
  simp only [negY, MarkedLabel, zero_mul, sub_zero] at hY
  have hh : weighted_polynomial_element_1 O x1 mixed_anticommutator_eq_scaled_delta hx hy (m + 3) = (weighted_polynomial_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy (m + 2)).1 - weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy := rfl
  have h_diff_78 : WeierstrassValuations.weighted_ring_hom O x1 mixed_anticommutator_eq_scaled_delta hx hy (d (weighted_polynomial_element_1 O x1 mixed_anticommutator_eq_scaled_delta hx hy (m + 3))) = -2 * ((m + 3 : ℕ) : L) * mixed_anticommutator_eq_scaled_delta := by
    rw [hh, map_sub, (h_mem_1423 m (fun j hj hjm => hu j hj (by omega))).1, hdx]
    simp only [map_sub, map_mul, map_ofNat, map_natCast, WeierstrassValuations.weierstrass_shift_valuation, hY]
    push_cast; ring
  refine ⟨d, h_mem_1949, hdx, hdy, hdl, ?_, ?_, ?_, ?_⟩
  · intro i mul_vec_mem_kernel nonnegative_scale_3
    rcases i with _ | _ | j
    · omega
    · show d (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy) = 2 * ((1 : ℕ) : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) * shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy ∧
        d (shi_101 O x1 mixed_anticommutator_eq_scaled_delta hx hy) = ((1 : ℕ) : weighted_polynomial_submodule_of_lattice_pairs O x1 mixed_anticommutator_eq_scaled_delta hx hy) * transform_weighted_polynomial O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_element O x1 mixed_anticommutator_eq_scaled_delta hx hy)
      rw [hdx, hdy]; push_cast; ring_nf; exact ⟨trivial, trivial⟩
    · obtain ⟨e1, e2, -⟩ := h_mem_1423 j (fun j' hj' h_ne_53 => hu j' hj' (by omega))
      rw [WeierstrassValuations.legendre_parameter_identity]
      exact ⟨e1, e2⟩
  · apply Subtype.ext
    have : WeierstrassValuations.weighted_ring_hom O x1 mixed_anticommutator_eq_scaled_delta hx hy (weighted_polynomial_element_1 O x1 mixed_anticommutator_eq_scaled_delta hx hy (m + 3)) = 0 := by
      rw [hh, map_sub, hX, WeierstrassValuations.recover_weighted_coordinate, sub_self]
    exact this
  · exact h_diff_78
  · rw [ValuationSubring.valuation_eq_one_iff]
    show O.valuation (WeierstrassValuations.weighted_ring_hom O x1 mixed_anticommutator_eq_scaled_delta hx hy (d (weighted_polynomial_element_1 O x1 mixed_anticommutator_eq_scaled_delta hx hy (m + 3)))) = 1
    obtain ⟨polynomial_span_condition_holds, -⟩ := WeierstrassValuations.valuation_two_and_nat_eq_one_of_mul O (m + 3) hU.1
    rw [h_diff_78, show -2 * ((m + 3 : ℕ) : L) * mixed_anticommutator_eq_scaled_delta = -(2 * ((m + 3 : ℕ) : L) * mixed_anticommutator_eq_scaled_delta) by ring, Valuation.map_neg,
      map_mul, hU.1, hyv, one_mul]

end residue_matrix_condition_6.L
