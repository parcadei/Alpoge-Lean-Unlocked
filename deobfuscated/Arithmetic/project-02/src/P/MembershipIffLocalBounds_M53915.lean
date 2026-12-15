import P.CoefficientBoundOfAlgebraicIndependenc_M87277
import P.LieWordBoundOfInjectiveSumElim_M54676
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Height

open Module uniform_ideal_estimate
open scoped NNReal Classical

namespace NonnegativeFinsupp

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

theorem membership_iff_local_bounds (hC : Bou_101) (X : Frame Ω F) (n : ℤ) (D : CartierDivisor Ω F) (q : F) :
    q ∈ X.R n D ↔ ∀ P : Place_1 Ω F, P.finrank_le_sum_local_contributions (-(n * X.K P) - D P) q := by
  unfold Frame.R
  rw [hC.algebraic_extension_condition_1 Ω F]
  refine forall_congr' fun P => ?_
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [neg_add, sub_eq_add_neg]

omit [IsCurveFunctionField Ω F] in
theorem local_contribution_congr {P : Place_1 Ω F} {a a' : ℤ} {q : F} (h : a = a') : P.finrank_le_sum_local_contributions a q ↔ P.finrank_le_sum_local_contributions a' q := by
  rw [h]

theorem special_dimension_vanishes (hC : Bou_101) (h_loc_21030 : local_expansion_and_residue_laws) (X : Frame Ω F) (x : Place_1 Ω F) (n : ℤ)
    (E : CartierDivisor Ω F) (q : F) :
    q ∈ X.R n (-(E + Finsupp.single x 1)) ↔ q ∈ X.R n (-E) ∧ eval_two_relation_of_algebraic_coefficients X n x.exists_bounded_homogeneous_reduction x (E x) q = 0 := by
  have hz := x.rec_101 hC.algebraic_extension_condition_3
  obtain ⟨-, -, -, -, h5, -, -, -, h_loc_102, -⟩ := h_loc_21030 Ω F X x x.exists_bounded_homogeneous_reduction hz
  have hx : x.finrank_le_sum_local_contributions (-(n * X.K x) - (-(E + Finsupp.single x 1) : CartierDivisor Ω F) x) q ↔
      x.finrank_le_sum_local_contributions (E x) (q / X.D x.exists_bounded_homogeneous_reduction ^ n) ∧ eval_two_relation_of_algebraic_coefficients X n x.exists_bounded_homogeneous_reduction x (E x) q = 0 := by
    rw [local_contribution_congr (a' := (E x + 1) - n * X.K x) (by simp; ring), h_loc_102, h5, h5]
    unfold eval_two_relation_of_algebraic_coefficients
    constructor
    · intro h
      exact ⟨fun l hl => h l (by omega), h (E x) (by omega)⟩
    · rintro ⟨h, h'⟩ l hl
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hl) with hl | rfl
      · exact h l hl
      · exact h'
  rw [membership_iff_local_bounds hC, membership_iff_local_bounds hC]
  constructor
  · intro h
    refine ⟨fun P => ?_, (hx.mp (h x)).2⟩
    by_cases hP : P = x
    · subst hP
      rw [local_contribution_congr (a' := E P - n * X.K P) (by simp; ring), h_loc_102]
      exact (hx.mp (h P)).1
    · have := h P
      rwa [local_contribution_congr (a' := -(n * X.K P) - (-E) P) (by simp [Ne.symm hP])] at this
  · rintro ⟨h, h'⟩ P
    by_cases hP : P = x
    · subst hP
      refine hx.mpr ⟨?_, h'⟩
      have := h P
      rwa [local_contribution_congr (a' := E P - n * X.K P) (by simp; ring), h_loc_102] at this
    · have := h P
      rwa [local_contribution_congr (a' := -(n * X.K P) - (-E) P) (by simp [Ne.symm hP])]

theorem rank_neg_effective_le (hC : Bou_101) (X : Frame Ω F) (n : ℤ) {E : CartierDivisor Ω F} (hE : 0 ≤ E) :
    X.R n (-E) ≤ X.R n 0 := by
  intro q hq
  rw [membership_iff_local_bounds hC] at hq ⊢
  intro P
  have h1 := Finsupp.le_def.mp hE P
  exact P.place_order_antitone (by simp at h1 ⊢; omega) (hq P)

theorem special_dimension_comparison (hC : Bou_101) (h_loc_21030 : local_expansion_and_residue_laws) (X : Frame Ω F) (x : Place_1 Ω F) (n i : ℤ) :
    ∃ l : F →ₗ[Ω] Ω, ∀ q, l q = eval_two_relation_of_algebraic_coefficients X n x.exists_bounded_homogeneous_reduction x i q := by
  obtain ⟨h1, h2, -⟩ := h_loc_21030 Ω F X x x.exists_bounded_homogeneous_reduction (x.rec_101 hC.algebraic_extension_condition_3)
  refine ⟨{ toFun := fun q => eval_two_relation_of_algebraic_coefficients X n x.exists_bounded_homogeneous_reduction x i q, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro a a'
    simp only [eval_two_relation_of_algebraic_coefficients, add_div]
    exact h1 _ _ _
  · intro c a
    simp only [eval_two_relation_of_algebraic_coefficients, smul_div_assoc, RingHom.id_apply]
    exact h2 _ _ _

theorem special_dimension_ne_zero (hC : Bou_101) (h_loc_21030 : local_expansion_and_residue_laws) (X : Frame Ω F) (x : Place_1 Ω F) (n : ℤ)
    (E : CartierDivisor Ω F) (exists_weighted_homogeneous_monic_relation : 2 * (prime_matrix_condition_of_siegel_geometry Ω F : ℤ) ≤ (n • X.K + -E).finrank_adjoin_le_card_of_galois_labels) :
    ∃ u ∈ X.R n (-E), eval_two_relation_of_algebraic_coefficients X n x.exists_bounded_homogeneous_reduction x (E x) u ≠ 0 := by
  by_contra eva_108
  push Not at eva_108
  have hnb := hC.finsupp_condition Ω F (n • X.K + -E) x exists_weighted_homogeneous_monic_relation
  have heq : X.R n (-(E + Finsupp.single x 1)) = X.R n (-E) := by
    apply le_antisymm
    · intro q hq
      exact ((special_dimension_vanishes hC h_loc_21030 X x n E q).mp hq).1
    · intro q hq
      exact (special_dimension_vanishes hC h_loc_21030 X x n E q).mpr ⟨hq, eva_108 q hq⟩
  have hd : n • X.K + -E - Finsupp.single x 1 = n • X.K + -(E + Finsupp.single x 1) := by
    rw [neg_add, ← add_assoc, sub_eq_add_neg]
  unfold Frame.R at heq
  rw [hd, heq] at hnb
  omega

theorem local_section_product_identity (hC : Bou_101) (h_loc_21030 : local_expansion_and_residue_laws) (X : Frame Ω F) (x : Place_1 Ω F) {m : ℤ}
    {E : CartierDivisor Ω F} {u s : F} (hu : u ∈ X.R m (-E)) (hs : s ∈ X.R 3 0) :
    u * s ∈ X.R (m + 3) (-E) ∧
      eval_two_relation_of_algebraic_coefficients X (m + 3) x.exists_bounded_homogeneous_reduction x (E x) (u * s) = eval_two_relation_of_algebraic_coefficients X m x.exists_bounded_homogeneous_reduction x (E x) u * eval_two_relation_of_algebraic_coefficients X 3 x.exists_bounded_homogeneous_reduction x 0 s := by
  have hz := x.rec_101 hC.algebraic_extension_condition_3
  obtain ⟨-, -, -, -, -, -, -, h_loc_9582, h_loc_102, -⟩ := h_loc_21030 Ω F X x x.exists_bounded_homogeneous_reduction hz
  have hD := X.deriv_ne_zero_of_order_one_1 hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 x hz
  rw [membership_iff_local_bounds hC] at hu hs
  refine ⟨?_, ?_⟩
  · rw [membership_iff_local_bounds hC]
    intro P
    have := P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (hu P) (hs P)
    exact (local_contribution_congr (by simp; ring)).mp this
  · have hu' : x.finrank_le_sum_local_contributions (E x) (u / X.D x.exists_bounded_homogeneous_reduction ^ m) :=
      (h_loc_102 m (E x) u).mp ((local_contribution_congr (by simp; ring)).mp (hu x))
    have hs' : x.finrank_le_sum_local_contributions 0 (s / X.D x.exists_bounded_homogeneous_reduction ^ (3 : ℤ)) :=
      (h_loc_102 3 0 s).mp ((local_contribution_congr (by simp)).mp (hs x))
    have := h_loc_9582 (E x) 0 _ _ hu' hs'
    rw [add_zero, div_mul_div_comm, ← zpow_add₀ hD] at this
    exact this

theorem cartier_divisor_interpolation_bound (hC : Bou_101) (h_loc_21030 : local_expansion_and_residue_laws) (X : Frame Ω F) (x : Place_1 Ω F) (ν : ℤ → F → ℝ≥0)
    (hν : ∀ n ≥ (2 : ℤ), ∀ q ∈ X.R n 0, ∀ q' ∈ X.R 3 0, ν (n + 3) (q * q') ≤ ν n q * ν 3 q')
    {m : ℤ} (hm : 2 ≤ m) {E : CartierDivisor Ω F} (hE : 0 ≤ E) {u s : F} (hu : u ∈ X.R m (-E))
    (hs : s ∈ X.R 3 0) (j : ℕ) :
    u * s ^ j ∈ X.R (m + 3 * j) (-E) ∧
      eval_two_relation_of_algebraic_coefficients X (m + 3 * j) x.exists_bounded_homogeneous_reduction x (E x) (u * s ^ j) = eval_two_relation_of_algebraic_coefficients X m x.exists_bounded_homogeneous_reduction x (E x) u * eval_two_relation_of_algebraic_coefficients X 3 x.exists_bounded_homogeneous_reduction x 0 s ^ j ∧
      ν (m + 3 * j) (u * s ^ j) ≤ ν m u * ν 3 s ^ j := by
  induction j with
  | zero => simpa using hu
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := local_section_product_identity hC h_loc_21030 X x h1 hs
    have e1 : m + 3 * ((j + 1 : ℕ) : ℤ) = m + 3 * j + 3 := by push_cast; ring
    rw [e1, pow_succ, ← mul_assoc]
    refine ⟨shifted_commutator_sandwich_eq_zero, by rw [mul_106, h2, pow_succ, mul_assoc], ?_⟩
    calc ν (m + 3 * j + 3) (u * s ^ j * s) ≤ ν (m + 3 * j) (u * s ^ j) * ν 3 s :=
          hν _ (by omega) _ (rank_neg_effective_le hC X _ hE h1) _ hs
      _ ≤ ν m u * ν 3 s ^ j * ν 3 s := mul_le_mul_of_nonneg_right h3 zero_le
      _ = ν m u * ν 3 s ^ (j + 1) := by rw [pow_succ, mul_assoc]

end NonnegativeFinsupp

end w_arith.IntermediateFieldIndependence_2.Height
