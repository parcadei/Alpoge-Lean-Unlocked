import Mathlib
import P.EventuallyAndOfFieldExtensions_M17692
import P.SignedLevelActionGrowthBounds_M80857
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry
open Matrix
variable {g : ℕ}

private theorem valuation_mul_inverse_eq_one (c : GermExpressionBound g) : c.1 * (c⁻¹).1 = 1 := by
  exact congrArg Subtype.val (mul_inv_cancel c)

private theorem germ_inv_mul (c : GermExpressionBound g) : (c⁻¹).1 * c.1 = 1 := by
  exact congrArg Subtype.val (inv_mul_cancel c)

private theorem to_real_mul (x y : upper_half_plane_relation g ℚ) : toR (x * y) = toR x * toR y :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private theorem germ_value_mul (x y : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (x * y) = exists_derivation_over_algebraic_extension x * exists_derivation_over_algebraic_extension y :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private theorem map_derivation_extension_mul (x y : upper_half_plane_relation g ℤ) : toR (exists_derivation_over_algebraic_extension (x * y)) = toR (exists_derivation_over_algebraic_extension x) * toR (exists_derivation_over_algebraic_extension y) := by
  rw [germ_value_mul, to_real_mul]

private theorem exists_positive_nat_smul_integral_lift (z : upper_half_plane_relation g ℚ) : ∃ (D : ℕ) (w : upper_half_plane_relation g ℤ), 0 < D ∧ exists_derivation_over_algebraic_extension w = (D : ℚ) • z := by
  set D := ∏ i, ∏ j, (z i j).den
  have hD : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (z i j).den_pos
  have h : ∀ i j, ∃ m : ℤ, (m : ℚ) = D * z i j := by
    intro i j
    obtain ⟨k, hk⟩ : (z i j).den ∣ D :=
      (Finset.dvd_prod_of_mem (fun j => (z i j).den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j, (z i j).den) (Finset.mem_univ i))
    refine ⟨k * (z i j).num, ?_⟩
    rw [hk]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose w hw using h
  exact ⟨D, Matrix.of w, hD, by ext i j; simp [exists_derivation_over_algebraic_extension, hw]⟩

private theorem finite_of_trace_le {P : upper_half_plane_relation g ℝ} (hP : P.PosDef) (c : ℝ) :
    {w : upper_half_plane_relation g ℤ | (toR (exists_derivation_over_algebraic_extension w) * (P⁻¹ * (toR (exists_derivation_over_algebraic_extension w))ᵀ * P)).trace ≤ c}.Finite := by
  have hH := hP.isHermitian
  set U : upper_half_plane_relation g ℝ := ↑hH.eigenvectorUnitary with hU
  set s : power_series_order_ideal g → ℝ := fun i => Real.sqrt (hH.eigenvalues i) with hs
  have hd : ∀ i, 0 < hH.eigenvalues i := hP.eigenvalues_pos
  have hs0 : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (hd i)
  have hss : ∀ i, s i * s i = hH.eigenvalues i := fun i => Real.mul_self_sqrt (hd i).le
  have h_loc_12483 : Uᵀ * U = 1 := by
    have := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hUU' : U * Uᵀ = 1 := by
    have := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hPs : P = U * diagonal hH.eigenvalues * Uᵀ := by
    have := hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at this
    simpa using this
  set R : upper_half_plane_relation g ℝ := diagonal s * Uᵀ with hR
  set h_loc_22716 : upper_half_plane_relation g ℝ := U * diagonal (fun i => (s i)⁻¹) with h_integrable_31
  have h_loc_5558 : R * h_loc_22716 = 1 := by
    rw [hR, h_integrable_31, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, h_loc_12483, Matrix.one_mul, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hs0 i).ne'
  have h_loc_19075 : h_loc_22716 * R = 1 := by
    rw [hR, h_integrable_31, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    have : (fun i => (s i)⁻¹ * s i) = fun _ => (1 : ℝ) := by
      funext i; exact inv_mul_cancel₀ (hs0 i).ne'
    rw [this, diagonal_one, Matrix.one_mul, hUU']
  have h_loc_18179 : Rᵀ * R = P := by
    rw [hR, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (diagonal s), diagonal_mul_diagonal, hPs, Matrix.mul_assoc]
    congr 3; funext i; exact hss i
  have h_loc_11160 : P⁻¹ = h_loc_22716 * h_loc_22716ᵀ := by
    apply inv_eq_right_inv
    rw [← h_loc_18179, Matrix.mul_assoc, ← Matrix.mul_assoc R, h_loc_5558, Matrix.one_mul, ← transpose_mul,
      h_loc_19075, transpose_one]
  clear_value R h_loc_22716
  have hQ : ∀ W : upper_half_plane_relation g ℝ, (W * (P⁻¹ * Wᵀ * P)).trace =
      ((R * W * h_loc_22716) * (R * W * h_loc_22716)ᵀ).trace := by
    intro W
    rw [h_loc_11160, ← h_loc_18179, transpose_mul, transpose_mul]
    have e1 : W * (h_loc_22716 * h_loc_22716ᵀ * Wᵀ * (Rᵀ * R)) = (W * (h_loc_22716 * h_loc_22716ᵀ * Wᵀ * Rᵀ)) * R := by
      simp only [Matrix.mul_assoc]
    have e2 : R * W * h_loc_22716 * (h_loc_22716ᵀ * (Wᵀ * Rᵀ)) = R * (W * (h_loc_22716 * h_loc_22716ᵀ * Wᵀ * Rᵀ)) := by
      simp only [Matrix.mul_assoc]
    rw [e1, e2, trace_mul_comm]
  have hsq : ∀ X : upper_half_plane_relation g ℝ, ∀ a b, |X a b| ≤ 1 + (X * Xᵀ).trace := by
    intro X a b
    have trace_bound_of_entry_bounds : (X * Xᵀ).trace = ∑ i, ∑ j, X i j * X i j := by
      simp [trace, mul_apply]
    have hle : X a b * X a b ≤ ∑ i, ∑ j, X i j * X i j := by
      have h1 : X a b * X a b ≤ ∑ j, X a j * X a j :=
        Finset.single_le_sum (f := fun j => X a j * X a j) (fun j _ => mul_self_nonneg _)
          (Finset.mem_univ b)
      have h2 : ∑ j, X a j * X a j ≤ ∑ i, ∑ j, X i j * X i j :=
        Finset.single_le_sum (f := fun i => ∑ j, X i j * X i j)
          (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _) (Finset.mem_univ a)
      linarith
    rw [trace_bound_of_entry_bounds]
    nlinarith [sq_abs (X a b), sq_nonneg (|X a b| - 1)]
  set norm_sq_mul_pow_le_sum_of_squares : power_series_order_ideal g → power_series_order_ideal g → ℝ := fun i j => (1 + c) * ∑ a, ∑ b, |h_loc_22716 i a| * |R b j| with noe_100
  refine (Set.finite_Icc (fun i j => -⌈norm_sq_mul_pow_le_sum_of_squares i j⌉) (fun i j => ⌈norm_sq_mul_pow_le_sum_of_squares i j⌉) :
    (Set.Icc _ _ : Set (power_series_order_ideal g → power_series_order_ideal g → ℤ)).Finite).subset ?_
  intro w hw
  set W := toR (exists_derivation_over_algebraic_extension w) with hW
  set X := R * W * h_loc_22716 with hX
  have h_loc_22594 : W = h_loc_22716 * X * R := by
    rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_loc_19075, Matrix.one_mul, Matrix.mul_assoc,
      h_loc_19075, Matrix.mul_one]
  have h_loc_8274 : (X * Xᵀ).trace ≤ c := by rw [hX, ← hQ]; exact hw
  have h_loc_576 : ∀ i j, |(w i j : ℝ)| ≤ norm_sq_mul_pow_le_sum_of_squares i j := by
    intro i j
    have h_loc_206 : (w i j : ℝ) = W i j := by rw [hW]; exact (Rat.cast_intCast _).symm
    rw [h_loc_206, h_loc_22594]
    simp only [mul_apply]
    calc |∑ b, (∑ a, h_loc_22716 i a * X a b) * R b j|
        ≤ ∑ b, |(∑ a, h_loc_22716 i a * X a b) * R b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, (∑ a, |h_loc_22716 i a| * (1 + c)) * |R b j| := by
          gcongr with b _
          rw [abs_mul]
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [abs_mul]
          gcongr
          exact (hsq X a b).trans (by linarith)
      _ = norm_sq_mul_pow_le_sum_of_squares i j := by
          rw [noe_100]
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have h := (abs_le.1 (h_loc_576 i j)).1
    have : -(⌈norm_sq_mul_pow_le_sum_of_squares i j⌉ : ℝ) ≤ w i j := le_trans (neg_le_neg (Int.le_ceil _)) h
    exact_mod_cast this
  · have h := (abs_le.1 (h_loc_576 i j)).2
    exact Int.cast_le.1 (h.trans (Int.le_ceil _))

private theorem conjugation_matrix_sub_identity (β : GermExpressionBound g) (h : congruent_at_prime 4 β.1 1 ∨ congruent_at_prime 4 β.1 (-1)) (p q : power_series_order_ideal g × power_series_order_ideal g) :
    (4 : ℤ) ∣ ((Matrix.of fun p q : power_series_order_ideal g × power_series_order_ideal g => β.1 p.1 q.1 * (β⁻¹ : GermExpressionBound g).1 q.2 p.2) - 1) p q := by
  have orbit_height : ∀ A B : upper_half_plane_relation g ℤ, congruent_at_prime 4 A B →
      A.map (Int.castRingHom (ZMod 4)) = B.map (Int.castRingHom (ZMod 4)) := by
    intro A B hAB
    ext i j
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((A - B) i j) 4).2 (by exact_mod_cast hAB i j)
    simpa [sub_eq_zero] using this
  obtain ⟨s, hs, hss⟩ : ∃ s : ZMod 4, β.1.map (Int.castRingHom (ZMod 4)) = s • 1 ∧ s * s = 1 := by
    rcases h with h | h
    · exact ⟨1, by simpa using orbit_height _ _ h, by decide⟩
    · refine ⟨-1, ?_, by decide⟩
      rw [orbit_height _ _ h]
      ext i j
      by_cases hij : i = j <;> simp [hij]
  have hinv : (β⁻¹ : GermExpressionBound g).1.map (Int.castRingHom (ZMod 4)) = s • 1 := by
    have h1 := congrArg (Matrix.map · (Int.castRingHom (ZMod 4))) (germ_inv_mul β)
    simp only [Matrix.map_mul, hs, Matrix.mul_smul, Matrix.mul_one, Matrix.map_one,
      map_zero, map_one] at h1
    calc (β⁻¹ : GermExpressionBound g).1.map (Int.castRingHom (ZMod 4))
        = (s * s) • (β⁻¹ : GermExpressionBound g).1.map (Int.castRingHom (ZMod 4)) := by rw [hss, one_smul]
      _ = s • 1 := by rw [mul_smul, h1]
  have he : ∀ (A : upper_half_plane_relation g ℤ), A.map (Int.castRingHom (ZMod 4)) = s • 1 → ∀ i j,
      (A i j : ZMod 4) = s * (1 : upper_half_plane_relation g (ZMod 4)) i j := by
    intro A hA i j
    simpa using congrFun (congrFun hA i) j
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1
  obtain ⟨p1, p2⟩ := p
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := q
  simp only [Matrix.sub_apply, Matrix.of_apply, Int.cast_sub, Int.cast_mul, he _ hs, he _ hinv,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : p1 = bracket_quadratic_form_le <;> by_cases h2 : p2 = definable_formula_exists_arrays
  · simp [h1, h2, hss]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h2]

private theorem conjugate_mod_mul_vec (β : GermExpressionBound g) (m : upper_half_plane_relation g ℤ) :
    (Matrix.of fun p q : power_series_order_ideal g × power_series_order_ideal g => β.1 p.1 q.1 * (β⁻¹ : GermExpressionBound g).1 q.2 p.2) *ᵥ
      (fun p => m p.1 p.2) = fun p => (β.1 * m * (β⁻¹).1) p.1 p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private theorem conjugation_power_mul_vec (β : GermExpressionBound g) (w : upper_half_plane_relation g ℤ) (n : ℕ) :
    (Matrix.of fun p q : power_series_order_ideal g × power_series_order_ideal g => β.1 p.1 q.1 * (β⁻¹ : GermExpressionBound g).1 q.2 p.2) ^ n *ᵥ
      (fun p => w p.1 p.2) = fun p => ((β ^ n).1 * w * ((β ^ n)⁻¹).1) p.1 p.2 := by
  induction n with
  | zero => funext p; simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, conjugate_mod_mul_vec, pow_succ', _root_.mul_inv_rev]
    simp only [Submonoid.coe_mul, Matrix.mul_assoc]

private theorem quadratic_form_invariant_under_action (hL2 : nondegenerate_matrix_conditions) (β : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    finite_type_of_open_fiber_point (arithmeticAction_1 β.1 τ) = (toR (exists_derivation_over_algebraic_extension (β⁻¹).1))ᵀ * finite_type_of_open_fiber_point τ * toR (exists_derivation_over_algebraic_extension (β⁻¹).1) := by
  have hα := ((hL2 g).2.1 β).1
  have hcx := (((hL2 g).2.2.2 _ hα).2 τ hτ).2.1
  have h_loc_430 : toR (exists_derivation_over_algebraic_extension β.1) * toR (exists_derivation_over_algebraic_extension (β⁻¹).1) = 1 := by
    rw [← map_derivation_extension_mul, valuation_mul_inverse_eq_one]; simp [toR, exists_derivation_over_algebraic_extension]
  have hinv : (toR (exists_derivation_over_algebraic_extension β.1))⁻¹ = toR (exists_derivation_over_algebraic_extension (β⁻¹).1) := Matrix.inv_eq_right_inv h_loc_430
  have commuting_matrix_polynomial_relation : (toR (exists_derivation_over_algebraic_extension β.1))ᵀ * J (Fin g) ℝ * toR (exists_derivation_over_algebraic_extension β.1) = J (Fin g) ℝ := by
    have h' := congrArg (fun m => toR (exists_derivation_over_algebraic_extension m)) (SymplecticGroup.mem_iff'.1 β.2)
    have blo_104 : toR (exists_derivation_over_algebraic_extension (J (Fin g) ℤ)) = J (Fin g) ℝ := by
      exact (congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) (Matrix.map_J (Fin g) (Int.castRingHom ℚ))).trans
        (Matrix.map_J (Fin g) (Rat.castHom ℝ))
    have hT : toR (exists_derivation_over_algebraic_extension β.1ᵀ) = (toR (exists_derivation_over_algebraic_extension β.1))ᵀ := by simp [toR, exists_derivation_over_algebraic_extension, Matrix.transpose_map]
    simpa only [map_derivation_extension_mul, blo_104, hT] using h'
  have blo_104 : J (Fin g) ℝ * toR (exists_derivation_over_algebraic_extension β.1) = (toR (exists_derivation_over_algebraic_extension (β⁻¹).1))ᵀ * J (Fin g) ℝ := by
    calc J (Fin g) ℝ * toR (exists_derivation_over_algebraic_extension β.1)
        = (toR (exists_derivation_over_algebraic_extension β.1) * toR (exists_derivation_over_algebraic_extension (β⁻¹).1))ᵀ * J (Fin g) ℝ * toR (exists_derivation_over_algebraic_extension β.1) := by
          rw [h_loc_430, Matrix.transpose_one, Matrix.one_mul]
      _ = (toR (exists_derivation_over_algebraic_extension (β⁻¹).1))ᵀ * ((toR (exists_derivation_over_algebraic_extension β.1))ᵀ * J (Fin g) ℝ * toR (exists_derivation_over_algebraic_extension β.1)) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (toR (exists_derivation_over_algebraic_extension (β⁻¹).1))ᵀ * J (Fin g) ℝ := by rw [commuting_matrix_polynomial_relation]
  rw [finite_type_of_open_fiber_point, finite_type_of_open_fiber_point, (hL2 g).1, hcx, hinv]
  calc -(J (Fin g) ℝ * (toR (exists_derivation_over_algebraic_extension β.1) * complex_of_rooted_direction_system τ * toR (exists_derivation_over_algebraic_extension (β⁻¹).1)))
      = -(J (Fin g) ℝ * toR (exists_derivation_over_algebraic_extension β.1) * complex_of_rooted_direction_system τ * toR (exists_derivation_over_algebraic_extension (β⁻¹).1)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [blo_104]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

private theorem lie_intertwining_relation {𝔩 : Lie g} {β : GermExpressionBound g} (h : RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension β.1) 𝔩 𝔩) {W : upper_half_plane_relation g ℝ}
    (hW : ∀ A ∈ 𝔩, W * toR A = toR A * W) (A : upper_half_plane_relation g ℚ) (hA : A ∈ 𝔩) :
    toR (exists_derivation_over_algebraic_extension β.1) * W * toR (exists_derivation_over_algebraic_extension (β⁻¹).1) * toR A = toR A * (toR (exists_derivation_over_algebraic_extension β.1) * W * toR (exists_derivation_over_algebraic_extension (β⁻¹).1)) := by
  have h_loc_3705 : exists_derivation_over_algebraic_extension β.1 * exists_derivation_over_algebraic_extension (β⁻¹).1 = 1 := by rw [← germ_value_mul, valuation_mul_inverse_eq_one]; simp [exists_derivation_over_algebraic_extension]
  have hA' : exists_derivation_over_algebraic_extension (β⁻¹).1 * A * exists_derivation_over_algebraic_extension β.1 ∈ 𝔩 := by
    apply (h _).2
    rw [Matrix.inv_eq_right_inv h_loc_3705]
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, h_loc_3705, Matrix.one_mul, Matrix.mul_assoc, h_loc_3705, Matrix.mul_one]
  have hc := hW _ hA'
  simp only [to_real_mul] at hc
  have hR1 : toR (exists_derivation_over_algebraic_extension β.1) * toR (exists_derivation_over_algebraic_extension (β⁻¹).1) = 1 := by rw [← to_real_mul, h_loc_3705]; simp [toR]
  calc toR (exists_derivation_over_algebraic_extension β.1) * W * toR (exists_derivation_over_algebraic_extension (β⁻¹).1) * toR A
      = toR (exists_derivation_over_algebraic_extension β.1) * (W * (toR (exists_derivation_over_algebraic_extension (β⁻¹).1) * toR A * toR (exists_derivation_over_algebraic_extension β.1))) * toR (exists_derivation_over_algebraic_extension (β⁻¹).1) := by
        simp only [Matrix.mul_assoc, hR1, Matrix.mul_one]
    _ = toR (exists_derivation_over_algebraic_extension β.1) * (toR (exists_derivation_over_algebraic_extension (β⁻¹).1) * toR A * toR (exists_derivation_over_algebraic_extension β.1) * W) * toR (exists_derivation_over_algebraic_extension (β⁻¹).1) := by
        rw [hc]
    _ = toR A * (toR (exists_derivation_over_algebraic_extension β.1) * W * toR (exists_derivation_over_algebraic_extension (β⁻¹).1)) := by
        simp only [← Matrix.mul_assoc, hR1, Matrix.one_mul]

private theorem invariant_matrix_of_lie_action (coefficient_norm_4 : coefficientNorm_1) (hL2 : nondegenerate_matrix_conditions) (valuation_extension_6 : multivariate_relation_bound_1) {𝔩 : Lie g} {τ : WittCoordinateLift g} {β : GermExpressionBound g}
    (hN : lie_subspace_compatible 𝔩 τ) (h_mem_1684 : arithmeticAction_1 β.1 τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ) {W : upper_half_plane_relation g ℝ}
    (hW : ∀ A ∈ 𝔩, toR (exists_derivation_over_algebraic_extension β.1) * W * toR (exists_derivation_over_algebraic_extension (β⁻¹).1) * toR A =
      toR A * (toR (exists_derivation_over_algebraic_extension β.1) * W * toR (exists_derivation_over_algebraic_extension (β⁻¹).1))) :
    (toR (exists_derivation_over_algebraic_extension β.1) * W * toR (exists_derivation_over_algebraic_extension (β⁻¹).1) * ((finite_type_of_open_fiber_point τ)⁻¹ *
      (toR (exists_derivation_over_algebraic_extension β.1) * W * toR (exists_derivation_over_algebraic_extension (β⁻¹).1))ᵀ * finite_type_of_open_fiber_point τ)).trace = (W * ((finite_type_of_open_fiber_point τ)⁻¹ * Wᵀ * finite_type_of_open_fiber_point τ)).trace := by
  have h_loc_9582 := (valuation_extension_6 g 𝔩 τ _ hN hW).2 _ h_mem_1684
  rw [quadratic_form_invariant_under_action hL2 β hN.1] at h_loc_9582
  set B := toR (exists_derivation_over_algebraic_extension β.1) with hB
  set IsRationalIsomorphismWithDenominators := toR (exists_derivation_over_algebraic_extension (β⁻¹).1) with hBi
  set P := finite_type_of_open_fiber_point τ with hP
  have hR1 : B * IsRationalIsomorphismWithDenominators = 1 := by rw [hB, hBi, ← map_derivation_extension_mul, valuation_mul_inverse_eq_one]; simp [toR, exists_derivation_over_algebraic_extension]
  have h_le_389 : IsRationalIsomorphismWithDenominators * B = 1 := by rw [hB, hBi, ← map_derivation_extension_mul, germ_inv_mul]; simp [toR, exists_derivation_over_algebraic_extension]
  have polynomial_relation_iff : Bᵀ * IsRationalIsomorphismWithDenominatorsᵀ = 1 := by rw [← Matrix.transpose_mul, h_le_389, Matrix.transpose_one]
  have dif_105 : IsUnit P.det := by rw [((coefficient_norm_4 g).1 τ hN.1).2.2.2.1]; exact isUnit_one
  have h_loc_18133 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P dif_105
  have hinv : (IsRationalIsomorphismWithDenominatorsᵀ * P * IsRationalIsomorphismWithDenominators)⁻¹ = B * P⁻¹ * Bᵀ := by
    apply Matrix.inv_eq_left_inv
    calc B * P⁻¹ * Bᵀ * (IsRationalIsomorphismWithDenominatorsᵀ * P * IsRationalIsomorphismWithDenominators) = B * (P⁻¹ * (Bᵀ * IsRationalIsomorphismWithDenominatorsᵀ) * P) * IsRationalIsomorphismWithDenominators := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [polynomial_relation_iff, Matrix.mul_one, h_loc_18133, Matrix.mul_one, hR1]
  rw [hinv] at h_loc_9582
  rw [← h_loc_9582]
  have h_loc_16710 : ∀ M : upper_half_plane_relation g ℝ, IsRationalIsomorphismWithDenominators * (B * M) = M := fun M => by
    rw [← Matrix.mul_assoc, h_le_389, Matrix.one_mul]
  have h_loc_21978 : ∀ M : upper_half_plane_relation g ℝ, Bᵀ * (IsRationalIsomorphismWithDenominatorsᵀ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, polynomial_relation_iff, Matrix.one_mul]
  have key : B * W * IsRationalIsomorphismWithDenominators * (B * P⁻¹ * Bᵀ * (B * W * IsRationalIsomorphismWithDenominators)ᵀ * (IsRationalIsomorphismWithDenominatorsᵀ * P * IsRationalIsomorphismWithDenominators)) =
      B * (W * (P⁻¹ * Wᵀ * P)) * IsRationalIsomorphismWithDenominators := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc, h_loc_16710, h_loc_21978]
  rw [key, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h_le_389, Matrix.one_mul]

theorem DifferentialMatrices.common_zeros_bound_of_relations : coefficientNorm_1 → nondegenerate_matrix_conditions → period_coordinate_list → polynomial_continuity_condition_17 → lie_normalizer_reduction_2 → continuous_polynomial_condition_36 → multivariate_relation_bound_1 → automorphic_period_and_dual_lattice_laws → card_common_zeros_le_of_not_dvd := by
  intro coefficient_norm_4 hL2 _ _ normalizer_reduction_1 group_module_condition_3 valuation_extension_6 submodule_geometry_condition g 𝔩 τ β hT hws
  have hα : exists_derivation_over_algebraic_extension β.1 ∈ symplecticGroup (Fin g) ℚ := ((hL2 g).2.1 β).1
  have hτ : τ ∈ exi_130 g := hT.1.1
  have hact : arithmeticAction_1 β.1 = upper_half_plane_action (exists_derivation_over_algebraic_extension β.1) := funext ((hL2 g).1 β.1)
  obtain ⟨h_arg_6425, h_mem_803⟩ := (group_module_condition_3 g _ hα).1 𝔩
  obtain ⟨-, -, h_mem_588⟩ := (group_module_condition_3 g _ hα).2.2 𝔩 h_arg_6425 h_mem_803
  obtain ⟨-, hT', -, h_loc_2541, -⟩ := h_mem_588 τ hτ
  have hT'' := hT' hT
  have h_loc_573 : analytic_sequence_of_auxiliary_hypotheses h_arg_6425 (upper_half_plane_action (exists_derivation_over_algebraic_extension β.1) τ) = analytic_sequence_of_auxiliary_hypotheses 𝔩 τ := by rw [← h_loc_2541, ← hact, hws]
  have h1 : 𝔩 ≤ h_arg_6425 := ((normalizer_reduction_1 g 𝔩 τ).2 hT).2.2 h_arg_6425 _ hT''.1 h_loc_573.ge
  have h2 : h_arg_6425 ≤ 𝔩 := ((normalizer_reduction_1 g h_arg_6425 _).2 hT'').2.2 𝔩 τ hT.1 h_loc_573.le
  have h_loc_9643 : RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension β.1) 𝔩 𝔩 := by rwa [le_antisymm h2 h1] at h_mem_803
  refine ⟨h_loc_9643, fun hβ z hz => ?_⟩
  have h_mem_1613 : τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ := ⟨hτ, by simp⟩
  have h_mem_1684 : arithmeticAction_1 β.1 τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ := hws ▸ ⟨τ, h_mem_1613, rfl⟩
  obtain ⟨D, w, hD, hw⟩ := exists_positive_nat_smul_integral_lift z
  have hwc : ∀ A ∈ 𝔩, toR (exists_derivation_over_algebraic_extension w) * toR A = toR A * toR (exists_derivation_over_algebraic_extension w) := by
    intro A hA
    rw [← to_real_mul, ← to_real_mul, hw, Matrix.smul_mul, Matrix.mul_smul, hz A hA]
  set Q : upper_half_plane_relation g ℝ → ℝ := fun W => (W * ((finite_type_of_open_fiber_point τ)⁻¹ * Wᵀ * finite_type_of_open_fiber_point τ)).trace with hQ
  set f : ℕ → upper_half_plane_relation g ℤ := fun n => (β ^ n).1 * w * ((β ^ n)⁻¹).1 with hf
  have h_mem_439 : ∀ n, (∀ A ∈ 𝔩, toR (exists_derivation_over_algebraic_extension (f n)) * toR A = toR A * toR (exists_derivation_over_algebraic_extension (f n))) ∧
      Q (toR (exists_derivation_over_algebraic_extension (f n))) = Q (toR (exists_derivation_over_algebraic_extension w)) := by
    intro n
    induction n with
    | zero => simpa [hf] using hwc
    | succ n ih =>
      have pairing_sub_left : f (n + 1) = β.1 * f n * (β⁻¹).1 := by
        simp only [hf, pow_succ', _root_.mul_inv_rev, Submonoid.coe_mul, Matrix.mul_assoc]
      have hc := lie_intertwining_relation h_loc_9643 ih.1
      rw [pairing_sub_left, map_derivation_extension_mul, map_derivation_extension_mul]
      exact ⟨hc, (invariant_matrix_of_lie_action coefficient_norm_4 hL2 valuation_extension_6 hT.1 h_mem_1684 hc).trans ih.2⟩
  obtain ⟨a, b, hab, hfab⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := f)
    (t := {w' : upper_half_plane_relation g ℤ | Q (toR (exists_derivation_over_algebraic_extension w')) ≤ Q (toR (exists_derivation_over_algebraic_extension w))}) (fun n => (h_mem_439 n).2.le)
    (finite_of_trace_le ((coefficient_norm_4 g).1 τ hτ).2.2.1 _)
  have h_loc_16477 : ∀ (c : GermExpressionBound g) (x y : upper_half_plane_relation g ℤ), c.1 * x * (c⁻¹).1 = c.1 * y * (c⁻¹).1 → x = y := by
    intro c x y h
    have := congrArg (fun m => (c⁻¹).1 * m * c.1) h
    simpa only [Matrix.mul_assoc, germ_inv_mul, Matrix.mul_one, ← Matrix.mul_assoc (c⁻¹).1,
      Matrix.one_mul] using this
  have hfix : (β ^ (b - a)).1 * w * ((β ^ (b - a))⁻¹).1 = w := by
    apply h_loc_16477 (β ^ a)
    have hb : β ^ b = β ^ a * β ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab.le]
    have := hfab.symm
    simp only [hf, hb, _root_.mul_inv_rev, Submonoid.coe_mul] at this
    simpa only [Matrix.mul_assoc] using this
  have wed_100 := conjugation_power_mul_vec β w (b - a)
  rw [hfix] at wed_100
  have h_loc_23618 := submodule_geometry_condition (power_series_order_ideal g × power_series_order_ideal g) _ (fun p => w p.1 p.2) (b - a) (conjugation_matrix_sub_identity β hβ)
    (Nat.sub_pos_of_lt hab) wed_100
  rw [← pow_one (Matrix.of _), conjugation_power_mul_vec, pow_one] at h_loc_23618
  have h_mem_1424 : β.1 * w * (β⁻¹).1 = w := by
    ext i j
    exact congrFun h_loc_23618 (i, j)
  have h_loc_18275 : β.1 * w = w * β.1 := by
    calc β.1 * w = β.1 * w * ((β⁻¹).1 * β.1) := by rw [germ_inv_mul, Matrix.mul_one]
      _ = w * β.1 := by rw [← Matrix.mul_assoc, h_mem_1424]
  have hq := congrArg exists_derivation_over_algebraic_extension h_loc_18275
  rw [germ_value_mul, germ_value_mul, hw, Matrix.smul_mul, Matrix.mul_smul] at hq
  exact smul_right_injective _ (by exact_mod_cast hD.ne') hq

end SiegelGeometry
