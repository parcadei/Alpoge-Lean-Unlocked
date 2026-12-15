module

public import P.InjectiveFiberMapEstimate_M13121

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies.FiniteResidueCoordinates

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueSets

variable {σ Pl h_arg_11590 : Type} (e : endpoint_order_condition Pl h_arg_11590 σ)
  {Q' : σ → ℕ}

theorem lifted_coordinate_update (c : Pl → ℤ) (b : Box Q') (π : Pl) :
    single_variable_substitution e 0 c b (e.up π) = b (e.up π) + ((c π : ℤ) : ZMod (Q' (e.up π))) := by
  simp [single_variable_substitution, endpoint_order_condition.up]

theorem residue_update_at_lower_index (c : Pl → ℤ) (b : Box Q') (π : Pl) : single_variable_substitution e 0 c b (e.lo π) = b (e.lo π) := by
  simp [single_variable_substitution, endpoint_order_condition.lo]

theorem substitution_inr (c : Pl → ℤ) (b : Box Q') (i : h_arg_11590) :
    single_variable_substitution e 0 c b (e (Sum.inr i)) = b (e (Sum.inr i)) := by
  simp [single_variable_substitution]

theorem substitution_add (c c' : Pl → ℤ) (b : Box Q') :
    single_variable_substitution e 0 c (single_variable_substitution e 0 c' b) = single_variable_substitution e 0 (c + c') b := by
  funext α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, j⟩ | i
  · fin_cases j
    · show single_variable_substitution e 0 c (single_variable_substitution e 0 c' b) (e.up π) = single_variable_substitution e 0 (c + c') b (e.up π)
      rw [lifted_coordinate_update, lifted_coordinate_update, lifted_coordinate_update, Pi.add_apply, Int.cast_add]
      abel
    · show single_variable_substitution e 0 c (single_variable_substitution e 0 c' b) (e.lo π) = single_variable_substitution e 0 (c + c') b (e.lo π)
      rw [residue_update_at_lower_index, residue_update_at_lower_index, residue_update_at_lower_index]
  · rw [substitution_inr, substitution_inr, substitution_inr]

theorem substitution_zero (b : Box Q') : single_variable_substitution e 0 (0 : Pl → ℤ) b = b := by
  funext α
  simp only [single_variable_substitution]
  split <;> simp

theorem single_substitution_bijective (c : Pl → ℤ) : Function.Bijective (single_variable_substitution (Q' := Q') e 0 c) := by
  refine Function.bijective_iff_has_inverse.2 ⟨single_variable_substitution e 0 (-c), fun b => ?_, fun b => ?_⟩
  · rw [substitution_add, neg_add_cancel, substitution_zero]
  · rw [substitution_add, add_neg_cancel, substitution_zero]

theorem zmod_val_add_int_mod_eq {M a : ℕ} [NeZero M] (hM : a ∣ M) (x : ZMod M) {k : ℤ} (hk : (a : ℤ) ∣ k) :
    (x + (k : ZMod M)).val % a = x.val % a := by
  have h1 : (((x + (k : ZMod M)).val : ℕ) : ZMod a) = ((x.val : ℕ) : ZMod a) := by
    rw [ZMod.natCast_val, ZMod.natCast_val, ZMod.cast_add hM, ZMod.cast_intCast hM,
      (ZMod.intCast_zmod_eq_zero_iff_dvd k a).2 hk, add_zero]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1

section polynomial_coordinate_height_comparison
variable {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : endpoint_order_condition Pl h_arg_11590 σ)

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem lifted_modulus_apply (a : ℕ) (q : σ → ℕ) (π : Pl) : e.skew_adjoint_of_hermitian_contraction a q (e.up π) = a * q (e.up π) := by
  simp [endpoint_order_condition.skew_adjoint_of_hermitian_contraction, endpoint_order_condition.up]

theorem place_index_substitution_zero {Q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (c : Pl → ℤ) (hc : ∀ π, (a : ℤ) ∣ c π)
    (b : Box (e.skew_adjoint_of_hermitian_contraction a Q)) (π : Pl) : e.box_place_index a (single_variable_substitution e 0 c b) π = e.box_place_index a b π := by
  unfold endpoint_order_condition.box_place_index
  rw [residue_update_at_lower_index, lifted_coordinate_update, zmod_val_add_int_mod_eq ⟨Q (e.up π), lifted_modulus_apply e a Q π⟩ _ (hc π)]

def integer_triple_1 : Fin 3 → ℤ := ![0, 1, -1]

theorem endpoint_weight_difference_bound {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (harnack_imaginary_part : 1 ≤ a)
    (polynomial_differentiation : a ≤ 2) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (h_le_6175 : 1 ≤ Hn)
    (weight_difference_bound : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (blo_104 : 4 ≤ J) (c : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl) :
    -1 ≤ e.box_place_weight_1 a wi c π ∧ e.box_place_weight_1 a wi c π ≤ 1 := by
  unfold endpoint_order_condition.box_place_weight_1
  set Y : ℤ := ((e.ex a wi c (e.up π)).val : ℤ) with h_le_8416
  set X : ℤ := ((e.ex a wi c (e.lo π)).val : ℤ) with h_mem_1673
  set L : ℤ := ((c (e.up π)).val : ℤ) with h_loc_13903
  have hY : Y < q (e.up π) := by rw [h_le_8416]; exact_mod_cast ZMod.val_lt _
  have hX : X < q (e.lo π) := by rw [h_mem_1673]; exact_mod_cast ZMod.val_lt _
  have hL : L < (a : ℤ) * q (e.up π) := by
    have h1 := lt_of_lt_of_eq (ZMod.val_lt (c (e.up π))) (lifted_modulus_apply e a q π)
    rw [h_loc_13903]; exact_mod_cast h1
  have h_mem_1528 : 0 ≤ Y := by rw [h_le_8416]; positivity
  have h_loc_24386 : 0 ≤ X := by rw [h_mem_1673]; positivity
  have h_lt_325 : 0 ≤ L := by rw [h_loc_13903]; positivity
  have h_loc_10071 : (1 : ℤ) ≤ q (e.up π) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_loc_17422 : ((a : ℝ) * wi + 1) * X < (a : ℝ) * q (e.up π) := by
    have h_loc_24704 : (X : ℝ) ≤ q (e.lo π) := by exact_mod_cast hX.le
    have h_loc_16923 : (0 : ℝ) ≤ X := by exact_mod_cast h_loc_24386
    have h_loc_22246 : (a : ℝ) ≤ 2 := by exact_mod_cast polynomial_differentiation
    have h_loc_24010 : (1 : ℝ) ≤ a := by exact_mod_cast harnack_imaginary_part
    have h_loc_2839 : (0 : ℝ) ≤ wi := by exact_mod_cast hw
    have h_loc_23930 : (1 : ℝ) ≤ q (e.up π) := by exact_mod_cast h_loc_10071
    have h_loc_14694 : (0 : ℝ) ≤ q (e.lo π) := by positivity
    have h1 : (a : ℝ) * wi + 1 ≤ 3 * Hn := by nlinarith
    have h2 : ((a : ℝ) * wi + 1) * X ≤ 3 * Hn * q (e.lo π) := by
      calc ((a : ℝ) * wi + 1) * X ≤ 3 * Hn * X := by nlinarith
        _ ≤ 3 * Hn * q (e.lo π) := by nlinarith
    have h3 : 4 * (Hn * q (e.lo π)) ≤ q (e.up π) := by
      have := weight_difference_bound π
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Hn) h_loc_14694]
    nlinarith
  have hint : ((a : ℤ) * wi + 1) * X < (a : ℤ) * q (e.up π) := by exact_mod_cast h_loc_17422
  have hD : (0 : ℤ) < (a : ℤ) * q (e.up π) := by
    have : (1 : ℤ) ≤ a := by exact_mod_cast harnack_imaginary_part
    nlinarith
  set D : ℤ := (a : ℤ) * q (e.up π) with h_le_2598
  set N : ℤ := (a : ℤ) * (Y + wi * X) + X - L with h_loc_1758
  have hN1 : N < 2 * D := by
    have : (a : ℤ) * Y < D := by
      rw [h_le_2598]; exact mul_lt_mul_of_pos_left hY (by exact_mod_cast harnack_imaginary_part)
    rw [h_loc_1758]; nlinarith
  have hN2 : -D < N := by
    have : 0 ≤ (a : ℤ) * (Y + wi * X) + X := by positivity
    rw [h_loc_1758]; linarith
  have h1 := Int.ediv_mul_le N hD.ne'
  have h2 := Int.lt_ediv_add_one_mul_self N hD
  constructor
  · by_contra hc
    push_neg at hc
    have : N / D + 1 ≤ -1 := by omega
    nlinarith
  · by_contra hc
    push_neg at hc
    have : 2 ≤ N / D := by omega
    nlinarith

theorem endpoint_modulus_weight_estimate {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] (harnack_imaginary_part : 1 ≤ a)
    (polynomial_differentiation : a ≤ 2) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (h_le_6175 : 1 ≤ Hn)
    (weight_difference_bound : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (blo_104 : 4 ≤ J) (c : Box (e.skew_adjoint_of_hermitian_contraction a q)) (π : Pl) :
    e.box_place_weight_1 a wi c π = integer_triple_1 (e.box_place_color a wi c π) := by
  obtain ⟨h1, h2⟩ := endpoint_weight_difference_bound e harnack_imaginary_part polynomial_differentiation hw hwH h_le_6175 weight_difference_bound blo_104 c π
  unfold endpoint_order_condition.box_place_color
  split_ifs with h0 h_loc_21736
  · simp [integer_triple_1, h0]
  · simp [integer_triple_1, h_loc_21736]
  · simp [integer_triple_1]; omega

end polynomial_coordinate_height_comparison

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies.FiniteResidueCoordinates
