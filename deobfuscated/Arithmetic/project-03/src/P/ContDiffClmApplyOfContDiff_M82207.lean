module
public import P.HomCongruenceOfTraceNondegenerate_M87273

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2.exponential_integrability_inequality
open MvPolynomial w_arith.V.EffectiveForm_1
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)
open Fintype (card)

namespace valued_derivation_of_siegel_generator_step

theorem polynomial_size_bounds_mono_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem polynomial_estimate_mono {ι : Type} {N N' m m' : ℕ} {J : ℝ} {y : ι → ℚ} (hN : N ≤ N') (hm : m ≤ m')
    (h : rational_coordinate_bound N' m J y) : rational_coordinate_bound N m' J y := by
  intro H hH hs
  refine h H hH ⟨hs.1.trans hN, fun b => ?_⟩
  have h0 : 0 ≤ w_arith.derivation_finset_prod (H.coeff b) := Real.log_nonneg (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) h0).trans (hs.2 b)

theorem mul_log_le_of_exp_bound {P X Y : ℕ} {J : ℝ} (hP : 0 < P) (hX : 2 ≤ X)
    (blo_104 : 4 * (P : ℝ) * Real.log X ≤ J) (hY : Y ≤ max X ⌈Real.exp (J / ((2 * P : ℕ) : ℝ))⌉₊) :
    (P : ℝ) * Real.log Y ≤ J := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hX2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_loc_19477 : 0 ≤ (P : ℝ) * Real.log X := mul_nonneg hP'.le (exc_100.le.trans hX2)
  have h_loc_16021 : 0 ≤ J := by linarith
  rcases Nat.eq_zero_or_pos Y with rfl | h_mem_1528
  · simpa using h_loc_16021
  have h_loc_23723 : (0 : ℝ) < Y := by exact_mod_cast h_mem_1528
  rcases le_max_iff.1 hY with h | h
  · have h1 : Real.log Y ≤ Real.log X := Real.log_le_log h_loc_23723 (by exact_mod_cast h)
    nlinarith [mul_le_mul_of_nonneg_left h1 hP'.le]
  · set t := J / ((2 * P : ℕ) : ℝ) with ht
    have exc_101 : 0 ≤ t := div_nonneg h_loc_16021 (by positivity)
    have hE : (Y : ℝ) ≤ 2 * Real.exp t := by
      have h1 : (Y : ℝ) ≤ ⌈Real.exp t⌉₊ := by exact_mod_cast h
      have h2 := Nat.ceil_lt_add_one (Real.exp_pos t).le
      have h3 : 1 ≤ Real.exp t := Real.one_le_exp exc_101
      linarith
    have exh_100 : Real.log Y ≤ Real.log 2 + t := by
      calc Real.log Y ≤ Real.log (2 * Real.exp t) := Real.log_le_log h_loc_23723 hE
        _ = Real.log 2 + t := by rw [Real.log_mul (by norm_num) (Real.exp_pos t).ne', Real.log_exp]
    have h_loc_11712 : (P : ℝ) * t = J / 2 := by
      rw [ht]; push_cast; field_simp
    nlinarith [mul_le_mul_of_nonneg_left exh_100 hP'.le, mul_le_mul_of_nonneg_left hX2 hP'.le]

theorem system_univ {σ τ : Type} [Fintype τ] (X L : ℕ) (p : σ → ℚ) (ω : τ → ℚ) :
    System X L p ω Finset.univ :=
  ⟨0, fun _ => ⟨by simp, by simp [coefficient_height]⟩,
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun v wed_100 _ => funext fun l => wed_100 l (Finset.mem_univ l)⟩⟩

theorem con_101 (h_loc_22189 : SiegelGeneratorStep) (backward_orbit_weight : degree_growth_bounds) (h_loc_22492 : tangent_minor_recurrence_bounds) {s : ℕ} {τ : Type} [Fintype τ]
    [DecidableEq τ] {a X L A m : ℕ} {J : ℝ} {p : Fin s → ℚ} {ω : τ → ℚ} (hs : s + card τ ≤ a)
    (hA : submodule_dimension_bound_of_span a 3 ≤ A) (h_ne_zero_72 : a ≤ L) (hL : 0 < L) (hX : 2 ≤ X)
    (blo_104 : ((m + 2) ^ size (A ^ (2 * card τ + 2) * L) : ℕ) * Real.log X ≤ J)
    (hp : rational_coordinate_bound (size (A ^ (2 * card τ + 2) * L)) m J p) {i Y : ℕ} {U : Finset τ}
    (hU : U.card + i ≤ card τ) (hXY : X ≤ Y)
    (hY : Y ≤ max X ⌈Real.exp (J / ((2 * (tangent_minor_cross_identity a A L m (card τ) i + 2) ^
      size (A * (hom_congruence_of_trace_nondegenerate a A L i + submodule_dimension_bound_of_span a 1)) : ℕ) : ℝ))⌉₊)
    (h_loc_8005 : System Y (hom_congruence_of_trace_nondegenerate a A L i) p ω U) :
    (∃ (U : Finset τ) (X' L' m' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' + submodule_dimension_bound_of_span a 1 ≤ A ^ (2 * card τ + 1) * L ∧
      System X' L' p ω U ∧ ((m' + 2) ^ size (A * (L' + submodule_dimension_bound_of_span a 1)) : ℕ) * Real.log X' ≤ J ∧
      rational_coordinate_bound (size (A * (L' + submodule_dimension_bound_of_span a 1))) m' J (Sum.elim p (ω ∘ Subtype.val : U → ℚ))) ∨
    ∃ (U' : Finset τ) (Y' : ℕ), U'.card + (i + 1) ≤ card τ ∧ X ≤ Y' ∧
      Y' ≤ max X ⌈Real.exp (J / ((2 * (tangent_minor_cross_identity a A L m (card τ) (i + 1) + 2) ^
        size (A * (hom_congruence_of_trace_nondegenerate a A L (i + 1) + submodule_dimension_bound_of_span a 1)) : ℕ) : ℝ))⌉₊ ∧
      System Y' (hom_congruence_of_trace_nondegenerate a A L (i + 1)) p ω U' := by
  have hi : i ≤ card τ := by omega
  have h_loc_3226 : 0 < submodule_dimension_bound_of_span a 3 := by unfold submodule_dimension_bound_of_span; positivity
  have hA1 : 0 < A := by omega
  obtain ⟨hr0, h_loc_16964, h_loc_20398, hrec⟩ := h_loc_22492 a A L m (card τ) X J hA hL hX (by omega) blo_104 i hi
  obtain ⟨h_loc_11844, -, hli⟩ := backward_orbit_weight a A L i hA hL
  have h_diff_62 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have h_loc_16021 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) h_diff_62) blo_104
  have ten_101 : A ^ (2 * i + 1) * L ≤ A ^ (2 * card τ + 1) * L :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hA1 (by omega))
  have hℓ : A * (hom_congruence_of_trace_nondegenerate a A L i + submodule_dimension_bound_of_span a 1) ≤ A ^ (2 * card τ + 2) * L :=
    calc A * (hom_congruence_of_trace_nondegenerate a A L i + submodule_dimension_bound_of_span a 1) ≤ A * (A ^ (2 * card τ + 1) * L) :=
          Nat.mul_le_mul_left _ (hli.trans ten_101)
      _ = A ^ (2 * card τ + 2) * L := by ring
  have h_le_7041 : hom_congruence_of_trace_nondegenerate a A L i + submodule_dimension_bound_of_span a 1 ≤ A * (hom_congruence_of_trace_nondegenerate a A L i + submodule_dimension_bound_of_span a 1) := Nat.le_mul_of_pos_left _ hA1
  by_cases hno : rational_coordinate_bound (size (A * (hom_congruence_of_trace_nondegenerate a A L i + submodule_dimension_bound_of_span a 1))) (tangent_minor_cross_identity a A L m (card τ) i) J
      (Sum.elim p (ω ∘ Subtype.val : U → ℚ))
  · refine Or.inl ⟨U, Y, hom_congruence_of_trace_nondegenerate a A L i, tangent_minor_cross_identity a A L m (card τ) i, hXY, h_loc_11844, hli.trans ten_101, h_loc_8005, ?_, hno⟩
    have hP : 0 < (tangent_minor_cross_identity a A L m (card τ) i + 2) ^ size (A * (hom_congruence_of_trace_nondegenerate a A L i + submodule_dimension_bound_of_span a 1)) := by positivity
    exact valued_derivation_of_siegel_generator_step.mul_log_le_of_exp_bound hP hX h_loc_20398 hY
  rcases h_loc_22189 s τ a Y (hom_congruence_of_trace_nondegenerate a A L i) (A * (hom_congruence_of_trace_nondegenerate a A L i + submodule_dimension_bound_of_span a 1)) (tangent_minor_cross_identity a A L m (card τ) i) J p ω U hs
      (by omega) (by omega) hr0 (hX.trans hXY) h_loc_8005 hno with hd | ⟨j, hj, h_loc_15670⟩
  · exact absurd (valued_derivation_of_siegel_generator_step.polynomial_estimate_mono (valued_derivation_of_siegel_generator_step.polynomial_size_bounds_mono_2 hℓ) h_loc_16964 hp) hd
  have hcard := Finset.card_erase_of_mem hj
  have hpos := Finset.card_pos.2 ⟨j, hj⟩
  have hr := hrec (by omega)
  set P := (tangent_minor_cross_identity a A L m (card τ) i + 2) ^ size (A * (hom_congruence_of_trace_nondegenerate a A L i + submodule_dimension_bound_of_span a 1)) with h_loc_20177
  set Q := (tangent_minor_cross_identity a A L m (card τ) (i + 1) + 2) ^ size (A * (hom_congruence_of_trace_nondegenerate a A L (i + 1) + submodule_dimension_bound_of_span a 1)) with h_loc_22225
  have hQP : 2 * Q ≤ 2 * P := by
    have : tangent_minor_cross_identity a A L m (card τ) i + 2 ≤ P :=
      Nat.le_self_pow (by unfold size; positivity) _
    omega
  have hQ : 0 < 2 * Q := by positivity
  have hmono : ⌈Real.exp (J / ((2 * P : ℕ) : ℝ))⌉₊ ≤ ⌈Real.exp (J / ((2 * Q : ℕ) : ℝ))⌉₊ :=
    Nat.ceil_mono (Real.exp_le_exp.2 (div_le_div_of_nonneg_left h_loc_16021 (by exact_mod_cast hQ)
      (by exact_mod_cast hQP)))
  refine Or.inr ⟨U.erase j, max Y ⌈Real.exp (J / (tangent_minor_cross_identity a A L m (card τ) i : ℝ))⌉₊, by omega,
    le_max_of_le_left hXY, ?_, h_loc_15670⟩
  rw [hr]
  exact max_le (hY.trans (max_le_max le_rfl hmono)) (le_max_right _ _)

end valued_derivation_of_siegel_generator_step

theorem polynomial_specialization : valued_derivation_of_siegel_generator_step := by
  intro h_loc_22189 backward_orbit_weight h_loc_22492 s τ _ _ a X L A m J p ω hs hA h_ne_zero_72 hL hX blo_104 hp
  by_contra eva_108
  have key : ∀ i, ∃ (U : Finset τ) (Y : ℕ), U.card + i ≤ card τ ∧ X ≤ Y ∧
      Y ≤ max X ⌈Real.exp (J / ((2 * (tangent_minor_cross_identity a A L m (card τ) i + 2) ^
        size (A * (hom_congruence_of_trace_nondegenerate a A L i + submodule_dimension_bound_of_span a 1)) : ℕ) : ℝ))⌉₊ ∧ System Y (hom_congruence_of_trace_nondegenerate a A L i) p ω U := by
    intro i
    induction i with
    | zero => exact ⟨Finset.univ, X, by simp, le_rfl, le_max_left _ _, valued_derivation_of_siegel_generator_step.system_univ X L p ω⟩
    | succ i ih =>
      obtain ⟨U, Y, hU, hXY, hY, h_loc_8005⟩ := ih
      exact (valued_derivation_of_siegel_generator_step.con_101 h_loc_22189 backward_orbit_weight h_loc_22492 hs hA h_ne_zero_72 hL hX blo_104 hp hU hXY hY h_loc_8005).resolve_left eva_108
  obtain ⟨U, Y, hU, -⟩ := key (card τ + 1)
  omega

end w_arith.V.number_field_polynomial_2.exponential_integrability_inequality
