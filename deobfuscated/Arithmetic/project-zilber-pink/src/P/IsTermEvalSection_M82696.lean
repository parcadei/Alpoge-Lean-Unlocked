import P.PeriodGrowthBounds_M06183
import P.LocalCongruenceOfIntertwining_M77392
import P.ExistsBoundedAnnihilatorOfAeval_M52583

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.weight_submonoid
open Matrix MvPolynomial finite_scale_index finite_scale_index.IsHypersurfacePresentation NumberFieldPolynomials_5 PolynomialMethods.K
open finite_scale_index.weight_submonoid (intermediate_field_of_polynomial_hypotheses)
variable {R R' j k n : ℕ} {a b : ℂ} {σ : Type}
theorem exists_polynomial_circuit_coefficients (h : is_dependent_over_set R a) : is_dependent_over_set (A j R) a := exists_uniform_power_bound_1 h (polynomial_sum_range_bound le_rfl)
theorem weighted_projectors_mul_inverse (h : is_dependent_over_set (A j R) a) (e : j ≤ k := by decide) : is_dependent_over_set (A k R) a := exists_uniform_power_bound_1 h (level_bound_mono e)
theorem det_rename_update_eq_update_row {P : MvPolynomial σ ℂ} (h : ZeroFreePolydisc (A j R) P) (e : j ≤ k := by decide) : ZeroFreePolydisc (A k R) P := AckermannBounds_1.closed_projective_embedding_mono h (level_bound_mono e)
theorem exists_bounded_homogeneous_matrix (B : ContainsSpecialLinear_1 (A j R)) (i : ℕ) (h : i ≤ 9999 := by omega) : (det_102 B).arithmetic_function_family_of_intertwining i ≤ A (j + 1) R := (special_linear_bound_aux B i h).trans_eq iterate_bound_succ.symm
section
variable (B : ContainsSpecialLinear_1 R)
include B
theorem valuation_matrix_aeval (p : is_dependent_over_set (A j R) a) (q : is_dependent_over_set (A j R) b) : is_dependent_over_set (A (j + 1) R) (a * b) :=
  exists_uniform_power_bound_1 (AckermannBounds_1.dependent_mul p q (algebraic_relation_of_cofinite_specializations B (by decide))) (((det_102 (exi_138 B (j := j))).optional_place_transition 0 4).trans (exists_bounded_homogeneous_matrix _ 1))
theorem add_lt_of_lt_1 (p : is_dependent_over_set (A j R) a) (q : is_dependent_over_set (A j R) b) : is_dependent_over_set (A (j + 1) R) (a / b) := (div_eq_mul_inv a b).symm ▸ valuation_matrix_aeval B p (AckermannBounds_1.dependent_inv q)
theorem bounded_rational_sub (p : is_dependent_over_set (A j R) a) (q : is_dependent_over_set (A j R) b) : is_dependent_over_set (A (j + 1) R) (a - b) := by
  have : BoundedProjectionData ℂ (det_102 (exi_138 B (j := j))) a 0 := ⟨fun _ => p⟩
  have : BoundedProjectionData ℂ (det_102 (exi_138 B (j := j))) b 0 := ⟨fun _ => q⟩
  exact exists_uniform_power_bound_1 ((PolynomialMethods.K.exists_uniform_bound_of_small_sq_integral (K := ℂ) (det_102 (exi_138 B (j := j))) 30 (b := a - b) :) ()) (exists_bounded_homogeneous_matrix _ 30)
theorem exists_ball_eventually_regular (p : is_dependent_over_set (A j R) a) (q : n ≤ A j R) : is_dependent_over_set (A (j + 1) R) (a ^ n) := by
  have := AckermannBounds_1.dependent_finset_prod_1 (s := Finset.range n) ((Finset.card_range n).trans_le q) fun _ _ => p
  rw [Finset.prod_const, Finset.card_range] at this
  exact exists_uniform_power_bound_1 this (((det_102 (exi_138 B (j := j))).optional_place_transition 0 4).trans (exists_bounded_homogeneous_matrix _ 1))
theorem exists_denominator_dual_derivation_basis {P : MvPolynomial σ ℂ} (p : is_dependent_over_set (A j R) a) (q : ZeroFreePolydisc (A j R) P) : ZeroFreePolydisc (A (j + 1) R) (C a * P) :=
  ⟨(smul_eq_C_mul P a ▸ totalDegree_smul_le a P).trans (up q.1 j.le_succ), fun m => (coeff_C_mul m a P).symm ▸ valuation_matrix_aeval B p (q.2 m)⟩
theorem auxiliary_quartic_bounds {x : σ → ℂ} (h : AdjointGeneratingTriple.EventuallyRingHom R x) (i i' : σ) : is_dependent_over_set (A 1 R) (x i / x i') :=
  let ⟨_, _, s, e⟩ := h; mul_div_mul_left _ _ s ▸ add_lt_of_lt_1 B (j := 0) (e i) (e i')
variable [Fintype σ] (c : Fintype.card σ ≤ A j R)
include c
theorem aeval_option_map_of_fixed {P : MvPolynomial σ ℂ} {v : σ → ℂ} (p : ZeroFreePolydisc (A j R) P) (q : ∀ i, is_dependent_over_set (A j R) (v i)) : is_dependent_over_set (A (j + 1) R) (eval v P) := by
  classical
  have : ScaleDominates (det_102 (exi_138 B (j := j))) (Fintype.card σ) 0 := ⟨c⟩
  have : BoundedProjectionData ℂ (det_102 (exi_138 B (j := j))) v 0 := ⟨fun i => q i.1⟩
  have := PadicComplexValuation.flat_step_of_bounded_projectors (s := det_102 (exi_138 B (j := j))) p
  exact exists_uniform_power_bound_1 ((PolynomialMethods.K.exists_uniform_bound_of_small_sq_integral (K := ℂ) (det_102 (exi_138 B (j := j))) 30 (b := eval v P) :) ()) (exists_bounded_homogeneous_matrix _ 30)
theorem is_term_eval_section [DecidableEq σ] {M : Matrix σ σ ℂ} (q : ∀ i l, is_dependent_over_set (A j R) (M i l)) : is_dependent_over_set (A (j + 1) R) M.det := by
  have : ScaleDominates (det_102 (exi_138 B (j := j))) (Fintype.card σ) 0 := ⟨c⟩
  have : BoundedProjectionData ℂ (det_102 (exi_138 B (j := j))) M 0 := ⟨fun i => q i.1 i.2.1⟩
  exact exists_uniform_power_bound_1 ((PolynomialMethods.K.exists_uniform_bound_of_small_sq_integral (K := ℂ) (det_102 (exi_138 B (j := j))) 30 (b := M.det) :) ()) (exists_bounded_homogeneous_matrix _ 30)
end
variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ}
theorem bounded_annihilator_and_dependence (h : HeightGrowthBounds D R) (q : dependent_automorphy_entries ℝ R y) (i l) : is_dependent_over_set (A 2 R) (D.exi_101 y i l) ∧ is_dependent_over_set (A 2 R) (D.pm y i l) := by
  have : EvenHeightInequalities (det_102 h.1) D.L 0 := ⟨h.2.1⟩
  have : BoundedProjectionData ℝ (det_102 h.1) y 0 := ⟨q⟩
  exact ⟨(box_parametrization_principle.weighted_vanishing_transfer.2.2 _ _ (exi_138 h.1 (j := 1))).2 fun x => AckermannBounds_1.is_dependent_over_set_mono_1 ((PolynomialMethods.K.exists_uniform_bound_of_small_sq_integral (K := ℝ) (det_102 h.1) 30 (b := D.exi_101 y) :) (i, l, x)) (special_linear_bound_aux _ 30),
    (box_parametrization_principle.weighted_vanishing_transfer.2.2 _ _ (exi_138 h.1 (j := 1))).2 fun x => AckermannBounds_1.is_dependent_over_set_mono_1 ((PolynomialMethods.K.exists_uniform_bound_of_small_sq_integral (K := ℝ) (det_102 h.1) 30 (b := D.pm y) :) (i, l, x)) (special_linear_bound_aux _ 30)⟩
theorem det_mem_bounded_set (h : HeightGrowthBounds D R) (q : dependent_automorphy_entries ℝ R y) {α : transform_compatible D.n ℚ} (s : IteratedIdealBounds R α) : is_dependent_over_set (A 3 R) (1 + (intermediate_field_of_polynomial_hypotheses α - 1) * D.pm y).det := by
  have B := exi_138 h.1 (j := 2)
  have : ScaleDominates (det_102 B) D.n 0 := ⟨polynomial_sum_range_bound h.2.1.1⟩
  have : BoundedProjectionData ℂ (det_102 B) (D.pm y) 0 := ⟨fun i => (bounded_annihilator_and_dependence h q i.1 i.2.1).2⟩
  have : BoundedProjectionData ℂ (det_102 B) (intermediate_field_of_polynomial_hypotheses α) 0 := ⟨fun i => exists_polynomial_circuit_coefficients (P.dependent_map (Rat.castHom ℂ) (s i.1 i.2.1))⟩
  exact exists_uniform_power_bound_1 ((PolynomialMethods.K.exists_uniform_bound_of_small_sq_integral (K := ℂ) (det_102 B) 30 (b := (1 + (intermediate_field_of_polynomial_hypotheses α - 1) * D.pm y).det) :) ()) (exists_bounded_homogeneous_matrix _ 30)

theorem exists_quadratic_killing_pairing_bound (e : R ≤ R') : CyclotomicBaseField R ≤ CyclotomicBaseField R' := IntermediateField.adjoin.mono _ _ _ fun _ h => exists_uniform_power_bound_1 h e
theorem BoundedAdicLifting.up {K} (h : BoundedAdicLifting K R) (e : R ≤ R') : BoundedAdicLifting K R' := ⟨h.1, h.2.1.trans e, h.2.2.imp fun _ h => ⟨h.1.trans e, h.2⟩⟩
theorem ideal_tuple_condition.up {K K' q} {α g : transform_compatible n ℚ} (h : ideal_tuple_condition K q α g) (e : K ≤ K') : ideal_tuple_condition K' q α g := fun v μ u =>
  (h v μ u).imp fun _ h => ⟨⟨e h.1.1, h.1.2⟩, h.2⟩
theorem height_growth_bounds_mono_1 (h : HeightGrowthBounds D R) (e : R ≤ R') : HeightGrowthBounds D R' :=
  ⟨h.1.trans e, ⟨h.2.1.1.trans e, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 e)⟩, fun i => AckermannBounds_1.is_dependent_over_set_mono_1 (h.2.2 i) e⟩
theorem filtered_coefficient_conditions_mono (h : AdjointGeneratingTriple.FilteredCoefficientConditions D R y) (e : R ≤ R') : AdjointGeneratingTriple.FilteredCoefficientConditions D R' y := ⟨h.1, fun i => AckermannBounds_1.is_dependent_over_set_mono_1 (h.2 i) e⟩

def period_lattice (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
variable {c c' : ℕ} {f g : ℕ → ℕ}
theorem period_lattice.const (n : ℕ) : period_lattice n fun _ => n := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem period_lattice.analytic_at_matrix_of : period_lattice 1 fun X => X := fun _ _ => (pow_one _).ge
theorem period_lattice.mul (h : period_lattice c f) (h' : period_lattice c' g) : period_lattice (c + c') fun X => f X * g X := fun X l =>
  (Nat.mul_le_mul (h X l) (h' X l)).trans_eq (pow_add ..).symm
theorem period_lattice.add (h : period_lattice c f) (h' : period_lattice c' g) : period_lattice (c + c' + 1) fun X => f X + g X := fun X l => by
  have u := (h X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c'))
  have v := (h' X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left c' c))
  rw [pow_succ]; nlinarith
theorem period_lattice.pow (h : period_lattice c f) (n : ℕ) : period_lattice (c * n) fun X => f X ^ n := fun X l => pow_mul X c n ▸ Nat.pow_le_pow_left (h X l) n
end PolynomialMethods.weight_submonoid
