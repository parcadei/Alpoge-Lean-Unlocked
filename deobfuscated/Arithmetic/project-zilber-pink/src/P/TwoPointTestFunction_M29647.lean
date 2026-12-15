module

public import P.LineDerivativePairingNonnegative_M66966

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.LocalIntegration_2
open MetricCone Had_100 EquivariantVectorCovectorFamily
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
variable {A B C W X Y Z : EquivariantVectorCovectorFamily a}
theorem pairing_comm_1 (A B : EquivariantVectorCovectorFamily a) : has_line_deriv_at_pairing A B = has_line_deriv_at_pairing B A := matrix_family_pairing_comm _ _
theorem tendsto_self_pairing (A : EquivariantVectorCovectorFamily a) : has_line_deriv_at_pairing A A = isi_100 (A.f 0) ^ 2 := pairing_self_eq_norm_sq _
theorem self_pairing_nonneg (A : EquivariantVectorCovectorFamily a) : 0 ≤ has_line_deriv_at_pairing A A := by rw [tendsto_self_pairing]; positivity
theorem line_deriv_pairing_smul_left (c : ℝ≥0) (A B : EquivariantVectorCovectorFamily a) : has_line_deriv_at_pairing (c • A) B = c * has_line_deriv_at_pairing A B :=
  bilinear_form_smul_left c _ _
theorem line_deriv_pairing_smul_right (c : ℝ≥0) (A B : EquivariantVectorCovectorFamily a) : has_line_deriv_at_pairing A (c • B) = c * has_line_deriv_at_pairing A B :=
  matrix_family_bilinear_form_smul_right c _ _
theorem pairing_congr {A' B' : EquivariantVectorCovectorFamily a} (h : Eqv A A') (h' : Eqv B B') : has_line_deriv_at_pairing A B = has_line_deriv_at_pairing A' B' := by
  rw [has_line_deriv_at_pairing, has_line_deriv_at_pairing, h.1, h'.1]
theorem valuation_transfer_equiv_refl (A : EquivariantVectorCovectorFamily a) : Eqv A A := ⟨rfl, rfl⟩
theorem eqv_symm (h : Eqv A B) : Eqv B A := ⟨h.1.symm, h.2.symm⟩
theorem eqv_trans (h : Eqv A B) (h' : Eqv B C) : Eqv A C := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem frame_smul_equiv (h : Eqv A B) (c : ℝ≥0) : Eqv (c • A) (c • B) :=
  ⟨congrArg (c • ·) h.1, congrArg (c • ·) h.2⟩
theorem scalar_retraction_unique_up_to_equiv {Z' : EquivariantVectorCovectorFamily a} (h : ScalarRetractionFamily X Y Z) (h' : ScalarRetractionFamily X Y Z') : Eqv Z Z' :=
  ⟨h.2.1.trans h'.2.1.symm, h.2.2.trans h'.2.2.symm⟩
theorem theta_transformation_smul_left (h : theta_transformation_law A B) (c : ℝ≥0) : theta_transformation_law (c • A) B := by
  simpa only [EquivariantVectorCovectorFamily.one_smul_family] using h.smul c 1
theorem theta_transformation_smul (h : theta_transformation_law A B) (c : ℝ≥0) : theta_transformation_law A (c • B) := by
  simpa only [EquivariantVectorCovectorFamily.one_smul_family] using h.smul 1 c
theorem line_derivative_pairing_add (h : ScalarRetractionFamily X Y Z) (hX : theta_transformation_law X W) (hY : theta_transformation_law Y W) :
    has_line_deriv_at_pairing W Z = has_line_deriv_at_pairing W X + has_line_deriv_at_pairing W Y := by
  rw [pairing_comm_1 W Z, h.has_line_deriv_at_pairing hX hY, pairing_comm_1 X, pairing_comm_1 Y]
theorem theta_transformation_from_retraction (h : ScalarRetractionFamily X Y Z) : theta_transformation_law Z X := (Le.local_sections_of_radial_contraction ⟨Y, h⟩).symm
theorem theta_law_of_scalar_retraction (h : ScalarRetractionFamily X Y Z) : theta_transformation_law Z Y := theta_transformation_from_retraction h.symm
theorem sq_distance_eq_pairing_expansion (A B : EquivariantVectorCovectorFamily a) :
    dist (A.f 0) (B.f 0) ^ 2 = has_line_deriv_at_pairing A A + has_line_deriv_at_pairing B B - 2 * has_line_deriv_at_pairing A B := by
  rw [dist_sq_eq_symm_integral, tendsto_self_pairing, tendsto_self_pairing]
theorem initial_dist_eq (h : theta_transformation_law A B) : dist (A.h 0) (B.h 0) = dist (A.f 0) (B.f 0) :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by
    rw [dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, A.chart_height_eq (coordinate_functional_condition 0), B.chart_height_eq (coordinate_functional_condition 0),
      h.pairing_eq_integral_mul (coordinate_functional_condition 0)])
theorem equivalent_of_pairing_bound (h : theta_transformation_law A B) (h0 : has_line_deriv_at_pairing A A + has_line_deriv_at_pairing B B - 2 * has_line_deriv_at_pairing A B ≤ 0) : Eqv A B := by
  have e : A.f 0 = B.f 0 := dist_eq_zero.1
    (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (sq_distance_eq_pairing_expansion A B ▸ h0) (sq_nonneg _)))
  exact ⟨e, dist_eq_zero.1 (by rw [initial_dist_eq h, e, dist_self])⟩
theorem scalar_retraction_family_congr {X' Y' Z' : EquivariantVectorCovectorFamily a} (h : ScalarRetractionFamily X Y Z) (hX : Eqv X X') (hY : Eqv Y Y')
    (int_109 : Eqv Z Z') : ScalarRetractionFamily X' Y' Z' :=
  ⟨h.1.congr hX hY, by rw [← int_109.1, ← hX.1, ← hY.1]; exact h.2.1,
    by rw [← int_109.2, ← hX.2, ← hY.2]; exact h.2.2⟩
theorem scalar_retraction_of_pairing_add (hAB : theta_transformation_law A B) (hAC : theta_transformation_law A C) (hBC : theta_transformation_law B C)
    (h₁ : has_line_deriv_at_pairing C A = has_line_deriv_at_pairing A A + has_line_deriv_at_pairing B A) (h₂ : has_line_deriv_at_pairing C B = has_line_deriv_at_pairing A B + has_line_deriv_at_pairing B B)
    (h₃ : has_line_deriv_at_pairing C C = has_line_deriv_at_pairing A C + has_line_deriv_at_pairing B C) : ScalarRetractionFamily A B C := by
  have s := box_scalar_retraction hAB
  have e := equivalent_of_pairing_bound (s.local_sections_of_radial_contraction hAC hBC).symm (by
    linarith [line_derivative_pairing_add s hAC hBC, s.has_line_deriv_at_pairing A.theta_transformation_refl hAB.symm, s.has_line_deriv_at_pairing hAB B.theta_transformation_refl,
      line_derivative_pairing_add s (theta_transformation_from_retraction s).symm (theta_law_of_scalar_retraction s).symm, pairing_comm_1 A C,
      pairing_comm_1 B C])
  exact ⟨hAB, e.1, e.2⟩
theorem scalar_retraction_zero (h : theta_transformation_law A B) : ScalarRetractionFamily A ((0 : ℝ≥0) • B) A :=
  ⟨theta_transformation_smul h 0, by simp, by simp⟩
theorem equiv_zero_of_nonpos_pairing (h : theta_transformation_law A B) (h0 : has_line_deriv_at_pairing A A ≤ 0) : Eqv A ((0 : ℝ≥0) • B) :=
  equivalent_of_pairing_bound (theta_transformation_smul h 0) (by simpa [line_deriv_pairing_smul_left, line_deriv_pairing_smul_right] using h0)
theorem scalar_retraction_cancel {P D D' V R R' : EquivariantVectorCovectorFamily a} (h : ScalarRetractionFamily P D R) (h' : ScalarRetractionFamily P D' R')
    (hV : ScalarRetractionFamily R V R') : ScalarRetractionFamily D V D' := by
  have h_loc_4065 := (hV.theta_law_of_scalar_retraction_1 (theta_transformation_from_retraction h) (theta_transformation_from_retraction h')).symm
  have h_loc_3782 := h.theta_law_of_scalar_retraction_1 h_loc_4065 hV.1
  have h_loc_17824 := (h'.theta_law_of_scalar_retraction_1 h.1 (h.theta_law_of_scalar_retraction_1 (theta_transformation_from_retraction h').symm
    (theta_transformation_from_retraction hV).symm).symm).symm
  have h_loc_1948 := (h'.theta_law_of_scalar_retraction_1 h_loc_4065 (theta_law_of_scalar_retraction hV)).symm
  have lin : ∀ U, theta_transformation_law P U → theta_transformation_law D U → theta_transformation_law V U → theta_transformation_law D' U →
      has_line_deriv_at_pairing D' U = has_line_deriv_at_pairing D U + has_line_deriv_at_pairing V U := fun U hP hD hV' hD' => by
    have hR := h.local_sections_of_radial_contraction hP hD
    linarith [hV.has_line_deriv_at_pairing hR hV', h.has_line_deriv_at_pairing hP hD, h'.has_line_deriv_at_pairing hP hD']
  exact scalar_retraction_of_pairing_add h_loc_3782 h_loc_17824 h_loc_1948 (lin D h.1 D.theta_transformation_refl h_loc_3782.symm h_loc_17824.symm)
    (lin V h_loc_4065 h_loc_3782 V.theta_transformation_refl h_loc_1948.symm)
    (lin D' h'.1 h_loc_17824 h_loc_1948 D'.theta_transformation_refl)
private theorem tendsto_bilinear_form_1 {E : Type*} [MetricSpace E] [MetricCone E] [Had_100 E] {x y : ℕ → E}
    {x' y' : E} (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => matrix_family_bilinear_form (x n) (y n)) atTop (𝓝 (matrix_family_bilinear_form x' y')) := by
  simpa only [Function.comp_def] using (continuous_bilinear_form_1.tendsto (x', y')).comp (hx.prodMk_nhds hy)
private theorem tendsto_cone_add {E : Type*} [MetricSpace E] [MetricCone E] [Had_100 E] {x y : ℕ → E}
    {x' y' : E} (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) := by
  simpa only [Function.comp_def] using
    (MetricCone.continuous_pair_add.tendsto (x', y')).comp (hx.prodMk_nhds hy)
def TwoPointTestFunction (A : ℕ → EquivariantVectorCovectorFamily a) (B : EquivariantVectorCovectorFamily a) : Prop :=
  Tendsto (fun n => (A n).f 0) atTop (𝓝 (B.f 0)) ∧ Tendsto (fun n => (A n).h 0) atTop (𝓝 (B.h 0))
theorem filtration_map_preserves_constants (B : EquivariantVectorCovectorFamily a) : TwoPointTestFunction (fun _ => B) B := ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem TwoPointTestFunction.has_line_deriv_at_pairing {A : ℕ → EquivariantVectorCovectorFamily a} (h : TwoPointTestFunction A B) (W : EquivariantVectorCovectorFamily a) :
    Tendsto (fun n => has_line_deriv_at_pairing (A n) W) atTop (𝓝 (has_line_deriv_at_pairing B W)) := tendsto_bilinear_form_1 h.1 tendsto_const_nhds
theorem TwoPointTestFunction.tendsto_self_pairing {A : ℕ → EquivariantVectorCovectorFamily a} (h : TwoPointTestFunction A B) :
    Tendsto (fun n => EquivariantVectorCovectorFamily.has_line_deriv_at_pairing (A n) (A n)) atTop (𝓝 (EquivariantVectorCovectorFamily.has_line_deriv_at_pairing B B)) := tendsto_bilinear_form_1 h.1 h.1
theorem TwoPointTestFunction.shift {A : ℕ → EquivariantVectorCovectorFamily a} (h : TwoPointTestFunction A B) (k : ℕ) : TwoPointTestFunction (fun n => A (n + k)) B :=
  ⟨h.1.comp (tendsto_add_atTop_nat k), h.2.comp (tendsto_add_atTop_nat k)⟩
theorem projective_generator_scaling {c : ℕ → ℝ≥0} {c' : ℝ≥0} {A : ℕ → EquivariantVectorCovectorFamily a} (hc : Tendsto c atTop (𝓝 c'))
    (h : TwoPointTestFunction A B) : TwoPointTestFunction (fun n => c n • A n) (c' • B) :=
  ⟨(MetricCone.continuous_smul_apply.tendsto _).comp (hc.prodMk_nhds h.1),
    (MetricCone.continuous_smul_apply.tendsto _).comp (hc.prodMk_nhds h.2)⟩
theorem two_point_test_of_pair {X Y Z : ℕ → EquivariantVectorCovectorFamily a} {X' Y' Z' : EquivariantVectorCovectorFamily a} (h : ∀ n, ScalarRetractionFamily (X n) (Y n) (Z n))
    (h' : ScalarRetractionFamily X' Y' Z') (hX : TwoPointTestFunction X X') (hY : TwoPointTestFunction Y Y') : TwoPointTestFunction Z Z' := by
  rw [TwoPointTestFunction, h'.2.1, h'.2.2]
  exact ⟨(tendsto_cone_add hX.1 hY.1).congr fun n => (h n).2.1.symm,
    (tendsto_cone_add hX.2 hY.2).congr fun n => (h n).2.2.symm⟩
theorem limit_preserves_order {X Y : ℕ → EquivariantVectorCovectorFamily a} {X' Y' : EquivariantVectorCovectorFamily a} (h : ∀ᶠ n in atTop, Le (X n) (Y n))
    (h_loc_12064 : ∀ m n, theta_transformation_law (X m) (X n)) (hXY : ∀ m n, theta_transformation_law (X m) (Y n))
    (h_loc_7458 : ∀ m n, theta_transformation_law (Y m) (Y n)) (hX : TwoPointTestFunction X X') (hY : TwoPointTestFunction Y Y') : Le X' Y' := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  exact Le.equivariant_family_limit (X := fun n => X (n + N)) (Y := fun n => Y (n + N))
    (fun n => hN _ (Nat.le_add_left N n)) (fun _ _ => h_loc_12064 _ _) (fun _ _ => hXY _ _)
    (fun _ _ => h_loc_7458 _ _) (hX.shift N) (hY.shift N)
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem pairing_difference_identity {R D π : EquivariantVectorCovectorFamily a} (hX : ScalarRetractionFamily R D X) (hA : ScalarRetractionFamily R C A) (h_loc_12507 : theta_transformation_law X A)
    (hR : theta_transformation_law R π) (h_loc_13240 : theta_transformation_law X π) (h_arg_14526 : theta_transformation_law A π) :
    compatible_submonoid X A π ≤ (has_line_deriv_at_pairing X π - has_line_deriv_at_pairing A π) / 2 + has_line_deriv_at_pairing C π := by
  have hRA := (theta_transformation_from_retraction hA).symm
  have hDA := hX.theta_law_of_scalar_retraction_1 hRA h_loc_12507
  have h_loc_9478 := hX.theta_law_of_scalar_retraction_1 hR h_loc_13240; have h_loc_722 := hA.theta_law_of_scalar_retraction_1 hR h_arg_14526
  have sub := compatible_submonoid_subadditive hX (scalar_retraction_zero hDA.symm) hRA (theta_transformation_smul hX.1 0) hDA
    (theta_transformation_smul D.theta_transformation_refl 0) π
  rw [compatible_submonoid_comm R A, compatible_submonoid_eq_half_pairing hA h_loc_722, compatible_submonoid_eq_half_pairing (scalar_retraction_zero D.theta_transformation_refl).symm h_loc_9478] at sub
  linarith [hX.has_line_deriv_at_pairing hR h_loc_9478, hA.has_line_deriv_at_pairing hR h_loc_722]
theorem square_eq_scaled_self_pairing (h : A.equivariant_pair_condition) : A.S ^ 2 = (p - 1) ^ 2 * has_line_deriv_at_pairing A A / 2 := by
  classical
  have e := A.theta_transformation_refl.pairing_modulus_eq_ite OnePoint.infty OnePoint.infty
  rw [ite_eq_left rfl, pairing_self_eq_norm_sq] at e
  rw [show A.S = _ from h, mul_pow, e]; ring
theorem pairing_le_self_pairings [IsAlgClosed K] (hM : M.paired_integrals_eq_diagonal = 1) {P R : EquivariantVectorCovectorFamily a} (hP : P.equivariant_pair_condition)
    (hR : R.equivariant_pair_condition) (h : theta_transformation_law P R) : (p + 1) * has_line_deriv_at_pairing P R ≤ p * has_line_deriv_at_pairing P P + has_line_deriv_at_pairing R R := by
  have le : P.S ^ 2 ≤ field_tower_derivation_property_of_uniformity P R ^ 2 := pow_le_pow_left₀ (matrix_norm_nonneg _) (torsion_subspace_bound hM P hR) 2
  rw [square_eq_scaled_self_pairing hP, pairing_quadratic_formula h, ← tendsto_self_pairing, ← tendsto_self_pairing] at le
  linear_combination (1 / 2 : ℝ) * le
end Ari_102.PrimeLocalAnalysis.LocalIntegration_2
