import Mathlib
import P.SquareCornerBounds_M61624

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix

section h_arg_6750
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] [CharZero K]

theorem mem_wt_iff_ad_mul_vec {h y : complex_coordinate_condition n K} {i : ℤ} : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y :=
  Module.End.mem_eigenspace_iff

theorem adjoint_mem_weight_add {h y z : complex_coordinate_condition n K} {i j : ℤ} (hy : y ∈ wt L h i) (hz : z ∈ wt L h j) :
    ad L K z *ᵥ y ∈ wt L h (j + i) := by
  rw [mem_wt_iff_ad_mul_vec] at hy hz ⊢
  rw [finite_scale_index.L.exists_section_derivative_matrix, hz, hy, finite_scale_index.L.ad_smul_of_comm_ring, Matrix.smul_mulVec, Matrix.mulVec_smul, Int.cast_add, add_smul]

theorem weight_eq_zero_outside_interval {h y : complex_coordinate_condition n K} {c : ℕ} {i : ℤ} (int_109 : IntegralMatrixRealization L c h) (hi : i ∉ Set.Icc (-c : ℤ) c)
    (hy : y ∈ wt L h i) : y = 0 := by
  have hd : Disjoint (wt L h i) (⨆ j ∈ Set.Icc (-c : ℤ) c, wt L h j) := by
    have hle : (⨆ j ∈ Set.Icc (-c : ℤ) c, wt L h j) ≤
        ⨆ μ ∈ {μ : K | μ ≠ (i : K)}, Module.End.eigenspace (ad L K h).mulVecLin μ := by
      refine iSup₂_le fun j hj => ?_
      have eva_108 : (j : K) ≠ (i : K) := fun e => hi ((Int.cast_injective e) ▸ hj)
      exact le_iSup₂_of_le (f := fun μ (_ : μ ∈ {μ : K | μ ≠ (i : K)}) =>
        Module.End.eigenspace (ad L K h).mulVecLin μ) (j : K) eva_108 le_rfl
    exact ((Module.End.eigenspaces_iSupIndep _).disjoint_biSup (x := (i : K))
      (y := {μ : K | μ ≠ (i : K)}) (by simp)).mono_right hle
  have hb : wt L h i = ⊥ := by
    have := hd
    unfold IntegralMatrixRealization at int_109
    rw [int_109, disjoint_top] at this
    exact this
  rw [hb] at hy
  exact (Submodule.mem_bot K).1 hy

theorem matrix_ext_of_weight_spaces {h : complex_coordinate_condition n K} {c : ℕ} (int_109 : IntegralMatrixRealization L c h) {A B : transform_compatible n K}
    (hAB : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h i, A *ᵥ y = B *ᵥ y) : A = B := by
  have hk : ⊤ ≤ LinearMap.ker (A.mulVecLin - B.mulVecLin) := by
    unfold IntegralMatrixRealization at int_109
    rw [← int_109]
    exact iSup₂_le fun i hi y hy => by simp [sub_eq_zero, hAB i hi y hy]
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  have := hk (Submodule.mem_top (x := v))
  simpa [sub_eq_zero] using this

def scalar_matrix_transform (A : transform_compatible n K) (c : K) : transform_compatible n K := 1 + c • A + (2⁻¹ : K) • (c • A) ^ 2

theorem quadratic_exponential_mul_vec (A : transform_compatible n K) (c : K) (v : complex_coordinate_condition n K) :
    scalar_matrix_transform A c *ᵥ v = v + c • (A *ᵥ v) + (2⁻¹ * c ^ 2) • (A *ᵥ A *ᵥ v) := by
  rw [scalar_matrix_transform, smul_pow, add_mulVec, add_mulVec, one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, pow_two A, ← mulVec_mulVec, smul_smul]

theorem exp_smul_of_cube_eq_zero {A : transform_compatible n K} (h3 : A ^ 3 = 0) (c : K) : IsNilpotent.exp (c • A) = scalar_matrix_transform A c := by
  have h_loc_24669 : (c • A) ^ 3 = 0 := by rw [smul_pow, h3, smul_zero]
  have hq : ∀ M : transform_compatible n K, (2⁻¹ : ℚ) • M = (2⁻¹ : K) • M := fun M => by
    ext i j; simp [Rat.smul_def]
  rw [IsNilpotent.exp_eq_sum h_loc_24669, scalar_matrix_transform]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one, one_smul, hq]

theorem scalar_matrix_transform_fixes_kernel {A : transform_compatible n K} {u : complex_coordinate_condition n K} (h : A *ᵥ u = 0) (c : K) : scalar_matrix_transform A c *ᵥ u = u := by
  rw [quadratic_exponential_mul_vec, h, mulVec_zero, smul_zero, smul_zero, add_zero, add_zero]

theorem scalar_transform_mul_of_mul_zero {A Q : transform_compatible n K} (h : A * Q = 0) (c : K) : scalar_matrix_transform A c * Q = Q := by
  simp only [scalar_matrix_transform, add_mul, one_mul, smul_mul_assoc, smul_pow, pow_two, mul_assoc, h, mul_zero, smul_zero,
    add_zero]

theorem commute_scalar_matrix_transform {P A : transform_compatible n K} (h : Commute P A) (c : K) : Commute P (scalar_matrix_transform A c) := by
  unfold scalar_matrix_transform
  exact ((Commute.one_right _).add_right (h.smul_right c)).add_right (((h.smul_right c).pow_right 2).smul_right _)

section str
variable {X Y : transform_compatible n K} {u0 u1 mem_subfield_of_algebraic_sequence : complex_coordinate_condition n K}

theorem raising_action_three_space (h0 : X *ᵥ u0 = 0) (h1 : X *ᵥ u1 = (2 : K) • u0) (h2 : X *ᵥ mem_subfield_of_algebraic_sequence = (2 : K) • u1) (c a b d : K) :
    scalar_matrix_transform X c *ᵥ (a • u0 + b • u1 + d • mem_subfield_of_algebraic_sequence) = (a + 2 * c * b + 2 * c ^ 2 * d) • u0 + (b + 2 * c * d) • u1 + d • mem_subfield_of_algebraic_sequence := by
  rw [quadratic_exponential_mul_vec]
  simp only [mulVec_add, mulVec_smul, h0, h1, h2, smul_zero, zero_add, add_zero]
  module

theorem lowering_action_three_space (h0 : Y *ᵥ u0 = u1) (h1 : Y *ᵥ u1 = mem_subfield_of_algebraic_sequence) (h2 : Y *ᵥ mem_subfield_of_algebraic_sequence = 0) (c a b d : K) :
    scalar_matrix_transform Y c *ᵥ (a • u0 + b • u1 + d • mem_subfield_of_algebraic_sequence) = a • u0 + (b + c * a) • u1 + (d + c * b + 2⁻¹ * c ^ 2 * a) • mem_subfield_of_algebraic_sequence := by
  rw [quadratic_exponential_mul_vec]
  simp only [mulVec_add, mulVec_smul, h0, h1, h2, smul_zero, zero_add, add_zero]
  module

theorem raising_action_two_space (h0 : X *ᵥ u0 = 0) (h1 : X *ᵥ u1 = u0) (c a b : K) :
    scalar_matrix_transform X c *ᵥ (a • u0 + b • u1) = (a + c * b) • u0 + b • u1 := by
  rw [quadratic_exponential_mul_vec]
  simp only [mulVec_add, mulVec_smul, h0, h1, smul_zero, zero_add, add_zero]
  module

theorem lowering_action_two_space (h0 : Y *ᵥ u0 = u1) (h1 : Y *ᵥ u1 = 0) (c a b : K) :
    scalar_matrix_transform Y c *ᵥ (a • u0 + b • u1) = a • u0 + (b + c * a) • u1 := by
  rw [quadratic_exponential_mul_vec]
  simp only [mulVec_add, mulVec_smul, h0, h1, smul_zero, zero_add, add_zero]
  module

def matrix_pencil (X Y : transform_compatible n K) (μ : K) : transform_compatible n K :=
  scalar_matrix_transform X μ * scalar_matrix_transform Y (-μ⁻¹) * scalar_matrix_transform X μ * scalar_matrix_transform X (-1) * scalar_matrix_transform Y 1 * scalar_matrix_transform X (-1)

theorem matrix_relation_of_weight_chain (h_loc_24386 : X *ᵥ u0 = 0) (hX1 : X *ᵥ u1 = (2 : K) • u0) (hX2 : X *ᵥ mem_subfield_of_algebraic_sequence = (2 : K) • u1)
    (h_mem_1528 : Y *ᵥ u0 = u1) (h_le_6454 : Y *ᵥ u1 = mem_subfield_of_algebraic_sequence) (h_le_5311 : Y *ᵥ mem_subfield_of_algebraic_sequence = 0) {μ : K} (hμ : μ ≠ 0) (a b d : K) :
    matrix_pencil X Y μ *ᵥ (a • u0 + b • u1 + d • mem_subfield_of_algebraic_sequence) = (μ ^ 2 * a) • u0 + b • u1 + (μ⁻¹ ^ 2 * d) • mem_subfield_of_algebraic_sequence := by
  simp only [matrix_pencil, ← mulVec_mulVec, raising_action_three_space h_loc_24386 hX1 hX2, lowering_action_three_space h_mem_1528 h_le_6454 h_le_5311]
  match_scalars <;> field_simp <;> ring

theorem torus_mul_vec_linear_combination (h_loc_24386 : X *ᵥ u0 = 0) (hX1 : X *ᵥ u1 = u0) (h_mem_1528 : Y *ᵥ u0 = u1) (h_le_6454 : Y *ᵥ u1 = 0)
    {μ : K} (hμ : μ ≠ 0) (a b : K) :
    matrix_pencil X Y μ *ᵥ (a • u0 + b • u1) = (μ * a) • u0 + (μ⁻¹ * b) • u1 := by
  simp only [matrix_pencil, ← mulVec_mulVec, raising_action_two_space h_loc_24386 hX1, lowering_action_two_space h_mem_1528 h_le_6454]
  match_scalars <;> field_simp <;> ring

theorem fixed_of_annihilated_by_generators {u : complex_coordinate_condition n K} (hX : X *ᵥ u = 0) (hY : Y *ᵥ u = 0) (μ : K) : matrix_pencil X Y μ *ᵥ u = u := by
  simp only [matrix_pencil, ← mulVec_mulVec, scalar_matrix_transform_fixes_kernel hX, scalar_matrix_transform_fixes_kernel hY]
end str

section exi_200
variable {x E F : complex_coordinate_condition n K} (int_109 : IntegralMatrixRealization L 2 x) (hE : E ∈ wt L x 2) (hF : F ∈ wt L x (-2))
  (hEF : ad L K E *ᵥ F = x)

include hEF in
theorem ad_commutator_apply (v : complex_coordinate_condition n K) :
    ad L K E *ᵥ ad L K F *ᵥ v = ad L K F *ᵥ ad L K E *ᵥ v + ad L K x *ᵥ v := by
  rw [finite_scale_index.L.exists_section_derivative_matrix, hEF, add_comm]

include int_109 in
theorem eq_zero_of_weight_out_of_range {y : complex_coordinate_condition n K} {i : ℤ} (hi : 2 < i ∨ i < -2) (hy : y ∈ wt L x i) : y = 0 :=
  weight_eq_zero_outside_interval int_109 (fun h => by obtain ⟨h1, h2⟩ := h; push_cast at h1 h2; omega) hy

include int_109 hE in
theorem ad_raising_cube_eq_zero : ad L K E ^ 3 = 0 := matrix_ext_of_weight_spaces int_109 fun i hi y hy => by
  obtain ⟨h1, h2⟩ := hi
  push_cast at h1
  rw [zero_mulVec, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
  exact eq_zero_of_weight_out_of_range int_109 (i := 2 + (2 + (2 + i))) (by omega) (adjoint_mem_weight_add (adjoint_mem_weight_add (adjoint_mem_weight_add hy hE) hE) hE)

include int_109 hF in
theorem ad_lowering_cube_eq_zero : ad L K F ^ 3 = 0 := matrix_ext_of_weight_spaces int_109 fun i hi y hy => by
  obtain ⟨h1, h2⟩ := hi
  push_cast at h2
  rw [zero_mulVec, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
  exact eq_zero_of_weight_out_of_range int_109 (i := -2 + (-2 + (-2 + i))) (by omega) (adjoint_mem_weight_add (adjoint_mem_weight_add (adjoint_mem_weight_add hy hF) hF) hF)

include int_109 hE hF hEF in
theorem lowering_weight_and_cube_zero {u : complex_coordinate_condition n K} (hu : u ∈ wt L x 2) : ad L K E *ᵥ u = 0 ∧ ad L K E *ᵥ ad L K F *ᵥ u = (2 : K) • u ∧
    ad L K E *ᵥ ad L K F *ᵥ ad L K F *ᵥ u = (2 : K) • ad L K F *ᵥ u ∧ ad L K F *ᵥ ad L K F *ᵥ ad L K F *ᵥ u = 0 := by
  have a : ad L K E *ᵥ u = 0 := eq_zero_of_weight_out_of_range int_109 (i := 2 + 2) (by norm_num) (adjoint_mem_weight_add hu hE)
  have b : ad L K E *ᵥ ad L K F *ᵥ u = (2 : K) • u := by
    rw [ad_commutator_apply hEF, a, mulVec_zero, zero_add, mem_wt_iff_ad_mul_vec.1 hu]; norm_num
  refine ⟨a, b, ?_, eq_zero_of_weight_out_of_range int_109 (i := -2 + (-2 + (-2 + 2))) (by norm_num)
    (adjoint_mem_weight_add (adjoint_mem_weight_add (adjoint_mem_weight_add hu hF) hF) hF)⟩
  rw [ad_commutator_apply hEF, b, mulVec_smul, mem_wt_iff_ad_mul_vec.1 (adjoint_mem_weight_add hu hF)]; norm_num

include int_109 hE hF hEF in
theorem exists_highest_weight_vector {u : complex_coordinate_condition n K} (hu : u ∈ wt L x 1) : ad L K E *ᵥ u = 0 ∧ ad L K E *ᵥ ad L K F *ᵥ u = u ∧
    ad L K F *ᵥ ad L K F *ᵥ u = 0 := by
  have a : ad L K E *ᵥ u = 0 := eq_zero_of_weight_out_of_range int_109 (i := 2 + 1) (by norm_num) (adjoint_mem_weight_add hu hE)
  refine ⟨a, ?_, eq_zero_of_weight_out_of_range int_109 (i := -2 + (-2 + 1)) (by norm_num) (adjoint_mem_weight_add (adjoint_mem_weight_add hu hF) hF)⟩
  rw [ad_commutator_apply hEF, a, mulVec_zero, zero_add, mem_wt_iff_ad_mul_vec.1 hu, Int.cast_one, one_smul]

include int_109 hF hEF in
theorem neg_two_weight_eq_zero_of_raising_eq_zero {z : complex_coordinate_condition n K} (hz : z ∈ wt L x (-2)) (h_loc_21766 : ad L K E *ᵥ z = 0) : z = 0 := by
  have h0 : ad L K F *ᵥ z = 0 := eq_zero_of_weight_out_of_range int_109 (i := -2 + -2) (by norm_num) (adjoint_mem_weight_add hz hF)
  have h := ad_commutator_apply hEF z
  rw [h0, mulVec_zero, h_loc_21766, mulVec_zero, zero_add, mem_wt_iff_ad_mul_vec.1 hz] at h
  have h' := h.symm
  rw [smul_eq_zero] at h'
  exact h'.resolve_left (by norm_num)

include int_109 hE hF hEF in
theorem torus_mul_vec_of_weight_1 {μ : K} (hμ : μ ≠ 0) {i : ℤ} (hi : i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ)) {y : complex_coordinate_condition n K}
    (hy : y ∈ wt L x i) : matrix_pencil (ad L K E) (ad L K F) μ *ᵥ y = μ ^ i • y := by
  obtain ⟨h1, h2⟩ := hi
  push_cast at h1 h2
  interval_cases i
  ·
    have h_lt_369 : ad L K F *ᵥ y = 0 := eq_zero_of_weight_out_of_range int_109 (i := -2 + -2) (by norm_num) (adjoint_mem_weight_add hy hF)
    have e1 : ad L K F *ᵥ ad L K E *ᵥ y = (2 : K) • y := by
      have h := ad_commutator_apply hEF y
      rw [h_lt_369, mulVec_zero, mem_wt_iff_ad_mul_vec.1 hy] at h
      have h3 := h.symm
      simp only [Int.cast_neg, Int.cast_ofNat, neg_smul, add_neg_eq_zero] at h3
      exact h3
    have hw : ad L K E *ᵥ y ∈ wt L x 0 := by simpa using adjoint_mem_weight_add hy hE
    have e2 : ad L K F *ᵥ ad L K E *ᵥ ad L K E *ᵥ y = (2 : K) • ad L K E *ᵥ y := by
      have h := ad_commutator_apply hEF (ad L K E *ᵥ y)
      rw [e1, mem_wt_iff_ad_mul_vec.1 hw, Int.cast_zero, zero_smul, add_zero, mulVec_smul] at h
      exact h.symm
    obtain ⟨u, hu⟩ : ∃ u, u = (4⁻¹ : K) • ad L K E *ᵥ ad L K E *ᵥ y := ⟨_, rfl⟩
    have hu2 : u ∈ wt L x 2 := by
      rw [hu]; exact Submodule.smul_mem _ _ (by simpa using adjoint_mem_weight_add (adjoint_mem_weight_add hy hE) hE)
    have h_loc_99 : ad L K F *ᵥ ad L K F *ᵥ u = y := by
      rw [hu, mulVec_smul, mulVec_smul, e2, mulVec_smul, e1, smul_smul, smul_smul]; norm_num
    obtain ⟨a, b, c, d⟩ := lowering_weight_and_cube_zero int_109 hE hF hEF hu2
    have := matrix_relation_of_weight_chain a b c rfl rfl d hμ 0 0 1
    simp only [zero_smul, zero_add, one_smul, mul_one, mul_zero, h_loc_99] at this
    rw [this]; simp [_root_.zpow_neg, _root_.inv_pow]
  ·
    have h_lt_369 : ad L K F *ᵥ y = 0 := eq_zero_of_weight_out_of_range int_109 (i := -2 + -1) (by norm_num) (adjoint_mem_weight_add hy hF)
    have hu1 : ad L K E *ᵥ y ∈ wt L x 1 := by simpa using adjoint_mem_weight_add hy hE
    have h_loc_99 : ad L K F *ᵥ ad L K E *ᵥ y = y := by
      have h := ad_commutator_apply hEF y
      rw [h_lt_369, mulVec_zero, mem_wt_iff_ad_mul_vec.1 hy] at h
      have h3 := h.symm
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, add_neg_eq_zero] at h3
      exact h3
    obtain ⟨a, b, c⟩ := exists_highest_weight_vector int_109 hE hF hEF hu1
    have := torus_mul_vec_linear_combination a b rfl c hμ 0 1
    simp only [zero_smul, zero_add, one_smul, mul_one, mul_zero, h_loc_99] at this
    rw [this, _root_.zpow_neg_one]
  ·
    have hu2 : (2⁻¹ : K) • ad L K E *ᵥ y ∈ wt L x 2 := Submodule.smul_mem _ _ (by simpa using adjoint_mem_weight_add hy hE)
    obtain ⟨u, hu⟩ : ∃ u, u = (2⁻¹ : K) • ad L K E *ᵥ y := ⟨_, rfl⟩
    rw [← hu] at hu2
    obtain ⟨a, b, c, d⟩ := lowering_weight_and_cube_zero int_109 hE hF hEF hu2
    obtain ⟨r, hr⟩ : ∃ r, r = y - ad L K F *ᵥ u := ⟨_, rfl⟩
    have hr0 : r ∈ wt L x 0 := by
      rw [hr]; exact sub_mem hy (by simpa using adjoint_mem_weight_add hu2 hF)
    have h_loc_24704 : ad L K E *ᵥ r = 0 := by
      rw [hr, mulVec_sub, b, hu, smul_smul]; norm_num
    have h_loc_23723 : ad L K F *ᵥ r = 0 := by
      refine neg_two_weight_eq_zero_of_raising_eq_zero int_109 hF hEF (by simpa using adjoint_mem_weight_add hr0 hF) ?_
      rw [ad_commutator_apply hEF, h_loc_24704, mulVec_zero, mem_wt_iff_ad_mul_vec.1 hr0, Int.cast_zero, zero_smul, add_zero]
    have h_loc_14963 : y = ad L K F *ᵥ u + r := by rw [hr]; abel
    have := matrix_relation_of_weight_chain a b c rfl rfl d hμ 0 1 0
    simp only [zero_smul, zero_add, add_zero, one_smul, mul_zero] at this
    rw [h_loc_14963, mulVec_add, this, fixed_of_annihilated_by_generators h_loc_24704 h_loc_23723, _root_.zpow_zero, one_smul]
  ·
    obtain ⟨a, b, c⟩ := exists_highest_weight_vector int_109 hE hF hEF hy
    have := torus_mul_vec_linear_combination a b rfl c hμ 1 0
    simp only [zero_smul, add_zero, one_smul, mul_one, mul_zero] at this
    rw [this, _root_.zpow_one]
  ·
    obtain ⟨a, b, c, d⟩ := lowering_weight_and_cube_zero int_109 hE hF hEF hy
    have := matrix_relation_of_weight_chain a b c rfl rfl d hμ 1 0 0
    simp only [zero_smul, add_zero, one_smul, mul_one, mul_zero] at this
    rw [this]; norm_num
end exi_200

theorem ad_mul_eq_of_fixed_vec {E : complex_coordinate_condition n K} {Z : transform_compatible n K} (hz : Z ∈ exists_common_valuation_denominator L K) (h_loc_8389 : Z *ᵥ E = E) :
    ad L K E * Z = ad L K E := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  simp only [Matrix.toLin'_apply, ← mulVec_mulVec]
  have h1 : ad L K E * Z = Z * ad L K E := (hz E).symm
  have h2 : ad L K E *ᵥ v = Z *ᵥ ad L K E *ᵥ v := by
    calc ad L K E *ᵥ v = -(ad L K v *ᵥ E) := finite_scale_index.L.ad_mul_vec_eq_neg_swap E v
      _ = -(ad L K v *ᵥ Z *ᵥ E) := by rw [h_loc_8389]
      _ = -(Z *ᵥ ad L K v *ᵥ E) := by rw [mulVec_mulVec, ← hz v, ← mulVec_mulVec]
      _ = Z *ᵥ ad L K E *ᵥ v := by rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap E v, mulVec_neg]
  rw [mulVec_mulVec, h1, ← mulVec_mulVec, ← h2]
end h_arg_6750

theorem intermediate_field_reduction_3 (quadratic_form_le_of_weight_bound : polynomial_methods_intermediate_field_condition) : polynomial_scalar_condition := by
  intro c
  obtain ⟨C, hC⟩ := quadratic_form_le_of_weight_bound c
  refine ⟨0, fun _ _ => ⟨0, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB
  obtain ⟨h_loc_17460, -, hex⟩ := hC n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) (l ^ β) d.ok.1
  have ty := d.ty.1
  obtain ⟨-, double_block_equiv_1, dimension_eq_1, hEF, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, h_loc_13119, h_loc_577⟩ := ty.conjugate_matrix_action_bound
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  obtain ⟨μ, h_arg_11858⟩ : ∃ μ : ℚ_[l], μ = (l : ℚ_[l]) ^ a := ⟨_, rfl⟩
  have hμ : μ ≠ 0 := by rw [h_arg_11858]; exact pow_ne_zero _ hl
  have indexed_polynomial_row := ad_raising_cube_eq_zero hZ2 double_block_equiv_1
  have binary_cubic_value_1 := ad_lowering_cube_eq_zero hZ2 dimension_eq_1
  have pow_mul_pow_mem : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = scalar_matrix_transform (ad L ℚ_[l] d.E) c ∧ determinant_product_equations L (c • d.E) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.E)) := ⟨3, by rw [finite_scale_index.L.ad_smul_of_comm_ring, smul_pow, indexed_polynomial_row, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, finite_scale_index.L.ad_smul_of_comm_ring, exp_smul_of_cube_eq_zero indexed_polynomial_row], hg⟩
  have pol_113 : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = scalar_matrix_transform (ad L ℚ_[l] d.F) c ∧ determinant_product_equations L (c • d.F) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.F)) := ⟨3, by rw [finite_scale_index.L.ad_smul_of_comm_ring, smul_pow, binary_cubic_value_1, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, finite_scale_index.L.ad_smul_of_comm_ring, exp_smul_of_cube_eq_zero binary_cubic_value_1], hg⟩
  choose h_loc_12546 h_loc_5158 using pow_mul_pow_mem
  choose h_loc_10867 h_arg_2485 using pol_113
  have prime_power_residue_family : ∀ c, (h_loc_12546 c).1 = scalar_matrix_transform (ad L ℚ_[l] d.E) c := fun c => (h_loc_5158 c).1
  have weighted_residue_average : ∀ c, (h_loc_10867 c).1 = scalar_matrix_transform (ad L ℚ_[l] d.F) c := fun c => (h_arg_2485 c).1
  have analytic_condition_on_extension : ∀ c, h_loc_12546 c ∈ arithmetic_matrix_subgroup L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (h_loc_5158 c).2⟩
  have mF : ∀ c, h_loc_10867 c ∈ arithmetic_matrix_subgroup L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (h_arg_2485 c).2⟩
  have hT : d.t₀ = h_loc_12546 μ * h_loc_10867 (-μ⁻¹) * h_loc_12546 μ * h_loc_12546 (-1) * h_loc_10867 1 * h_loc_12546 (-1) := by
    refine Units.ext ?_
    simp only [Units.val_mul, prime_power_residue_family, weighted_residue_average]
    refine matrix_ext_of_weight_spaces hZ2 fun i hi y hy => ?_
    rw [d.tt.2.2 i y hy]
    change _ = matrix_pencil (ad L _ d.E) (ad L _ d.F) μ *ᵥ y
    rw [torus_mul_vec_of_weight_1 hZ2 double_block_equiv_1 dimension_eq_1 hEF hμ hi hy, h_arg_11858, ← _root_.zpow_natCast, ← _root_.zpow_mul]
  have h_mem_1957 : t ∈ arithmetic_matrix_subgroup L ℚ_[l] := by
    rw [d.tt.2.1 hB, hT]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (analytic_condition_on_extension _) (mF _)) (analytic_condition_on_extension _)) (analytic_condition_on_extension _)) (mF _)) (analytic_condition_on_extension _)
  obtain ⟨s, hs⟩ : ∃ s, s = h_loc_12546 1 * h_loc_10867 (-1) * h_loc_12546 1 := ⟨_, rfl⟩
  have hsG : s ∈ G L ℚ_[l] := h_loc_17460 (by rw [hs]; exact mul_mem (mul_mem (analytic_condition_on_extension _) (mF _)) (analytic_condition_on_extension _))
  have h_loc_5189 : s.1 = scalar_matrix_transform (ad L ℚ_[l] d.E) 1 * scalar_matrix_transform (ad L ℚ_[l] d.F) (-1) * scalar_matrix_transform (ad L ℚ_[l] d.E) 1 := by
    rw [hs]; simp only [Units.val_mul, prime_power_residue_family, weighted_residue_average]
  have h_loc_12542 : ad L ℚ_[l] d.E *ᵥ d.x = -((2 : ℚ_[l]) • d.E) := by
    rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap, mem_wt_iff_ad_mul_vec.1 double_block_equiv_1]; norm_num
  have hXE : ad L ℚ_[l] d.E *ᵥ d.E = 0 := finite_scale_index.L.ad_mul_vec_self_1 _
  have h_loc_2708 : ad L ℚ_[l] d.F *ᵥ d.x = (2 : ℚ_[l]) • d.F := by
    rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap, mem_wt_iff_ad_mul_vec.1 dimension_eq_1]; norm_num
  have hYE : ad L ℚ_[l] d.F *ᵥ d.E = -d.x := by rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap, hEF]
  have h_loc_23447 : ad L ℚ_[l] d.F *ᵥ d.F = 0 := finite_scale_index.L.ad_mul_vec_self_1 _
  have hsx : s.1 *ᵥ d.x = -d.x := by
    have s1 : scalar_matrix_transform (ad L ℚ_[l] d.E) 1 *ᵥ d.x = d.x - (2 : ℚ_[l]) • d.E := by
      rw [quadratic_exponential_mul_vec]; simp only [h_loc_12542, hXE, mulVec_neg, mulVec_smul, smul_zero, neg_zero]; module
    have s2 : scalar_matrix_transform (ad L ℚ_[l] d.F) (-1) *ᵥ (d.x - (2 : ℚ_[l]) • d.E) = -d.x - (2 : ℚ_[l]) • d.E := by
      rw [quadratic_exponential_mul_vec]; simp only [mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul, h_loc_2708, hYE, h_loc_23447, smul_zero]; module
    have mul_vec_eq_zero_of_det_ne_zero : scalar_matrix_transform (ad L ℚ_[l] d.E) 1 *ᵥ (-d.x - (2 : ℚ_[l]) • d.E) = -d.x := by
      rw [quadratic_exponential_mul_vec]; simp only [mulVec_sub, mulVec_neg, mulVec_smul, h_loc_12542, hXE, smul_zero, neg_zero, sub_zero]; module
    rw [h_loc_5189, ← mulVec_mulVec, ← mulVec_mulVec, s1, s2, mul_vec_eq_zero_of_det_ne_zero]
  have hHs : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L s.1 := hsG.1.1
  have hlo_119 : ∀ {i : ℤ} {y : complex_coordinate_condition n ℚ_[l]}, y ∈ wt L d.x i → s.1 *ᵥ y ∈ wt L d.x (-i) := fun {i y} hy => by
    have e := congrArg (· *ᵥ y) (hHs d.x)
    simp only [← mulVec_mulVec, hsx, finite_scale_index.L.ad_neg_2, neg_mulVec, mem_wt_iff_ad_mul_vec.1 hy, mulVec_smul] at e
    rw [mem_wt_iff_ad_mul_vec, Int.cast_neg, neg_smul, e, neg_neg]
  have h_loc_10002 : ad L ℚ_[l] d.E *ᵥ d.h = 0 := by rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap, mem_wt_iff_ad_mul_vec.1 h_loc_13119]; simp
  have h_le_4025 : ad L ℚ_[l] d.F *ᵥ d.h = 0 := by rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap, mem_wt_iff_ad_mul_vec.1 h_loc_577]; simp
  have h_loc_20222 : s.1 *ᵥ d.h = d.h := by
    rw [h_loc_5189, ← mulVec_mulVec, ← mulVec_mulVec, scalar_matrix_transform_fixes_kernel h_loc_10002, scalar_matrix_transform_fixes_kernel h_le_4025, scalar_matrix_transform_fixes_kernel h_loc_10002]
  have h_mem_1526 : s ∈ projection_sum_smul_eq_self d.h := ⟨h_loc_20222, by
    change (s⁻¹).1 *ᵥ d.h = d.h
    conv_lhs => rw [← h_loc_20222]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]⟩
  have h_loc_22580 : d.e₁ *ᵥ d.E = d.E := by
    rw [← ty.mem.2.1, mulVec_mulVec, d.cut.2.2.1]
  have h_loc_6301 : d.e₁ *ᵥ d.F = d.F := by
    rw [← ty.mem.2.2.1, mulVec_mulVec, d.cut.2.2.1]
  have hXe : ad L ℚ_[l] d.E * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, ad_mul_eq_of_fixed_vec d.cut.1 h_loc_22580, sub_self]
  have h_diff_28 : ad L ℚ_[l] d.F * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, ad_mul_eq_of_fixed_vec d.cut.1 h_loc_6301, sub_self]
  have h_loc_5369 : s.1 * (1 - d.e₁) = 1 - d.e₁ := by
    rw [h_loc_5189, mul_assoc, mul_assoc, scalar_transform_mul_of_mul_zero hXe, scalar_transform_mul_of_mul_zero h_diff_28, scalar_transform_mul_of_mul_zero hXe]
  have hsδ : s ∈ smooth_mollifier_commutator_deriv_bound {δ.1} := (d.ww.2.2 s hsG).1 h_loc_5369 h_mem_1526
  have h_loc_4279 : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L w.1 := d.ww.1.1.1
  have h_le_923 : w.1 *ᵥ d.E = d.E := by rw [← ty.mem.2.1, mulVec_mulVec, d.ww.2.1]
  have h_loc_15996 : w.1 *ᵥ d.F = d.F := by rw [← ty.mem.2.2.1, mulVec_mulVec, d.ww.2.1]
  have h_mem_432 : Commute w.1 (ad L ℚ_[l] d.E) := by
    show w.1 * ad L ℚ_[l] d.E = ad L ℚ_[l] d.E * w.1
    rw [h_loc_4279 d.E, h_le_923]
  have h_loc_9693 : Commute w.1 (ad L ℚ_[l] d.F) := by
    show w.1 * ad L ℚ_[l] d.F = ad L ℚ_[l] d.F * w.1
    rw [h_loc_4279 d.F, h_loc_15996]
  have hws : Commute w.1 s.1 := by
    rw [h_loc_5189]; exact ((commute_scalar_matrix_transform h_mem_432 1).mul_right (commute_scalar_matrix_transform h_loc_9693 (-1))).mul_right (commute_scalar_matrix_transform h_mem_432 1)
  have h_mem_409 : s ∈ smooth_mollifier_commutator_deriv_bound {δ.1, w.1} := by
    obtain ⟨h1, h2⟩ := hsδ
    have h_loc_21736 : (s : transform_compatible n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h1
    have h2' : ((s⁻¹ : GL (Fin n) ℚ_[l]) : transform_compatible n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h2
    refine ⟨show (s : transform_compatible n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_,
      show ((s⁻¹ : GL (Fin n) ℚ_[l]) : transform_compatible n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_⟩
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h_loc_21736 _ (Set.mem_singleton _)
      · exact hws.eq
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h2' _ (Set.mem_singleton _)
      · exact hws.units_inv_right.eq
  refine ⟨h_mem_1957, s, ⟨hsG, h_mem_409⟩, ?_⟩
  rw [d.tt.2.1 hB, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  refine Units.ext ?_
  simp only [Units.val_mul]
  refine matrix_ext_of_weight_spaces hZ2 fun i _ y hy => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, d.tt.2.2 i y hy, mulVec_smul, mulVec_smul, d.tt.2.2 (-i) _ (hlo_119 hy),
    smul_smul, ← _root_.zpow_add₀ hl, show (a : ℤ) * i + a * -i = 0 by ring, _root_.zpow_zero, one_smul]

theorem intermediate_field_of_quadratic_bound (quadratic_form_le_of_weight_bound : polynomial_methods_intermediate_field_condition) : polynomial_scalar_condition := intermediate_field_reduction_3 quadratic_form_le_of_weight_bound

end finite_scale_index.finitary_prime_condition
