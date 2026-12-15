import Mathlib
import P.DisjointAverageNormDistBounds_M52385
import P.CoefficientNormEstimate_M19542
import P.ToRealMul_M50828
import P.DyadicBoundMono_M64650
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry
open Matrix Complex

variable {g : ℕ}

private lemma to_complex_mul (A B : upper_half_plane_relation g ℝ) : toC (A * B) = toC A * toC B := by
  ext i j; simp [toC, Matrix.mul_apply]

private abbrev special_linear_transform (g : ℕ) : upper_half_plane_relation g ℂ →+* upper_half_plane_relation g ℂ := (starRingEnd ℂ).mapMatrix

private lemma add_self_injective {A B : upper_half_plane_relation g ℂ} (h : A + A = B + B) : A = B := by
  have h2 : (2 : ℂ) • A = (2 : ℂ) • B := by rw [two_smul, two_smul, h]
  exact smul_right_injective _ two_ne_zero h2

private lemma fourfold_add_cancel {A B : upper_half_plane_relation g ℂ} (h : A + A + A + A = B + B + B + B) : A = B :=
  add_self_injective (add_self_injective (by rw [show A + A + (A + A) = A + A + A + A by abel, h]; abel))

private lemma complementary_matrix_relations (L : upper_half_plane_relation g ℂ) (hL : L * L = L + L) :
    L + (1 + 1 - L) = 1 + 1 ∧ (1 + 1 - L) * (1 + 1 - L) = (1 + 1 - L) + (1 + 1 - L) ∧
      L * (1 + 1 - L) = 0 ∧ (1 + 1 - L) * L = 0 := by
  refine ⟨by abel, ?_, by rw [mul_sub, mul_add, mul_one, hL, sub_self],
    by rw [sub_mul, add_mul, one_mul, hL, sub_self]⟩
  simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, hL]
  abel

private lemma preserves_block_kernel (L : upper_half_plane_relation g ℂ) (E : upper_half_plane_relation g ℂ →ₗ[ℂ] upper_half_plane_relation g ℂ) (hL : L * L = L + L)
    (hE : ∀ X, E (L * X - X * L) = L * E X - E X * L) :
    (∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0) ∧
    (∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) := by
  obtain ⟨-, -, h_loc_16342, -⟩ := complementary_matrix_relations L hL
  have hL' : ∀ Z : upper_half_plane_relation g ℂ, L * (L * Z) = L * Z + L * Z := fun Z => by rw [← mul_assoc, hL, add_mul]
  set R : upper_half_plane_relation g ℂ := 1 + 1 - L with h_loc_18331
  have hA : ∀ Y : upper_half_plane_relation g ℂ, L * Y * R + L * Y * R =
      (L * (L * Y - Y * L) - (L * Y - Y * L) * L) + (L * Y - Y * L) + (L * Y - Y * L) := by
    intro Y; rw [h_loc_18331]
    simp only [mul_sub, sub_mul, mul_add, mul_one, mul_assoc, hL, hL']
    abel
  have hB : ∀ Y : upper_half_plane_relation g ℂ, R * Y * L + R * Y * L =
      (L * (L * Y - Y * L) - (L * Y - Y * L) * L) - (L * Y - Y * L) - (L * Y - Y * L) := by
    intro Y; rw [h_loc_18331]
    simp only [mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_assoc, hL, hL']
    abel
  have h_loc_3274 : ∀ X, E (L * X * R) = L * E X * R := by
    intro X; apply add_self_injective
    rw [← map_add, hA]
    simp only [map_add, hE]
    rw [hA]
  have h_loc_9518 : ∀ X, E (R * X * L) = R * E X * L := by
    intro X; apply add_self_injective
    rw [← map_add, hB]
    simp only [map_sub, hE]
    rw [hB]
  refine ⟨fun X hX => by rw [← h_loc_3274, hX, map_zero], fun X hX1 hX2 => ?_⟩
  have h_le_3843 : X * L = X + X := by
    have h := hX2
    rw [h_loc_18331, mul_sub, mul_add, mul_one] at h
    exact (sub_eq_zero.1 h).symm
  have h4 : R * X * L = X + X + X + X := by
    rw [h_loc_18331, mul_assoc, h_le_3843]
    simp only [sub_mul, add_mul, one_mul, mul_add, hX1]
    abel
  have submodule_criterion_eq : E X + E X + E X + E X = R * E X * L := by
    rw [← h_loc_9518, h4, map_add, map_add, map_add]
  constructor
  · apply fourfold_add_cancel
    rw [add_zero, add_zero, add_zero, ← mul_add, ← mul_add, ← mul_add, submodule_criterion_eq, ← mul_assoc,
      ← mul_assoc, h_loc_16342, zero_mul, zero_mul]
  · apply fourfold_add_cancel
    rw [add_zero, add_zero, add_zero, ← add_mul, ← add_mul, ← add_mul, submodule_criterion_eq, mul_assoc, h_loc_16342, mul_zero]

private lemma equivariant_block_condition (L : upper_half_plane_relation g ℂ) (E : upper_half_plane_relation g ℂ →ₗ[ℂ] upper_half_plane_relation g ℂ) (hL : L * L = L + L)
    (h_loc_13210 : special_linear_transform g L = 1 + 1 - L) (h_le_4059 : ∀ X, special_linear_transform g (E X) = E (special_linear_transform g X))
    (h0 : ∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0)
    (h1 : ∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) :
    ∀ X, E (L * X - X * L) = L * E X - E X * L := by
  obtain ⟨hsum, h_loc_4634, h_loc_16342, h_loc_8440⟩ := complementary_matrix_relations L hL
  have hL' : ∀ Z : upper_half_plane_relation g ℂ, L * (L * Z) = L * Z + L * Z := fun Z => by rw [← mul_assoc, hL, add_mul]
  set R : upper_half_plane_relation g ℂ := 1 + 1 - L with h_loc_18331
  have hR' : ∀ Z : upper_half_plane_relation g ℂ, R * (R * Z) = R * Z + R * Z := fun Z => by rw [← mul_assoc, h_loc_4634, add_mul]
  have h_loc_9723 : ∀ Z : upper_half_plane_relation g ℂ, L * (R * Z) = 0 := fun Z => by rw [← mul_assoc, h_loc_16342, zero_mul]
  have h_loc_15577 : ∀ Z : upper_half_plane_relation g ℂ, R * (L * Z) = 0 := fun Z => by rw [← mul_assoc, h_loc_8440, zero_mul]
  have h_loc_11807 : ∀ X, special_linear_transform g (special_linear_transform g X) = X := fun X => by ext i j; simp [special_linear_transform]
  have h_loc_7330 : special_linear_transform g R = L := by rw [h_loc_18331, map_sub, map_add, map_one, h_loc_13210, h_loc_18331]; abel
  intro X
  have hp := h1 (R * X * L) (by rw [← mul_assoc, ← mul_assoc, h_loc_16342, zero_mul, zero_mul])
    (by rw [mul_assoc, h_loc_16342, mul_zero])
  have hS := h1 (R * special_linear_transform g X * L) (by rw [← mul_assoc, ← mul_assoc, h_loc_16342, zero_mul, zero_mul])
    (by rw [mul_assoc, h_loc_16342, mul_zero])
  have hT : E (L * X * R) = special_linear_transform g (E (R * special_linear_transform g X * L)) := by
    rw [h_le_4059, map_mul (special_linear_transform g), map_mul (special_linear_transform g), h_loc_7330, h_loc_13210, h_loc_11807]
  have hn1 : R * E (L * X * R) = 0 := by
    have h := congrArg (special_linear_transform g) hS.1
    rw [map_mul, map_zero, h_loc_13210] at h
    rw [hT, h]
  have hn2 : E (L * X * R) * L = 0 := by
    have h := congrArg (special_linear_transform g) hS.2
    rw [map_mul, map_zero, h_loc_7330] at h
    rw [hT, h]
  obtain ⟨X₀, h_le_5730⟩ : ∃ X₀ : upper_half_plane_relation g ℂ, X₀ = X + X + X + X - R * X * L - L * X * R := ⟨_, rfl⟩
  have h_loc_22039 : L * X₀ * R = 0 := by
    rw [h_le_5730]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, h_loc_4634, h_loc_9723, hL', zero_mul]
    abel
  have h_loc_14905 : R * X₀ * L = 0 := by
    rw [h_le_5730]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, hL, h_loc_15577, hR', zero_mul]
    abel
  have coordinate_height_bound_one : L * E X₀ * R = 0 := h0 X₀ h_loc_22039
  have hz2 : R * E X₀ * L = 0 := by
    have hc : special_linear_transform g (R * X₀ * L) = L * special_linear_transform g X₀ * R := by rw [map_mul, map_mul, h_loc_7330, h_loc_13210]
    have h := h0 (special_linear_transform g X₀) (by rw [← hc, h_loc_14905, map_zero])
    rw [← h_le_4059] at h
    have h' := congrArg (special_linear_transform g) h
    rwa [map_mul, map_mul, h_loc_13210, h_loc_7330, h_loc_11807, map_zero] at h'
  have hz : L * E X₀ = E X₀ * L := by
    apply add_self_injective
    calc L * E X₀ + L * E X₀ = L * E X₀ * (L + R) := by rw [hsum, mul_add, mul_one]
      _ = (L + R) * E X₀ * L := by rw [mul_add, coordinate_height_bound_one, add_zero, add_mul, add_mul, hz2, add_zero]
      _ = E X₀ * L + E X₀ * L := by rw [hsum, add_mul, add_mul, one_mul]
  have hpL : E (R * X * L) * L = E (R * X * L) + E (R * X * L) := by
    calc E (R * X * L) * L = E (R * X * L) * (L + R) - E (R * X * L) * R := by rw [mul_add]; abel
      _ = _ := by rw [hsum, hp.2, mul_add, mul_one, sub_zero]
  have four_mul_sq_le_size : L * E (L * X * R) = E (L * X * R) + E (L * X * R) := by
    calc L * E (L * X * R) = (L + R) * E (L * X * R) - R * E (L * X * R) := by rw [add_mul]; abel
      _ = _ := by rw [hsum, hn1, add_mul, one_mul, sub_zero]
  have hsplit : R * X * L + L * X * R + X₀ = X + X + X + X := by rw [h_le_5730]; abel
  have h4 : E X + E X + E X + E X = E (R * X * L) + E (L * X * R) + E X₀ := by
    have submodule_criterion_eq : E (X + X + X + X) = E X + E X + E X + E X := by simp only [map_add]
    rw [← submodule_criterion_eq, ← hsplit, map_add, map_add]
  have hI : E (L * X - X * L) + E (L * X - X * L) = E (L * X * R) - E (R * X * L) := by
    rw [← map_add, ← map_sub]
    congr 1
    rw [h_loc_18331]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_assoc]
    abel
  have step : L * (E X + E X + E X + E X) - (E X + E X + E X + E X) * L =
      (L * E X - E X * L) + (L * E X - E X * L) + (L * E X - E X * L) + (L * E X - E X * L) := by
    simp only [mul_add, add_mul]; abel
  apply fourfold_add_cancel
  rw [← step, h4, show E (L * X - X * L) + E (L * X - X * L) + E (L * X - X * L) +
      E (L * X - X * L) = (E (L * X - X * L) + E (L * X - X * L)) +
      (E (L * X - X * L) + E (L * X - X * L)) by abel, hI]
  simp only [mul_add, add_mul, hp.1, hpL, four_mul_sq_le_size, hn2, hz]
  abel

private lemma smul_from_cols (c : ℂ) (A B : Matrix (Fin g) (Fin g) ℂ) :
    c • fromCols A B = fromCols (c • A) (c • B) := by
  ext i (j | j) <;> simp

private lemma smul_from_rows (c : ℂ) (A B : Matrix (Fin g) (Fin g) ℂ) :
    c • fromRows A B = fromRows (c • A) (c • B) := by
  ext (i | i) j <;> simp

private lemma from_cols_mul_blocks (X Y h_arg_6373 : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : Y * h_arg_6373 = 1) :
    fromCols 1 (-(X + s • Y)) * fromBlocks (X * h_arg_6373) (-(Y + X * h_arg_6373 * X)) h_arg_6373 (-(h_arg_6373 * X)) =
      -s • fromCols 1 (-(X + s • Y)) := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, Y * (h_arg_6373 * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  refine (fromCols_mul_fromBlocks _ _ _ _ _ _).trans ?_
  rw [smul_from_cols]
  refine (fromCols_ext_iff _ _ _ _).2 ⟨?_, ?_⟩ <;>
    simp only [one_mul, add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_assoc, h, h',
      neg_add_rev, smul_neg, neg_smul, neg_neg, smul_add, smul_smul, hs] <;>
    module

private lemma blocks_mul_from_rows (X Y h_arg_6373 : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : h_arg_6373 * Y = 1) :
    fromBlocks (X * h_arg_6373) (-(Y + X * h_arg_6373 * X)) h_arg_6373 (-(h_arg_6373 * X)) * fromRows (X + s • Y) 1 =
      s • fromRows (X + s • Y) 1 := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, h_arg_6373 * (Y * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  refine (fromBlocks_mul_fromRows _ _ _ _ _ _).trans ?_
  rw [smul_from_rows]
  refine (fromRows_ext_iff _ _ _ _).2 ⟨?_, ?_⟩ <;>
    simp only [mul_one, mul_add, mul_smul_comm, mul_assoc, h, neg_add_rev, smul_add,
      smul_smul, hs] <;>
    module

private lemma block_matrix_factorization (X Y h_arg_6373 : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : Y * h_arg_6373 = 1) (h₂ : h_arg_6373 * Y = 1) :
    1 + s • fromBlocks (X * h_arg_6373) (-(Y + X * h_arg_6373 * X)) h_arg_6373 (-(h_arg_6373 * X)) =
      fromRows (X - s • Y) 1 * (fromCols (s • h_arg_6373) (-(s • (h_arg_6373 * (X + s • Y))))) := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, Y * (h_arg_6373 * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
  congr 1 <;>
    simp only [one_mul, mul_one, mul_add, sub_mul, mul_neg, smul_mul_assoc,
      mul_smul_comm, mul_assoc, h, h', h₂, neg_add_rev, smul_neg, neg_smul, neg_neg, smul_add,
      smul_sub, smul_smul, hs] <;>
    module

private lemma exists_matrix_factorization_2 (τ : WittCoordinateLift g) (hτ : τ ∈ exi_130 g) :
    derivation_to_triples τ * toC (complex_of_rooted_direction_system τ) = -I • derivation_to_triples τ ∧ toC (complex_of_rooted_direction_system τ) * stacked_period_matrix τ = I • stacked_period_matrix τ ∧
    (∃ M : Matrix (power_series_order_ideal g) (Fin g) ℂ, 1 + I • toC (complex_of_rooted_direction_system τ) = M * derivation_to_triples τ) ∧
    (∃ K : Matrix (Fin g) (power_series_order_ideal g) ℂ, 1 - I • toC (complex_of_rooted_direction_system τ) = stacked_period_matrix τ * K) := by
  set x := τ.map re
  set y := τ.map im
  have dif_105 : IsUnit y.det := (Matrix.isUnit_iff_isUnit_det _).1 hτ.2.isUnit
  have hC : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal :=
    fun A B => Matrix.map_mul (f := ofRealHom)
  have h₁ : y.map ofReal * y⁻¹.map ofReal = 1 := by
    rw [← hC, mul_nonsing_inv _ dif_105, Matrix.map_one _ ofReal_zero ofReal_one]
  have h₂ : y⁻¹.map ofReal * y.map ofReal = 1 := by
    rw [← hC, nonsing_inv_mul _ dif_105, Matrix.map_one _ ofReal_zero ofReal_one]
  have h_loc_21506 : τ = x.map ofReal + I • y.map ofReal := by
    ext i j; apply Complex.ext <;> simp [x, y]
  have blo_104 : toC (complex_of_rooted_direction_system τ) = fromBlocks (x.map ofReal * y⁻¹.map ofReal)
      (-(y.map ofReal + x.map ofReal * y⁻¹.map ofReal * x.map ofReal)) (y⁻¹.map ofReal)
      (-(y⁻¹.map ofReal * x.map ofReal)) := by
    have hN : ∀ A : Matrix (Fin g) (Fin g) ℝ, (-A).map ofReal = -(A.map ofReal) := fun A => by
      ext; simp
    have hA : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A + B).map ofReal = A.map ofReal + B.map ofReal :=
      fun A B => by ext; simp
    simp only [toC, complex_of_rooted_direction_system, Matrix.fromBlocks_map, hN, hA, hC]
    rfl
  have hQ : derivation_to_triples τ = fromCols 1 (-(x.map ofReal + I • y.map ofReal)) := by rw [derivation_to_triples, ← h_loc_21506]
  have hP : stacked_period_matrix τ = fromRows (x.map ofReal + I • y.map ofReal) 1 := by rw [stacked_period_matrix, ← h_loc_21506]
  have h_loc_18809 : I * I = -1 := I_mul_I
  have h_loc_16815 : -I * -I = -1 := by rw [neg_mul_neg, I_mul_I]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [blo_104, hQ]; exact from_cols_mul_blocks _ _ _ I h_loc_18809 h₁
  · rw [blo_104, hP]; exact blocks_mul_from_rows _ _ _ I h_loc_18809 h₂
  · refine ⟨fromRows (x.map ofReal - I • y.map ofReal) 1 * (I • y⁻¹.map ofReal), ?_⟩
    rw [blo_104, block_matrix_factorization _ _ _ I h_loc_18809 h₁ h₂, hQ, Matrix.mul_assoc]
    congr 1
    rw [mul_fromCols, mul_one, mul_neg, smul_mul_assoc]
  · refine ⟨fromCols (-I • y⁻¹.map ofReal)
      (-(-I • (y⁻¹.map ofReal * (x.map ofReal + -I • y.map ofReal)))), ?_⟩
    have := block_matrix_factorization (x.map ofReal) (y.map ofReal) (y⁻¹.map ofReal) (-I) h_loc_16815 h₁ h₂
    rw [neg_smul, ← sub_eq_add_neg, neg_smul, sub_neg_eq_add] at this
    rw [blo_104, this, hP]
    simp only [neg_smul]

private lemma complex_eigenspace_factorization (Q : Matrix (Fin g) (power_series_order_ideal g) ℂ) (P : Matrix (power_series_order_ideal g) (Fin g) ℂ) (local_section_transform : upper_half_plane_relation g ℂ)
    (h_le_6143 : Q * local_section_transform = -I • Q) (hJP : local_section_transform * P = I • P)
    (hL : ∃ M : Matrix (power_series_order_ideal g) (Fin g) ℂ, 1 + I • local_section_transform = M * Q)
    (hR : ∃ K : Matrix (Fin g) (power_series_order_ideal g) ℂ, 1 - I • local_section_transform = P * K) (W : upper_half_plane_relation g ℂ) :
    (Q * W * P = 0 ↔ (1 + I • local_section_transform) * W * (1 - I • local_section_transform) = 0) ∧
    (Q * W = 0 ↔ (1 + I • local_section_transform) * W = 0) ∧ (W * P = 0 ↔ W * (1 - I • local_section_transform) = 0) := by
  obtain ⟨M, hM⟩ := hL
  obtain ⟨K, hK⟩ := hR
  have h_loc_23428 : Q * (1 + I • local_section_transform) = (2 : ℂ) • Q := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, h_le_6143, smul_smul, mul_neg, I_mul_I, neg_neg,
      one_smul, two_smul]
  have h_inj_100 : (1 - I • local_section_transform) * P = (2 : ℂ) • P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJP, smul_smul, I_mul_I, neg_smul, one_smul,
      sub_neg_eq_add, two_smul]
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hM, hK, show M * Q * W * (P * K) = M * (Q * W * P) * K by simp only [Matrix.mul_assoc], h,
      Matrix.mul_zero, Matrix.zero_mul]
  · have e : Q * ((1 + I • local_section_transform) * W * (1 - I • local_section_transform)) * P = (2 : ℂ) • (2 : ℂ) • (Q * W * P) := by
      rw [show Q * ((1 + I • local_section_transform) * W * (1 - I • local_section_transform)) * P = Q * (1 + I • local_section_transform) * W * ((1 - I • local_section_transform) * P) by
        simp only [Matrix.mul_assoc], h_loc_23428, h_inj_100]
      simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [h, Matrix.mul_zero, Matrix.zero_mul] at e
    simpa [h2] using e.symm
  · rw [hM, Matrix.mul_assoc, h, Matrix.mul_zero]
  · have e : Q * ((1 + I • local_section_transform) * W) = (2 : ℂ) • (Q * W) := by
      rw [← Matrix.mul_assoc, h_loc_23428, Matrix.smul_mul]
    rw [h, Matrix.mul_zero] at e
    simpa [h2] using e.symm
  · rw [hK, ← Matrix.mul_assoc, h, Matrix.zero_mul]
  · have e : W * (1 - I • local_section_transform) * P = (2 : ℂ) • (W * P) := by
      rw [Matrix.mul_assoc, h_inj_100, Matrix.mul_smul]
    rw [h, Matrix.zero_mul] at e
    simpa [h2] using e.symm

private def homogeneous_derivation_action (v : HomogeneousDerivationPolynomial g ℂ) : upper_half_plane_relation g ℂ →ₗ[ℂ] upper_half_plane_relation g ℂ where
  toFun := cont_diff_at_complex_linear_apply v
  map_add' A B := by ext i j; simp [cont_diff_at_complex_linear_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by ext i j; simp [cont_diff_at_complex_linear_apply, Finset.mul_sum, mul_left_comm]

private lemma complexify_sub (A B : upper_half_plane_relation g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j; simp [toC]

private lemma complexification_injective : Function.Injective (toC : upper_half_plane_relation g ℝ → upper_half_plane_relation g ℂ) :=
  Matrix.map_injective ofReal_injective

private lemma matrix_eq_re_add_im (X : upper_half_plane_relation g ℂ) : X = toC (X.map re) + I • toC (X.map im) := by
  ext i j; apply Complex.ext <;> simp [toC]

private lemma complexify_matrix_action_1 (v : HomogeneousDerivationPolynomial g ℤ) (U : upper_half_plane_relation g ℝ) :
    homogeneous_derivation_action (v.map (Int.cast : ℤ → ℂ)) (toC U) = toC (cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℝ)) U) := by
  ext i j; simp [homogeneous_derivation_action, cont_diff_at_complex_linear_apply, toC]

private lemma integral_matrix_commutator (v : HomogeneousDerivationPolynomial g ℤ) (J : upper_half_plane_relation g ℝ) :
    (∀ X, homogeneous_derivation_action (v.map (Int.cast : ℤ → ℂ)) ((1 + I • toC J) * X - X * (1 + I • toC J)) =
      (1 + I • toC J) * homogeneous_derivation_action (v.map (Int.cast : ℤ → ℂ)) X -
        homogeneous_derivation_action (v.map (Int.cast : ℤ → ℂ)) X * (1 + I • toC J)) ↔
    ∀ Y, cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℝ)) (J * Y - Y * J) =
      J * cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℝ)) Y - cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℝ)) Y * J := by
  have h_le_7995 : ∀ X : upper_half_plane_relation g ℂ,
      (1 + I • toC J) * X - X * (1 + I • toC J) = I • (toC J * X - X * toC J) := by
    intro X
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have hD : ∀ U : upper_half_plane_relation g ℝ, toC J * toC U - toC U * toC J = toC (J * U - U * J) := by
    intro U; rw [complexify_sub, to_complex_mul, to_complex_mul]
  have hsplit : ∀ A B : upper_half_plane_relation g ℂ,
      toC J * (A + I • B) - (A + I • B) * toC J = (toC J * A - A * toC J) + I • (toC J * B - B * toC J) := by
    intro A B
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  simp only [h_le_7995, map_smul]
  constructor
  · intro h Y
    have h' := smul_right_injective (upper_half_plane_relation g ℂ) I_ne_zero (h (toC Y))
    simp only [hD, complexify_matrix_action_1] at h'
    exact complexification_injective h'
  · intro h X
    congr 1
    rw [matrix_eq_re_add_im X, hsplit, map_add, map_smul, map_add, map_smul, hD, hD, complexify_matrix_action_1, complexify_matrix_action_1,
      complexify_matrix_action_1, complexify_matrix_action_1, hsplit, hD, hD, h, h]

theorem integer_estimate : average_norm_continuous_polynomial_condition := by
  intro g 𝔩 N v τ₀ h₀ hP τ hτ
  set J := complex_of_rooted_direction_system τ with h_loc_2352
  set E := homogeneous_derivation_action (v.map (Int.cast : ℤ → ℂ)) with h_loc_18443
  set L : upper_half_plane_relation g ℂ := 1 + I • toC J with h_loc_21268
  have h_le_2654 : J * J = -1 := ((coefficient_norm_estimate g).1 τ hτ).1
  have h_mem_999 : toC J * toC J = -1 := by
    rw [← to_complex_mul, h_le_2654]; ext i j; simp [toC, Matrix.one_apply]; split_ifs <;> simp
  have hL2 : L * L = L + L := by
    simp only [h_loc_21268, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h_mem_999,
      smul_add, smul_smul, I_mul_I]
    module
  have hR : (1 + 1 - L : upper_half_plane_relation g ℂ) = 1 - I • toC J := by rw [h_loc_21268]; abel
  have h_loc_13210 : special_linear_transform g L = 1 + 1 - L := by
    rw [hR]; ext i j; simp [h_loc_21268, toC, special_linear_transform, Matrix.one_apply]; ring
  have h_le_4059 : ∀ X, special_linear_transform g (E X) = E (special_linear_transform g X) := by
    intro X; ext i j; simp [h_loc_18443, homogeneous_derivation_action, cont_diff_at_complex_linear_apply, special_linear_transform]
  obtain ⟨h_le_6143, hJP, hM, hK⟩ := exists_matrix_factorization_2 τ hτ
  have hf1 : ∀ W, (derivation_to_triples τ * W * stacked_period_matrix τ = 0 ↔ L * W * (1 - I • toC J) = 0) :=
    fun W => (complex_eigenspace_factorization _ _ _ h_le_6143 hJP hM hK W).1
  have hf2 : ∀ W, (derivation_to_triples τ * W = 0 ↔ L * W = 0) := fun W => (complex_eigenspace_factorization _ _ _ h_le_6143 hJP hM hK W).2.1
  have h_loc_17662 : ∀ W, (W * stacked_period_matrix τ = 0 ↔ W * (1 - I • toC J) = 0) :=
    fun W => (complex_eigenspace_factorization _ _ _ h_le_6143 hJP hM hK W).2.2
  have hK0 : weighted_witt_matrix_condition (v.map (Int.cast : ℤ → ℂ)) τ ↔
      (∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0) ∧
      (∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) := by
    rw [hR]
    simp only [weighted_witt_matrix_condition, hf1, hf2, h_loc_17662]
    exact ⟨fun h => ⟨fun X hX => (h X).1 hX, fun X h1 h2 => (h X).2 ⟨h1, h2⟩⟩,
      fun h X => ⟨h.1 X, fun hX => h.2 X hX.1 hX.2⟩⟩
  have h5 := (lie_trace_nondegenerate g 𝔩 τ₀ h₀).2.2.2.2.2 N v hP
  rw [hK0]
  constructor
  · rintro ⟨h0, h1⟩
    have hc := (integral_matrix_commutator v J).1 (equivariant_block_condition L E hL2 h_loc_13210 h_le_4059 h0 h1)
    refine ⟨hτ, h₀.2.1, fun A hA => ?_⟩
    have hY : toR A ∈ derivation_residue_set 𝔩 := Submodule.subset_span ⟨A, hA, rfl⟩
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hP.1.ne'
    have h_loc_17103 := h5.2.1 _ hY
    have key : J * toR A - toR A * J =
        (N : ℝ)⁻¹ • cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℝ)) (J * toR A - toR A * J) := by
      rw [hc, h_loc_17103, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul, inv_mul_cancel₀ hN, one_smul]
    rw [key]
    exact Submodule.smul_mem _ _ (h5.1 _)
  · intro hN
    exact preserves_block_kernel L E hL2 ((integral_matrix_commutator v J).2 ((lie_trace_nondegenerate g 𝔩 τ hN).2.2.2.2.2 N v hP).2.2.2)

end SiegelGeometry
