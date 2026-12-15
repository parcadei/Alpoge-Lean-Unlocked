import P.SignedLevelActionGrowthBounds_M80857
import P.ExistsIntegralCommutatorExpansion_M11623

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace IntegralMatrixLattices
variable {g : ℕ}

open scoped MatrixOrder in
theorem local_implicit_function_estimate {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (hQ : Q.PosDef) :
    ∃ P : Matrix n n ℝ, Pᵀ * P = Q := by
  obtain ⟨P, hP⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  exact ⟨P, by rw [hP, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]⟩

theorem to_real_mul (A B : upper_half_plane_relation g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem to_real_sub (A B : upper_half_plane_relation g ℚ) : toR (A - B) = toR A - toR B := by ext i j; simp [toR]
theorem to_real_add (A B : upper_half_plane_relation g ℚ) : toR (A + B) = toR A + toR B := by ext i j; simp [toR]
theorem to_real_rat_smul (a : ℚ) (A : upper_half_plane_relation g ℚ) : toR (a • A) = (a : ℝ) • toR A := by ext i j; simp [toR]
theorem to_real_zero : toR (0 : upper_half_plane_relation g ℚ) = 0 := by ext i j; simp [toR]
theorem to_real_int_matrix (A : upper_half_plane_relation g ℤ) : toR (exists_derivation_over_algebraic_extension A) = A.map (Int.castRingHom ℝ) := by ext i j; simp [toR, exists_derivation_over_algebraic_extension]
theorem trace_to_real_1 (A : upper_half_plane_relation g ℚ) : (toR A).trace = (A.trace : ℚ) :=
  (AddMonoidHom.map_trace (Rat.castHom ℝ) A).symm
theorem to_real_mem_lie {𝔩 : Lie g} {A : upper_half_plane_relation g ℚ} (h : A ∈ 𝔩) : toR A ∈ derivation_residue_set 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩

theorem real_span_le_of_mem {𝔩 : Lie g} (W : Submodule ℝ (upper_half_plane_relation g ℝ)) (h : ∀ A ∈ 𝔩, toR A ∈ W) : derivation_residue_set 𝔩 ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)

theorem specialization_of_mem_residue {𝔩 : Lie g} (h : upper_half_plane_condition_1 𝔩) : ∀ Y ∈ derivation_residue_set 𝔩, PlaceSpecialization Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have h1 := congrArg toR (h A hA)
    have blo_104 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [toR, J, Matrix.one_apply, apply_ite]
    rw [to_real_add, to_real_mul, to_real_mul, blo_104, to_real_zero] at h1
    exact h1
  | zero => simp [PlaceSpecialization]
  | add x y _ _ hx hy =>
    unfold PlaceSpecialization at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold PlaceSpecialization at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

theorem bracket_span_le {𝔥 𝔫 : Lie g} (h : 𝔥 ≤ 𝔫.normalizer) : ∀ a ∈ derivation_residue_set 𝔥, ∀ z ∈ derivation_residue_set 𝔫, a * z - z * a ∈ derivation_residue_set 𝔫 := by
  intro a ha z hz
  refine real_span_le_of_mem ((derivation_residue_set 𝔫).comap (LinearMap.mulRight ℝ z - LinearMap.mulLeft ℝ z)) (fun A hA => ?_) ha
  refine real_span_le_of_mem ((derivation_residue_set 𝔫).comap (LinearMap.mulLeft ℝ (toR A) - LinearMap.mulRight ℝ (toR A)))
    (fun B hB => ?_) hz
  change toR A * toR B - toR B * toR A ∈ derivation_residue_set 𝔫
  rw [← to_real_mul, ← to_real_mul, ← to_real_sub]
  exact to_real_mem_lie ((LieSubalgebra.mem_normalizer_iff _ A).1 (h hA) B hB)

theorem trace_mul_eq_zero_of_commutators {𝔫 : Lie g}
    (h : ∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) (y : upper_half_plane_relation g ℝ)
    (hy : ∀ z ∈ derivation_residue_set 𝔫, ∀ z' ∈ derivation_residue_set 𝔫, (y * (z * z' - z' * z)).trace = 0) : ∀ w ∈ derivation_residue_set 𝔫, (y * w).trace = 0 := by
  intro w hw
  refine real_span_le_of_mem (LinearMap.ker (Matrix.traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ y)) (fun A hA => ?_) hw
  change (y * toR A).trace = 0
  have hA' := h A hA
  clear hA
  induction hA' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, B, hB, rfl⟩ := hx
    rw [to_real_sub, to_real_mul, to_real_mul]
    exact hy _ (to_real_mem_lie hA) _ (to_real_mem_lie hB)
  | zero => rw [to_real_zero, Matrix.mul_zero, Matrix.trace_zero]
  | add x z _ _ hx hz => rw [to_real_add, Matrix.mul_add, Matrix.trace_add, hx, hz, add_zero]
  | smul a x _ hx => rw [to_real_rat_smul, Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

theorem bound (m N : ℕ) : (2 * ((4 * m + 1) * N ^ 2)) ^ m ≤ (N + 2) ^ ((8 * m + 4) * m) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ m
  have h1 : 8 * m + 2 ≤ (N + 2) ^ (8 * m + 2) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left 2 N) _)
  have h2 : N ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right N 2) _
  calc 2 * ((4 * m + 1) * N ^ 2) = (8 * m + 2) * N ^ 2 := by ring
    _ ≤ (N + 2) ^ (8 * m + 2) * (N + 2) ^ 2 := Nat.mul_le_mul h1 h2
    _ = (N + 2) ^ (8 * m + 4) := by rw [← pow_add]

end IntegralMatrixLattices

open IntegralMatrixLattices in
theorem valuation_of_lie_trace (h1 : coefficientNorm_1) (h3 : period_coordinate_list) (h5 : lie_trace_nondegeneracy) : minimal_prime_count_and_generator_bounds := by
  intro g
  refine ⟨(8 * Fintype.card (power_series_order_ideal g × power_series_order_ideal g) + 4) * Fintype.card (power_series_order_ideal g × power_series_order_ideal g), ?_⟩
  intro 𝔥 𝔫 τ N h_mem_1809 h_loc_14661 hle local_valuation_transfer_of_variable_family h_loc_14232 hN
  obtain ⟨hcc, -, hQ, dif_105, -⟩ := (h1 g).1 τ h_mem_1809.1
  obtain ⟨P, hP⟩ := local_implicit_function_estimate _ hQ
  have h_loc_13041 : IsUnit P.det := by
    rw [← hP, Matrix.det_mul] at dif_105
    exact IsUnit.of_mul_eq_one_right _ dif_105
  obtain ⟨st, b, I, hst⟩ := exists_integral_left_inverse P P⁻¹ (Matrix.mul_nonsing_inv P h_loc_13041) (Matrix.nonsing_inv_mul P h_loc_13041)
  rw [hP] at hst
  have hstab : ∀ 𝔩 : Lie g, lie_subspace_compatible 𝔩 τ → ∀ x ∈ derivation_residue_set 𝔩, st x ∈ derivation_residue_set 𝔩 := by
    intro 𝔩 h_arg_3462 x hx
    have commuting_matrix_polynomial_relation : xᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * x) := eq_neg_of_add_eq_zero_left (specialization_of_mem_residue h_arg_3462.2.1 x hx)
    have e : finite_type_of_open_fiber_point τ * st x = finite_type_of_open_fiber_point τ * (complex_of_rooted_direction_system τ * x * complex_of_rooted_direction_system τ) := by
      rw [hst, finite_type_of_open_fiber_point, Matrix.mul_neg, ← Matrix.mul_assoc, commuting_matrix_polynomial_relation, Matrix.neg_mul, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc (complex_of_rooted_direction_system τ) x, Matrix.mul_assoc _ (complex_of_rooted_direction_system τ), ← Matrix.mul_assoc (complex_of_rooted_direction_system τ) (complex_of_rooted_direction_system τ), hcc,
        Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [hQ.isUnit.mul_left_cancel e]
    exact (h5 g 𝔩 τ h_arg_3462).1 x hx
  obtain ⟨-, -, -, wed_100, -, hpr⟩ := h5 g 𝔥 τ h_mem_1809
  obtain ⟨-, -, ⟨N₀, hN₀⟩, hv₀, -, h_arg_10441⟩ := h5 g 𝔫 τ h_loc_14661
  obtain ⟨v, wed_100⟩ := (wed_100 N).1 hN
  obtain ⟨v₀, hv₀⟩ := (hv₀ N₀).1 hN₀
  obtain ⟨e1, e2, spe_100, -⟩ := hpr N v wed_100
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, -⟩ := h_arg_10441 N₀ v₀ hv₀
  have he : IntegralFieldRealization (derivation_residue_set 𝔥) N (v.map (Int.castRingHom ℝ)) := ⟨e1, e2, spe_100⟩
  have hp₀ : IntegralFieldRealization (derivation_residue_set 𝔫) N₀ (v₀.map (Int.castRingHom ℝ)) := ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩
  have lie_103 : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hN₀.1.ne'
  have hp : IntegralFieldRealization (derivation_residue_set 𝔫) 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)) := by
    refine ⟨fun x => ?_, fun x hx => ?_, fun x y => ?_⟩
    · rw [homogeneous_family_smul_pow]; exact Submodule.smul_mem _ _ (hp₀.mem x)
    · rw [homogeneous_family_smul_pow, hp₀.id x hx, smul_smul, inv_mul_cancel₀ lie_103]
    · rw [homogeneous_family_smul_pow, homogeneous_family_smul_pow, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hp₀.sym]
  obtain ⟨D, hD, h_le_3096, hB⟩ := I.den hN.1 he hp (hstab 𝔥 h_mem_1809) (hstab 𝔫 h_loc_14661)
    (real_span_le_of_mem _ fun A hA => to_real_mem_lie (hle hA)) (bracket_span_le local_valuation_transfer_of_variable_family) (trace_mul_eq_zero_of_commutators h_loc_14232)
  refine ⟨D, h_le_3096.trans (bound _ N), hD, fun A => ?_⟩
  obtain ⟨B, hB1, submodule_independence⟩ := hB A
  refine ⟨B, (((h3 g).2.2 𝔫).2.1 _).1 (by rwa [to_real_int_matrix]), fun Y hY => ?_⟩
  have h := submodule_independence _ (to_real_mem_lie hY)
  rw [← to_real_int_matrix, ← to_real_int_matrix, ← Rat.cast_natCast, ← to_real_rat_smul, ← to_real_sub, ← to_real_mul, trace_to_real_1] at h
  exact_mod_cast h

end SiegelGeometry
