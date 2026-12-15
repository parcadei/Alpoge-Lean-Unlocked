import Mathlib
import P.DisjointAverageNormDistBounds_M52385
import P.CoefficientNormEstimate_M19542
import P.PeriodCoordinateListHolds_M61749
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry
open Matrix
open scoped MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma to_real_mem_derivation_residue {𝔩 : Lie g} {A : upper_half_plane_relation g ℚ} (h : A ∈ 𝔩) : toR A ∈ derivation_residue_set 𝔩 :=
  Submodule.subset_span ⟨A, h, rfl⟩

private lemma map_rational_symplectic_form : (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) = J (Fin g) ℝ := by
  unfold Matrix.J
  rw [Matrix.fromBlocks_map]
  congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [one_apply, hij]

private lemma specialization_to_real {A : upper_half_plane_relation g ℚ} (h : PlaceSpecialization A) : PlaceSpecialization (toR A) := by
  have e := congrArg (Rat.castHom ℝ).mapMatrix h
  rw [map_add, map_mul, map_mul, map_zero, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, transpose_map] at e
  unfold PlaceSpecialization toR
  rw [← map_rational_symplectic_form]
  exact e

private lemma place_specialization_of_symplectic_residue {𝔩 : Lie g} (h : upper_half_plane_condition_1 𝔩) : ∀ Y ∈ derivation_residue_set 𝔩, PlaceSpecialization Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact specialization_to_real (h A hA)
  | zero => simp [PlaceSpecialization]
  | add x y _ _ hx hy =>
    unfold PlaceSpecialization at *
    rw [transpose_add, add_mul, mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul c x _ hx =>
    unfold PlaceSpecialization at *
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

private lemma commutator_mem_residue_space_1 {𝔩 : Lie g} {τ : WittCoordinateLift g} (h : lie_subspace_compatible 𝔩 τ) :
    ∀ Y ∈ derivation_residue_set 𝔩, complex_of_rooted_direction_system τ * Y - Y * complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔩 := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul, add_sub_add_comm]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ c hx

private lemma conjugate_mem_residue_set_1 {𝔩 : Lie g} {τ : WittCoordinateLift g} (h : lie_subspace_compatible 𝔩 τ) :
    ∀ Y ∈ derivation_residue_set 𝔩, complex_of_rooted_direction_system τ * Y * complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔩 := by
  intro Y hY
  have blo_104 : complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ = -1 := ((coefficient_norm_estimate g).1 τ h.1).1
  have e : complex_of_rooted_direction_system τ * Y * complex_of_rooted_direction_system τ = -Y - (1 / 2 : ℝ) •
      (complex_of_rooted_direction_system τ * (complex_of_rooted_direction_system τ * Y - Y * complex_of_rooted_direction_system τ) - (complex_of_rooted_direction_system τ * Y - Y * complex_of_rooted_direction_system τ) * complex_of_rooted_direction_system τ) := by
    have e1 : complex_of_rooted_direction_system τ * (complex_of_rooted_direction_system τ * Y - Y * complex_of_rooted_direction_system τ) - (complex_of_rooted_direction_system τ * Y - Y * complex_of_rooted_direction_system τ) * complex_of_rooted_direction_system τ =
        (complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ) * Y - (2 : ℝ) • (complex_of_rooted_direction_system τ * Y * complex_of_rooted_direction_system τ) + Y * (complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ) := by
      simp only [mul_sub, sub_mul, mul_assoc, two_smul]
      abel
    rw [e1, blo_104, neg_one_mul, mul_neg_one]
    module
  rw [e]
  exact sub_mem (neg_mem hY) (Submodule.smul_mem _ _ (commutator_mem_residue_space_1 h _ (commutator_mem_residue_space_1 h Y hY)))

private lemma trace_pos_of_pos_def {n : Type} [Fintype n] [DecidableEq n]
    {P Q Y : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) (hY : Y ≠ 0) :
    0 < (Y * P * Yᵀ * Q).trace := by
  obtain ⟨C, hC, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hP.isStrictlyPositive
  obtain ⟨B, hB, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hQ.isStrictlyPositive
  have hX : B * Y * star C ≠ 0 := by
    intro h0
    rw [hC.star.mul_left_eq_zero, hB.mul_right_eq_zero] at h0
    exact hY h0
  have e : (Y * (star C * C) * Yᵀ * (star B * B)).trace =
      ((B * Y * star C) * (B * Y * star C)ᴴ).trace := by
    rw [conjTranspose_mul, conjTranspose_mul, ← star_eq_conjTranspose, ← star_eq_conjTranspose,
      ← star_eq_conjTranspose, star_star, star_eq_conjTranspose Y,
      conjTranspose_eq_transpose_of_trivial]
    rw [show Y * (star C * C) * Yᵀ * (star B * B) = (Y * star C * C * Yᵀ * star B) * B by
      simp only [mul_assoc], trace_mul_comm]
    simp only [mul_assoc]
  rw [e]
  exact lt_of_le_of_ne (posSemidef_self_mul_conjTranspose _).trace_nonneg
    (Ne.symm fun h0 => hX (trace_mul_conjTranspose_self_eq_zero_iff.mp h0))

private lemma trace_form_identity {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) {Y : upper_half_plane_relation g ℝ} (hY : PlaceSpecialization Y)
    (h0 : Y ≠ 0) : 0 < (Y * (complex_of_rooted_direction_system τ * Y * complex_of_rooted_direction_system τ)).trace := by
  obtain ⟨h_le_2654, -, hq, -⟩ := (coefficient_norm_estimate g).1 τ hτ
  have h_loc_16021 : J (Fin g) ℝ * J (Fin g) ℝ = -1 := J_squared _ _
  have hsym : J (Fin g) ℝ * (Yᵀ * J (Fin g) ℝ) = Y := by
    rw [eq_neg_of_add_eq_zero_left hY, mul_neg, ← mul_assoc, h_loc_16021]
    simp
  have h_loc_17231 : finite_type_of_open_fiber_point τ * (-(complex_of_rooted_direction_system τ * J (Fin g) ℝ)) = 1 := by
    rw [finite_type_of_open_fiber_point, neg_mul_neg, mul_assoc, ← mul_assoc (complex_of_rooted_direction_system τ), h_le_2654, neg_one_mul, mul_neg, h_loc_16021, neg_neg]
  have hP : (finite_type_of_open_fiber_point τ)⁻¹ = -(complex_of_rooted_direction_system τ * J (Fin g) ℝ) := inv_eq_right_inv h_loc_17231
  have h_lt_117 := hq.inv
  rw [hP] at h_lt_117
  have e : Y * (-(complex_of_rooted_direction_system τ * J (Fin g) ℝ)) * Yᵀ * finite_type_of_open_fiber_point τ =
      Y * (complex_of_rooted_direction_system τ * (J (Fin g) ℝ * (Yᵀ * J (Fin g) ℝ)) * complex_of_rooted_direction_system τ) := by
    simp only [finite_type_of_open_fiber_point, mul_neg, neg_mul, neg_neg, mul_assoc]
  rw [hsym] at e
  rw [← e]
  exact trace_pos_of_pos_def h_lt_117 hq h0

private lemma trace_pairing_nondegenerate_1 {𝔩 : Lie g} {τ : WittCoordinateLift g} (h : lie_subspace_compatible 𝔩 τ) :
    ∀ Y ∈ derivation_residue_set 𝔩, (∀ Z ∈ derivation_residue_set 𝔩, (Y * Z).trace = 0) → Y = 0 := by
  intro Y hY int_109
  by_contra h0
  have hpos := trace_form_identity h.1 (place_specialization_of_symplectic_residue h.2.1 Y hY) h0
  rw [int_109 _ (conjugate_mem_residue_set_1 h Y hY)] at hpos
  exact lt_irrefl _ hpos

private lemma trace_to_real_2 (M : upper_half_plane_relation g ℚ) : (toR M).trace = (M.trace : ℝ) := by
  simp [toR, trace, Rat.cast_sum]

private lemma trace_pairing_nondegenerate_3 {𝔩 : Lie g} {τ : WittCoordinateLift g} (h : lie_subspace_compatible 𝔩 τ) :
    ∀ A ∈ 𝔩, (∀ B ∈ 𝔩, (A * B).trace = 0) → A = 0 := by
  intro A hA hB
  have int_109 : ∀ Z ∈ derivation_residue_set 𝔩, (toR A * Z).trace = 0 := by
    intro Z int_109
    induction int_109 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB', rfl⟩ := hx
      have e : toR A * toR B = toR (A * B) := (Matrix.map_mul (f := Rat.castHom ℝ)).symm
      show (toR A * toR B).trace = 0
      rw [e, trace_to_real_2, hB B hB', Rat.cast_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
    | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]
  have h0 := trace_pairing_nondegenerate_1 h _ (to_real_mem_derivation_residue hA) int_109
  ext i j
  have := congrFun (congrFun h0 i) j
  simpa [toR] using this

private def lie_trace_pairing (𝔩 : Lie g) : 𝔩.toSubmodule →ₗ[ℚ] Module.Dual ℚ 𝔩.toSubmodule :=
  LinearMap.mk₂ ℚ (fun A B : 𝔩.toSubmodule => ((A : upper_half_plane_relation g ℚ) * B).trace)
    (fun A A' B => by simp [add_mul, trace_add]) (fun c A B => by simp [trace_smul])
    (fun A B B' => by simp [mul_add, trace_add]) (fun c A B => by simp [trace_smul])

private lemma exists_trace_orthogonal_projection {𝔩 : Lie g} (hnd : ∀ A ∈ 𝔩, (∀ B ∈ 𝔩, (A * B).trace = 0) → A = 0)
    (X : upper_half_plane_relation g ℚ) : ∃ P ∈ 𝔩, ∀ Y ∈ 𝔩, ((X - P) * Y).trace = 0 := by
  have hinj : Function.Injective (lie_trace_pairing 𝔩) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro A hA
    exact Subtype.ext (hnd A A.2 fun B hB => by
      simpa [lie_trace_pairing] using LinearMap.congr_fun hA ⟨B, hB⟩)
  have hsurj : Function.Surjective (lie_trace_pairing 𝔩) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hinj
  let f : Module.Dual ℚ 𝔩.toSubmodule :=
    { toFun := fun B => (X * B).trace
      map_add' := fun B B' => by simp [mul_add, trace_add]
      map_smul' := fun c B => by simp [trace_smul] }
  obtain ⟨P, hP⟩ := hsurj f
  refine ⟨P, P.2, fun Y hY => ?_⟩
  have h := LinearMap.congr_fun hP ⟨Y, hY⟩
  simp only [lie_trace_pairing, LinearMap.mk₂_apply, f, LinearMap.coe_mk, AddHom.coe_mk] at h
  rw [sub_mul, trace_sub, h, sub_self]

private lemma exists_common_height_denominator {ι : Type} [Fintype ι] (P : ι → upper_half_plane_relation g ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ k, ∃ B : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension B = (N : ℚ) • P k := by
  classical
  refine ⟨∏ k, ∏ i, ∏ j, (P k i j).den,
    Finset.prod_pos fun k _ => Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      (P k i j).den_pos, fun k => ?_⟩
  set N := ∏ k, ∏ i, ∏ j, (P k i j).den
  have hd : ∀ i j, (P k i j).den ∣ N := fun i j =>
    (Finset.dvd_prod_of_mem (fun j => (P k i j).den) (Finset.mem_univ j)).trans
      ((Finset.dvd_prod_of_mem (fun i => ∏ j, (P k i j).den) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun k => ∏ i, ∏ j, (P k i j).den) (Finset.mem_univ k)))
  refine ⟨Matrix.of fun i j => ((N / (P k i j).den : ℕ) : ℤ) * (P k i j).num, ?_⟩
  ext i j
  simp only [exists_derivation_over_algebraic_extension, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast]
  rw [Nat.cast_div (hd i j) (by exact_mod_cast (P k i j).den_nz)]
  conv_rhs => rw [← Rat.num_div_den (P k i j)]
  ring

private lemma homogeneous_metric_of_trace_eq_zero {𝔩 : Lie g} {N : ℕ} (hN : 0 < N) (B : power_series_order_ideal g × power_series_order_ideal g → upper_half_plane_relation g ℤ)
    (hB : ∀ q, exists_derivation_over_algebraic_extension (B q) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩,
      (((N : ℚ) • exists_derivation_over_algebraic_extension (single q.1 q.2 1) - exists_derivation_over_algebraic_extension (B q)) * Y).trace = 0) :
    HomogeneousMetricData 𝔩 N (fun p q => B q p.1 p.2) := by
  classical
  refine ⟨hN, fun A => ?_⟩
  have happ : exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply (fun p q => B q p.1 p.2) A) = ∑ q : power_series_order_ideal g × power_series_order_ideal g, (A q.1 q.2 : ℚ) • exists_derivation_over_algebraic_extension (B q) := by
    ext i j
    simp [cont_diff_at_complex_linear_apply, exists_derivation_over_algebraic_extension, Matrix.sum_apply, mul_comm]
  have hA : exists_derivation_over_algebraic_extension A = ∑ q : power_series_order_ideal g × power_series_order_ideal g, (A q.1 q.2 : ℚ) • exists_derivation_over_algebraic_extension (single q.1 q.2 1) := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
    · simp [exists_derivation_over_algebraic_extension]
    · rintro q - hq
      have eva_108 : ¬(q.1 = i ∧ q.2 = j) := fun h => hq (Prod.ext h.1 h.2)
      simp [exists_derivation_over_algebraic_extension, eva_108]
    · simp
  refine ⟨happ ▸ sum_mem fun q _ => 𝔩.smul_mem _ (hB q).1, fun Y hY => ?_⟩
  have e : (N : ℚ) • exists_derivation_over_algebraic_extension A - exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply (fun p q => B q p.1 p.2) A) =
      ∑ q : power_series_order_ideal g × power_series_order_ideal g, (A q.1 q.2 : ℚ) • ((N : ℚ) • exists_derivation_over_algebraic_extension (single q.1 q.2 1) - exists_derivation_over_algebraic_extension (B q)) := by
    rw [happ, hA, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by rw [smul_sub, smul_comm]
  rw [e, Finset.sum_mul, trace_sum]
  exact Finset.sum_eq_zero fun q _ => by rw [smul_mul_assoc, trace_smul, (hB q).2 Y hY, smul_zero]

private lemma matrix_eq_sum_smul_basis {R : Type} [CommRing R] (w : HomogeneousDerivationPolynomial g R) (Y : upper_half_plane_relation g R) :
    cont_diff_at_complex_linear_apply w Y = ∑ q : power_series_order_ideal g × power_series_order_ideal g, Y q.1 q.2 • Matrix.of fun i j => w (i, j) q := by
  ext i j
  simp [cont_diff_at_complex_linear_apply, Matrix.sum_apply, mul_comm]

private lemma matrix_action_single_1 {R : Type} [CommRing R] (w : HomogeneousDerivationPolynomial g R) (q : power_series_order_ideal g × power_series_order_ideal g) :
    cont_diff_at_complex_linear_apply w (single q.1 q.2 1) = Matrix.of fun i j => w (i, j) q := by
  ext i j
  simp only [cont_diff_at_complex_linear_apply, of_apply, single_apply]
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    rw [ite_eq_right_iff.2 fun h => absurd (Prod.ext h.1 h.2).symm hb, mul_zero]
  · simp

private lemma matrix_eq_sum_single_1 {R : Type} [CommRing R] (Y : upper_half_plane_relation g R) :
    Y = ∑ q : power_series_order_ideal g × power_series_order_ideal g, Y q.1 q.2 • single q.1 q.2 (1 : R) := by
  ext i j
  simp [Matrix.sum_apply, single_apply, Fintype.sum_prod_type, ite_and]

private lemma to_real_int_matrix (M : upper_half_plane_relation g ℤ) : toR (exists_derivation_over_algebraic_extension M) = M.map (Int.cast : ℤ → ℝ) := by
  ext
  simp [toR, exists_derivation_over_algebraic_extension]

private lemma to_real_mul (M M' : upper_half_plane_relation g ℚ) : toR (M * M') = toR M * toR M' :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private lemma matrix_action_mem_residue_set {𝔩 : Lie g} {N : ℕ} {v : HomogeneousDerivationPolynomial g ℤ} (wed_100 : HomogeneousMetricData 𝔩 N v) (Y : upper_half_plane_relation g ℝ) :
    cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℝ)) Y ∈ derivation_residue_set 𝔩 := by
  rw [matrix_eq_sum_smul_basis]
  refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ ?_
  have h := to_real_mem_derivation_residue (wed_100.2 (single q.1 q.2 1)).1
  rw [to_real_int_matrix, matrix_action_single_1] at h
  convert h using 1
  ext i j
  simp

private lemma trace_difference_mul_eq_zero {𝔩 : Lie g} {N : ℕ} {v : HomogeneousDerivationPolynomial g ℤ} (wed_100 : HomogeneousMetricData 𝔩 N v) (Y : upper_half_plane_relation g ℝ) :
    ∀ Z ∈ derivation_residue_set 𝔩, (((N : ℝ) • Y - cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℝ)) Y) * Z).trace = 0 := by
  intro Z int_109
  induction int_109 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨B, hB, rfl⟩ := hx
    show (((N : ℝ) • Y - cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℝ)) Y) * toR B).trace = 0
    have h_le_487 : ∀ q : power_series_order_ideal g × power_series_order_ideal g,
        toR ((N : ℚ) • exists_derivation_over_algebraic_extension (single q.1 q.2 1) - exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v (single q.1 q.2 1))) =
          (N : ℝ) • single q.1 q.2 1 - Matrix.of fun i j => (v.map (Int.cast : ℤ → ℝ)) (i, j) q := by
      intro q
      rw [matrix_action_single_1]
      ext i j
      simp only [toR, exists_derivation_over_algebraic_extension, map_apply, Matrix.sub_apply, Matrix.smul_apply, single_apply, of_apply]
      split_ifs <;> simp
    have key : (N : ℝ) • Y - cont_diff_at_complex_linear_apply (v.map (Int.cast : ℤ → ℝ)) Y = ∑ q : power_series_order_ideal g × power_series_order_ideal g, Y q.1 q.2 •
        toR ((N : ℚ) • exists_derivation_over_algebraic_extension (single q.1 q.2 1) - exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v (single q.1 q.2 1))) := by
      rw [matrix_eq_sum_smul_basis]
      conv_lhs => arg 1; arg 2; rw [matrix_eq_sum_single_1 Y]
      simp only [h_le_487, Finset.smul_sum, smul_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_comm]
    rw [key, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [smul_mul_assoc, trace_smul, ← to_real_mul, trace_to_real_2, (wed_100.2 (single q.1 q.2 1)).2 B hB]
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
  | smul a x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]

private lemma trace_commutator_identity (A B C : upper_half_plane_relation g ℝ) :
    ((A * B - B * A) * C).trace = -(B * (A * C - C * A)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle B C A]
  ring

private lemma trace_commutator_invariant (A B C : upper_half_plane_relation g ℝ) :
    ((A * B - B * A) * C).trace = (A * (B * C - C * B)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle A C B]

section Abstract
variable {R : Submodule ℝ (upper_half_plane_relation g ℝ)} (hnd : ∀ Y ∈ R, (∀ Z ∈ R, (Y * Z).trace = 0) → Y = 0)
  {N : ℝ} {e : upper_half_plane_relation g ℝ → upper_half_plane_relation g ℝ} (hmem : ∀ Y, e Y ∈ R)
  (h_loc_2977 : ∀ Y, ∀ Z ∈ R, ((N • Y - e Y) * Z).trace = 0)
include hnd hmem h_loc_2977

private lemma projection_on_range (Y : upper_half_plane_relation g ℝ) (hY : Y ∈ R) : e Y = N • Y :=
  (sub_eq_zero.mp (hnd _ (R.sub_mem (R.smul_mem N hY) (hmem Y)) (h_loc_2977 Y))).symm

omit hnd in
private lemma projection_trace_self_adjoint (hN : N ≠ 0) (Y Z : upper_half_plane_relation g ℝ) : (e Y * Z).trace = (Y * e Z).trace := by
  have h1 := h_loc_2977 Z (e Y) (hmem Y)
  have h2 := h_loc_2977 Y (e Z) (hmem Z)
  rw [trace_mul_comm] at h1 h2
  rw [mul_sub, trace_sub, mul_smul_comm, trace_smul, smul_eq_mul, sub_eq_zero] at h1 h2
  apply mul_left_cancel₀ hN
  rw [h1, trace_mul_comm Y, h2, trace_mul_comm]

private lemma projection_commutes_with_commutator {J : upper_half_plane_relation g ℝ} (blo_104 : ∀ Y ∈ R, J * Y - Y * J ∈ R) (Y : upper_half_plane_relation g ℝ) :
    e (J * Y - Y * J) = J * e Y - e Y * J := by
  have hD : e (J * Y - Y * J) - (J * e Y - e Y * J) ∈ R := R.sub_mem (hmem _) (blo_104 _ (hmem Y))
  refine sub_eq_zero.mp (hnd _ hD fun Z int_109 => ?_)
  have a1 := h_loc_2977 (J * Y - Y * J) Z int_109
  have a2 := h_loc_2977 Y _ (blo_104 Z int_109)
  rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, smul_eq_mul, sub_eq_zero] at a1 a2
  rw [sub_mul, trace_sub, ← a1, trace_commutator_identity J Y Z, trace_commutator_identity J (e Y) Z, ← a2]
  ring

private lemma projection_residual_centralizes (hN : N ≠ 0) (h_loc_19016 : ∀ Y ∈ R, ∀ Z ∈ R, Y * Z - Z * Y ∈ R)
    {J : upper_half_plane_relation g ℝ} (blo_104 : ∀ Y ∈ R, J * Y - Y * J ∈ R) :
    ∀ Y ∈ R, (J - N⁻¹ • e J) * Y = Y * (J - N⁻¹ • e J) ∧ ((J - N⁻¹ • e J) * Y).trace = 0 := by
  have hW : J - N⁻¹ • e J = N⁻¹ • (N • J - e J) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hN, one_smul]
  have h_mem_792 : ∀ Z ∈ R, ((J - N⁻¹ • e J) * Z).trace = 0 := by
    intro Z int_109
    rw [hW, smul_mul_assoc, trace_smul, h_loc_2977 J Z int_109, smul_zero]
  have hA : N⁻¹ • e J ∈ R := R.smul_mem _ (hmem J)
  intro Y hY
  refine ⟨sub_eq_zero.mp (hnd _ ?_ fun Z int_109 => ?_), h_mem_792 Y hY⟩
  · have : (J - N⁻¹ • e J) * Y - Y * (J - N⁻¹ • e J) =
        (J * Y - Y * J) - (N⁻¹ • e J * Y - Y * (N⁻¹ • e J)) := by
      rw [sub_mul, mul_sub]
      abel
    rw [this]
    exact R.sub_mem (blo_104 Y hY) (h_loc_19016 _ hA Y hY)
  · rw [trace_commutator_invariant]
    exact h_mem_792 _ (h_loc_19016 Y hY Z int_109)

end Abstract

theorem lie_trace_nondegenerate : lie_trace_nondegeneracy := by
  intro g 𝔩 τ h
  have hnd := trace_pairing_nondegenerate_1 h
  have h_loc_19016 : ∀ Y ∈ derivation_residue_set 𝔩, ∀ Z ∈ derivation_residue_set 𝔩, Y * Z - Z * Y ∈ derivation_residue_set 𝔩 := ((period_coordinate_list_holds g).2.2 𝔩).2.2.1
  have hiff : ∀ N, subalgebra_compatibility (𝔩 : Set (upper_half_plane_relation g ℚ)) N ↔ ∃ v, HomogeneousMetricData 𝔩 N v := by
    intro N
    constructor
    · rintro ⟨hN, hD⟩
      choose B hB using fun q : power_series_order_ideal g × power_series_order_ideal g => hD (single q.1 q.2 1)
      exact ⟨_, homogeneous_metric_of_trace_eq_zero hN B fun q => ⟨(hB q).1, (hB q).2⟩⟩
    · rintro ⟨v, hN, wed_100⟩
      exact ⟨hN, fun A => ⟨cont_diff_at_complex_linear_apply v A, wed_100 A⟩⟩
  have hex : ∃ N, subalgebra_compatibility (𝔩 : Set (upper_half_plane_relation g ℚ)) N := by
    choose P hP h_loc_10913 using fun q : power_series_order_ideal g × power_series_order_ideal g => exists_trace_orthogonal_projection (trace_pairing_nondegenerate_3 h) (single q.1 q.2 1)
    obtain ⟨N, hN, hB⟩ := exists_common_height_denominator P
    choose B hB using hB
    refine ⟨N, (hiff N).2 ⟨_, homogeneous_metric_of_trace_eq_zero hN B fun q => ⟨?_, fun Y hY => ?_⟩⟩⟩
    · rw [hB q]
      exact Submodule.smul_mem _ _ (hP q)
    · have e1 : exists_derivation_over_algebraic_extension (single q.1 q.2 (1 : ℤ)) = single q.1 q.2 1 := by
        ext i j
        simp only [exists_derivation_over_algebraic_extension, map_apply, single_apply]
        split_ifs <;> simp
      rw [hB q, e1, ← smul_sub, smul_mul_assoc, trace_smul, h_loc_10913 q Y hY, smul_zero]
  obtain ⟨N₀, hN₀⟩ := hex
  obtain ⟨v₀, hv₀⟩ := (hiff N₀).1 hN₀
  have h_loc_21135 : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hv₀.1.ne'
  refine ⟨conjugate_mem_residue_set_1 h, hnd, ⟨N₀, hN₀⟩, hiff,
    ⟨(N₀ : ℝ)⁻¹ • cont_diff_at_complex_linear_apply (v₀.map (Int.cast : ℤ → ℝ)) (complex_of_rooted_direction_system τ),
      Submodule.smul_mem _ _ (matrix_action_mem_residue_set hv₀ _),
      projection_residual_centralizes hnd (matrix_action_mem_residue_set hv₀) (trace_difference_mul_eq_zero hv₀) h_loc_21135 h_loc_19016 (commutator_mem_residue_space_1 h)⟩, ?_⟩
  intro N v wed_100
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast wed_100.1.ne'
  exact ⟨matrix_action_mem_residue_set wed_100, projection_on_range hnd (matrix_action_mem_residue_set wed_100) (trace_difference_mul_eq_zero wed_100),
    projection_trace_self_adjoint (matrix_action_mem_residue_set wed_100) (trace_difference_mul_eq_zero wed_100) hN,
    projection_commutes_with_commutator hnd (matrix_action_mem_residue_set wed_100) (trace_difference_mul_eq_zero wed_100) (commutator_mem_residue_space_1 h)⟩

end SiegelGeometry
