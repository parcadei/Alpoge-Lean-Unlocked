import Mathlib
import P.DisjointAverageNormDistBounds_M52385

set_option autoImplicit false
namespace SiegelGeometry

open Matrix Complex
open scoped ComplexOrder

section DifferentialCoordinateSystem

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped MatrixOrder in
private theorem positive_definite_complexification_iff {A : Matrix n n ℝ} :
    (A.map ofReal).PosDef ↔ A.PosDef := by
  have h_loc_15228 : Function.Semiconj (ofReal : ℝ → ℂ) star star := fun r => by simp
  constructor
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · have h1 := h.isHermitian
      unfold IsHermitian at h1 ⊢
      rw [← conjTranspose_map _ h_loc_15228] at h1
      exact Matrix.map_injective ofReal_injective h1
    · intro x hx
      have hx' : (fun i => (x i : ℂ)) ≠ 0 := fun h0 => hx (funext fun i => by
        simpa using congrFun h0 i)
      have := h.dotProduct_mulVec_pos hx'
      have e : star (fun i => (x i : ℂ)) ⬝ᵥ (A.map ofReal *ᵥ fun i => (x i : ℂ)) =
          ((star x ⬝ᵥ (A *ᵥ x) : ℝ) : ℂ) := by
        simp [dotProduct, mulVec]
      rw [e] at this
      simpa using this
  · intro h
    have hA : 0 ≤ A := by
      rw [Matrix.nonneg_iff_posSemidef]; exact h.posSemidef
    have analytic_condition_12 : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA
    have h_lt_1192 : (CFC.sqrt A)ᴴ = CFC.sqrt A := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq
    have is_unit_of_matrix_base_change : A.map ofReal = ((CFC.sqrt A).map ofReal)ᴴ * (CFC.sqrt A).map ofReal := by
      rw [← conjTranspose_map _ h_loc_15228, h_lt_1192]
      conv_lhs => rw [← analytic_condition_12]
      exact Matrix.map_mul (f := Complex.ofRealHom)
    have h_loc_19974 : (A.map ofReal).PosSemidef := by
      rw [is_unit_of_matrix_base_change]; exact posSemidef_conjTranspose_mul_self _
    rw [h_loc_19974.posDef_iff_det_ne_zero]
    have : (A.map ofReal).det = ((A.det : ℝ) : ℂ) := by
      exact (RingHom.map_det Complex.ofRealHom A).symm
    rw [this, ofReal_ne_zero]
    exact h.det_pos.ne'

omit [DecidableEq n] in
private theorem is_open_pos_def_locus {X : Type*} [TopologicalSpace X] {f : X → Matrix n n ℂ}
    (hf : Continuous f) (hH : ∀ x, (f x).IsHermitian) : IsOpen {x | (f x).PosDef} := by
  have hc : Continuous fun p : X × (n → ℂ) => (star p.2 ⬝ᵥ (f p.1 *ᵥ p.2)).re := by
    fun_prop
  rw [isOpen_iff_eventually]
  intro x₀ hx₀
  have hK : IsCompact (Metric.sphere (0 : n → ℂ) 1) := isCompact_sphere 0 1
  have exi_115 : ∀ᶠ x in nhds x₀, ∀ v ∈ Metric.sphere (0 : n → ℂ) 1,
      0 < (star v ⬝ᵥ (f x *ᵥ v)).re := by
    refine hK.eventually_forall_of_forall_eventually fun v wed_100 => ?_
    have height_cons_one_le_sum : v ≠ 0 := by
      rintro rfl
      simp at wed_100
    have hpos : 0 < (star v ⬝ᵥ (f x₀ *ᵥ v)).re :=
      (Complex.pos_iff.mp (hx₀.dotProduct_mulVec_pos height_cons_one_le_sum)).1
    exact continuousAt_const.eventually_lt hc.continuousAt hpos
  refine exi_115.mono fun x hx => posDef_iff_dotProduct_mulVec.mpr ⟨hH x, fun v wed_100 => ?_⟩
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr wed_100
  have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : n → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hr.ne']
  have h1 := hx _ hw
  rw [star_smul, star_trivial, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul,
    Complex.real_smul, Complex.re_ofReal_mul] at h1
  have twisted_real_part_cosine_bound : 0 < (star v ⬝ᵥ (f x *ᵥ v)).re := pos_of_mul_pos_right h1 (by positivity)
  refine Complex.pos_iff.mpr ⟨twisted_real_part_cosine_bound, ?_⟩
  have has_fderiv_at_im_of_has_deriv_at := (hH x).im_star_dotProduct_mulVec_self v
  simpa using has_fderiv_at_im_of_has_deriv_at.symm

omit [DecidableEq n] in
private theorem dot_product_conj_transpose_mul_vec (z : Matrix n n ℂ) (v w : n → ℂ) :
    star v ⬝ᵥ (zᴴ *ᵥ w) = star (z *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, star_mulVec]

private theorem is_unit_of_pos_def_kernel {z P : Matrix n n ℂ} (hP : P.PosDef)
    (h : ∀ v, z *ᵥ v = 0 → star v ⬝ᵥ (P *ᵥ v) = 0) : IsUnit z := by
  refine mulVec_injective_iff_isUnit.mp fun v w hvw => ?_
  by_contra eva_108
  have hz : z *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  have hpos := hP.dotProduct_mulVec_pos (sub_ne_zero.mpr eva_108)
  rw [h _ hz] at hpos
  exact lt_irrefl _ hpos

omit [Fintype n] [DecidableEq n] in
private theorem hermitian_of_real_symmetric {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (A.map ofReal).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, hA.apply i j]

private theorem complexified_inverse_mul_identities {A : Matrix n n ℝ} (hA : IsUnit A.det) :
    (A⁻¹).map ofReal * A.map ofReal = 1 ∧ A.map ofReal * (A⁻¹).map ofReal = 1 := by
  constructor
  · have e : (A⁻¹ * A).map ofReal = (A⁻¹).map ofReal * A.map ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)
    rw [← e, nonsing_inv_mul A hA]
    simp
  · have e : (A * A⁻¹).map ofReal = A.map ofReal * (A⁻¹).map ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)
    rw [← e, mul_nonsing_inv A hA]
    simp

end DifferentialCoordinateSystem

variable {g : ℕ}

private theorem det_sub_conj_eq_im_det (τ : WittCoordinateLift g) : τ - disjoint_average_norm_dist_bounds τ = (2 * I) • (τ.map im).map ofReal := by
  ext i j
  simp only [disjoint_average_norm_dist_bounds, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.sub_conj]
  push_cast
  ring

private theorem conj_transpose_eq_conj_of_symm {τ : WittCoordinateLift g} (hτ : τ.IsSymm) : τᴴ = disjoint_average_norm_dist_bounds τ := by
  ext i j
  simp [disjoint_average_norm_dist_bounds, conjTranspose_apply, hτ.apply i j]

private theorem lift_preserves_symmetry {τ : WittCoordinateLift g} (hτ : τ.IsSymm) : (disjoint_average_norm_dist_bounds τ).IsSymm := by
  ext i j
  simp [disjoint_average_norm_dist_bounds, hτ.apply i j]

private theorem conj_transpose_conj_eq_of_symm {τ : WittCoordinateLift g} (hτ : τ.IsSymm) : (disjoint_average_norm_dist_bounds τ)ᴴ = τ := by
  ext i j
  simp [disjoint_average_norm_dist_bounds, conjTranspose_apply, hτ.apply i j]

private theorem imaginary_part_symmetric {τ : WittCoordinateLift g} (hτ : τ.IsSymm) : (τ.map im).IsSymm := by
  ext i j
  simp [hτ.apply i j]

private theorem inv_sub_conj_eq_smul_inv_im {τ₀ : WittCoordinateLift g} (h₀ : τ₀ ∈ exi_130 g) :
    (τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ = (-(I / 2)) • ((τ₀.map im)⁻¹).map ofReal := by
  have dif_105 : IsUnit (τ₀.map im).det := (isUnit_iff_isUnit_det _).mp h₀.2.isUnit
  rw [det_sub_conj_eq_im_det]
  refine inv_eq_left_inv ?_
  rw [smul_mul_smul_comm, (complexified_inverse_mul_identities dif_105).1]
  have hI : -(I / 2) * (2 * I) = 1 := by
    rw [show -(I / 2) * (2 * I) = -(I * I) by ring, I_mul_I, neg_neg]
  rw [hI, one_smul]

private theorem inverse_shift_adjoint_identity {τ₀ : WittCoordinateLift g} (h₀ : τ₀ ∈ exi_130 g) (s : WittCoordinateLift g) :
    (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s =
      (I / 2) • (((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + s) - ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + s)ᴴ) -
        ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + s)ᴴ * (τ₀.map im).map ofReal * ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + s) := by
  have dif_105 : IsUnit (τ₀.map im).det := (isUnit_iff_isUnit_det _).mp h₀.2.isUnit
  have hinv := complexified_inverse_mul_identities dif_105
  have h_loc_19264 : (((τ₀.map im)⁻¹).map ofReal)ᴴ = ((τ₀.map im)⁻¹).map ofReal :=
    hermitian_of_real_symmetric (imaginary_part_symmetric h₀.1).inv
  have hleft : ∀ M : WittCoordinateLift g, ((τ₀.map im)⁻¹).map ofReal * ((τ₀.map im).map ofReal * M) = M := by
    intro M
    rw [← Matrix.mul_assoc, hinv.1, Matrix.one_mul]
  rw [inv_sub_conj_eq_smul_inv_im h₀]
  simp only [conjTranspose_add, conjTranspose_smul, h_loc_19264, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hinv.2, Matrix.mul_one, hleft]
  simp only [star_neg, star_div₀, star_def, conj_I, map_ofNat]
  match_scalars <;> first
    | ring1
    | (ring_nf; simp [I_sq]; ring1)

private theorem imaginary_part_adjoint_difference {τ₀ τ : WittCoordinateLift g} (h₀ : τ₀.IsSymm) (hτ : τ.IsSymm) :
    (τ.map im).map ofReal + (τ₀.map im).map ofReal =
      (I / 2) • ((τ - disjoint_average_norm_dist_bounds τ₀)ᴴ - (τ - disjoint_average_norm_dist_bounds τ₀)) := by
  rw [conjTranspose_sub, conj_transpose_eq_conj_of_symm hτ, conj_transpose_conj_eq_of_symm h₀]
  have e : disjoint_average_norm_dist_bounds τ - τ₀ - (τ - disjoint_average_norm_dist_bounds τ₀) = -((τ - disjoint_average_norm_dist_bounds τ) + (τ₀ - disjoint_average_norm_dist_bounds τ₀)) := by abel
  rw [e, det_sub_conj_eq_im_det, det_sub_conj_eq_im_det, ← smul_add, smul_neg, smul_smul]
  have hI : I / 2 * (2 * I) = -1 := by
    rw [show I / 2 * (2 * I) = I * I by ring, I_mul_I]
  rw [hI, neg_one_smul, neg_neg]

private theorem inverse_congruence_imaginary_part {τ₀ τ : WittCoordinateLift g} (h₀ : τ₀.IsSymm) (hτ : τ.IsSymm)
    (hu : IsUnit (τ - disjoint_average_norm_dist_bounds τ₀).det) :
    (I / 2) • ((τ - disjoint_average_norm_dist_bounds τ₀)⁻¹ - ((τ - disjoint_average_norm_dist_bounds τ₀)⁻¹)ᴴ) -
        ((τ - disjoint_average_norm_dist_bounds τ₀)⁻¹)ᴴ * (τ₀.map im).map ofReal * (τ - disjoint_average_norm_dist_bounds τ₀)⁻¹ =
      ((τ - disjoint_average_norm_dist_bounds τ₀)⁻¹)ᴴ * (τ.map im).map ofReal * (τ - disjoint_average_norm_dist_bounds τ₀)⁻¹ := by
  have h_loc_19454 : (τ - disjoint_average_norm_dist_bounds τ₀) * (τ - disjoint_average_norm_dist_bounds τ₀)⁻¹ = 1 := mul_nonsing_inv _ hu
  have hzu : ((τ - disjoint_average_norm_dist_bounds τ₀)⁻¹)ᴴ * (τ - disjoint_average_norm_dist_bounds τ₀)ᴴ = 1 := by
    rw [← conjTranspose_mul, h_loc_19454, conjTranspose_one]
  have hsum : ((τ - disjoint_average_norm_dist_bounds τ₀)⁻¹)ᴴ * (τ.map im).map ofReal * (τ - disjoint_average_norm_dist_bounds τ₀)⁻¹ +
      ((τ - disjoint_average_norm_dist_bounds τ₀)⁻¹)ᴴ * (τ₀.map im).map ofReal * (τ - disjoint_average_norm_dist_bounds τ₀)⁻¹ =
      (I / 2) • ((τ - disjoint_average_norm_dist_bounds τ₀)⁻¹ - ((τ - disjoint_average_norm_dist_bounds τ₀)⁻¹)ᴴ) := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, imaginary_part_adjoint_difference h₀ hτ, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, hzu, Matrix.one_mul, Matrix.mul_assoc, h_loc_19454, Matrix.mul_one]
  rw [← hsum]
  abel

private theorem pos_def_complex_imaginary_part {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) : ((τ.map im).map ofReal).PosDef :=
  positive_definite_complexification_iff.mpr hτ.2

private theorem period_difference_det_is_unit {τ₀ τ : WittCoordinateLift g} (h₀ : τ₀ ∈ exi_130 g) (hτ : τ ∈ exi_130 g) :
    IsUnit (τ - disjoint_average_norm_dist_bounds τ₀).det := by
  rw [← isUnit_iff_isUnit_det]
  refine is_unit_of_pos_def_kernel ((pos_def_complex_imaginary_part hτ).add (pos_def_complex_imaginary_part h₀)) fun v wed_100 => ?_
  rw [imaginary_part_adjoint_difference h₀.1 hτ.1, smul_mulVec, sub_mulVec, wed_100, sub_zero, dotProduct_smul,
    dot_product_conj_transpose_mul_vec, wed_100, star_zero, zero_dotProduct, smul_zero]

private theorem is_unit_det_inverse_shift {τ₀ s : WittCoordinateLift g} (h₀ : τ₀ ∈ exi_130 g) (hs : s ∈ scaled_ball_mean_le_integral τ₀) :
    IsUnit ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + s).det := by
  rw [← isUnit_iff_isUnit_det]
  have hP := hs.2
  rw [inverse_shift_adjoint_identity h₀] at hP
  refine is_unit_of_pos_def_kernel hP fun v wed_100 => ?_
  rw [sub_mulVec, smul_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, wed_100,
    mulVec_zero, mulVec_zero, dotProduct_sub, dotProduct_smul, dotProduct_sub,
    dot_product_conj_transpose_mul_vec, wed_100]
  simp

private theorem cayley_mem_and_translate_eq {τ₀ τ : WittCoordinateLift g} (h₀ : τ₀ ∈ exi_130 g) (hτ : τ ∈ exi_130 g) :
    co τ₀ τ ∈ scaled_ball_mean_le_integral τ₀ ∧ translate_witt_lift τ₀ (co τ₀ τ) = τ := by
  have hu := period_difference_det_is_unit h₀ hτ
  have hsymm : (co τ₀ τ).IsSymm :=
    (hτ.1.sub (lift_preserves_symmetry h₀.1)).inv.sub (h₀.1.sub (lift_preserves_symmetry h₀.1)).inv
  have hz : (τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + co τ₀ τ = (τ - disjoint_average_norm_dist_bounds τ₀)⁻¹ := by
    simp [co]
  refine ⟨⟨hsymm, ?_⟩, ?_⟩
  · rw [inverse_shift_adjoint_identity h₀, hz, inverse_congruence_imaginary_part h₀.1 hτ.1 hu]
    have hzu : IsUnit (τ - disjoint_average_norm_dist_bounds τ₀)⁻¹ :=
      isUnit_nonsing_inv_iff.mpr ((isUnit_iff_isUnit_det _).mpr hu)
    exact (IsUnit.posDef_star_left_conjugate_iff hzu).mpr (pos_def_complex_imaginary_part hτ)
  · rw [translate_witt_lift, hz, nonsing_inv_nonsing_inv _ hu]
    abel

private theorem translate_mem_and_coordinate_eq {τ₀ s : WittCoordinateLift g} (h₀ : τ₀ ∈ exi_130 g) (hs : s ∈ scaled_ball_mean_le_integral τ₀) :
    translate_witt_lift τ₀ s ∈ exi_130 g ∧ co τ₀ (translate_witt_lift τ₀ s) = s := by
  have hz := is_unit_det_inverse_shift h₀ hs
  have hsub : translate_witt_lift τ₀ s - disjoint_average_norm_dist_bounds τ₀ = ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + s)⁻¹ := by
    rw [translate_witt_lift]
    abel
  have h_loc_20857 : ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + s).IsSymm := (h₀.1.sub (lift_preserves_symmetry h₀.1)).inv.add hs.1
  have h_loc_3482 : (translate_witt_lift τ₀ s).IsSymm := (lift_preserves_symmetry h₀.1).add h_loc_20857.inv
  have hu : IsUnit (translate_witt_lift τ₀ s - disjoint_average_norm_dist_bounds τ₀).det := by
    rw [hsub]
    exact isUnit_nonsing_inv_det _ hz
  have key := inverse_congruence_imaginary_part h₀.1 h_loc_3482 hu
  rw [hsub, nonsing_inv_nonsing_inv _ hz] at key
  have hM := hs.2
  rw [inverse_shift_adjoint_identity h₀, key] at hM
  refine ⟨⟨h_loc_3482, positive_definite_complexification_iff.mp
    ((IsUnit.posDef_star_left_conjugate_iff ((isUnit_iff_isUnit_det _).mpr hz)).mp hM)⟩, ?_⟩
  rw [co, hsub, nonsing_inv_nonsing_inv _ hz]
  abel

private theorem convex_cayley_domain {τ₀ : WittCoordinateLift g} (h₀ : τ₀ ∈ exi_130 g) : Convex ℝ (scaled_ball_mean_le_integral τ₀) := by
  rw [convex_iff_forall_pos]
  intro s hs t ht a b ha hb hab
  refine ⟨(hs.1.smul a).add (ht.1.smul b), ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have local_valuation_transfer_of_variable_family : (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal -
        (a • s + (1 - a) • t)ᴴ * (τ₀.map im).map ofReal * (a • s + (1 - a) • t) =
      (a : ℂ) • ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s) +
        ((1 - a : ℝ) : ℂ) • ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - tᴴ * (τ₀.map im).map ofReal * t) +
        ((a * (1 - a) : ℝ) : ℂ) • ((s - t)ᴴ * (τ₀.map im).map ofReal * (s - t)) := by
    rw [← Complex.coe_smul a s, ← Complex.coe_smul (1 - a) t]
    simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_smul, star_def, conj_ofReal,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul]
    push_cast
    match_scalars <;> ring
  rw [local_valuation_transfer_of_variable_family]
  have hY : ((τ₀.map im).map ofReal).PosSemidef := (pos_def_complex_imaginary_part h₀).posSemidef
  refine ((hs.2.smul (a := (a : ℂ)) ?_).add (ht.2.smul (a := ((1 - a : ℝ) : ℂ)) ?_)).add_posSemidef
    ((hY.conjTranspose_mul_mul_same (s - t)).smul (a := ((a * (1 - a) : ℝ) : ℂ)) ?_)
  · exact_mod_cast ha
  · exact_mod_cast hb
  · exact_mod_cast (mul_pos ha hb).le

private theorem cayley_domain_eq_open_inter_symm {τ₀ : WittCoordinateLift g} (h₀ : τ₀ ∈ exi_130 g) :
    ∃ O, IsOpen O ∧ scaled_ball_mean_le_integral τ₀ = O ∩ {s | s.IsSymm} := by
  have h_loc_19264 : (((τ₀.map im)⁻¹).map ofReal)ᴴ = ((τ₀.map im)⁻¹).map ofReal :=
    hermitian_of_real_symmetric (imaginary_part_symmetric h₀.1).inv
  refine ⟨{s | ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal -
      sᴴ * (τ₀.map im).map ofReal * s).PosDef}, is_open_pos_def_locus ?_ fun s => ?_, ?_⟩
  · exact continuous_const.sub
      ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id)
  · refine IsHermitian.sub ?_ (isHermitian_conjTranspose_mul_mul s (pos_def_complex_imaginary_part h₀).isHermitian)
    rw [IsHermitian, conjTranspose_smul, h_loc_19264]
    norm_num
  · ext s
    simp only [scaled_ball_mean_le_integral, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact and_comm

private theorem continuous_on_cayley {τ₀ : WittCoordinateLift g} (h₀ : τ₀ ∈ exi_130 g) :
    ContinuousOn (co τ₀) (exi_130 g) := by
  intro τ hτ
  have dif_105 := period_difference_det_is_unit h₀ hτ
  have hinv : ContinuousAt Inv.inv (τ - disjoint_average_norm_dist_bounds τ₀) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ dif_105.ne_zero
  have hsub : ContinuousAt (fun x : WittCoordinateLift g => x - disjoint_average_norm_dist_bounds τ₀) τ :=
    (continuous_id.sub continuous_const).continuousAt
  exact ((ContinuousAt.comp (f := fun x : WittCoordinateLift g => x - disjoint_average_norm_dist_bounds τ₀) hinv hsub).sub
    continuousAt_const).continuousWithinAt

private theorem continuous_on_inverse_cayley {τ₀ : WittCoordinateLift g} (h₀ : τ₀ ∈ exi_130 g) :
    ContinuousOn (translate_witt_lift τ₀) (scaled_ball_mean_le_integral τ₀) := by
  intro s hs
  have dif_105 := is_unit_det_inverse_shift h₀ hs
  have hinv : ContinuousAt Inv.inv ((τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + s) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ dif_105.ne_zero
  have log_height_add_le_of_finrank_le : ContinuousAt (fun x : WittCoordinateLift g => (τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + x) s :=
    (continuous_const.add continuous_id).continuousAt
  exact (continuousAt_const.add
    (ContinuousAt.comp (f := fun x : WittCoordinateLift g => (τ₀ - disjoint_average_norm_dist_bounds τ₀)⁻¹ + x) hinv log_height_add_le_of_finrank_le)).continuousWithinAt

theorem polynomial_continuity : mv_polynomial_continuity_condition := by
  intro g τ₀ h₀
  exact ⟨fun τ hτ => cayley_mem_and_translate_eq h₀ hτ,
    fun s hs => ⟨(translate_mem_and_coordinate_eq h₀ hs).1, (translate_mem_and_coordinate_eq h₀ hs).2,
      (isUnit_iff_ne_zero.mp (is_unit_det_inverse_shift h₀ hs))⟩,
    sub_self _, convex_cayley_domain h₀, cayley_domain_eq_open_inter_symm h₀, continuous_on_cayley h₀, continuous_on_inverse_cayley h₀⟩

end SiegelGeometry
