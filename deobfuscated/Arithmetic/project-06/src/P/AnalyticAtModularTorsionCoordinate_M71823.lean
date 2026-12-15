module
public import P.ComputableIte_M12132
import P.ModularTorsionValueSmul_M34984
import P.UpperHalfPlaneValueNeZero_M43155

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real
open scoped MatrixGroups Topology

variable {p : ℕ} [Fact p.Prime]

def residue_matrix_2 (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, -1; 1, 1]

private lemma matrix_eq_member_of_pointwise_agreement {ι : Type*} [Fintype ι] (hι : Fintype.card ι < p)
    (U : ι → Matrix (Fin 2) (Fin 2) (ZMod p)) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : ∀ a, a ≠ 0 → ∃ i, M *ᵥ a = U i *ᵥ a) : ∃ i, M = U i := by
  choose f hf using fun t : ZMod p => h ![1, t] (fun e => by simpa using congrFun e 0)
  obtain ⟨s, t, hst, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by rwa [ZMod.card])
  refine ⟨f s, ?_⟩
  have hs := hf s
  have ht := e ▸ hf t
  have row : ∀ i, M i 0 = U (f s) i 0 ∧ M i 1 = U (f s) i 1 := by
    intro i
    have a := congrFun hs i
    have b := congrFun ht i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] at a b
    have h1 : M i 1 = U (f s) i 1 :=
      mul_right_cancel₀ (sub_ne_zero.2 hst) (by linear_combination a - b)
    exact ⟨by linear_combination a - s * h1, h1⟩
  ext i j
  fin_cases j
  · exact (row i).1
  · exact (row i).2

theorem exp_two_pi_i_div_three_eq_rho : Complex.exp (2 * π * Complex.I / 3) = (ρ : ℂ) := by
  have h : (2 * π * Complex.I / 3 : ℂ) = ((π - π / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  refine Complex.ext ?_ ?_
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num [ρ]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub, Real.sin_pi_div_three]
    norm_num [ρ]

private lemma coe_st_smul (τ : ℍ) :
    (((ModularGroup.S * ModularGroup.T) • τ : ℍ) : ℂ) = -((τ : ℂ) + 1)⁻¹ := by
  rw [mul_smul, modular_S_smul, modular_T_smul]
  simp only [coe_vadd, Complex.ofReal_one, inv_neg, add_comm]

private lemma rho_add_one_ne_zero : (ρ : ℂ) + 1 ≠ 0 := fun h =>
  pow_ne_zero 2 ρ.ne_zero (by linear_combination ρ_sq - h)

private lemma rho_sq_ne_one : (ρ : ℂ) ^ 2 ≠ 1 := fun h => by
  have h1 : (ρ : ℂ) = -2 := by linear_combination ρ_sq - h
  have h2 := ρ_sq
  rw [h1] at h2
  norm_num at h2

private lemma st_fixes_rho : (ModularGroup.S * ModularGroup.T) • ρ = ρ := by
  ext
  rw [coe_st_smul]
  have := rho_add_one_ne_zero
  field_simp
  linear_combination -ρ_sq

private lemma reduce_modular_st :
    (ModularGroup.S * ModularGroup.T).1.map ((↑) : ℤ → ZMod p) = residue_matrix_2 p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [residue_matrix_2, ModularGroup.coe_S, ModularGroup.coe_T]

private lemma residue_mul_adjugate_apply (u : Fin 2 → ZMod p) :
    residue_matrix_2 p *ᵥ (residue_matrix_2 p).adjugate *ᵥ u = u := by
  rw [mulVec_mulVec, mul_adjugate]
  simp [residue_matrix_2, det_fin_two]

private lemma automorphy_factor_st_rho : automorphy_factor (ModularGroup.S * ModularGroup.T) ρ = ρ + 1 := by
  simp [automorphy_factor, ModularGroup.coe_S, ModularGroup.coe_T]

private lemma upper_half_plane_function_zero_at_elliptic : upper_half_plane_function ρ = 0 := by
  have h := (upper_half_plane_transformation (ModularGroup.S * ModularGroup.T) ρ).1
  rw [st_fixes_rho, automorphy_factor_st_rho] at h
  refine (mul_eq_zero.1 (?_ : ((ρ : ℂ) ^ 2 - 1) * upper_half_plane_function ρ = 0)).resolve_left
    (sub_ne_zero.2 rho_sq_ne_one)
  linear_combination -h - upper_half_plane_function ρ * ((ρ : ℂ) ^ 2 + 3 * ρ + 1) * ρ_sq

private lemma modular_value_rho_ne_zero : upper_half_plane_function_1 ρ ≠ 0 := fun h =>
  upper_half_plane_value_ne_zero_1 ρ (by simp [upper_half_plane_value, h, upper_half_plane_function_zero_at_elliptic])

private lemma modular_torsion_value_neg (u : Fin 2 → ZMod p) (τ : ℍ) : modular_torsion_value p (-u) τ = modular_torsion_value p u τ := by
  have h := modular_torsion_value_smul p (-1) u τ
  have hM : (-1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hM, ModularGroup.SL_neg_smul, one_smul, neg_mulVec, one_mulVec] at h
  simpa [automorphy_factor] using h

private lemma torsion_value_adjugate_at_rho (u : Fin 2 → ZMod p) :
    modular_torsion_value p ((residue_matrix_2 p).adjugate *ᵥ u) ρ = (ρ : ℂ) ^ 2 * modular_torsion_value p u ρ := by
  have h := modular_torsion_value_smul p (ModularGroup.S * ModularGroup.T) ((residue_matrix_2 p).adjugate *ᵥ u) ρ
  rw [reduce_modular_st, residue_mul_adjugate_apply, st_fixes_rho, automorphy_factor_st_rho] at h
  rw [h]
  linear_combination (-modular_torsion_value p ((residue_matrix_2 p).adjugate *ᵥ u) ρ * ((ρ : ℂ) ^ 2 + ρ - 1)) * ρ_sq

private lemma torsion_eq_up_to_sign (hS : torsion_separation_and_pair_fourier_expansions) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : modular_torsion_value p a ρ = modular_torsion_value p b ρ) : a = b ∨ a = -b := by
  by_contra eva_108
  rw [not_or] at eva_108
  exact (hS p a b ha hb eva_108.1 eva_108.2).1 ρ h

private lemma adjugate_mul_vec_ne_zero {u : Fin 2 → ZMod p} (hu : u ≠ 0) :
    (residue_matrix_2 p).adjugate *ᵥ u ≠ 0 := fun h =>
  hu (by rw [← residue_mul_adjugate_apply u, h, mulVec_zero])

private lemma modular_torsion_value_rho_ne_zero (hS : torsion_separation_and_pair_fourier_expansions) (hp : 3 < p) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) : modular_torsion_value p u ρ ≠ 0 := by
  intro h0
  have h3 : (3 : ZMod p) ≠ 0 := fun h =>
    absurd (Nat.le_of_dvd three_pos ((ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast h)))
      (by omega)
  have key : u 0 = 0 → u 1 = 0 → False := fun h0 h1 =>
    hu (by ext i; fin_cases i <;> simp [h0, h1])
  have h_loc_21134 : (residue_matrix_2 p).adjugate *ᵥ u = ![u 0 + u 1, -u 0] := by
    ext i
    fin_cases i <;> simp [residue_matrix_2, adjugate_fin_two, mulVec, dotProduct, Fin.sum_univ_two]
  rcases torsion_eq_up_to_sign hS (adjugate_mul_vec_ne_zero hu) hu
    (by rw [torsion_value_adjugate_at_rho, h0, mul_zero]) with e | e <;> rw [h_loc_21134] at e
  · have e0 : u 0 + u 1 = u 0 := congrFun e 0
    have e1 : -u 0 = u 1 := congrFun e 1
    exact key (by linear_combination -e1 - e0) (by linear_combination e0)
  · have e0 : u 0 + u 1 = -u 0 := congrFun e 0
    have e1 : -u 0 = -u 1 := congrFun e 1
    have h : u 0 = 0 := mul_left_cancel₀ h3 (by linear_combination e0 - e1)
    exact key h (by linear_combination e1 + h)

def indexed_residue_matrix (p : ℕ) (i : Bool × Fin 3) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  if i.1 then -residue_matrix_2 p ^ i.2.val else residue_matrix_2 p ^ i.2.val

private lemma adjugate_neg_fin_two (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    (-M).adjugate = -M.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]

theorem exists_residue_power_of_torsion_invariance (hS : torsion_separation_and_pair_fourier_expansions) (hp : 6 < p) (h : GL (Fin 2) (ZMod p))
    (hh : ∀ u : Fin 2 → ZMod p, u ≠ 0 →
      modular_torsion_coordinate 2 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) ρ = modular_torsion_coordinate 2 p u ρ) :
    ∃ i, (h : Matrix (Fin 2) (Fin 2) (ZMod p)) = indexed_residue_matrix p i := by
  have hadj : ∃ i, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate = (indexed_residue_matrix p i).adjugate := by
    refine matrix_eq_member_of_pointwise_agreement (by simpa using hp) _ _ fun u hu => ?_
    have hu' := adjugate_mul_vec_ne_zero_1 h hu
    have h3 := hh u hu
    simp only [modular_torsion_coordinate, div_left_inj' (upper_half_plane_value_ne_zero_1 ρ),
      mul_right_inj' modular_value_rho_ne_zero] at h3
    have h_mem_2233 : ∀ j : Fin 3, (residue_matrix_2 p ^ j.val).adjugate *ᵥ u ≠ 0 →
        modular_torsion_value p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) ρ =
          modular_torsion_value p ((residue_matrix_2 p ^ j.val).adjugate *ᵥ u) ρ →
        ∃ i, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u =
          (indexed_residue_matrix p i).adjugate *ᵥ u := by
      intro j hj e
      rcases torsion_eq_up_to_sign hS hu' hj e with e' | e'
      · exact ⟨(false, j), by simpa [indexed_residue_matrix] using e'⟩
      · exact ⟨(true, j), by rw [e', indexed_residue_matrix, ite_eq_left rfl, adjugate_neg_fin_two, neg_mulVec]⟩
    have hsq : (residue_matrix_2 p ^ 2).adjugate *ᵥ u =
        (residue_matrix_2 p).adjugate *ᵥ (residue_matrix_2 p).adjugate *ᵥ u := by
      rw [sq, adjugate_mul_distrib, mulVec_mulVec]
    generalize hx : modular_torsion_value p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) ρ = x at h3 h_mem_2233
    have hfac : (x - modular_torsion_value p u ρ) * (x - (ρ : ℂ) ^ 2 * modular_torsion_value p u ρ) *
        (x - (ρ : ℂ) ^ 2 * ((ρ : ℂ) ^ 2 * modular_torsion_value p u ρ)) = 0 := by
      generalize modular_torsion_value p u ρ = y at h3
      have hr : (ρ : ℂ) ^ 2 * ((ρ : ℂ) ^ 2 * y) = ρ * y := by
        linear_combination y * ((ρ : ℂ) ^ 2 - ρ) * ρ_sq
      rw [hr]
      linear_combination h3 + (x - y) * (-x * y + y ^ 2 * ((ρ : ℂ) - 1)) * ρ_sq
    rcases mul_eq_zero.1 hfac with e | e
    · rcases mul_eq_zero.1 e with e | e
      · exact h_mem_2233 0 (by simpa using hu) (by simpa using sub_eq_zero.1 e)
      · exact h_mem_2233 1 (by simpa using adjugate_mul_vec_ne_zero hu)
          (by rw [Fin.val_one, pow_one, torsion_value_adjugate_at_rho]; exact sub_eq_zero.1 e)
    · refine h_mem_2233 2 ?_ ?_
      · change (residue_matrix_2 p ^ 2).adjugate *ᵥ u ≠ 0
        rw [hsq]
        exact adjugate_mul_vec_ne_zero (adjugate_mul_vec_ne_zero hu)
      · change x = modular_torsion_value p ((residue_matrix_2 p ^ 2).adjugate *ᵥ u) ρ
        rw [hsq, torsion_value_adjugate_at_rho, torsion_value_adjugate_at_rho]
        exact sub_eq_zero.1 e
  obtain ⟨i, hi⟩ := hadj
  refine ⟨i, ?_⟩
  simpa [adjugate_adjugate] using congrArg adjugate hi

theorem analytic_at_modular_torsion_coordinate (hE : torsion_coordinate_fourier_expansion) (i : Fin 3) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) : AnalyticAt ℂ (fun z => modular_torsion_coordinate i p u (ofComplex z)) (ρ : ℂ) := by
  obtain ⟨β, -, hβ, -⟩ := hE i p u hu
  have hM : (valuation_exponent_1 i p : ℂ) ≠ 0 := by
    simp [valuation_exponent_1, (Fact.out : p.Prime).ne_zero]
  have h := (UpperHalfPlane.mdifferentiable_iff.1 hβ).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds ρ.im_pos)
  have h' := (analyticAt_const (v := (valuation_exponent_1 i p : ℂ)⁻¹)).mul h
  convert h' using 1
  funext z
  simp [hM]

omit [Fact p.Prime] in
theorem modular_torsion_coordinate_zero_at_rho (u : Fin 2 → ZMod p) : modular_torsion_coordinate 0 p u ρ = 0 := by
  simp [modular_torsion_coordinate, upper_half_plane_function_zero_at_elliptic]

noncomputable def residue_pair_value (u : Fin 2 → ZMod p) : ℂ :=
  deriv (fun z => modular_torsion_coordinate 0 p u (ofComplex z)) (ρ : ℂ)

theorem residue_pair_value_ne_zero (hE : torsion_coordinate_fourier_expansion) (hS : torsion_separation_and_pair_fourier_expansions) (blo_104 : modular_value_eq_discriminant)
    (hR : modular_torsion_square_and_cube) (hO : valuation_bound_condition_7) (hp : 3 < p) {u : Fin 2 → ZMod p} (hu : u ≠ 0) :
    residue_pair_value u ≠ 0 := by
  have hj : modular_discriminant ρ = 0 := by simp [← blo_104 ρ, modular_value_1, upper_half_plane_function_zero_at_elliptic]
  have h3 : analyticOrderAt (fun z => modular_discriminant (ofComplex z)) (ρ : ℂ) = 3 := by simpa [hj] using hO ρ
  have h_ne_28 : AnalyticAt ℂ (fun z => modular_discriminant (ofComplex z)) (ρ : ℂ) := by
    by_contra hn
    rw [analyticOrderAt_eq_zero.2 (Or.inl hn)] at h3
    exact absurd h3 (by norm_num)
  have h0 := analytic_at_modular_torsion_coordinate hE 0 hu
  have h2 := analytic_at_modular_torsion_coordinate hE 2 hu
  have h_analytic_33 : AnalyticAt ℂ (fun z => modular_discriminant (ofComplex z) - 1728) (ρ : ℂ) := h_ne_28.sub analyticAt_const
  have hrel : (fun z => modular_torsion_coordinate 0 p u (ofComplex z)) ^ 3 = (fun z => modular_discriminant (ofComplex z)) *
      (fun z => modular_discriminant (ofComplex z) - 1728) * fun z => modular_torsion_coordinate 2 p u (ofComplex z) :=
    funext fun z => (hR p u (ofComplex z)).2
  have h_loc_11950 := congrArg (analyticOrderAt · (ρ : ℂ)) hrel
  have e1 : analyticOrderAt (fun z => modular_discriminant (ofComplex z) - 1728) (ρ : ℂ) = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (by simp [hj]))
  have e2 : analyticOrderAt (fun z => modular_torsion_coordinate 2 p u (ofComplex z)) (ρ : ℂ) = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (by
      simp [modular_torsion_coordinate, modular_value_rho_ne_zero, upper_half_plane_value_ne_zero_1, modular_torsion_value_rho_ne_zero hS hp hu]))
  simp only [analyticOrderAt_pow h0, analyticOrderAt_mul (h_ne_28.mul h_analytic_33) h2,
    analyticOrderAt_mul h_ne_28 h_analytic_33, h3, e1, e2, add_zero] at h_loc_11950
  intro hd
  have hle : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z => modular_torsion_coordinate 0 p u (ofComplex z)) (ρ : ℂ) := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h0]
    intro i hi
    interval_cases i
    · simp [modular_torsion_coordinate_zero_at_rho]
    · rw [iteratedDeriv_one]
      exact hd
  have := nsmul_le_nsmul_right hle 3
  rw [h_loc_11950] at this
  exact absurd this (by decide)

private lemma residue_pair_value_neg (u : Fin 2 → ZMod p) : residue_pair_value (-u) = residue_pair_value u := by
  simp only [residue_pair_value, modular_torsion_coordinate, modular_torsion_value_neg]

private lemma residue_pair_value_adjugate (hW : modular_torsion_coordinate_invariance) (hE : torsion_coordinate_fourier_expansion) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) : residue_pair_value ((residue_matrix_2 p).adjugate *ᵥ u) = (ρ : ℂ) ^ 2 * residue_pair_value u := by
  have hfix : -((ρ : ℂ) + 1)⁻¹ = ρ := by rw [← coe_st_smul, st_fixes_rho]
  have combine_arithmetic_bounds : HasDerivAt (fun z : ℂ => -(z + 1)⁻¹) ((ρ : ℂ) ^ 2) ρ := by
    refine (((hasDerivAt_id (ρ : ℂ)).add_const 1).inv rho_add_one_ne_zero).neg.congr_deriv ?_
    conv_rhs => rw [← hfix]
    simp [neg_div]
  have hout : HasDerivAt (fun z => modular_torsion_coordinate 0 p u (ofComplex z)) (residue_pair_value u)
      (-((ρ : ℂ) + 1)⁻¹) := by
    rw [hfix]
    exact (analytic_at_modular_torsion_coordinate hE 0 hu).differentiableAt.hasDerivAt
  have heq : (fun z => modular_torsion_coordinate 0 p ((residue_matrix_2 p).adjugate *ᵥ u) (ofComplex z)) =ᶠ[𝓝 (ρ : ℂ)]
      (fun z => modular_torsion_coordinate 0 p u (ofComplex z)) ∘ fun z : ℂ => -(z + 1)⁻¹ := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds ρ.im_pos] with z hz
    have h := hW 0 p (ModularGroup.S * ModularGroup.T) ((residue_matrix_2 p).adjugate *ᵥ u) ⟨z, hz⟩
    rw [reduce_modular_st, residue_mul_adjugate_apply] at h
    rw [ofComplex_apply_of_im_pos hz, ← h, Function.comp_apply,
      show -(z + 1)⁻¹ = _ from (coe_st_smul ⟨z, hz⟩).symm, ofComplex_apply]
  rw [residue_pair_value, heq.deriv_eq, (hout.comp (ρ : ℂ) combine_arithmetic_bounds).deriv, mul_comm]

theorem weight_transform_residue_power (hW : modular_torsion_coordinate_invariance) (hE : torsion_coordinate_fourier_expansion) {k : ℕ}
    {w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hw : ∀ Y, w (-Y) = w Y)
    (h_loc_21134 : ∀ Y, w (Y * residue_matrix_2 p) = (ρ : ℂ) ^ (2 * k) * w Y) (i : Bool × Fin 3)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) {u : Fin 2 → ZMod p} (hu : u ≠ 0) :
    w Y * residue_pair_value ((indexed_residue_matrix p i).adjugate *ᵥ u) ^ k =
      w (Y * indexed_residue_matrix p i) * residue_pair_value u ^ k := by
  have ten_101 : ∀ j : ℕ, (residue_matrix_2 p ^ j).adjugate *ᵥ u ≠ 0 ∧
      w Y * residue_pair_value ((residue_matrix_2 p ^ j).adjugate *ᵥ u) ^ k =
        w (Y * residue_matrix_2 p ^ j) * residue_pair_value u ^ k := by
    intro j
    induction j with
    | zero => simpa using hu
    | succ j ih =>
      rw [pow_succ, adjugate_mul_distrib, ← mulVec_mulVec, residue_pair_value_adjugate hW hE ih.1,
        ← Matrix.mul_assoc, h_loc_21134, mul_assoc, ← ih.2]
      exact ⟨adjugate_mul_vec_ne_zero ih.1, by ring⟩
  unfold indexed_residue_matrix
  split_ifs
  · rw [adjugate_neg_fin_two, neg_mulVec, residue_pair_value_neg, Matrix.mul_neg, hw]
    exact (ten_101 _).2
  · exact (ten_101 _).2

end Corollaries_1
