import P.DifferentialGeneratingSystem_M99013

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix
open Matrix Complex finite_scale_index
variable {n : ℕ}

def matrix_differential_to_finite_scale_index : Prop := matrix_differential_hypothesis_1 → finite_scale_index.matrix_differential_hypothesis_1
def height_bounds_of_matrix_differential : Prop := matrix_differential_hypothesis_1 → is_admissible_matrix.small_parameter_valuation_of_germ_subgroup ∧ is_admissible_matrix.small_parameter_valuation_of_matrix_subgroup

theorem mem_transfer_zero_iff_smul_eq_zero (L : IntegralLieBracket n) (R : Type) [Field R] (k : ℕ) (x : Fin n → R) : x ∈ transfer_invariant_valuation_predicate L 0 R k ↔ (k : R) • x = 0 := by
  simp [transfer_invariant_valuation_predicate, derivation_valuation_bound_mono, ad, eq_comm]

def approximation_of_integral (L : IntegralLieBracket n) : ApproximateRootTranslations n where
  L := L
  w := 0
  u := ⊥
  deg := by simp [ad]
  exists_common_valuation_denominator := by
    intro x _ _ s hs
    have : s = 0 := by simpa using (mem_transfer_zero_iff_smul_eq_zero L ℚ 2 s).1 hs
    simp [this]
  low := by
    intro x hx
    have : x = 0 := by simpa using hx
    exact (mem_transfer_zero_iff_smul_eq_zero L ℚ 2 x).2 (by simp [this])

theorem neg_imaginary_smul_mem (L : IntegralLieBracket n) (J : Fin n → ℝ) (h : J ∈ finite_scale_index.homogeneous_system_of_integral_extension L) : (fun i => -I * J i) ∈ homogeneous_system_of_integral_extension (approximation_of_integral L) := by
  refine ⟨J, 0, 0, ⟨(mem_transfer_zero_iff_smul_eq_zero L ℝ 0 J).2 (by simp), fun x _ => ⟨?_, fun hx _ => ?_⟩, ⟨0, fun v wed_100 => ?_⟩, fun s hs => ?_⟩,
    (mem_transfer_zero_iff_smul_eq_zero L ℝ 1 0).2 (by simp), (mem_transfer_zero_iff_smul_eq_zero L ℂ 2 0).2 (by simp), ?_⟩
  · show (ad L ℝ J ^ 3) *ᵥ x = -(ad L ℝ J *ᵥ x)
    rw [h.1, neg_mulVec]
  · have := h.2.dotProduct_mulVec_pos hx
    rw [neg_mulVec, dotProduct_neg, star_trivial] at this
    exact neg_pos.1 this
  · have : v = 0 := by simpa using (mem_transfer_zero_iff_smul_eq_zero L ℝ 1 v).1 wed_100
    simp [this]
  · have : s = 0 := by simpa using (mem_transfer_zero_iff_smul_eq_zero L ℝ 2 s).1 hs
    simp [this]
  · simp [approximation_of_integral, ad]

def five_dimensional_bracket : IntegralLieBracket 5 where
  c := ![!![0,0,0,0,0; 0,0,0,0,0; 0,0,1,0,0; 0,0,0,1,0; 0,0,0,0,2], !![0,0,0,0,0; 0,0,0,0,0; 0,0,0,-1,0; 0,0,1,0,0; 0,0,0,0,0],
    !![0,0,0,0,0; 0,0,0,0,0; -1,0,0,0,0; 0,-1,0,0,0; 0,0,0,1,0], !![0,0,0,0,0; 0,0,0,0,0; 0,1,0,0,0; -1,0,0,0,0; 0,0,-1,0,0],
    !![0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0; -2,0,0,0,0]]
  alt := by decide
  jac := by decide +kernel

theorem five_dimensional_bracket_apply (R : Type) [CommRing R] (x y : Fin 5 → R) : ad five_dimensional_bracket R x *ᵥ y = ![0, 0, -x 2 * y 0 + x 3 * y 1 + x 0 * y 2 - x 1 * y 3,
    -x 3 * y 0 - x 2 * y 1 + x 1 * y 2 + x 0 * y 3, -2 * x 4 * y 0 - x 3 * y 2 + x 2 * y 3 + 2 * x 0 * y 4] := by
  ext i; fin_cases i <;> simp [ad, five_dimensional_bracket, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem five_dimensional_trace_form (R : Type) [CommRing R] (x y : Fin 5 → R) : x ⬝ᵥ scaled_mul_mem_filtration five_dimensional_bracket R *ᵥ y = 6 * x 0 * y 0 - 2 * x 1 * y 1 := by
  have : ∀ i j : Fin 5, (five_dimensional_bracket.c i * five_dimensional_bracket.c j).trace = if i = 0 ∧ j = 0 then 6 else if i = 1 ∧ j = 1 then -2 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [five_dimensional_bracket, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]
  simp [scaled_mul_mem_filtration, this, mulVec, dotProduct, Fin.sum_univ_succ]; ring

theorem eigenvector_iff_coordinate_equations (R : Type) [Field R] (k : ℕ) (x : Fin 5 → R) : x ∈ transfer_invariant_valuation_predicate five_dimensional_bracket ![1,0,0,0,0] R k ↔
    0 = k * x 0 ∧ 0 = k * x 1 ∧ x 2 = k * x 2 ∧ x 3 = k * x 3 ∧ 2 * x 4 = k * x 4 := by
  simp [transfer_invariant_valuation_predicate, five_dimensional_bracket_apply, derivation_valuation_bound_mono, funext_iff, Fin.forall_fin_succ]

def quintic_root_translations : ApproximateRootTranslations 5 where
  L := five_dimensional_bracket
  w := ![1,0,0,0,0]
  u := ⊥
  deg := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have h2 : ∀ y : Fin 5 → ℚ, (2 : Matrix (Fin 5) (Fin 5) ℚ) *ᵥ y = y + y := fun y => by
      rw [← one_add_one_eq_two, add_mulVec, one_mulVec]
    generalize (Pi.single i 1 : Fin 5 → ℚ) = y
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, h2, five_dimensional_bracket_apply, zero_mulVec]
    ext k; fin_cases k <;> simp [vecHead, vecTail] <;> ring
  exists_common_valuation_denominator := by
    intro x hx h0 s hs
    rw [eigenvector_iff_coordinate_equations] at hx hs; rw [five_dimensional_trace_form] at h0
    obtain ⟨-, -, a2, a3, le_one_sub_inv_mul⟩ := hx; obtain ⟨exi_122, evr_100, blm_100, def_100, -⟩ := hs
    have : x 0 = 0 := by simpa using h0
    have c0 : s 0 = 0 := by simpa using exi_122
    have c1 : s 1 = 0 := by simpa using evr_100
    have c2 : s 2 = 0 := by push_cast at blm_100; linarith
    have curve_point_vanishing_of_fiber_hypotheses : s 3 = 0 := by push_cast at def_100; linarith
    simp [five_dimensional_bracket_apply, this, c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses]
  low := by
    intro x hx
    have : x = 0 := by simpa using hx
    simp [this, transfer_invariant_valuation_predicate]

theorem principal_part_basis_half_vector : PrincipalPartBasis quintic_root_translations ![0, 1 / 2, 0, 0, 0] := by
  refine ⟨(eigenvector_iff_coordinate_equations ℝ 0 _).2 (by simp), fun x hx => ?_, ⟨![0,0,0,0,1], fun v wed_100 => ?_⟩, fun s hs => ?_⟩
  · obtain ⟨-, -, a2, a3, le_one_sub_inv_mul⟩ := (eigenvector_iff_coordinate_equations ℝ 0 x).1 hx
    simp only [Nat.cast_zero, zero_mul] at a2 a3 le_one_sub_inv_mul
    have h : ad five_dimensional_bracket ℝ ![0, 1 / 2, 0, 0, 0] *ᵥ x = 0 := by simp [five_dimensional_bracket_apply, a2, a3]
    refine ⟨?_, fun eva_108 h0 => ?_⟩
    · show (ad five_dimensional_bracket ℝ _ ^ 3) *ᵥ x = -(ad five_dimensional_bracket ℝ _ *ᵥ x)
      rw [pow_succ, ← mulVec_mulVec, h]; simp
    · show x ⬝ᵥ (scaled_mul_mem_filtration five_dimensional_bracket ℝ * (1 + (2 : ℝ) • ad five_dimensional_bracket ℝ _ ^ 2)) *ᵥ x < 0
      have h_loc_23187 : x 0 = 0 := by
        have : x ⬝ᵥ scaled_mul_mem_filtration five_dimensional_bracket ℝ *ᵥ derivation_valuation_bound_mono ℝ ![1,0,0,0,0] = 0 := h0
        rw [five_dimensional_trace_form] at this; simpa [derivation_valuation_bound_mono] using this
      have h1 : x 1 ≠ 0 := fun h1 => eva_108 (by ext k; fin_cases k <;> simp [*]; linarith)
      rw [← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_zero, smul_zero, add_zero,
        five_dimensional_trace_form, h_loc_23187]
      have := mul_self_pos.2 h1
      nlinarith
  · obtain ⟨a0, a1, -, -, le_one_sub_inv_mul⟩ := (eigenvector_iff_coordinate_equations ℝ 1 v).1 wed_100
    simp only [Nat.cast_one, one_mul] at a0 a1 le_one_sub_inv_mul
    have h_le_8541 : v 4 = 0 := by linarith
    refine ⟨?_, fun eva_108 => ?_⟩
    · show ((4 : ℝ) • ad five_dimensional_bracket ℝ _ ^ 2) *ᵥ v = -v
      rw [smul_mulVec, pow_two, ← mulVec_mulVec, five_dimensional_bracket_apply, five_dimensional_bracket_apply]
      ext k; fin_cases k <;> simp [← a0, ← a1, h_le_8541] <;> ring
    · show 0 < _ ⬝ᵥ ad five_dimensional_bracket ℝ v *ᵥ ad five_dimensional_bracket ℝ _ *ᵥ v
      rw [five_dimensional_bracket_apply, five_dimensional_bracket_apply]
      have : v 2 ≠ 0 ∨ v 3 ≠ 0 := by
        by_contra hc; push_neg at hc
        exact eva_108 (by ext k; fin_cases k <;> simp [← a0, ← a1, h_le_8541, hc.1, hc.2])
      simp [dotProduct, Fin.sum_univ_succ]
      rcases this with h | h <;> have := mul_self_pos.2 h <;> nlinarith [mul_self_nonneg (v 2), mul_self_nonneg (v 3)]
  · obtain ⟨-, -, blm_100, def_100, -⟩ := (eigenvector_iff_coordinate_equations ℝ 2 s).1 hs
    have c2 : s 2 = 0 := by push_cast at blm_100; linarith
    have curve_point_vanishing_of_fiber_hypotheses : s 3 = 0 := by push_cast at def_100; linarith
    show ad five_dimensional_bracket ℝ _ *ᵥ s = 0
    simp [five_dimensional_bracket_apply, c2, curve_point_vanishing_of_fiber_hypotheses]

theorem integral_system_nonempty : (homogeneous_system_of_integral_extension quintic_root_translations).Nonempty :=
  ⟨_, _, 0, 0, principal_part_basis_half_vector, by simp [transfer_invariant_valuation_predicate], by simp [transfer_invariant_valuation_predicate], rfl⟩

end ArithmeticMatrix
