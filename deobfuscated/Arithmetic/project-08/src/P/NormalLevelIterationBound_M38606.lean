module
public import P.WeierstrassLocalBound_M46584

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm

variable {p : ℕ}

private def residue_pair_det (u v : Fin 2 → ZMod p) : ZMod p := u 0 * v 1 - u 1 * v 0

private theorem alternating_pairing_sl_invariant (u v : Fin 2 → ZMod p) (g : SL(2, ZMod p)) :
    residue_pair_det (u ᵥ* g.1) (v ᵥ* g.1) = residue_pair_det u v := by
  have hg : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have := g.2
    rwa [Matrix.det_fin_two] at this
  simp only [residue_pair_det, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  linear_combination (u 0 * v 1 - u 1 * v 0) * hg

private theorem matrix_eq_of_vec_mul_basis [Fact p.Prime] {a b : Fin 2 → ZMod p}
    (hd : residue_pair_det a b ≠ 0) {X Y : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (ha : a ᵥ* X = a ᵥ* Y) (hb : b ᵥ* X = b ᵥ* Y) : X = Y := by
  have ha0 := congrFun ha 0
  have harnack_imaginary_part := congrFun ha 1
  have analytic_polynomial_condition_of_special_linear := congrFun hb 0
  have hb1 := congrFun hb 1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at ha0 harnack_imaginary_part analytic_polynomial_condition_of_special_linear hb1
  simp only [residue_pair_det] at hd
  ext i j
  fin_cases i <;> fin_cases j
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 0 0 - Y 0 0) = 0 := by
      linear_combination b 1 * ha0 - a 1 * analytic_polynomial_condition_of_special_linear
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 0 1 - Y 0 1) = 0 := by
      linear_combination b 1 * harnack_imaginary_part - a 1 * hb1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 1 0 - Y 1 0) = 0 := by
      linear_combination a 0 * analytic_polynomial_condition_of_special_linear - b 0 * ha0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)
  · have h : (a 0 * b 1 - a 1 * b 0) * (X 1 1 - Y 1 1) = 0 := by
      linear_combination a 0 * hb1 - b 0 * harnack_imaginary_part
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)

private noncomputable def ternary_polynomial_matrix (a b : Fin 2 → ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (residue_pair_det a b)⁻¹ • !![a 0 * b 1 + a 1 * b 0, 2 * a 1 * b 1; -2 * a 0 * b 0,
    -(a 1 * b 0 + a 0 * b 1)]

private theorem reflection_fixes_first [Fact p.Prime] {a b : Fin 2 → ZMod p}
    (hd : residue_pair_det a b ≠ 0) : a ᵥ* ternary_polynomial_matrix a b = a := by
  have key := mul_inv_cancel₀ hd
  simp only [residue_pair_det] at key
  ext i
  fin_cases i
  · simp [ternary_polynomial_matrix, residue_pair_det, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination a 0 * key
  · simp [ternary_polynomial_matrix, residue_pair_det, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination a 1 * key

private theorem reflection_negates_second [Fact p.Prime] {a b : Fin 2 → ZMod p}
    (hd : residue_pair_det a b ≠ 0) : b ᵥ* ternary_polynomial_matrix a b = -b := by
  have key := mul_inv_cancel₀ hd
  simp only [residue_pair_det] at key
  ext i
  fin_cases i
  · simp [ternary_polynomial_matrix, residue_pair_det, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination (-b 0) * key
  · simp [ternary_polynomial_matrix, residue_pair_det, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination (-b 1) * key

private def matrix_stabilizer_1 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Subgroup SL(2, ZMod p) where
  carrier := {g | g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul] at hg hh ⊢
    rcases hg with hg | hg <;> rcases hh with hh | hh
    · left
      rw [Matrix.mul_assoc, hh, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]
    · right
      rw [Matrix.mul_assoc, hh, Matrix.mul_neg, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]
    · right
      rw [Matrix.mul_assoc, hh, ← Matrix.mul_assoc, hg, Matrix.neg_mul, Matrix.mul_assoc]
    · left
      rw [Matrix.mul_assoc, hh, Matrix.mul_neg, ← Matrix.mul_assoc, hg, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc]
  inv_mem' := by
    intro g hg
    have h1 : (g⁻¹).1 * g.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h2 : g.1 * (g⁻¹).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rcases hg with hg | hg
    · left
      calc (g⁻¹).1 * J = (g⁻¹).1 * J * (g.1 * (g⁻¹).1) := by rw [h2, Matrix.mul_one]
        _ = (g⁻¹).1 * (J * g.1) * (g⁻¹).1 := by simp only [Matrix.mul_assoc]
        _ = (g⁻¹).1 * (g.1 * J) * (g⁻¹).1 := by rw [hg]
        _ = J * (g⁻¹).1 := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    · right
      have hg' : J * g.1 = -(g.1 * J) := by rw [hg, neg_neg]
      calc (g⁻¹).1 * J = (g⁻¹).1 * J * (g.1 * (g⁻¹).1) := by rw [h2, Matrix.mul_one]
        _ = (g⁻¹).1 * (J * g.1) * (g⁻¹).1 := by simp only [Matrix.mul_assoc]
        _ = (g⁻¹).1 * -(g.1 * J) * (g⁻¹).1 := by rw [hg']
        _ = -(J * (g⁻¹).1) := by
          rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul]

open Classical in
private theorem matrix_action_eq_representation_transform [Fact p.Prime]
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : subgroup_function_transform ρ (matrix_stabilizer_1 J) φ = representation_transform ρ J φ := by
  unfold subgroup_function_transform representation_transform special_linear_fiber
  congr 1
  ext g
  simp [matrix_stabilizer_1]

section binary_value_condition_2

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} [Fact p.Prime]

open Classical in
private theorem normal_level_iteration_bound {e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W}
    {T : Fin 2 → weierstrass_representation_space W} (he : torsion_basis_condition_1 W p e) (hT : torsion_pair_condition W p T) :
    ∃ a b : Fin 2 → ZMod p, e a = T 0 ∧ e b = T 1 ∧ a ≠ 0 ∧ b ≠ 0 ∧ residue_pair_det a b ≠ 0 := by
  obtain ⟨h_loc_11950, hind, -⟩ := hT
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).ne_one
  have hmem : ∀ i, T i ∈ e.range := fun i =>
    he.2 _ (by rw [← h_loc_11950 i]; exact addOrderOf_nsmul_eq_zero _)
  obtain ⟨a, ha⟩ := hmem 0
  obtain ⟨b, hb⟩ := hmem 1
  have eva_108 : ∀ i, T i ≠ 0 := fun i h => hp1 (by rw [← h_loc_11950 i, h, addOrderOf_zero])
  refine ⟨a, b, ha, hb, ?_, ?_, ?_⟩
  · rintro rfl
    exact eva_108 0 (by rw [← ha, map_zero])
  · rintro rfl
    exact eva_108 1 (by rw [← hb, map_zero])
  · intro hd
    apply hind
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact eva_108 0 (by rw [← ha, map_zero])
    obtain ⟨m, hm⟩ : ∃ m : ZMod p, b = m • a := by
      by_cases h0 : a 0 = 0
      · have h1 : a 1 ≠ 0 := by
          intro h1
          apply ha0
          ext i
          fin_cases i
          · exact h0
          · exact h1
        refine ⟨b 1 / a 1, ?_⟩
        have analytic_polynomial_condition_of_special_linear : b 0 = 0 := by
          simp only [residue_pair_det, h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hd
          exact hd.resolve_left h1
        ext i
        fin_cases i
        · simp [analytic_polynomial_condition_of_special_linear, h0]
        · simp [div_mul_cancel₀ _ h1]
      · refine ⟨b 0 / a 0, ?_⟩
        ext i
        fin_cases i
        · simp [div_mul_cancel₀ _ h0]
        · have : b 1 * a 0 = a 1 * b 0 := by
            simp only [residue_pair_det] at hd
            linear_combination hd
          simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
          field_simp
          linear_combination this
    rw [← hb, ← ha, hm, ← ZMod.natCast_zmod_val m, Nat.cast_smul_eq_nsmul, map_nsmul]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _

open Classical in
private theorem torsion_basis_galois_action {e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W}
    {T : Fin 2 → weierstrass_representation_space W} (he : torsion_basis_condition_1 W p e) (hT : torsion_pair_condition W p T)
    {a b : Fin 2 → ZMod p} (ha : e a = T 0) (hb : e b = T 1) (hd : residue_pair_det a b ≠ 0)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : SL(2, ZMod p))
    (hσ : ∀ v, galois_action_on_points W σ (e v) = e (v ᵥ* g.1)) : g ∈ matrix_stabilizer_1 (ternary_polynomial_matrix a b) := by
  have height_bihomogeneous_le : ∀ (i : Fin 2) (u : Fin 2 → ZMod p), e u = T i →
      ∃ (j : Fin 2) (z : ℤ), u ᵥ* g.1 = z • ![a, b] j := by
    intro i u hu
    obtain ⟨j, hj⟩ := hT.2.2 σ i
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hj
    refine ⟨j, z, he.1 ?_⟩
    rw [← hσ, hu, ← hz, map_zsmul]
    congr 1
    fin_cases j
    · simpa using ha.symm
    · simpa using hb.symm
  obtain ⟨j, z, hz⟩ := height_bihomogeneous_le 0 a ha
  obtain ⟨j', z', hz'⟩ := height_bihomogeneous_le 1 b hb
  have h_loc_4251 := alternating_pairing_sl_invariant a b g
  have h_loc_2793 := reflection_fixes_first hd
  have h_loc_13515 := reflection_negates_second hd
  change _ ∨ _
  fin_cases j <;> fin_cases j' <;>
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hz hz' <;>
    rw [← Int.cast_smul_eq_zsmul (ZMod p)] at hz hz'
  · exfalso
    apply hd
    rw [← h_loc_4251, hz, hz']
    simp only [residue_pair_det, Pi.smul_apply, smul_eq_mul]
    ring
  · left
    apply matrix_eq_of_vec_mul_basis hd
    · rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, h_loc_2793, hz, Matrix.smul_vecMul, h_loc_2793]
    · rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, h_loc_13515, hz', Matrix.smul_vecMul, h_loc_13515,
        Matrix.neg_vecMul, hz', smul_neg]
  · right
    apply matrix_eq_of_vec_mul_basis hd
    · rw [Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hz,
        Matrix.smul_vecMul, h_loc_13515, h_loc_2793, hz, smul_neg]
    · rw [Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hz',
        Matrix.smul_vecMul, h_loc_2793, h_loc_13515, Matrix.neg_vecMul, hz', neg_neg]
  · exfalso
    apply hd
    rw [← h_loc_4251, hz, hz']
    simp only [residue_pair_det, Pi.smul_apply, smul_eq_mul]
    ring

end binary_value_condition_2

private def weierstrass_index (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem weierstrass_degree_bound_eq_index_1 : weierstrass_degree_bound_1 = weierstrass_index 160 := rfl

private theorem double_exponential_le_weierstrass_index (k : ℕ) (hk : 20 ≤ k) : 2 ^ 2 ^ 20 ≤ weierstrass_index k := by
  unfold weierstrass_index
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)

private theorem double_exponential_le_of_degree_bound (h : weierstrass_degree_bound_1 ≤ p) : 2 ^ 2 ^ 20 ≤ p := by
  rw [weierstrass_degree_bound_eq_index_1] at h
  exact (double_exponential_le_weierstrass_index 160 (by norm_num)).trans h

open Classical in
public theorem dedekind_torsion_condition : arithmetic_curve_condition := by
  intro h_arg_6458 hS F _ _ W p n s k _ κ ρ T hΔ hp hType h_loc_24298 h_arg_8610 hT
  have h_loc_15676 : 2 ^ 2 ^ 20 ≤ p := double_exponential_le_of_degree_bound hp
  have h5 : (2 : ℕ) ^ 5 ≤ 2 ^ 2 ^ 20 :=
    Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h_le_6587 : 20 ≤ p := ((by norm_num : (20 : ℕ) ≤ 2 ^ 5).trans h5).trans h_loc_15676
  refine or_iff_not_imp_right.mpr fun hz => ?_
  push Not at hz
  obtain ⟨ι, τ, μ, orbit_height, eva_108⟩ := hz
  obtain ⟨e, f, ζ, he, hf, hζ, hσ, h_loc_12721⟩ :=
    h_arg_6458 F W p n s k κ ρ ι τ μ hΔ h_le_6587 hType h_loc_24298 h_arg_8610 orbit_height
  obtain ⟨a, b, ha, hb, ha0, analytic_polynomial_condition_of_special_linear, hd⟩ := normal_level_iteration_bound he hT
  have hsum : representation_transform ρ (ternary_polynomial_matrix a b) (period_coordinate_value κ τ) ≠ 0 := by
    refine eva_108 (ternary_polynomial_matrix a b) a b 1 one_ne_zero ha0 analytic_polynomial_condition_of_special_linear ?_ ?_ ?_ ?_
    · simpa using reflection_fixes_first hd
    · simpa using reflection_negates_second hd
    · rw [← ha]
      exact h_loc_12721 a ha0
    · rw [← hb]
      exact h_loc_12721 b analytic_polynomial_condition_of_special_linear
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hsum
  rw [Pi.zero_apply] at hx
  exact hS F W p n s k κ ρ ι τ μ e f ζ (matrix_stabilizer_1 (ternary_polynomial_matrix a b)) x hΔ hp hType h_loc_24298
    h_arg_8610 orbit_height he hf hζ hσ (torsion_basis_galois_action he hT ha hb hd)
    (by rwa [matrix_action_eq_representation_transform])

end Corollaries_1
