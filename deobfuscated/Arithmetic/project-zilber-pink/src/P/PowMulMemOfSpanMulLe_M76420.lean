import P.ExistsIntegralCommutatorExpansion_M92669

set_option autoImplicit false
noncomputable section
namespace Sym_100.determinant_product_equations
open Matrix Complex Sym_100.B
open SiegelGeometry (upper_half_plane_relation exi_130 is_compatible_complex_structure_1)
open finite_scale_index (IntegralLieBracket ad scaled_mul_mem_filtration homogeneous_system_of_integral_extension prime_quotient_substitution_relations mollify_support_and_fderiv real_matrix_condition is_arithmetic_subgroup)

section
variable {n : ℕ} (L : IntegralLieBracket n) (J₀ : Fin n → ℝ)

lemma matrix_mul_action_eq_comp_apply (γ δ : GL (Fin n) ℤ) : finite_scale_index.arithmeticAction_1 (γ * δ) = finite_scale_index.arithmeticAction_1 γ ∘ finite_scale_index.arithmeticAction_1 δ :=
  funext fun x => (congrArg (· *ᵥ x) (lift_mul_eq_lift_add γ δ)).trans (mulVec_mulVec _ _ _).symm
lemma one_matrix_action : finite_scale_index.arithmeticAction_1 (1 : GL (Fin n) ℤ) = id := funext fun x => (congrArg (· *ᵥ x) matrix_lift_one).trans (one_mulVec x)

def relation_height_data : Subgroup (GL (Fin n) ℤ) where
  carrier := {γ | real_matrix_condition L J₀ γ}
  one_mem' := ⟨fun x => by simp, by rw [one_matrix_action, Set.image_id]⟩
  mul_mem' := fun {γ δ} a b => ⟨fun x => by
    rw [Units.val_mul, mul_assoc, b.1, ← mul_assoc, a.1, mulVec_mulVec, mul_assoc],
    by rw [matrix_mul_action_eq_comp_apply, Set.image_comp, b.2, a.2]⟩
  inv_mem' := fun {γ} a => ⟨fun x => by
    have := a.1 (γ⁻¹.1 *ᵥ x)
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, this, Units.mul_inv_cancel_right], by
    conv_lhs => rw [← a.2, ← Set.image_comp, ← matrix_mul_action_eq_comp_apply, inv_mul_cancel, one_matrix_action, Set.image_id]⟩

theorem app_100 : is_arithmetic_subgroup L J₀ (relation_height_data L J₀) :=
  ⟨fun _ h => h, {1}, Set.finite_singleton _, fun γ h => ⟨1, rfl, by rwa [inv_one, one_mul]⟩⟩
end

def low_weight_matrix_action : IntegralLieBracket 3 where
  c := ![!![0, -2, 0; 0, 0, 1; 0, 0, 0], !![2, 0, 0; 0, 0, 0; 0, 0, -2], !![0, 0, 0; -1, 0, 0; 0, 2, 0]]
  alt := by decide
  jac := by decide

def J₀ : Fin 3 → ℝ := ![-1 / 2, 0, 1 / 2]

lemma adjoint_matrix_eq {R : Type} [CommRing R] (x : Fin 3 → R) :
    ad low_weight_matrix_action R x = !![2 * x 1, -2 * x 0, 0; -x 2, 0, x 0; 0, 2 * x 2, -2 * x 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ad, low_weight_matrix_action, Fin.sum_univ_three, mul_comm]

lemma sl_two_killing_matrix : scaled_mul_mem_filtration low_weight_matrix_action ℝ = !![0, 0, 4; 0, 8, 0; 4, 0, 0] := by
  have : scaled_mul_mem_filtration low_weight_matrix_action ℤ = !![0, 0, 4; 0, 8, 0; 4, 0, 0] := by decide
  rw [show scaled_mul_mem_filtration low_weight_matrix_action ℝ = (scaled_mul_mem_filtration low_weight_matrix_action ℤ).map (Int.cast : ℤ → ℝ) from rfl, this]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma ad_standard_generator : ad low_weight_matrix_action ℝ J₀ = !![0, 1, 0; -1 / 2, 0, -1 / 2; 0, 1, 0] := by
  rw [adjoint_matrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J₀] <;> norm_num

theorem pow_mul_mem_of_span_mul_le : J₀ ∈ homogeneous_system_of_integral_extension low_weight_matrix_action := by
  refine ⟨?_, ?_⟩
  · rw [ad_standard_generator, pow_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three] <;> norm_num
  · rw [show -(scaled_mul_mem_filtration low_weight_matrix_action ℝ * (1 + (2 : ℝ) • ad low_weight_matrix_action ℝ J₀ ^ 2)) = diagonal ![4, 8, 4] by
      rw [ad_standard_generator, sl_two_killing_matrix, pow_two, one_fin_three]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three] <;> norm_num]
    exact posDef_diagonal_iff.2 fun i => by fin_cases i <;> simp

theorem adjoint_intertwining_criterion : mollify_support_and_fderiv low_weight_matrix_action J₀ = 1 := by
  have a := rank_le_width (ad low_weight_matrix_action ℝ J₀)
  have e : (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ) * ad low_weight_matrix_action ℝ J₀ *
      (!![0, -2; 1, 0; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ) = 1 := by
    rw [ad_standard_generator]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three]
  have b := (rank_mul_le_left _ (!![0, -2; 1, 0; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ)).trans
    (rank_mul_le_right (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ) (ad low_weight_matrix_action ℝ J₀))
  rw [e, rank_one, Fintype.card_fin] at b
  rw [mollify_support_and_fderiv]
  omega

def exists_residue_hom : Fin 3 → upper_half_plane_relation 1 ℤ := ![fromBlocks 0 1 0 0, fromBlocks 1 0 0 (-1), fromBlocks 0 0 1 0]

def exists_ring_model_of_galois_rat_func : SeparatingFormFamily low_weight_matrix_action J₀ 1 0 where
  ρ i := (Int.castRingHom ℚ).mapMatrix (exists_residue_hom i)
  z := Fin.elim0
  t := Fin.elim0
  τ₀ := diagonal fun _ => I
  ind := Fintype.linearIndependent_iff.2 fun x h i => by
    have a := congrFun (congrFun h (.inl 0)) (.inr 0)
    have b := congrFun (congrFun h (.inl 0)) (.inl 0)
    have c := congrFun (congrFun h (.inr 0)) (.inl 0)
    simp [Fin.sum_univ_three, exists_residue_hom] at a b c
    fin_cases i
    exacts [a, b, c]
  lie i j := by
    have : ∀ i j, exists_residue_hom i * exists_residue_hom j - exists_residue_hom j * exists_residue_hom i = ∑ k, low_weight_matrix_action.c i k j • exists_residue_hom k := by decide
    rw [← map_mul, ← map_mul, ← map_sub, this, map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm
  infinitesimally_symplectic i := by
    ext (p | p) (q | q) <;> fin_cases i <;> fin_cases p <;> fin_cases q <;> simp [exists_residue_hom, J, mul_apply]
  mem_of_same_polynomial_relations k := k.elim0
  exists_common_valuation_denominator k := k.elim0
  mem := ⟨isSymm_diagonal _, by
    rw [diagonal_map zero_im]
    exact posDef_diagonal_iff.2 fun _ => by simp⟩
  complex_of_rooted_direction_system := by
    ext (p | p) q <;> fin_cases p <;> fin_cases q <;>
      simp [exists_residue_hom, J₀, mul_apply, Fin.sum_univ_three, Matrix.sum_apply] <;> norm_num

def U {R : Type} [CommRing R] (t : R) : Matrix (Fin 3) (Fin 3) R := !![1, -2 * t, -t ^ 2; 0, 1, t; 0, 0, 1]

section
variable {R : Type} [CommRing R]
lemma point_valuation_add (s t : R) : U s * U t = U (s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, mul_apply, Fin.sum_univ_three] <;> ring
lemma zero_iterate_apply : U (0 : R) = 1 := by rw [one_fin_three]; simp [U]
lemma unipotent_intertwines_ad (t : R) (x : Fin 3 → R) : U t * ad low_weight_matrix_action R x = ad low_weight_matrix_action R (U t *ᵥ x) * U t := by
  rw [adjoint_matrix_eq, adjoint_matrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, mul_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
end

lemma low_weight_action_mem (t : ℝ) {x : Fin 3 → ℝ} (h : x ∈ homogeneous_system_of_integral_extension low_weight_matrix_action) : U t *ᵥ x ∈ homogeneous_system_of_integral_extension low_weight_matrix_action := by
  have a : U t * U (-t) = 1 := by rw [point_valuation_add, add_neg_cancel, zero_iterate_apply]
  have u : IsUnit (U t) := isUnit_iff_exists.2 ⟨_, a, by rw [point_valuation_add, neg_add_cancel, zero_iterate_apply]⟩
  have s : ∀ k : ℕ, U t * ad low_weight_matrix_action ℝ x ^ k = ad low_weight_matrix_action ℝ (U t *ᵥ x) ^ k * U t := fun k =>
    SemiconjBy.pow_right (unipotent_intertwines_ad t x) k
  have k : star (U t) * scaled_mul_mem_filtration low_weight_matrix_action ℝ * U t = scaled_mul_mem_filtration low_weight_matrix_action ℝ := by
    rw [sl_two_killing_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, mul_apply, Fin.sum_univ_three] <;> ring
  refine ⟨u.mul_right_cancel (by rw [← s, h.1, mul_neg, neg_mul, unipotent_intertwines_ad]),
    (Matrix.IsUnit.posDef_star_left_conjugate_iff u).1 ?_⟩
  rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (U t), add_mul, Matrix.smul_mul, ← s, one_mul, mul_add,
    Matrix.mul_smul, ← mul_assoc, k]
  have := h.2
  rwa [mul_add, mul_one, Matrix.mul_smul] at this

lemma low_weight_relation_stable (t : ℝ) {x : Fin 3 → ℝ} (h : x ∈ prime_quotient_substitution_relations low_weight_matrix_action J₀) : U t *ᵥ x ∈ prime_quotient_substitution_relations low_weight_matrix_action J₀ := by
  have c : Continuous fun t : ℝ => U t *ᵥ x := Continuous.matrix_mulVec (continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp [U] <;> fun_prop) continuous_const
  rw [prime_quotient_substitution_relations, connectedComponentIn_eq h]
  exact (isPreconnected_range c).subset_connectedComponentIn ⟨0, by beta_reduce; rw [zero_iterate_apply, one_mulVec]⟩
    (by rintro _ ⟨s, rfl⟩; exact low_weight_action_mem s (connectedComponentIn_subset _ _ h)) ⟨t, rfl⟩

def V (k : ℤ) : GL (Fin 3) ℤ :=
  ⟨U k, U (-k), by rw [point_valuation_add, add_neg_cancel, zero_iterate_apply], by rw [point_valuation_add, neg_add_cancel, zero_iterate_apply]⟩

lemma real_matrix_condition_of_weight (k : ℤ) : real_matrix_condition low_weight_matrix_action J₀ (V k) := by
  have e : ∀ x, finite_scale_index.arithmeticAction_1 (V k) x = U (k : ℝ) *ᵥ x := fun x => congrArg (· *ᵥ x) (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, U])
  refine ⟨unipotent_intertwines_ad k, Set.Subset.antisymm ?_ fun x h => ⟨_, low_weight_relation_stable (-k) h, ?_⟩⟩
  · rintro _ ⟨x, h, rfl⟩
    rw [e]
    exact low_weight_relation_stable _ h
  · rw [e, mulVec_mulVec, point_valuation_add, add_neg_cancel, zero_iterate_apply, one_mulVec]

theorem ex : ∃ (L : IntegralLieBracket 3) (J₀ : Fin 3 → ℝ) (Γ : Subgroup (GL (Fin 3) ℤ)), J₀ ∈ homogeneous_system_of_integral_extension L ∧
    (∃ g m, Nonempty (SeparatingFormFamily L J₀ g m)) ∧ is_arithmetic_subgroup L J₀ Γ ∧ mollify_support_and_fderiv L J₀ = 1 ∧ (Γ : Set (GL (Fin 3) ℤ)).Infinite :=
  ⟨low_weight_matrix_action, J₀, relation_height_data _ _, pow_mul_mem_of_span_mul_le, ⟨1, 0, ⟨exists_ring_model_of_galois_rat_func⟩⟩, app_100 _ _, adjoint_intertwining_criterion, Set.infinite_of_injective_forall_mem (f := V)
    (fun _ _ h => congrArg (fun γ : GL (Fin 3) ℤ => γ.1 1 2) h) real_matrix_condition_of_weight⟩

end Sym_100.determinant_product_equations
