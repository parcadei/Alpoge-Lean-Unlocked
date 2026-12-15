module

public import P.ExistsUniformLocalFactorBound_M93813
public import P.BranchedFiberData_M86648
public import P.DetMapIntCastReal_M66847
public import P.ExistsNormalizedKernelExpansion_M98406

@[expose] public section

namespace PrimeValuations.E
open Corollaries_1 hiding prime_residue_space_2 modular_expansion_condition_1 residue_character_sum residue_kernel_1 modular_pair_value residue_theta_value residue_component_value residue_kernel modular_kernel
  residue_integer_value two_variable_modular_kernel paired_residue_value residue_pair_coefficient local_bivariate_series transform_residue_function polynomial_coefficient_product matrix_residue_weight_1 PrimeKernelExpansionData
open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : PairedCoordinateIndices p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : PairedCoordinateIndices p}

theorem torsion_value_eq_quotient (l : BranchedFiberData p) (τ : ℍ) : torsion_value l τ = hecke_discriminant_branch l τ / ModularForm.discriminant τ := by
  cases l <;> simp [torsion_value, residue_modular_function, projective_representative, hecke_discriminant_branch]

theorem residue_index_projective_representative (l : BranchedFiberData p) : prime_residue_index (projective_representative l) = branched_fiber_index l := by
  cases l <;> simp [prime_residue_index, projective_representative, branched_fiber_index]

theorem torsion_value_ne_zero (l : BranchedFiberData p) (τ : ℍ) : torsion_value l τ ≠ 0 :=
  torsion_value_eq_quotient l τ ▸ div_ne_zero (discriminant_factor_ne_zero l τ) (ModularForm.discriminant_ne_zero τ)

theorem mdifferentiable_torsion_value (l : BranchedFiberData p) : MDiff (torsion_value l) := by
  rw [funext (torsion_value_eq_quotient l), UpperHalfPlane.mdifferentiable_iff]
  exact (UpperHalfPlane.mdifferentiable_iff.1 (mdifferentiable_fiber_function l)).div
    (UpperHalfPlane.mdifferentiable_iff.1 CuspForm.discriminant.holo') fun _ _ => ModularForm.discriminant_ne_zero _

theorem discriminant_product_ne_zero (n : Option (ZMod p) → ℕ) (τ : ℍ) : projective_modular_product n τ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (torsion_value_ne_zero l τ)

theorem discriminant_product_differentiable (n : Option (ZMod p) → ℕ) : MDiff (projective_modular_product n) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact DifferentiableOn.fun_finset_prod fun l _ => (UpperHalfPlane.mdifferentiable_iff.1 (mdifferentiable_torsion_value l)).pow _

theorem modular_product_add (n n' : Option (ZMod p) → ℕ) (τ : ℍ) : projective_modular_product (n + n') τ = projective_modular_product n τ * projective_modular_product n' τ := by
  simp [projective_modular_product, pow_add, Finset.prod_mul_distrib]

theorem residue_transform_add (n n' : Option (ZMod p) → ℕ) : projective_residue_sum (n + n') = projective_residue_sum n + projective_residue_sum n' := by
  simp [projective_residue_sum, add_mul, Finset.sum_add_distrib]

theorem scaled_discriminant_product_eq (n : BranchedFiberData p → ℕ) (τ : ℍ) : (p : ℂ) ^ (12 * n none) * projective_modular_product n τ = ∏ l, branched_fiber_value l τ ^ n l := by
  simp only [projective_modular_product, Fintype.prod_option, branched_fiber_value, torsion_value_eq_quotient, ↓reduceIte, reduceCtorEq, pow_zero, one_mul,
    mul_div_assoc, mul_pow, pow_mul, mul_assoc, one_pow]

theorem reduced_det_ne_zero (g : SL(2, ℤ)) : (dist_le_of_rare_residue_error p g.1).det ≠ 0 := by simp [H.det_approx_eq]

theorem scaled_modular_product_invariant (g : SL(2, ℤ)) {n n' : BranchedFiberData p → ℕ} (h : ∀ l, n' (transform_fiber (dist_le_of_rare_residue_error p g.1) l) = n l) (τ : ℍ) :
    (p : ℂ) ^ (12 * n' none) * projective_modular_product n' (g • τ) = (p : ℂ) ^ (12 * n none) * projective_modular_product n τ := by
  rw [scaled_discriminant_product_eq, scaled_discriminant_product_eq, ← (bijective_fiber_action_of_det_ne_zero (reduced_det_ne_zero g)).prod_comp]
  simp only [h, discriminant_action_invariant]

theorem lie_compatibility_none (k : Fin 2) (u : Fin 2 → ZMod p) :
    exists_character_of_lie_compatibility k none u = if k = 0 then !![0, u 0; 0, u 1] else !![u 1, -u 0; 0, 0] := by
  unfold exists_character_of_lie_compatibility
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [projective_representative, adjugate_fin_two, vecMulVec_apply, one_apply]

theorem paired_matrix_formula (k : Fin 2) (κ : ZMod p) (u : Fin 2 → ZMod p) :
    exists_character_of_lie_compatibility k (some κ) u = if k = 0 then !![u 0, u 0 * κ; u 1, u 1 * κ] else !![u 1 * κ, -(u 0 * κ); -u 1, u 0] := by
  unfold exists_character_of_lie_compatibility
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [projective_representative, adjugate_fin_two, vecMulVec_apply]

theorem fiber_matrix_det_zero (k : Fin 2) (l : BranchedFiberData p) (u : Fin 2 → ZMod p) : (exists_character_of_lie_compatibility k l u).det = 0 := by
  cases l <;> simp only [lie_compatibility_none, paired_matrix_formula] <;> split_ifs <;> rw [det_fin_two_of] <;> ring

theorem fiber_matrix_ne_zero (k : Fin 2) (l : BranchedFiberData p) {u : Fin 2 → ZMod p} (hu : u ≠ 0) : exists_character_of_lie_compatibility k l u ≠ 0 := by
  intro h
  refine hu ?_
  have a := congrFun (congrFun h 0) 0
  have b := congrFun (congrFun h 0) 1
  have c := congrFun (congrFun h 1) 0
  have d := congrFun (congrFun h 1) 1
  ext i
  cases l <;> simp only [lie_compatibility_none, paired_matrix_formula] at a b c d <;> split_ifs at a b c d <;> fin_cases i <;> simp_all

theorem fiber_matrix_smul (k : Fin 2) (l : BranchedFiberData p) (a : ZMod p) (u : Fin 2 → ZMod p) : exists_character_of_lie_compatibility k l (a • u) = a • exists_character_of_lie_compatibility k l u := by
  cases l <;> simp only [lie_compatibility_none, paired_matrix_formula] <;> split_ifs <;> simp [mul_assoc]

theorem adjugate_character_matrix (l : BranchedFiberData p) (u : Fin 2 → ZMod p) : (exists_character_of_lie_compatibility 0 l u).adjugate = exists_character_of_lie_compatibility 1 l u := rfl
theorem adjugate_fiber_matrix_one (l : BranchedFiberData p) (u : Fin 2 → ZMod p) : (exists_character_of_lie_compatibility 1 l u).adjugate = exists_character_of_lie_compatibility 0 l u := PairedCoordinateIndices.exists_adjoint_in_adjoin _

theorem weight_smul_of_ne_zero (i y : ℕ) (U : Sub p) {a : ZMod p} (ha : a ≠ 0) (X : residue_ring_mod_nat p) (m : ℝ) :
    wt i y U (a • X) m = wt i y U X m := by
  have h : tensor_subspace_condition U (a • X) ↔ tensor_subspace_condition U X :=
    ⟨H.tensor_condition_of_smul ha, fun h => H.tensor_condition_of_smul (inv_ne_zero ha) (by rwa [smul_smul, inv_mul_cancel₀ ha, one_smul])⟩
  classical
  exact congrArg₂ (· + ·) (if_congr (U.smul_mem_iff ha) rfl rfl) (if_congr h rfl rfl)

theorem weight_invariant_under_matrix_action (i y : ℕ) (U : Sub p) {g h : residue_ring_mod_nat p} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (X : residue_ring_mod_nat p) (m : ℝ) :
    wt i y (aeval_preserves_congruence g h U) (g * X * h) m = wt i y U X m := by
  classical
  exact congrArg₂ (· + ·) (if_congr (H.mem_transport_iff_symm_mem hg hh) rfl rfl) (if_congr (H.tensor_subspace_change_basis_iff hg hh) rfl rfl)

theorem modular_expansion_condition_1.coefficient_smul_of_det_eq_zero (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) {X : residue_ring_mod_nat p} (hX : X.det = 0)
    {a : ZMod p} (ha : a ≠ 0) : c ψ 0 (a • X) = c ψ 0 X := by
  by_cases h0 : X = 0
  · rw [h0, smul_zero]
  have h := (H.2.2 ψ hψ).2.2.2.2.2.1
  exact Int.cast_injective (α := ℝ) 
    (by rw [h _ (by simp [hX]) (smul_ne_zero ha h0), h _ hX h0]; exact congrArg _ (weight_smul_of_ne_zero _ _ ψ ha X 0))

theorem modular_expansion_condition_1.specialization_character_cast (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) (k : Fin 2) (l : BranchedFiberData p) :
    (algebraic_relation_of_cofinite_specializations k c ψ l : ℤ) = c ψ 0 (exists_character_of_lie_compatibility k l ![1, 0]) := by
  refine Int.toNat_of_nonneg (Int.cast_nonneg_iff (R := ℝ).1 ?_)
  rw [(H.2.2 ψ hψ).2.2.2.2.2.1 _ (fiber_matrix_det_zero _ _ _) (fiber_matrix_ne_zero _ _ (by simp))]
  exact mul_nonneg (Nat.cast_nonneg _) (wt_nonneg _ _ _ _ _)

theorem modular_expansion_condition_1.specialization_order_eq_scaled_weight (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) (k : Fin 2) (l : BranchedFiberData p) :
    (algebraic_relation_of_cofinite_specializations k c ψ l : ℝ) = N₀ * wt t.1 t.2 ψ (exists_character_of_lie_compatibility k l ![1, 0]) 0 := by
  rw [← (H.2.2 ψ hψ).2.2.2.2.2.1 _ (fiber_matrix_det_zero _ _ _) (fiber_matrix_ne_zero _ _ (by simp)), ← H.specialization_character_cast hψ, Int.cast_natCast]

theorem coprime_sequence_action_iff (U : Sub p) {g h : residue_ring_mod_nat p} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (X : residue_ring_mod_nat p) :
    PairedCoordinateIndices.CoprimeTripleSequence (aeval_preserves_congruence g h U) (g * X * h) ↔ PairedCoordinateIndices.CoprimeTripleSequence U X := by
  have e : Module.finrank (ZMod p) (aeval_preserves_congruence g h U) = Module.finrank (ZMod p) U :=
    (Submodule.equivMapOfInjective _ (LinearMap.injective_iff_surjective.2 fun A => ⟨_, H.cancel_inverse_matrix_actions hg hh A⟩)
      U).finrank_eq.symm
  simp only [PairedCoordinateIndices.CoprimeTripleSequence, H.mem_transport_iff_symm_mem hg hh, H.tensor_subspace_change_basis_iff hg hh, e]

theorem extension_value_invariant {k : Fin 2} {l l' : BranchedFiberData p} {g h A : residue_ring_mod_nat p} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (hA : A.det ≠ 0)
    (e : ∀ u, g * exists_character_of_lie_compatibility k l u * h = exists_character_of_lie_compatibility k l' (A *ᵥ u)) (ψ : PairedCoordinateIndices p) : ext k (aeval_preserves_congruence g h ψ) N₀ l' = ext k ψ N₀ l := by
  classical
  unfold ext
  refine if_congr ⟨fun ⟨u, a, b⟩ => ?_, fun ⟨u, a, b⟩ =>
    ⟨A *ᵥ u, fun z => a (eq_zero_of_mulVec_eq_zero hA z), e u ▸ (coprime_sequence_action_iff ψ hg hh _).2 b⟩⟩ rfl rfl
  have r : A *ᵥ (A⁻¹ *ᵥ u) = u := by rw [mulVec_mulVec, mul_nonsing_inv _ hA.isUnit, one_mulVec]
  exact ⟨A⁻¹ *ᵥ u, fun z => a (by rw [← r, z, mulVec_zero]), (coprime_sequence_action_iff ψ hg hh _).1 (by rwa [e, r])⟩

theorem modular_expansion_condition_1.fiber_matrix_double_action (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) {k : Fin 2} {l l' : BranchedFiberData p} {g h A : residue_ring_mod_nat p}
    (hg : g.det ≠ 0) (hh : h.det ≠ 0) (hA : A.det ≠ 0) (h0 : A 1 0 = 0)
    (e : ∀ u, g * exists_character_of_lie_compatibility k l u * h = exists_character_of_lie_compatibility k l' (A *ᵥ u)) : algebraic_relation_of_cofinite_specializations k c (aeval_preserves_congruence g h ψ) l' = algebraic_relation_of_cofinite_specializations k c ψ l := by
  have a : A 0 0 ≠ 0 := fun z => hA (by simp [det_fin_two, z, h0])
  have r : A *ᵥ ![1, 0] = A 0 0 • ![1, 0] := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h0]
  refine Nat.cast_injective (R := ℝ) ?_
  rw [H.specialization_order_eq_scaled_weight (ψ := aeval_preserves_congruence g h ψ) (PrimeValuations.H.polynomial_list_bounds_preserved hg hh hψ), H.specialization_order_eq_scaled_weight hψ]
  exact congrArg _ ((weight_smul_of_ne_zero _ _ _ a _ 0).symm.trans (by rw [← fiber_matrix_smul, ← r, ← e]; exact weight_invariant_under_matrix_action _ _ ψ hg hh _ 0))

theorem fiber_matrix_left_action {g : residue_ring_mod_nat p} (hg : g.det ≠ 0) (l : BranchedFiberData p) : ∃ a : ZMod p, a ≠ 0 ∧
    ∀ u, g * exists_character_of_lie_compatibility 1 l u * 1 = exists_character_of_lie_compatibility 1 (transform_fiber g l) ((a • (1 : residue_ring_mod_nat p)) *ᵥ u) := by
  have k : ∀ l : BranchedFiberData p, ∃ ε : ZMod p, ε * ε = 1 ∧ ∀ u, exists_character_of_lie_compatibility 1 l u = ε • vecMulVec (fiber_representative l) ![-u 1, u 0] := fun l => by
    cases l
    · exact ⟨-1, by simp, fun u => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [lie_compatibility_none, fiber_representative, vecMulVec_apply]⟩
    · exact ⟨1, by simp, fun u => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [paired_matrix_formula, fiber_representative, vecMulVec_apply, mul_comm]⟩
  obtain ⟨a, ha, e⟩ := exists_projective_action_scalar hg l
  obtain ⟨ε, h1, e1⟩ := k l
  obtain ⟨ε', h2, e2⟩ := k (transform_fiber g l)
  refine ⟨ε * a * ε', mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul_eq_one h1) ha) (left_ne_zero_of_mul_eq_one h2),
    fun u => ?_⟩
  rw [smul_mulVec, one_mulVec, fiber_matrix_smul, e1, e2, mul_one, Matrix.mul_smul, mul_vecMulVec, e, smul_vecMulVec, smul_smul,
    smul_smul, mul_assoc _ ε', h2, mul_one]

theorem fiber_matrix_diagonal_action {s : ZMod p} (hs : s ≠ 0) (k : Fin 2) (l : BranchedFiberData p) : ∃ A : residue_ring_mod_nat p, A.det ≠ 0 ∧ A 1 0 = 0 ∧
    ∀ u, !![1, 0; 0, s⁻¹] * exists_character_of_lie_compatibility k l u * !![1, 0; 0, s] = exists_character_of_lie_compatibility k (l.map (· * s)) (A *ᵥ u) := by
  cases l
  · refine ⟨!![s, 0; 0, 1], by simpa using hs, rfl, fun u => ?_⟩
    simp only [Option.map, lie_compatibility_none]
    split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [vecHead, vecTail] <;> field_simp
  · refine ⟨!![1, 0; 0, s⁻¹], by simpa using hs, rfl, fun u => ?_⟩
    simp only [Option.map, paired_matrix_formula]
    split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [vecHead, vecTail] <;> field_simp

theorem ext_of_projections {g : residue_ring_mod_nat p} (hg : g.det ≠ 0) : ext 0 (g * ψ) N₀ = ext 0 ψ N₀ :=
  funext fun l => extension_value_invariant hg (by simp) hg (fun u => (mul_one _).trans (mul_vecMulVec _ _ _)) ψ

theorem extension_value_action_invariant {g : residue_ring_mod_nat p} (hg : g.det ≠ 0) (ψ : PairedCoordinateIndices p) (l : BranchedFiberData p) :
    ext 1 (g * ψ) N₀ (transform_fiber g l) = ext 1 ψ N₀ l := by
  obtain ⟨a, ha, e⟩ := fiber_matrix_left_action hg l
  exact extension_value_invariant hg (by simp) (by simpa using ha) e ψ

theorem modular_expansion_condition_1.specialization_relation_action_invariant (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) {g : residue_ring_mod_nat p} (hg : g.det ≠ 0) (l : BranchedFiberData p) :
    algebraic_relation_of_cofinite_specializations 1 c (g * ψ) (transform_fiber g l) = algebraic_relation_of_cofinite_specializations 1 c ψ l := by
  obtain ⟨a, ha, e⟩ := fiber_matrix_left_action hg l
  exact H.fiber_matrix_double_action hψ hg (by simp) (by simpa using ha) (by simp) e

theorem extension_diagonal_conjugation {s : ZMod p} (hs : s ≠ 0) (k l) :
    ext k (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) N₀ (Option.map (· * s) l) = ext k ψ N₀ l := by
  obtain ⟨A, a, -, e⟩ := fiber_matrix_diagonal_action hs k l
  rw [PairedCoordinateIndices.fiber_sum_eq_sum_indicator]
  exact extension_value_invariant (by simpa using hs) (by simpa using hs) a e ψ

theorem modular_expansion_condition_1.specialization_relation_diagonal_conjugation (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) {s : ZMod p} (hs : s ≠ 0) (k l) :
    algebraic_relation_of_cofinite_specializations k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) (Option.map (· * s) l) = algebraic_relation_of_cofinite_specializations k c ψ l := by
  obtain ⟨A, a, b, e⟩ := fiber_matrix_diagonal_action hs k l
  rw [PairedCoordinateIndices.fiber_sum_eq_sum_indicator]
  exact H.fiber_matrix_double_action hψ (by simpa using hs) (by simpa using hs) a b e

theorem projective_scaling_bijective {s : ZMod p} (hs : s ≠ 0) : Function.Bijective (Option.map (· * s) : BranchedFiberData p → BranchedFiberData p) :=
  (Equiv.mulRight₀ s hs).optionCongr.bijective

theorem residue_statistic_invariant_mul {s : ZMod p} (hs : s ≠ 0) {n n' : Option (ZMod p) → ℕ} (h : ∀ l, n' (l.map (· * s)) = n l) :
    projective_residue_sum n' = projective_residue_sum n := by
  rw [projective_residue_sum, ← (projective_scaling_bijective hs).sum_comp]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h]
  cases l <;> simp [residue_index_projective_representative, branched_fiber_index]

theorem coprime_sequence_adjugate_iff (ψ : PairedCoordinateIndices p) (X : residue_ring_mod_nat p) : PairedCoordinateIndices.CoprimeTripleSequence ψ.uniform_basis_bound_adjugate X.adjugate ↔ PairedCoordinateIndices.CoprimeTripleSequence ψ X :=
  or_congr (PairedCoordinateIndices.tensor_condition_adjugate_iff ψ X) (and_congr (Eq.congr_left (PairedCoordinateIndices.finrank_map_adjugate ψ)) (PairedCoordinateIndices.adjugate_entry_mem ψ X))

theorem adjugate_swaps_extensions : ext 0 ψ.uniform_basis_bound_adjugate N₀ = ext 1 ψ N₀ ∧ ext 1 ψ.uniform_basis_bound_adjugate N₀ = ext 0 ψ N₀ := by
  classical
  exact ⟨funext fun l => if_congr (exists_congr fun u => and_congr_right' (adjugate_fiber_matrix_one l u ▸ coprime_sequence_adjugate_iff ψ _)) rfl rfl,
    funext fun l => if_congr (exists_congr fun u => and_congr_right' (coprime_sequence_adjugate_iff ψ _)) rfl rfl⟩

theorem modular_expansion_condition_1.modular_relation_none_eq (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) :
    algebraic_relation_of_cofinite_specializations 0 c ψ.uniform_basis_bound_adjugate = algebraic_relation_of_cofinite_specializations 1 c ψ ∧ algebraic_relation_of_cofinite_specializations 1 c ψ.uniform_basis_bound_adjugate = algebraic_relation_of_cofinite_specializations 0 c ψ ∧ algebraic_relation_of_cofinite_specializations 1 c ψ none = algebraic_relation_of_cofinite_specializations 0 c ψ none := by
  refine ⟨funext fun l => ?_, funext fun l => ?_, ?_⟩
  · rw [algebraic_relation_of_cofinite_specializations, ← adjugate_fiber_matrix_one, (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1, algebraic_relation_of_cofinite_specializations]
  · rw [algebraic_relation_of_cofinite_specializations, ← adjugate_character_matrix, (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1, algebraic_relation_of_cofinite_specializations]
  · rw [algebraic_relation_of_cofinite_specializations, algebraic_relation_of_cofinite_specializations, ← H.coefficient_smul_of_det_eq_zero hψ (fiber_matrix_det_zero _ _ _) (neg_ne_zero.2 one_ne_zero)]
    simp [lie_compatibility_none]

theorem modular_expansion_condition_1.modular_expansion_transform (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) (g : SL(2, ℤ)) (τ : ℍ) :
    (p : ℂ) ^ (12 * algebraic_relation_of_cofinite_specializations 0 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) none) *
      paired_modular_sum 1 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) N₀ (g • τ) =
    (p : ℂ) ^ (12 * algebraic_relation_of_cofinite_specializations 0 c ψ none) * paired_modular_sum 1 c ψ N₀ τ := by
  rw [← (H.modular_relation_none_eq hψ).2.2, ← (H.modular_relation_none_eq (hψ.left (reduced_det_ne_zero g))).2.2, paired_modular_sum, paired_modular_sum, ← mul_assoc, ← mul_assoc,
    ← pow_add, ← pow_add, ← mul_add, ← mul_add]
  exact scaled_modular_product_invariant g (n := algebraic_relation_of_cofinite_specializations 1 c ψ + ext 1 ψ N₀) (n' := algebraic_relation_of_cofinite_specializations 1 c (dist_le_of_rare_residue_error p g.1 * ψ) + ext 1 (dist_le_of_rare_residue_error p g.1 * ψ) N₀) (fun l => by
    rw [Pi.add_apply, Pi.add_apply, H.specialization_relation_action_invariant hψ (reduced_det_ne_zero g), extension_value_action_invariant (reduced_det_ne_zero g)]) τ

theorem zpow_neg_eq_product_fiber_powers {T : ℂ} (hT : T ≠ 0) (n : BranchedFiberData p → ℕ) :
    T ^ (-projective_residue_sum n) = ∏ l, (T ^ ((p : ℤ) - branched_fiber_index l)) ^ n l := by
  have k : ∀ s : Finset (BranchedFiberData p), T ^ (-∑ l ∈ s, n l * ((prime_residue_index (projective_representative l) : ℤ) - p)) =
      ∏ l ∈ s, (T ^ ((p : ℤ) - branched_fiber_index l)) ^ n l := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, neg_add, zpow_add₀ hT, ih, ← zpow_natCast, ← _root_.zpow_mul,
        residue_index_projective_representative]
      congr 2
      ring
  exact k _

theorem normalized_discriminant_product_expansion (n : BranchedFiberData p → ℕ) (τ : ℍ) : qParam p τ ^ (-projective_residue_sum n) * projective_modular_product n τ =
    ∏ l, (qParam p τ ^ ((p : ℤ) - branched_fiber_index l) * hecke_discriminant_branch l τ / ModularForm.discriminant τ) ^ n l := by
  rw [zpow_neg_eq_product_fiber_powers (qParam_ne_zero _), projective_modular_product, ← Finset.prod_mul_distrib]
  simp only [torsion_value_eq_quotient, mul_div_assoc, mul_pow]

theorem has_sum_finset_product_series {ι : Type} (s : Finset ι) {V : ι → PowerSeries (prime_complex_subring p)} {T : ℂ} {v : ι → ℂ}
    (h : ∀ i, HasSum (fun j => ((PowerSeries.coeff j (V i) : prime_complex_subring p) : ℂ) * T ^ j) (v i)) :
    HasSum (fun j => ((PowerSeries.coeff j (∏ i ∈ s, V i) : prime_complex_subring p) : ℂ) * T ^ j) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasSum_single (f := fun j => ((PowerSeries.coeff j (1 : PowerSeries (prime_complex_subring p)) :
      prime_complex_subring p) : ℂ) * T ^ j) 0 fun j hj => by simp [PowerSeries.coeff_one, hj]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have a := (h i).summable.norm
    have b := ih.summable.norm
    have k := (summable_norm_sum_mul_antidiagonal_of_summable_norm a b).of_norm.hasSum
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm a b, (h i).tsum_eq, ih.tsum_eq] at k
    convert k using 2 with j
    rw [PowerSeries.coeff_mul, AddSubmonoidClass.coe_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, MulMemClass.coe_mul]
    ring

theorem has_sum_laurent_expansion : ∃ V : (Option (ZMod p) → ℕ) → PowerSeries (prime_complex_subring p),
    (∀ n, IsUnit (PowerSeries.constantCoeff (V n)) ∧ ∀ τ : ℍ, HasSum (fun j =>
      ((PowerSeries.coeff j (V n) : prime_complex_subring p) : ℂ) * qParam p τ ^ j) (qParam p τ ^ (-projective_residue_sum n) * projective_modular_product n τ)) ∧
    ∀ (σ : prime_complex_subring p ≃+* prime_complex_subring p) (s : ZMod p), s ≠ 0 → σ (prime_subring_element p) = prime_subring_element p ^ s.val →
      ∀ n n', (∀ l, n' (l.map (· * s)) = n l) → PowerSeries.map σ.toRingHom (V n) = V n' := by
  obtain ⟨V, h1, h2⟩ := fiber_function_q_expansion (p := p)
  refine ⟨fun n => ∏ l, V l ^ n l, fun n => ⟨?_, fun τ => ?_⟩, fun σ s hs hσ n n' h => ?_⟩
  · rw [map_prod]
    exact IsUnit.prod_univ_iff.2 fun l => by rw [map_pow]; exact (h1 l).1.pow _
  · rw [normalized_discriminant_product_expansion]
    exact has_sum_finset_product_series _ fun l => by
      simpa only [Finset.prod_const, Finset.card_range] using has_sum_finset_product_series (Finset.range (n l)) fun _ => (h1 l).2 τ
  · simp only
    rw [map_prod, ← (projective_scaling_bijective hs).prod_comp fun l => V l ^ n' l]
    simp only [map_pow, h2 σ s hs hσ, h, mul_comm s]

theorem modular_expansion_condition_1.residue_modular_discriminant_power_identity (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) (τ : ℍ) :
    Complex.exp (24 * residue_theta_value 0 c ψ τ) * qParam p τ ^ projective_residue_sum (algebraic_relation_of_cofinite_specializations 0 c ψ) =
      projective_modular_product (algebraic_relation_of_cofinite_specializations 0 c ψ) τ * (ModularForm.discriminant τ / qParam p τ ^ p) ^ c ψ 0 0 := by
  have hT : qParam p (τ : ℂ) ≠ 0 := qParam_ne_zero _
  have hΔ := ModularForm.discriminant_ne_zero τ
  have hE := div_ne_zero hΔ (pow_ne_zero p hT)
  rw [← eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero _ hT), ← _root_.zpow_neg, mul_comm _ (_ ^ (-_)), ← mul_assoc,
    residue_theta_value, exp_torsion_sum_formula _ (fun l => algebraic_relation_of_cofinite_specializations 0 c ψ l) (c ψ 0 0)
    (fun l => H.specialization_character_cast hψ 0 l ▸ (dvd_mul_left _ _).trans ((H.2.2 ψ hψ).2.2.1 _ _)) fun x => ?_,
    normalized_discriminant_product_expansion, zpow_sub₀ hE, ← Nat.cast_sum, zpow_natCast, ← Finset.prod_pow_eq_pow_sum, mul_div_assoc',
    mul_div_right_comm, ← Finset.prod_div_distrib]
  · congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [zpow_natCast, ← div_pow, zpow_sub₀ hT, zpow_natCast, zpow_natCast]
    congr 1
    field_simp
  · simp only [H.specialization_character_cast hψ, ↓reduceIte, prime_residue_element]
    push_cast
    generalize (x.1 : ZMod p) + 1 = a
    generalize x.2 = b
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · rw [if_pos ⟨ha, hb⟩, ha, hb]
        congr 1
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      · rw [if_neg (fun h => hb h.2), ← H.coefficient_smul_of_det_eq_zero hψ (fiber_matrix_det_zero _ _ _) hb]
        simp [ha, chart_fiber, lie_compatibility_none]
    · rw [if_neg (fun h => ha h.1), ← H.coefficient_smul_of_det_eq_zero hψ (fiber_matrix_det_zero _ _ _) ha]
      simp [ha, chart_fiber, paired_matrix_formula, mul_div_cancel₀]

end PrimeValuations.E
