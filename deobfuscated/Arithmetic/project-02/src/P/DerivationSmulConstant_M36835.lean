import P.GradedCoefficientSystem_M40050
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical

namespace SubmoduleFiniteSpan

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F)

theorem derivation_place_bound (hP : polynomial_extension_condition_13) {a : Derivation ℤ F F} {D D' : Finset (Place_1 k F)} {N N' : ℕ}
    (h : derivation_place_condition a D (fun P => P.exists_bounded_homogeneous_reduction) N) (hD : D ⊆ D') (hN : N ≤ N') (h1 : 1 ≤ N') :
    derivation_place_condition a D' (fun P => P.exists_bounded_homogeneous_reduction) N' := by
  refine ⟨fun P _ => ?_, fun P hP' => h.2 P fun hm => hP' (hD hm)⟩
  by_cases hm : P ∈ D
  · exact ⟨(h.1 P hm).1, P.place_order_antitone (by omega) (h.1 P hm).2⟩
  · exact ⟨P.rec_101 hP, P.place_order_antitone (by omega) (h.2 P hm)⟩

omit [IsCurveFunctionField k F] in
theorem lift_add_union {d d' : Derivation ℤ k k} {a a' : Derivation ℤ F F} (ha : CompatibleReductionLift d a) (ha' : CompatibleReductionLift d' a') :
    CompatibleReductionLift (d + d') (a + a') := fun c => by
  rw [Derivation.add_apply, Derivation.add_apply, ha c, ha' c, map_add]

omit [IsCurveFunctionField k F] in
theorem derivation_smul_constant (c : k) {d : Derivation ℤ k k} {a : Derivation ℤ F F} (ha : CompatibleReductionLift d a) :
    CompatibleReductionLift (c • d) (algebraMap k F c • a) := fun e => by
  rw [Derivation.smul_apply, Derivation.smul_apply, ha e, smul_eq_mul, smul_eq_mul, map_mul]

theorem eventual_translated_coordinate_expansion (hP : polynomial_extension_condition_13) (h_loc_20689 : integral_matrix_condition_1) (h_loc_20812 : matrix_integrality_condition_1) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (ha : CompatibleReductionLift d a) : ∃ (D : Finset (Place_1 k F)) (N : ℕ), ∀ D' N', D ⊆ D' → N ≤ N' →
      ∀ q ∈ X.R 2 0, translated_coordinate_estimate X a q = ∑ P ∈ D', P.exists_nonzero_coeff_expansion P.exists_bounded_homogeneous_reduction (-1) (q / X.D P.exists_bounded_homogeneous_reduction ^ 2 * a P.exists_bounded_homogeneous_reduction) := by
  obtain ⟨⟨D, N, h⟩, -⟩ := h_loc_20689 k F X d a ha
  refine ⟨D, N + 1, fun D' N' hD hN q hq => ?_⟩
  exact h_loc_20812 k F X d a D' _ N' ha (derivation_place_bound hP h hD (by omega) (by omega)) q hq

theorem translated_coordinate_add (hL : Bou_101) (hCf : local_expansion_and_residue_laws) (h_loc_20689 : integral_matrix_condition_1) (h_loc_20812 : matrix_integrality_condition_1) {d d' : Derivation ℤ k k}
    {a a' : Derivation ℤ F F} (ha : CompatibleReductionLift d a) (ha' : CompatibleReductionLift d' a') (q : F) (hq : q ∈ X.R 2 0) :
    translated_coordinate_estimate X (a + a') q = translated_coordinate_estimate X a q + translated_coordinate_estimate X a' q := by
  obtain ⟨D₁, N₁, e₁⟩ := eventual_translated_coordinate_expansion X hL.algebraic_extension_condition_3 h_loc_20689 h_loc_20812 ha
  obtain ⟨D₂, N₂, e₂⟩ := eventual_translated_coordinate_expansion X hL.algebraic_extension_condition_3 h_loc_20689 h_loc_20812 ha'
  obtain ⟨D₃, N₃, e₃⟩ := eventual_translated_coordinate_expansion X hL.algebraic_extension_condition_3 h_loc_20689 h_loc_20812 (lift_add_union ha ha')
  rw [e₁ (D₁ ∪ D₂ ∪ D₃) (N₁ + N₂ + N₃) (fun P hP => by simp [hP]) (by omega) q hq,
    e₂ (D₁ ∪ D₂ ∪ D₃) (N₁ + N₂ + N₃) (fun P hP => by simp [hP]) (by omega) q hq,
    e₃ (D₁ ∪ D₂ ∪ D₃) (N₁ + N₂ + N₃) (fun P hP => by simp [hP]) (by omega) q hq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Derivation.add_apply, mul_add]
  exact (hCf k F X P _ (P.rec_101 hL.algebraic_extension_condition_3)).1 _ _ _

theorem translated_coordinate_smul_left (hL : Bou_101) (hCf : local_expansion_and_residue_laws) (h_loc_20689 : integral_matrix_condition_1) (h_loc_20812 : matrix_integrality_condition_1) (c : k) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} (ha : CompatibleReductionLift d a) (q : F) (hq : q ∈ X.R 2 0) :
    translated_coordinate_estimate X (algebraMap k F c • a) q = c * translated_coordinate_estimate X a q := by
  obtain ⟨D₁, N₁, e₁⟩ := eventual_translated_coordinate_expansion X hL.algebraic_extension_condition_3 h_loc_20689 h_loc_20812 ha
  obtain ⟨D₂, N₂, e₂⟩ := eventual_translated_coordinate_expansion X hL.algebraic_extension_condition_3 h_loc_20689 h_loc_20812 (derivation_smul_constant c ha)
  rw [e₁ (D₁ ∪ D₂) (N₁ + N₂) Finset.subset_union_left (by omega) q hq,
    e₂ (D₁ ∪ D₂) (N₁ + N₂) Finset.subset_union_right (by omega) q hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← (hCf k F X P _ (P.rec_101 hL.algebraic_extension_condition_3)).2.1, Derivation.smul_apply, smul_eq_mul,
    Algebra.smul_def]
  ring_nf

theorem translated_coordinate_add_right (hL : Bou_101) (hCf : local_expansion_and_residue_laws) (h_loc_20689 : integral_matrix_condition_1) (h_loc_20812 : matrix_integrality_condition_1) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} (ha : CompatibleReductionLift d a) (q q' : F) (hq : q ∈ X.R 2 0) (hq' : q' ∈ X.R 2 0) :
    translated_coordinate_estimate X a (q + q') = translated_coordinate_estimate X a q + translated_coordinate_estimate X a q' := by
  obtain ⟨D, N, e⟩ := eventual_translated_coordinate_expansion X hL.algebraic_extension_condition_3 h_loc_20689 h_loc_20812 ha
  rw [e D N le_rfl le_rfl _ (add_mem hq hq'), e D N le_rfl le_rfl q hq, e D N le_rfl le_rfl q' hq',
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [add_div, add_mul]
  exact (hCf k F X P _ (P.rec_101 hL.algebraic_extension_condition_3)).1 _ _ _

theorem translated_coordinate_smul_right (hL : Bou_101) (hCf : local_expansion_and_residue_laws) (h_loc_20689 : integral_matrix_condition_1) (h_loc_20812 : matrix_integrality_condition_1) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} (ha : CompatibleReductionLift d a) (c : k) (q : F) (hq : q ∈ X.R 2 0) :
    translated_coordinate_estimate X a (c • q) = c * translated_coordinate_estimate X a q := by
  obtain ⟨D, N, e⟩ := eventual_translated_coordinate_expansion X hL.algebraic_extension_condition_3 h_loc_20689 h_loc_20812 ha
  rw [e D N le_rfl le_rfl _ (Submodule.smul_mem _ c hq), e D N le_rfl le_rfl q hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← (hCf k F X P _ (P.rec_101 hL.algebraic_extension_condition_3)).2.1, Algebra.smul_def, Algebra.smul_def]
  ring_nf

theorem translated_coordinate_vanishes (hL : Bou_101) (h_arg_9178 : matrix_integrality_condition_2) (f q : F) : translated_coordinate_estimate X (exists_finite_valuation_test X f) q = 0 := by
  have h : ∀ P : Place_1 k F, X.exists_residue_specialization P (q * exists_finite_valuation_test X f P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) = X.exists_residue_specialization P (q * f) := fun P => by
    rw [((h_arg_9178 k F X).2.1 f).2]
    have := Frame.deriv_ne_zero_of_order_one_1 hL.field_algebra_condition hL.continuous_polynomial_eq hL.field_algebra_condition_10 X P (P.rec_101 hL.algebraic_extension_condition_3)
    congr 1
    field_simp
  obtain ⟨S, hS, hsum⟩ := hL.finite_field_subset_condition_1 k F X (q * f)
  unfold translated_coordinate_estimate
  rw [finsum_congr h, finsum_eq_sum_of_support_subset _ (s := S) fun P hP => ?_]
  · exact hsum
  · by_contra hn
    exact hP (hS P hn)

theorem translated_coordinate_congr (hL : Bou_101) (hCf : local_expansion_and_residue_laws) (h_arg_9178 : matrix_integrality_condition_2) (h_loc_20689 : integral_matrix_condition_1) (h_loc_20812 : matrix_integrality_condition_1)
    {d : Derivation ℤ k k} {a a' : Derivation ℤ F F} (ha : CompatibleReductionLift d a) (ha' : CompatibleReductionLift d a') (q : F)
    (hq : q ∈ X.R 2 0) : translated_coordinate_estimate X a' q = translated_coordinate_estimate X a q := by
  rw [((h_arg_9178 k F X).2.2.2 d a ha).1 a' ha', translated_coordinate_add X hL hCf h_loc_20689 h_loc_20812 ha ((h_arg_9178 k F X).2.1 _).1 q hq,
    translated_coordinate_vanishes X hL h_arg_9178, add_zero]

end SubmoduleFiniteSpan

open SubmoduleFiniteSpan in
theorem integral_matrix_submodule_criterion : derivation_pairing_of_matrix_conditions := by
  intro hL hCf h_arg_9178 h_loc_20689 h_loc_20812 k F _ _ _ _ X
  choose A hA using fun d : Derivation ℤ k k => ((h_arg_9178 k F X).1 d 0).exists
  refine ⟨LinearMap.mk₂ k (fun d (q : X.R 2 0) => translated_coordinate_estimate X (A d) q) (fun d d' q => ?_) (fun c d q => ?_)
    (fun d q q' => ?_) (fun c d q => ?_), fun d a ha q => ?_⟩
  · rw [← translated_coordinate_congr X hL hCf h_arg_9178 h_loc_20689 h_loc_20812 (hA (d + d')).1 (lift_add_union (hA d).1 (hA d').1) q q.2,
      translated_coordinate_add X hL hCf h_loc_20689 h_loc_20812 (hA d).1 (hA d').1 q q.2]
  · rw [smul_eq_mul, ← translated_coordinate_smul_left X hL hCf h_loc_20689 h_loc_20812 c (hA d).1 q q.2]
    exact (translated_coordinate_congr X hL hCf h_arg_9178 h_loc_20689 h_loc_20812 (hA (c • d)).1 (derivation_smul_constant c (hA d).1) q q.2).symm
  · rw [Submodule.coe_add]
    exact translated_coordinate_add_right X hL hCf h_loc_20689 h_loc_20812 (hA d).1 q q' q.2 q'.2
  · rw [Submodule.coe_smul, smul_eq_mul]
    exact translated_coordinate_smul_right X hL hCf h_loc_20689 h_loc_20812 (hA d).1 c q q.2
  · rw [LinearMap.mk₂_apply]
    exact translated_coordinate_congr X hL hCf h_arg_9178 h_loc_20689 h_loc_20812 (hA d).1 ha q q.2

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
