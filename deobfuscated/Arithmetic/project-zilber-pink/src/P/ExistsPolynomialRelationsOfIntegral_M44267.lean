import P.ValuationNeighborhoodCondition_M17130
import P.ExistsSimultaneousValuationWitness_M02833

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.constraint_indicator_product
open SiegelGeometry.scalar_extension_condition_1 MvPolynomial Filter Topology

theorem polynomial_bounds_prod {σ ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ ℤ} {D : ℕ} {B : ℝ} (h : ∀ i, ClosedProjectiveEmbedding (f i) D B) :
    ClosedProjectiveEmbedding (∏ i ∈ s, f i) (s.card * D) (B ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ClosedProjectiveEmbedding.tendsto_of_flat_valuation_transfer
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm, pow_succ']
    exact (h a).mul ih

def reindex_cast_complex (n : ℕ) : MvPolynomial (Fin (n + 1)) ℤ →+* MvPolynomial (Option (Fin n)) ℂ :=
  (MvPolynomial.map (Int.castRingHom ℂ)).comp (rename (finSuccEquiv n)).toRingHom
theorem reindex_cast_complex_injective (n : ℕ) : Function.Injective (reindex_cast_complex n) :=
  (map_injective _ Int.cast_injective).comp (rename_injective _ (finSuccEquiv n).injective)
theorem eval_comp_reindex_cast_complex {n : ℕ} (t : Fin (n + 1) → ℂ) : (eval (bounded_weighted_family_estimate t)).comp (reindex_cast_complex n) = eval_int_mv_polynomial t :=
  ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [reindex_cast_complex, bounded_weighted_family_estimate]

theorem exists_polynomial_relations_of_integral (projection_eq_of_bracket_eq_zero : scalar_extension_condition_1.finite_place_chordal_distance_properties) (h3 : scalar_extension_condition_1.binary_cubic_covariant) (scaled_ball_mean_le_integral : scalar_extension_condition_1.eliminant_differential_continuity_condition) : valuation_restriction_neighborhood_condition := by
  intro n q
  refine ⟨q + 4, ?_⟩
  intro L _ _ _ T hT κ _ b N e Y hq hY h
  classical
  have := hT.isAlgebraic_field
  have one : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
  let s : κ → MvPolynomial (Fin (n + 1)) ℤ := fun k => (N k : MvPolynomial (Fin (n + 1)) ℤ) * X 0 ^ e k
  have valuation_threshold_1 : ∀ {F : Type} [Field F] (t : Fin (n + 1) → F) k, eval_int_mv_polynomial t (s k) = N k * t 0 ^ e k := fun t k => by simp [s]
  have s0 : ∀ k, s k ≠ 0 := fun k => mul_ne_zero (Nat.cast_ne_zero.2 (h k).1.ne') (pow_ne_zero _ (X_ne_zero _))
  have extend_matrix_subspace : ∀ k, (N k * T 0 ^ e k : L) ∈ matrix_submodule T := fun k => mul_mem (natCast_mem _ _) (pow_mem (mem_matrix_submodule T 0) _)
  set u : κ → L := fun k => N k * T 0 ^ e k * b k with hu
  have du : ∀ k, scalar_extension_condition_1.finrank_adjoin_le_card_of_galois_labels T (u k) ≤ Y := fun k => by
    refine le_trans ?_ (h k).2.2
    unfold scalar_extension_condition_1.finrank_adjoin_le_card_of_galois_labels
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := matrix_submodule T) (b k))
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _),
      ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem ((IntermediateField.adjoin (matrix_submodule T) {b k}).algebraMap_mem ⟨_, extend_matrix_subspace k⟩)
         (IntermediateField.mem_adjoin_simple_self _ _)))
  choose p pm pd valuation_bound_polynomial_eval _ using fun k => h3 _ L T hT (u k) (h k).2.1.1
  choose Δ h_ne_zero_33 h_arg_9224 h_arg_6473 h_arg_10858 using fun k => (scaled_ball_mean_le_integral _ L T hT (u k) Y _ one (h k).2.1).2
  obtain ⟨a₀, J, h_loc_17283, blo_104⟩ := (projection_eq_of_bracket_eq_zero _ (∏ k, Δ k) 0 0 0).2.2 (Finset.prod_ne_zero_iff.2 fun k _ => h_ne_zero_33 k)
  have complex_block_matrix : J ≠ 0 := fun h => blo_104 (h ▸ dvd_zero _)
  have h_loc_5827 : ∀ k, Δ k ∣ X 0 ^ a₀ * J := fun k => h_loc_17283 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  let a := a₀ + ∑ k, e k * (Y + 1)
  have complex_linear_part_basis : ∀ k, e k * (Y + 1) + a₀ ≤ a := fun k => by
    have := Finset.single_le_sum (f := fun k => e k * (Y + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have sd : ∀ k, reindex_cast_complex n (s k) ∣ reindex_cast_complex n (X 0) ^ e k := fun k => by
    have : IsUnit (reindex_cast_complex n (N k)) := by
      rw [map_natCast, ← map_natCast (C : ℂ →+* _)]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (h k).1.ne')).map _
    simp only [s]
    rw [map_mul, map_pow, this.mul_left_dvd]
  have exi_138 : ∀ k i, i ≤ Y + 1 → reindex_cast_complex n (s k) ^ i * reindex_cast_complex n (Δ k) ∣ reindex_cast_complex n (X 0 * J) ^ (a + 1) := fun k i hi => by
    refine (mul_dvd_mul (pow_dvd_pow_of_dvd (sd k) i) (map_dvd _ (h_loc_5827 k))).trans ?_
    rw [map_mul, map_mul, map_pow, ← pow_mul, ← mul_assoc, ← pow_add, mul_pow]
    refine mul_dvd_mul (pow_dvd_pow _ ?_) (dvd_pow_self _ (by omega))
    have := Nat.mul_le_mul_left (e k) hi
    have := complex_linear_part_basis k
    omega
  have fs : ∀ k, reindex_cast_complex n (s k) ≠ 0 := fun k => (map_ne_zero_iff _ (reindex_cast_complex_injective n)).2 (s0 k)
  have nd : ∀ k, (Polynomial.C (reindex_cast_complex n (s k)) * Polynomial.X).natDegree = 1 := fun k =>
    Polynomial.natDegree_C_mul_X _ (fs k)
  let eval_to_adjoin : MvPolynomial (Fin (n + 1)) ℤ →+* divisor_section_space_1 T := (eval_int_mv_polynomial T).codRestrict _ (aeval_mem_of_integral_coeffs _ (coordinate_mem_generated T))
  have ev : ∀ k (x : divisor_section_space_1 T), ((((p k).map eval_to_adjoin).eval x : divisor_section_space_1 T) : L) = Polynomial.aeval (x : L) (minpoly (matrix_submodule T) (u k)) ∧
      (((Polynomial.derivative ((p k).map eval_to_adjoin)).eval x : divisor_section_space_1 T) : L) =
        Polynomial.aeval (x : L) (Polynomial.derivative (minpoly (matrix_submodule T) (u k))) := fun k x => by
    rw [← Polynomial.eval_map_algebraMap, ← Polynomial.eval_map_algebraMap, ← Polynomial.derivative_map, ← valuation_bound_polynomial_eval,
      Polynomial.derivative_map, Polynomial.derivative_map]
    simp only [Polynomial.eval_map]
    exact ⟨Polynomial.hom_eval₂ _ eval_to_adjoin (divisor_section_space_1 T).subtype x, Polynomial.hom_eval₂ _ eval_to_adjoin (divisor_section_space_1 T).subtype x⟩
  have definable_coordinate_bounds : ∀ k, ((p k).map eval_to_adjoin).eval ⟨u k, (h k).2.1.matrix_relation_of_mem⟩ = 0 := fun k =>
    Subtype.ext ((ev k _).1.trans (minpoly.aeval _ _))
  refine ⟨J, a, ⟨fun k => ((p k).map (reindex_cast_complex n)).comp (Polynomial.C (reindex_cast_complex n (s k)) * Polynomial.X),
    reindex_cast_complex n (X 0 * J) ^ (a + 1), pow_ne_zero _ ((map_ne_zero_iff _ (reindex_cast_complex_injective n)).2 (mul_ne_zero (X_ne_zero _) complex_block_matrix)),
    fun k => ?_, fun k => ?_⟩, blo_104, ?_, rfl, fun k => ?_, fun φ k y hy => ?_, fun g k hg => ?_⟩
  · rw [Polynomial.leadingCoeff_comp (by rw [nd]; exact one_ne_zero), ((pm k).map _).leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C_mul_X, (pm k).natDegree_map, pd]
    exact (Dvd.intro _ rfl).trans (exi_138 k _ ((du k).trans (Nat.le_succ _)))
  · obtain ⟨A, B, hAB⟩ := h_arg_10858 k (p k) (valuation_bound_polynomial_eval k)
    obtain ⟨c, hc⟩ := exi_138 k 1 (by omega)
    have := congrArg (fun r => (r.map (reindex_cast_complex n)).comp (Polynomial.C (reindex_cast_complex n (s k)) * Polynomial.X)) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp] at this
    refine ⟨Polynomial.C c * Polynomial.C (reindex_cast_complex n (s k)) * (A.map (reindex_cast_complex n)).comp (Polynomial.C (reindex_cast_complex n (s k)) * Polynomial.X),
      Polynomial.C c * (B.map (reindex_cast_complex n)).comp (Polynomial.C (reindex_cast_complex n (s k)) * Polynomial.X), ?_⟩
    rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul_X, Polynomial.derivative_map, hc, pow_one,
      Polynomial.C_mul, Polynomial.C_mul, ← this]
    ring
  · have evr_100 : ∀ k, ClosedProjectiveEmbedding (Δ k) (Y ^ 4) (2 ^ Y ^ 4) := fun k => by
      have d2 : scalar_extension_condition_1.finrank_adjoin_le_card_of_galois_labels T (u k) ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (du k) 2
      have y2 : Y + 1 ≤ Y ^ 2 := by nlinarith
      have := Nat.mul_le_mul y2 d2
      refine (h_arg_9224 k).mono (by nlinarith) ?_
      rw [← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by nlinarith)
    have blm_100 : Fintype.card κ * Y ^ 4 ≤ Y ^ (q + 4) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (hq.trans (Nat.lt_pow_self (by omega)).le)
    refine (projection_eq_of_bracket_eq_zero _ J _ _ 0).2.1 a₀ (h_loc_17283 ▸ (polynomial_bounds_prod Finset.univ evr_100).mono blm_100 ?_)
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_right₀ one_le_two blm_100
  · simp only []
    rw [Polynomial.natDegree_comp, nd, mul_one, (pm k).natDegree_map, pd]; exact du k
  · have e1 : φ.comp eval_to_adjoin = eval_int_mv_polynomial fun i => val φ (T i) := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      rw [eval_int_eq_aeval, aeval_X, val_of_cross_mul φ (coordinate_mem_generated T i)]; exact congrArg φ (Subtype.ext (aeval_X (R := ℤ) T i))
    have e2 := congrArg φ (definable_coordinate_bounds k)
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, e1, ← val_of_cross_mul φ (h k).2.1.matrix_relation_of_mem, ← hy, map_zero] at e2
    have spe_100 : eval (bounded_weighted_family_estimate fun i => val φ (T i)) (reindex_cast_complex n (s k)) = N k * val φ (T 0) ^ e k :=
      (RingHom.congr_fun (eval_comp_reindex_cast_complex _) _).trans (valuation_threshold_1 _ k)
    simp only [holds_for_admissible_forms.residue_weighted_subobject, Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_map, eval_comp_reindex_cast_complex, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, spe_100]
    rwa [Polynomial.eval_map]
  · have eventually_eq_chart_transition : g (u k) ∈ divisor_section_space_1 T := map_mem_divisor_section_space (g : L →+* L) (alg_equiv_fix_generator g) (h k).2.1.matrix_relation_of_mem
    have is_unit_det_of_mem_group : g (u k) - u k = (g (b k) - b k) * (N k * T 0 ^ e k) := by
      simp only [hu, map_mul, map_natCast, map_pow, alg_equiv_fix_generator]; ring
    have symmetric_shear_conjugation : g (u k) - u k ≠ 0 := by
      rw [is_unit_det_of_mem_group, ← valuation_threshold_1]; exact mul_ne_zero (sub_ne_zero.2 hg) ((fraction_field_image_of_independent hT.1).eval_ne_zero_iff_eventually (s0 k))
    obtain ⟨c, hc⟩ := ((p k).map eval_to_adjoin).binomExpansion ⟨u k, (h k).2.1.matrix_relation_of_mem⟩ (⟨_, eventually_eq_chart_transition⟩ - ⟨u k, (h k).2.1.matrix_relation_of_mem⟩)
    rw [add_sub_cancel, definable_coordinate_bounds] at hc
    have hc' := congrArg Subtype.val hc
    push_cast at hc'
    rw [(ev k _).1, (ev k _).2, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero] at hc'
    have transfer_definable_iff_from_distinguished_model : scalar_extension_condition_1.abs_val_form_le T (u k) = -(c * (g (u k) - u k)) :=
      mul_right_cancel₀ symmetric_shear_conjugation (by unfold scalar_extension_condition_1.abs_val_form_le; linear_combination -hc')
    obtain ⟨b', hb', antilinear_part_eq⟩ := h_arg_6473 k
    obtain ⟨r, hr⟩ := h_loc_5827 k
    have finite_prime_condition_of_max_valuation_diff := congrArg (eval_int_mv_polynomial T) hr
    simp only [map_mul, map_pow, eval_int_eq_aeval, aeval_X] at finite_prime_condition_of_max_valuation_diff
    refine ⟨-(eval_int_mv_polynomial T (s k * r * X 0 * J ^ a₀) * c * b'), neg_mem (mul_mem (mul_mem (aeval_mem_of_integral_coeffs _ (coordinate_mem_generated T) _) c.2) hb'.matrix_relation_of_mem),
      a₀ + 1, ?_⟩
    rw [transfer_definable_iff_from_distinguished_model, is_unit_det_of_mem_group] at antilinear_part_eq
    simp only [map_mul, map_pow, valuation_threshold_1]
    simp only [eval_int_eq_aeval, aeval_X]
    linear_combination (aeval T r * T 0 * aeval T J ^ a₀) * antilinear_part_eq - (T 0 * aeval T J ^ a₀) * finite_prime_condition_of_max_valuation_diff

end SiegelGeometry.weighted_degree_sequence_condition.constraint_indicator_product
