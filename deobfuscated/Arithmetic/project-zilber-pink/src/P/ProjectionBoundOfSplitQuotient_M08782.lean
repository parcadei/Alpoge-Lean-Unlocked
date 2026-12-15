import P.EqZeroOfForallLieEqZero_M72490

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace ArithmeticAlgebra.E
open Matrix finite_scale_index finite_scale_index.L ArithmeticMatrix PolynomialMethods.K PolynomialMethods.AckermannBounds_1 Filter
open ArithmeticMatrix.S hiding normalized_vector_mem_succ GeneratedDegreeBound
open PolynomialMethods (ContainsSpecialLinear_1 A is_dependent_over_set dependent_automorphy_entries WeightedAutomorphyFactor smooth_transition_chain_rule complex_series_value)
variable {s : Sc} {n m g r i j l R : ℕ} {D : ApproximateRootTranslations n}

theorem exists_bounded_lie_quotient [u : EvenHeightInequalities s D.L 0] [BoundedProjectionData ℚ s D.w 0] : ∃ (m : ℕ) (L' : IntegralLieBracket m), ∃ α β, SplitLieQuotient D L' α β ∧ EvenHeightInequalities s L' 60 ∧ BoundedProjectionData ℚ s α 60 := by
  have := u.dim
  obtain ⟨M, _, hM⟩ : ∃ M : Matrix (Fin n × Fin n) (Fin n) ℚ, BoundedProjectionData ℚ s M 11 ∧ ∀ x, M *ᵥ x = 0 ↔ local_matrix_subgroup D ℚ * ad D.L ℚ x = 0 :=
    ⟨of fun p k => (local_matrix_subgroup D ℚ * (D.L.c k).map (Int.cast : ℤ → ℚ)) p.1 p.2, ⟨exists_uniform_bound_of_small_sq_integral s _⟩, fun x => by
      simp [funext_iff, ← Matrix.ext_iff, ad, Matrix.mul_sum, Matrix.sum_apply, mulVec, dotProduct, mul_comm (x _)]⟩
  obtain ⟨m, l, p, d, a⟩ := exists_complementary_rank_minor M
  have : ScaleDominates s m 0 := ⟨l.trans (o097893 s _ 0)⟩
  have : BoundedProjectionData ℚ s (M.submatrix p id) 11 := ⟨exists_uniform_bound_of_small_sq_integral s _⟩
  replace a := fun x => (a x).trans (hM x)
  generalize M.submatrix p id = α at *
  obtain ⟨β, _, b⟩ : ∃ β : Matrix (Fin n) (Fin m) ℚ, BoundedProjectionData ℚ s β 22 ∧ α * β = 1 :=
    have : BoundedProjectionData ℚ s (α * αᵀ) 13 := ⟨exists_uniform_bound_of_small_sq_integral s _⟩
    ⟨αᵀ * (α * αᵀ)⁻¹, ⟨exists_uniform_bound_of_small_sq_integral s _⟩, by rw [← Matrix.mul_assoc, mul_nonsing_inv _ d]⟩
  choose c hc using fun i j k => den box_parametrization_principle.arithmetic_valuation_condition_holds (exists_bounded_projective_scaling s 31 (q := (α * ad D.L ℚ (β *ᵥ Pi.single i 1) * β) j k))
  have is_compatible_lie_extension : ((s.arithmetic_function_family_of_intertwining 31).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have : BoundedProjectionData ℚ s ((s.arithmetic_function_family_of_intertwining 31).factorial : ℚ) 33 := inferInstance
  generalize ((s.arithmetic_function_family_of_intertwining 31).factorial : ℚ) = N at *
  have b' : (N⁻¹ • α) * (N • β) = 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ is_compatible_lie_extension, b]
  have a' : ∀ x, (N⁻¹ • α) *ᵥ x = 0 ↔ _ := fun x => by rw [smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero is_compatible_lie_extension), a]
  obtain ⟨L', q⟩ := fraction_field_extension_property (L := D.L) b' (fun x y h => by
    rw [a'] at h ⊢
    rw [ad_mul_vec_eq_commutator, mul_sub, ← mul_assoc, ← mul_assoc, h, ← projector_mul_ad_mul, mul_assoc _ _ (ad _ _ y), h]; simp) (fun i => of (c i)) fun i => by
      rw [smul_mulVec, ad_smul_of_comm_ring, Matrix.smul_mul, Matrix.mul_smul α, inv_smul_smul₀ is_compatible_lie_extension, Matrix.mul_smul]
      exact Matrix.ext (hc i)
  refine ⟨m, L', _, local_matrix_subgroup D ℚ * (N • β), ⟨by rw [← Matrix.mul_assoc, exists_polynomial_circuit_coefficients fun x => (a' x).2, b'], by rw [← Matrix.mul_assoc, twisted_sum_commutes_on_vector], a', q⟩,
    ⟨o097893 s _ _, fun i j k => abs_int_le_of_dependent box_parametrization_principle.arithmetic_valuation_condition_holds ?_⟩, ⟨exists_uniform_bound_of_small_sq_integral s _⟩⟩
  have := exists_bounded_projective_scaling s 60 (q := (N⁻¹ • α * ad D.L ℚ ((N • β) *ᵥ Pi.single i 1) * N • β) j k)
  rw [q, mulVec_mulVec, Matrix.mul_assoc, b', one_mulVec, Matrix.mul_one] at this
  simpa [ad, Pi.single_apply] using this
variable (B : ContainsSpecialLinear_1 R) [u : EvenHeightInequalities (coordinate_row_pairing B) D.L 0] [BoundedProjectionData ℚ (coordinate_row_pairing B) D.w 0] {y : complex_coordinate_condition n ℝ} (h : PrincipalPartBasis D y)
include h
theorem projection_bound_of_split_quotient {L' : IntegralLieBracket m} {α β} (a : SplitLieQuotient D L' α β) [BoundedProjectionData ℚ (coordinate_row_pairing B) α 0] [BoundedProjectionData ℝ (coordinate_row_pairing B) (minpoly_eq_of_monic_irreducible ℝ α *ᵥ y) 0] : dependent_automorphy_entries ℝ (A 60 R) y := by
  have := u.dim
  have := box_parametrization_principle.local_height_condition_holds_3.coordinate_row_pairing B
  have d : ∃ k ≤ 50, HasBoundedRelationComplexity complex_series_value (coordinate_row_pairing B) (fun _ (p : complex_coordinate_condition n ℝ × Unit) => PrincipalPartBasis D p.1 ∧ minpoly_eq_of_monic_irreducible ℝ α *ᵥ p.1 = minpoly_eq_of_monic_irreducible ℝ α *ᵥ y) k := by
    unfold ArithmeticMatrix.PrincipalPartBasis
    refine ⟨_, ?_, inferInstance⟩
    decide
  obtain ⟨k, l, d⟩ := d
  have : ScaleDominates (coordinate_row_pairing B) (smooth_transition_chain_rule ℝ (complex_coordinate_condition n ℝ)) 55 := ⟨o097893 _ _ _⟩
  refine (exists_bounded_degree_coefficients box_parametrization_principle.number_field_valuation_condition_holds_8 box_parametrization_principle.weighted_vanishing_transfer B (d.comp _ _ _ (h' := bounded_doubled_coordinates d.c)).up ⟨h, rfl⟩ ?_).al
  have f : ∀ x, Continuous fun z => (1 + ad D.L ℝ (z - x) ^ 2).det := fun x => (continuous_const.add
    (((matrix_to_derivation_polynomial D.L ℝ).continuous_of_finiteDimensional.comp (continuous_sub_right x)).pow 2)).matrix_det
  obtain ⟨t, -, c, e⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := fun x => {x})
    (s := {z | PrincipalPartBasis D z ∧ minpoly_eq_of_monic_irreducible ℝ α *ᵥ z = minpoly_eq_of_monic_irreducible ℝ α *ᵥ y}) fun x m => eventually_nhdsWithin_iff.2
      (((f x).continuousAt.eventually_ne (y := 0) (by simp [ad_zero_2])).mono fun z o m' => by
      have q : minpoly_eq_of_monic_irreducible ℝ α *ᵥ (z - x) = 0 := by rw [mulVec_sub, m.2, m'.2, sub_self]
      have e : ad D.L ℝ (z - x) = 0 := ((isUnit_iff_isUnit_det _).2 o.isUnit).mul_left_eq_zero.1 (by
        linear_combination (norm := noncomm_ring) a.mem_of_coordinate_extension m'.1 m.1 q)
      exact sub_eq_zero.1 (a.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero h (sub_mem (S := Submodule ℝ _) m'.1.1 m.1.1) q (by simp [dot_killing_mul_vec_eq_trace_2, e]) (by simp [dot_killing_mul_vec_eq_trace_2, e])))
  exact c.mono (e.trans (Set.biUnion_of_singleton t).le)
theorem exists_filtered_valuation_unit [BoundedProjectionData ℝ (coordinate_row_pairing B) y 0] : ∃ r ≤ n + 1, ∃ χ : Fin r → complex_coordinate_condition n ℚ, (∀ j, S.GeneratedDegreeBound D y (derivation_valuation_bound_mono ℝ (χ j))) ∧ FilteredValuationUnit D χ ∧ dependent_automorphy_entries ℚ (A 45 R) χ := by
  have := u.dim
  have := box_parametrization_principle.local_height_condition_holds_3.coordinate_row_pairing B
  obtain w | w := nhds_within_eq_of_generation_bounds h
  · exact ⟨0, Nat.zero_le _, isEmptyElim, isEmptyElim, .inl ⟨rfl, w⟩, fun j => j.1.elim0⟩
  obtain ⟨χ, c, p⟩ := box_parametrization_principle.exists_finite_valuation_neighborhood (Fin n) _ (S.GeneratedDegreeBound D y) ((coordinate_row_pairing B).definable_vector_combination 30) (o097893 _ _ _) (unary_relation_complexity_bound (coordinate_row_pairing B) 30 (S := fun _ χ =>
    ∀ v ∈ transfer_invariant_valuation_predicate D.L D.w ℝ 1, v ≠ 0 → 0 < χ ⬝ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ y *ᵥ v))
    ⟨_, mem_interior_iff_mem_nhds.2 (eventually_generated_degree_bound_1 fun u q => (h.2.2.1.choose_spec u q).2)⟩
  rw [show A 5 ((coordinate_row_pairing B).arithmetic_function_family_of_intertwining 30) = (coordinate_row_pairing B).arithmetic_function_family_of_intertwining 35 from iterate_bound_add 5 30 R] at c p
  have : BoundedProjectionData ℚ (coordinate_row_pairing B) χ 35 := ⟨fun y => c y.1⟩
  have is_compatible_lie_extension : 0 < (coordinate_row_pairing B).arithmetic_function_family_of_intertwining 35 := P.exists_rescaled_parameter_bounds ((coordinate_row_pairing B).definable_vector_combination _)
  have : ScaleDominates (coordinate_row_pairing B) ((coordinate_row_pairing B).arithmetic_function_family_of_intertwining 35) 35 := inferInstance
  generalize (coordinate_row_pairing B).arithmetic_function_family_of_intertwining 35 = N at *
  refine ⟨n + 1, le_rfl, Fin.cons χ fun i => χ + ((N : ℚ)⁻¹ * 4⁻¹) • Pi.single i 1, Fin.cases (p _ ((dist_self _).trans_le (by positivity)))
    fun i => p _ ((dist_pi_le_iff (by positivity)).2 fun j => ?a), .inr ⟨n.succ_ne_zero, w, N, fun i => ⟨i.succ, 0, fun x => ?b⟩⟩,
    fun ⟨j, z⟩ => Fin.cases (exists_bounded_projective_scaling (coordinate_row_pairing B) 45 (q := χ z.1)) (fun i => exists_bounded_projective_scaling (coordinate_row_pairing B) 45 (q := (χ + ((N : ℚ)⁻¹ * 4⁻¹) • Pi.single i 1 : complex_coordinate_condition n ℚ) z.1)) j⟩
  case a =>
    by_cases e : j = i <;> simp [ArithmeticMatrix.derivation_valuation_bound_mono, e]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  · simp only [Fin.cons_succ, Fin.cons_zero, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul]
    field_simp; ring
end ArithmeticAlgebra.E
