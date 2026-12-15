import P.AlgebraicIndependentOfAdjoinEqTop_M39408

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.MinimalPolynomial_2
open Matrix NormedSpace int_102 finite_scale_index.L finite_scale_index.analytic_matrix_data.MatrixNorms Module
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence valuative_differential_condition BoundedCentralizerWitness Pair bounded_presentation_embedding determinant_product_equations)
open polynomial_differentiation_condition_1 (quadratic_forms_eq_sum_embeddings ModularDivisibilityData)
open polynomial_differentiation_condition_1.A
open NumberFieldLinearAlgebra (exists_bounded_integer_kernel_generators mem_fixed_kernel_iff rank_eq_rank_mul_add_kernel_finrank homogeneous_gluing_base_change exists_ring_maps_with_nilpotent_images exp_pair_mem_1 aeval_pair_mem_1)

section
variable {m m₀ : ℕ} {𝔅 : Subalgebra ℚ (transform_compatible m₀ ℚ)} (κ : 𝔅 →ₐ[ℚ] transform_compatible m ℚ) (a P : transform_compatible m ℝ) {x : transform_compatible m₀ ℝ} {y : transform_compatible m ℝ}
theorem dependent_pair_germ_bound {n : ℕ} {y : transform_compatible n ℝ} (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, y.map φ = 0) : y = 0 := NumberFieldLinearAlgebra.mem_of_linear_tests ⊥ fun φ => by rw [h φ]; exact map_zero (NumberFieldLinearAlgebra.exists_ring_realization_of_stabilizer ℝ)
theorem hypersurface_bound_of_jacobian {π : Matrix (Fin m) (Fin m₀) ℝ} {s : Matrix (Fin m₀) (Fin m) ℝ} {ε t g g' : transform_compatible m ℝ} {t₀ g₀ g₀' : transform_compatible m₀ ℝ} (zero_free_polydisc_iff_ring_bifiltration : π * s = ε)
    (matrix_transform_bound_mono_1 : s * ε = s) (c₁ : t * ε = ε * t) (c : t * π = π * t₀) (c₀ : t₀ * (s * π) = s * π * t₀) (a1 : s * g = g₀ * s)
    (a2 : g₀ * (1 - s * π) = 1 - s * π) (i : g * g' = 1) (i₀ : g₀' * g₀ = 1) : g₀ * t₀ * g₀' - t₀ = s * (g * t * g' - t) * π := by
  have st : s * t = t₀ * s := (show _ = s * (t * (π * s)) by rw [zero_free_polydisc_iff_ring_bifiltration, c₁, ← Matrix.mul_assoc, matrix_transform_bound_mono_1]).trans (by
    rw [← Matrix.mul_assoc t, c, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← c₀, Matrix.mul_assoc, Matrix.mul_assoc, zero_free_polydisc_iff_ring_bifiltration, matrix_transform_bound_mono_1])
  have evr_100 : g₀' * s = s * g' := (show _ = g₀' * (s * g * g') by rw [Matrix.mul_assoc s, i, Matrix.mul_one]).trans (by
    rw [a1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, i₀, Matrix.one_mul])
  have blm_100 : g₀' * (1 - s * π) = 1 - s * π := (congrArg (g₀' * ·) a2).symm.trans (by rw [← mul_assoc, i₀, one_mul])
  have def_100 : t₀ * (1 - s * π) = (1 - s * π) * t₀ := by rw [mul_sub, sub_mul, c₀, mul_one, one_mul]
  have par_102 : s * (g * t * g' - t) = (g₀ * t₀ * g₀' - t₀) * s := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc s, ← Matrix.mul_assoc s, a1, Matrix.mul_assoc g₀ s, st, Matrix.mul_assoc _ g₀', evr_100]
    simp only [Matrix.mul_assoc]
  rw [par_102, Matrix.mul_assoc _ s, ← sub_eq_zero, ← mul_one_sub, sub_mul, mul_assoc, blm_100, mul_assoc, def_100, ← mul_assoc, a2, sub_self]
def GradedFractionGenerators : Subalgebra ℝ (transform_compatible m₀ ℝ × transform_compatible m ℝ) := Algebra.adjoin ℝ (MonoidHom.mrange ((rational_matrix_to_real_1.comp 𝔅.val).prod (rational_matrix_to_real_1.comp κ)))
theorem base_change_mem_invariant_space (b : 𝔅) : (bifiltration_and_deriv_compatibility_of_over b.1, bifiltration_and_deriv_compatibility_of_over (κ b)) ∈ GradedFractionGenerators κ := Algebra.subset_adjoin ⟨b, rfl⟩
variable {κ a P}
theorem exists_rational_linear_projection {w} (h : w ∈ GradedFractionGenerators κ) : ∀ φ : ℝ →ₗ[ℚ] ℚ, ∃ b : 𝔅, b.1 = w.1.map φ ∧ κ b = w.2.map φ := by
  replace h : w ∈ (GradedFractionGenerators κ).toSubmodule := h
  rw [GradedFractionGenerators, Algebra.adjoin_eq_span, Submonoid.closure_eq] at h
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨b, rfl⟩ := h
    have : ∀ (φ : ℝ →ₗ[ℚ] ℚ) {n} (c : transform_compatible n ℚ), φ 1 • c = (rational_matrix_to_real_1 c).map φ := fun φ _ c => Matrix.ext fun i j =>
      (mul_comm _ _).trans ((NumberFieldLinearAlgebra.pm φ 1 (c i j)).symm.trans (congrArg φ (mul_one _)))
    exact fun φ => ⟨φ 1 • b, this φ _, (map_smul κ _ b).trans (this φ _)⟩
  | zero => exact fun φ => ⟨0, (Matrix.map_zero _ φ.map_zero).symm, (map_zero κ).trans (Matrix.map_zero _ φ.map_zero).symm⟩
  | add _ _ _ _ u v => exact fun φ => let ⟨b, p, q⟩ := u φ; let ⟨b', p', q'⟩ := v φ
      ⟨b + b', (congrArg₂ (· + ·) p p').trans (Matrix.map_add _ φ.map_add _ _).symm,
        (map_add κ b b').trans ((congrArg₂ (· + ·) q q').trans (Matrix.map_add _ φ.map_add _ _).symm)⟩
  | smul c _ _ u => exact fun φ => u (φ ∘ₗ LinearMap.mulLeft ℚ c)
theorem eq_zero_of_vertical_mem (h : (0, y) ∈ GradedFractionGenerators κ) : y = 0 := dependent_pair_germ_bound fun φ => let ⟨b, p, q⟩ := exists_rational_linear_projection h φ
  q.symm.trans ((congrArg κ (Subtype.ext (p.trans (Matrix.map_zero _ φ.map_zero)))).trans (map_zero κ))
theorem paired_structures_commute {a₀ : transform_compatible m₀ ℚ} {a : transform_compatible m ℚ} (c₀ : ∀ b : 𝔅, b.1 * a₀ = a₀ * b.1) (c : ∀ b, κ b * a = a * κ b) (h : (x, y) ∈ GradedFractionGenerators κ) :
    Commute (bifiltration_and_deriv_compatibility_of_over a₀) x ∧ Commute (bifiltration_and_deriv_compatibility_of_over a) y := Prod.mk.inj (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (a := (bifiltration_and_deriv_compatibility_of_over a₀, bifiltration_and_deriv_compatibility_of_over a)) h (by
  rintro _ ⟨b, rfl⟩
  exact Prod.ext (Commute.map (c₀ b).symm rational_matrix_to_real_1) (Commute.map (c b).symm rational_matrix_to_real_1)))
variable (κ P) in
def ConvexEquivariantParametrization (c : ∀ w ∈ GradedFractionGenerators κ, Commute P w.2) : Subalgebra ℝ (transform_compatible m₀ ℝ × transform_compatible m ℝ) where
  carrier := {w | ∃ y, (w.1, y) ∈ GradedFractionGenerators κ ∧ P * w.2 = P * y}
  mul_mem' := fun ⟨y, p, q⟩ ⟨y', p', q'⟩ => ⟨y * y', mul_mem p p', by
    rw [Prod.snd_mul, ← mul_assoc, q, (c _ p).eq, mul_assoc, q', ← mul_assoc, ← (c _ p).eq, mul_assoc]⟩
  add_mem' := fun ⟨y, p, q⟩ ⟨y', p', q'⟩ => ⟨y + y', add_mem p p', by rw [Prod.snd_add, mul_add, mul_add, q, q']⟩
  algebraMap_mem' r := ⟨_, algebraMap_mem _ r, rfl⟩
theorem selector_eq_iff_eventually_eq {c y'} (h : (x, y) ∈ ConvexEquivariantParametrization κ P c) (h' : (x, y') ∈ ConvexEquivariantParametrization κ P c) : P * y = P * y' := by
  obtain ⟨w, p, q⟩ := sub_mem h h'
  rw [Prod.fst_sub, sub_self] at p
  rwa [eq_zero_of_vertical_mem p, mul_zero, Prod.snd_sub, mul_sub, sub_eq_zero] at q
end

variable {D : IsHypersurfacePresentation} {m : ℕ} {ρ : Fin D.n → transform_compatible m ℚ} {ψ a : transform_compatible m ℚ} {z : transform_compatible m ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {e : Fin 2 → transform_compatible m ℚ} {y : complex_coordinate_condition D.n ℝ}
theorem exists_intermediate_field_with_indep_generators {X q} (r : LieRepresentationData ρ ψ a z y t e X q) {P f H : transform_compatible m ℝ} (ad_commutes_with_local_operators : P ∈ Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a}) (P0 : P ≠ 0) (cf : Commute (bifiltration_and_deriv_compatibility_of_over a) f)
    (cH : H * bifiltration_and_deriv_compatibility_of_over a = bifiltration_and_deriv_compatibility_of_over a * H) (i : H⁻¹ * H = 1) (k : ∀ b, Commute (bifiltration_and_deriv_compatibility_of_over a) b → ∃ c ∈ Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a}, P * (f * b * f) = P * (c * f))
    {W : Submodule ℚ (complex_coordinate_condition m ℚ)} (h : ∀ v ∈ W, (P * f) *ᵥ H⁻¹ *ᵥ cartier_operator_of_perfect_field v = P *ᵥ H⁻¹ *ᵥ cartier_operator_of_perfect_field v) : finrank ℚ W ≤ (minpoly ℚ a).natDegree := by
  obtain rfl | n := eq_or_ne W ⊥
  · exact (finrank_bot ℚ _).trans_le (Nat.zero_le _)
  obtain ⟨v, mv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt dependent_pair_germ_bound P0)
  have u := exists_bounded_conjugate_fields r.pair.1.cm.2.2.2.1 (NumberFieldLinearAlgebra.map_mem_adjoin_of_mem_base_change φ ad_commutes_with_local_operators) hφ
  have all := (invariant_subspace_eq_bot_or_top r.pair.1 r.pair.2.2 r.congruent_up_to_unit_transfer ((Subalgebra.centralizer ℚ {a}).toSubmodule.map ((mulVecBilin ℚ ℚ).flip v)) (by
      rintro _ ⟨b, c, rfl⟩
      exact ⟨a * b, Subalgebra.mul_mem _ (by rintro _ rfl; rfl) c, (mulVec_mulVec v a b).symm⟩) (by
      rintro j _ ⟨b, c, rfl⟩
      exact ⟨ρ j * b, Subalgebra.mul_mem _ (by rintro _ rfl; exact (r.pair.1.lie j j).2.2) c, (mulVec_mulVec v _ b).symm⟩)).resolve_left
    fun z => v0 ((one_mulVec v).symm.trans (z.le ⟨1, Subalgebra.one_mem _, rfl⟩))
  refine (Submodule.equivMapOfInjective (P.map φ).mulVecLin (mulVec_injective_of_isUnit u) W).finrank_eq.trans_le (NumberFieldLinearAlgebra.gluing_degree_le_low (w := v) ?_)
  rintro _ ⟨w, monodromy_sup, rfl⟩
  obtain ⟨b, valuation_det_le_of_span, rfl⟩ := all.ge (Submodule.mem_top (x := w))
  have c' := continuous_at_period_matrix i cH
  have valuation_family_of_filtered : Commute (bifiltration_and_deriv_compatibility_of_over a) (H⁻¹ * bifiltration_and_deriv_compatibility_of_over b * H) := (Commute.mul_right c'.symm (Commute.map (valuation_det_le_of_span a rfl) rational_matrix_to_real_1)).mul_right cH.symm
  obtain ⟨c, com_124, e⟩ := k _ valuation_family_of_filtered
  have complex_coordinate_components : ∀ Y : transform_compatible m ℝ, ∀ v, φ ∘ (Y *ᵥ cartier_operator_of_perfect_field v) = Y.map φ *ᵥ v := fun Y v => funext fun j => by
    simp only [Function.comp, mulVec, dotProduct, map_sum, cartier_operator_of_perfect_field, mul_comm (Y _ _), NumberFieldLinearAlgebra.pm, map_apply, mul_comm (φ _)]
  refine ⟨(c * P).map φ, NumberFieldLinearAlgebra.map_mem_adjoin_of_mem_base_change φ (mul_mem com_124 ad_commutes_with_local_operators), (complex_coordinate_components _ v).symm.trans (Eq.trans (congrArg (φ ∘ ·) ?_) (complex_coordinate_components P _))⟩
  refine mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ i) ?_
  have h₁ := h v mv
  have h₂ := h _ monodromy_sup
  change (P * f) *ᵥ H⁻¹ *ᵥ cartier_operator_of_perfect_field (b *ᵥ v) = P *ᵥ H⁻¹ *ᵥ cartier_operator_of_perfect_field (b *ᵥ v) at h₂
  change H⁻¹ *ᵥ _ = H⁻¹ *ᵥ P *ᵥ cartier_operator_of_perfect_field (b *ᵥ v)
  rw [mulVec_mulVec, mulVec_mulVec, commute_of_mem_adjoin c' ad_commutes_with_local_operators, commute_of_mem_adjoin c' (mul_mem com_124 ad_commutes_with_local_operators), ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← h₁, ← h₂,
    mulVec_mulVec _ c, ← mul_assoc, commute_of_mem_adjoin (commute_of_mem_adjoin rfl com_124).symm ad_commutes_with_local_operators, mul_assoc, ← e, ← mul_assoc, ← commute_of_mem_adjoin (cf.mul_right valuation_family_of_filtered).symm ad_commutes_with_local_operators,
    mul_assoc, ← mulVec_mulVec, h₁, mulVec_mulVec _ _ P, commute_of_mem_adjoin (cf.mul_right valuation_family_of_filtered).symm ad_commutes_with_local_operators, ← lifted_matrix_mul_vec]
  simp only [mulVec_mulVec, mul_assoc, mul_eq_one_comm.1 i, mul_one]; rfl

theorem minimal_polynomial_of_modularity (pos : signed_level_modular_matrix_condition) : polynomial_minpoly_condition := fun D₀ m₀ ρ₀ h_loc_16503 a₀ z₀ y₀ t₀ e₀ d => by
  obtain ⟨p, mp, p0, pp, η, eta_pos, hη⟩ := exists_valuation_adapted_coordinates d
  refine ⟨η, eta_pos, fun D ι X t m ρ ψ a z e q eval_eq_zero_of_aeval_eq_zero_of_indep ex r ⟨κ, transcendence_basis_specialization_step, _⟩ B T α l e' x hα ⟨_, _, h, mul_height_le_exp_of_log_height, norm_lt_one_of_trace_bounds⟩ => ?_⟩
  have q₀ := d.pair.1
  have q₁ := r.pair.1
  have k₀ := pos _ _ _ _ _ _ _ _ _ d
  have gc := fun {x y} => paired_structures_commute (κ := κ) (x := x) (y := y) (fun b => (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (a := a₀) b.2 (by
    rintro _ (rfl | ⟨j, rfl⟩); exacts [rfl, (q₀.lie j j).2.2])).symm) fun b => (transcendence_basis_specialization_step b).1
  have on : ∀ x, Commute (bifiltration_and_deriv_compatibility_of_over a₀) x → ∃ y, (x, y) ∈ GradedFractionGenerators κ := fun x c => by
    obtain ⟨w, u, rfl⟩ := Algebra.adjoin_le (S := (GradedFractionGenerators κ).map (AlgHom.fst ℝ _ _)) (by
      rintro _ ⟨b, u, rfl⟩; exact ⟨_, base_change_mem_invariant_space κ ⟨b, Algebra.subset_adjoin u⟩, rfl⟩) (mem_adjoin_of_commute q₀ k₀ d.congruent_up_to_unit_transfer c.symm)
    exact ⟨_, u⟩
  have option_equiv_left_rename_some : ∀ c ∈ Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a₀}, ∃ c' ∈ Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a}, (c, c') ∈ GradedFractionGenerators κ := fun c u => by
    obtain ⟨Q, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℝ _).le u
    exact ⟨_, Algebra.adjoin_le (Set.singleton_subset_iff.2 (NumberFieldLinearAlgebra.base_change_mem_adjoin ((transcendence_basis_specialization_step ⟨a₀, Algebra.subset_adjoin (.inl rfl)⟩).2.2.2.2.2 rfl).1))
      (Polynomial.aeval_mem_adjoin_singleton ℝ _), aeval_pair_mem_1 (base_change_mem_invariant_space κ ⟨a₀, Algebra.subset_adjoin (.inl rfl)⟩) Q⟩
  have ge : ∀ i, (bifiltration_and_deriv_compatibility_of_over (e₀ i), bifiltration_and_deriv_compatibility_of_over (e i)) ∈ GradedFractionGenerators κ := fun i => by
    obtain ⟨w, u⟩ := on _ (complex_linear_part_basis q₀ i).symm
    obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    obtain ⟨b, v, -⟩ := exists_rational_linear_projection u φ
    have : b.1 = e₀ i := v.trans (Matrix.ext fun j k => LinearMap.congr_fun hφ (e₀ i j k))
    exact this ▸ (transcendence_basis_specialization_step b).2.2.2.1 i this ▸ base_change_mem_invariant_space κ b
  have h_mem_1257 : ∀ u, (optional_sum_weight ρ₀ u, optional_sum_weight ρ (exists_positive_trace_ratio ι *ᵥ u)) ∈ GradedFractionGenerators κ := fun u => by
    rw [show optional_sum_weight ρ (exists_positive_trace_ratio ι *ᵥ u) = _ from NumberFieldLinearAlgebra.eval_mul_vec_eq_sum_columns ρ (exists_positive_trace_ratio ι) u, optional_sum_weight, prod_mk_sum]
    exact sum_mem fun j _ => (GradedFractionGenerators κ).smul_mem (x := (_, _)) (by
      have := base_change_mem_invariant_space κ ⟨ρ₀ j, Algebra.subset_adjoin (.inr ⟨j, rfl⟩)⟩
      rwa [(transcendence_basis_specialization_step _).2.2.1 j rfl, extend_sum_smul] at this) _
  obtain ⟨p', h_loc_17328, gp⟩ := option_equiv_left_rename_some p mp
  have h_loc_7498 : p' * p' = p' := sub_eq_zero.1 (eq_zero_of_vertical_mem (by simpa only [Prod.mk_mul_mk, Prod.mk_sub_mk, pp, sub_self] using sub_mem (mul_mem gp gp) gp))
  obtain ⟨ε, Y, pm, measure_normalization_constant, hY, P0⟩ : ∃ ε Y, lie_coordinate_transform D ε ∧ Y ∈ Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a} ∧ (∀ u, optional_sum_weight ρ (ε *ᵥ u) = Y * optional_sum_weight ρ u) ∧ p' * Y ≠ 0 := by
    obtain ⟨n, ε, pm, s1, -⟩ := exists_hypersurface_presentation D
    obtain ⟨-, -, -, ht⟩ := NumberFieldLinearAlgebra.hat (R := ℝ) q₁
    choose Y measure_normalization_constant hY using fun j => ht (ε j) (E.ArithmeticCoordinates_2.chain_matrix_conditions_iff_descends.2 fun x => ((pm j).1 x).symm)
    by_contra! z
    obtain ⟨B, hB⟩ := NumberFieldLinearAlgebra.exists_bounded_integral_polynomial q₁ r.pair.2.2 r.congruent_up_to_unit_transfer r.cut.1.1
    obtain rfl : p' = 0 := NumberFieldLinearAlgebra.polynomial_estimate_of_height_data hB fun u => by
      rw [← one_mulVec u, ← s1, sum_mulVec, map_sum, Finset.mul_sum, zero_mul]
      exact Finset.sum_eq_zero fun j _ => by rw [hY j u, ← mul_assoc, z _ _ (pm j) (NumberFieldLinearAlgebra.mem_adjoin_of_mem_adjoin_square (measure_normalization_constant j)) (hY j), zero_mul]
    refine p0 (dependent_pair_germ_bound fun φ => by_contra fun n => ?_)
    obtain ⟨b, u, v⟩ := exists_rational_linear_projection gp φ
    refine r.pair.2.1 ?_
    obtain ⟨b', i⟩ := (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft ℚ b)).1 (fun _ _ h => Subtype.ext
      ((u ▸ exists_bounded_conjugate_fields q₀.cm.2.2.2.1 (NumberFieldLinearAlgebra.map_mem_adjoin_of_mem_base_change φ mp) n).mul_left_cancel (congrArg Subtype.val h))) 1
    rw [← one_mul a, ← map_one κ, ← i, LinearMap.mulLeft_apply, map_mul, v, Matrix.map_zero _ φ.map_zero, zero_mul, zero_mul]
  obtain ⟨s, S⟩ := exists_etale_factorization_1 eval_eq_zero_of_aeval_eq_zero_of_indep pm
  have ad_commutes_with_local_operators := mul_mem h_loc_17328 measure_normalization_constant
  let 𝓡 := ConvexEquivariantParametrization κ (p' * Y) fun w u => (commute_of_mem_adjoin (gc u).2.symm ad_commutes_with_local_operators).symm
  have le : ∀ {w}, w ∈ GradedFractionGenerators κ → w ∈ 𝓡 := fun u => ⟨_, u, rfl⟩
  have r1 : (p, 1) ∈ 𝓡 := ⟨p', gp, by rw [mul_one, mul_assoc, ← commute_of_mem_adjoin (commute_of_mem_adjoin rfl h_loc_17328).symm measure_normalization_constant, ← mul_assoc, h_loc_7498]⟩
  have r2 : ∀ x, (optional_sum_weight ρ₀ (s *ᵥ x), optional_sum_weight ρ x) ∈ 𝓡 := fun x => ⟨_, h_mem_1257 _, by
    rw [mul_assoc, mul_assoc, ← hY, ← hY, mulVec_mulVec, mulVec_mulVec, S.zero_free_polydisc_iff_ring_bifiltration]⟩
  have all := algebraic_independent_of_adjoin_eq_top (D := D) (P := fun g => ∃ g₀ ∈ BoundedCentralizerWitness D₀, ∃ A₀ A, Lift ρ₀ h_loc_16503 a₀ g₀ A₀ ∧ Lift ρ ψ a g A ∧ s * g = g₀ * s ∧
      g₀ * (1 - s * (ε * exists_positive_trace_ratio ι)) = 1 - s * (ε * exists_positive_trace_ratio ι) ∧ (A₀, A) ∈ 𝓡 ∧ (A₀⁻¹, A⁻¹) ∈ 𝓡)
    ⟨1, one_mem_bounded_centralizer, 1, 1, lift_one_1, lift_one_1, by simp, one_mul _, one_mem _, by rw [inv_one, inv_one]; exact one_mem _⟩
    fun g x ⟨g₀, m₀, A₀, A, u₀, u, a1, a2, a3, le_one_sub_inv_mul⟩ => ⟨_, bounded_centralizer_mul_mem (exp_ad_mem_centralizer _) m₀, _, _, lift_mul_1 (lift_exp_ad q₀ (s *ᵥ x)) u₀, lift_mul_1 (lift_exp_ad q₁ x) u,
      mul_mem (exp_pair_mem_1 (S := exists_ring_maps_with_nilpotent_images s) (intertwine_ad_mul_vec pm S x)) (show (g₀, g) ∈ exists_ring_maps_with_nilpotent_images s from a1), by
      have := exp_pair_mem_1 (S := exists_ring_maps_with_nilpotent_images (1 - s * (ε * exists_positive_trace_ratio ι))) (x := ad D₀.L ℝ (s *ᵥ x)) (y := 0) (show _ = _ by rw [mul_zero, mul_sub, adjoint_intertwining_1 S, mul_one, sub_self])
      rw [mul_assoc, a2, ← show _ = exp _ * _ from this, exp_zero, mul_one], mul_mem (exp_pair_mem_1 (r2 x)) a3, by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.exp_neg, ← Matrix.exp_neg]; exact mul_mem le_one_sub_inv_mul (exp_pair_mem_1 (neg_mem (r2 x)))⟩
  obtain ⟨H, uH⟩ := valuation_growth_sequence_bound q₁ h mul_height_le_exp_of_log_height
  have scaled_observable_preserves_invariant_tensors := fun i => bounded_centralizer_mul_mem (bounded_centralizer_inv mul_height_le_exp_of_log_height) (hα i).1.2.1
  choose g₀ m₀ A₀ A u₀ u a1 a2 a3 le_one_sub_inv_mul using fun i => all _ (scaled_observable_preserves_invariant_tensors i)
  have rk := hη g₀ A₀ fun i => ⟨m₀ i, u₀ i, fun v => by
    have ce : ∀ {D : IsHypersurfacePresentation} {ω} {t : transform_compatible D.n ℚ}, ind_102 D ω → (∀ ω ∈ matrix_sequence_congruence D, ω * t = t * ω) → bifiltration_and_deriv_compatibility_of_over t * ω = ω * bifiltration_and_deriv_compatibility_of_over t := fun c k =>
      (Submodule.span_le (p := (Subalgebra.centralizer ℝ {bifiltration_and_deriv_compatibility_of_over _}).toSubmodule)).2 (by
        rintro _ ⟨ω, u, rfl⟩ _ rfl; exact Commute.map (k ω u).symm rational_matrix_to_real_1) (mem_span_of_matrix_system c) _ rfl
    rw [hypersurface_bound_of_jacobian S.zero_free_polydisc_iff_ring_bifiltration S.matrix_transform_bound_mono_1 (ce pm.1 (ex i).2) (by
      rw [← Matrix.mul_assoc, ce pm.1 (ex i).2, Matrix.mul_assoc, Matrix.mul_assoc]
      exact congrArg (HMul.hMul ε) ((matrix_transform_mul_1 (t i) ι).symm.trans ((congrArg exists_positive_trace_ratio (ex i).1).trans (matrix_transform_mul_1 ι _)))) (ce S.pm.1 (q₀.inv i).2.2.1) (a1 i) (a2 i)
      (exists_column_submatrix_factorization (scaled_observable_preserves_invariant_tensors i)).1 (exists_column_submatrix_factorization (m₀ i)).2]
    refine specialization_of_eventually_local pm S d.cut.exists_limit_polynomial_system.2.2.2 r.cut.2.1 eta_pos.le (fun v => ?_) v
    rw [← quadratic_pairing_invariant mul_height_le_exp_of_log_height, mulVec_mulVec, mul_sub, mul_assoc h⁻¹, ← show bifiltration_and_deriv_compatibility_of_over (l i) * bifiltration_and_deriv_compatibility_of_over (α i) = bifiltration_and_deriv_compatibility_of_over (α i) * bifiltration_and_deriv_compatibility_of_over (t i) from
      (map_mul rational_matrix_to_real_1 _ _).symm.trans ((congrArg rational_matrix_to_real_1 (hα i).2.1).trans (map_mul rational_matrix_to_real_1 _ _)), Matrix.mul_inv_rev,
      nonsing_inv_nonsing_inv _ (finite_family_of_mem_centralizer mul_height_le_exp_of_log_height).1.1]
    simpa only [← mul_assoc, (exists_column_submatrix_factorization mul_height_le_exp_of_log_height).1, one_mul, mul_assoc _ (bifiltration_and_deriv_compatibility_of_over (α i)), (exists_column_submatrix_factorization (hα i).1.2.1).1, mul_one] using norm_lt_one_of_trace_bounds i v⟩
  clear hη norm_lt_one_of_trace_bounds all ex eval_eq_zero_of_aeval_eq_zero_of_indep transcendence_basis_specialization_step
  have block_matrix_complexity_bound := fun i => (((show Commute _ _ from (u₀ i).2.1).mul_left (complex_linear_part_basis q₀ i)).mul_left (exists_analytic_local_left_inverse q₀ (m₀ i) (u₀ i)).2.1).symm
  have coordinate_matrix_linear_map_2 := fun i => mul_mem (mul_mem (a3 i) (le (ge i))) (le_one_sub_inv_mul i)
  have scaled_pairing_coeff_square_bound : ∀ i, A i * bifiltration_and_deriv_compatibility_of_over (e i) * (A i)⁻¹ * H⁻¹ = H⁻¹ * bifiltration_and_deriv_compatibility_of_over (e' i) := fun i => by
    obtain ⟨C, theta_coefficient_1, c⟩ := (hα i).2.2
    have v := lift_mul_1 (exists_analytic_local_left_inverse q₁ (scaled_observable_preserves_invariant_tensors i) (u i)) (lift_mul_1 (exists_analytic_local_left_inverse q₁ mul_height_le_exp_of_log_height uH) theta_coefficient_1)
    rw [(exists_column_submatrix_factorization (scaled_observable_preserves_invariant_tensors i)).2] at v
    have := commute_of_mem_adjoin (complex_linear_part_basis q₁ i) (mem_adjoin_of_commutes r.congruent_up_to_unit_transfer v.2.1 fun x => by rw [v.2.2, one_mulVec])
    refine (IsUnit.of_mul_eq_one _ (lift_inverse q₁ theta_coefficient_1).2.1).mul_right_cancel ?_
    simp only [mul_assoc] at this ⊢
    rw [this, c, ← mul_assoc, (lift_inverse q₁ (u i)).2.1, one_mul]
  obtain ⟨y₁, y₂, f, c₁, c₂, c₃, e₁, k⟩ := exists_commuting_bezout_relation (Q := bifiltration_and_deriv_compatibility_of_over h_loc_16503 * coordinate_exponent_2 ρ₀ z₀ y₀) (a := bifiltration_and_deriv_compatibility_of_over a₀) k₀ (by
      rw [← mul_assoc, transpose_mul_eq_neg_mul q₀, neg_mul, mul_assoc, (commute_coordinate_exponent q₀ (.refl _) (commute_of_representation q₀ y₀).symm).eq, mul_assoc])
    ((exists_bounded_conjugate_fields q₀.cm.2.2.2.1 (Algebra.self_mem_adjoin_singleton _ _) d.pair.2).map rational_matrix_to_real_1) (block_matrix_complexity_bound 1) ((block_matrix_complexity_bound 0).mul_right (commute_of_mem_adjoin rfl mp)) (by
      rw [mul_assoc, ← mul_assoc p, ← commute_of_mem_adjoin (block_matrix_complexity_bound 0).symm mp, mul_assoc _ p, pp, ← mul_assoc, conjugate_idempotent q₀ (u₀ 0)]) rk
  obtain ⟨w₁, g₁⟩ := on _ c₁
  obtain ⟨w₂, g₂⟩ := on _ c₂
  obtain ⟨f', g₃⟩ := on _ c₃
  have e₂ := selector_eq_iff_eventually_eq (y' := 1) (e₁ ▸ add_mem (add_mem (mul_mem (le g₁) (coordinate_matrix_linear_map_2 1)) (mul_mem (le g₂) (sub_mem (one_mem _) (mul_mem (coordinate_matrix_linear_map_2 0) r1)))) (le g₃) :
    (1, w₁ * (A 1 * bifiltration_and_deriv_compatibility_of_over (e 1) * (A 1)⁻¹) + w₂ * (1 - A 0 * bifiltration_and_deriv_compatibility_of_over (e 0) * (A 0)⁻¹ * 1) + f') ∈ 𝓡) (one_mem 𝓡)
  have h_loc_12339 := lift_inverse q₁ uH
  clear coordinate_matrix_linear_map_2 block_matrix_complexity_bound rk a1 a2 a3 le_one_sub_inv_mul u₀ m₀ ge h_mem_1257 hα on S pos d k₀ e₁ g₁ g₂ c₁ c₂ c₃ hY r1 gp pm scaled_observable_preserves_invariant_tensors
  rw [rank_eq_rank_mul_add_kernel_finrank (e' 1) (e' 0)]
  refine Nat.add_le_add_left (exists_intermediate_field_with_indep_generators r ad_commutes_with_local_operators P0 (gc g₃).2 uH.2.1 h_loc_12339.1 (fun b valuation_det_le_of_span => ?_) fun v mv => ?_) _
  · let 𝓜 : Submonoid (transform_compatible m ℝ) := ⟨⟨{b | ∃ c ∈ Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a}, ∃ x y, (x, y) ∈ 𝓡 ∧ Commute y (bifiltration_and_deriv_compatibility_of_over a) ∧ b = c * y},
      fun ⟨c, u, x, y, v, w, e⟩ ⟨c', u', x', y', v', w', e'⟩ => ⟨_, mul_mem u u', _, _, mul_mem v v', w.mul_left w', by
        rw [e, e', mul_assoc, ← mul_assoc y, commute_of_mem_adjoin w u', mul_assoc, mul_assoc]; rfl⟩⟩, 1, one_mem _, 1, 1, one_mem _, .one_left _, (one_mul 1).symm⟩
    have : b ∈ (Algebra.adjoin ℝ _).toSubmodule := mem_adjoin_of_commute q₁ r.pair.2.2 r.congruent_up_to_unit_transfer valuation_det_le_of_span.symm
    rw [Algebra.adjoin_eq_span] at this
    refine (Submodule.span_le (p := ((Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a}).toSubmodule.map (LinearMap.mulLeft ℝ (p' * Y) ∘ₗ LinearMap.mulRight ℝ f')).comap
      (LinearMap.mulLeft ℝ (p' * Y) ∘ₗ LinearMap.mulRight ℝ f' ∘ₗ LinearMap.mulLeft ℝ f'))).2 (fun b u => ?_) this |>.imp fun _ h => ⟨h.1, h.2.symm⟩
    obtain ⟨c, com_124, x, y, v, -, rfl⟩ := (Submonoid.closure_le (S := 𝓜)).2 (by
      rintro _ ⟨_, rfl | ⟨j, rfl⟩, rfl⟩
      exacts [⟨_, Algebra.self_mem_adjoin_singleton _ _, 1, 1, one_mem _, .one_left _, (mul_one _).symm⟩,
        ⟨1, one_mem _, _, _, r2 _, commute_of_representation q₁ _, ((one_mul _).trans (weighted_sum_single j)).symm⟩]) u
    obtain ⟨c₀, m₀, e₃⟩ := k x (let ⟨_, w, _⟩ := v; (gc w).1)
    obtain ⟨c', m', w⟩ := option_equiv_left_rename_some c₀ m₀
    have := selector_eq_iff_eventually_eq (y' := c' * f') (e₃ ▸ mul_mem (mul_mem (le g₃) v) (le g₃) : (c₀ * f, f' * y * f') ∈ 𝓡) (mul_mem (le w) (le g₃))
    have coordinate_field_const := commute_of_mem_adjoin (commute_of_mem_adjoin rfl ad_commutes_with_local_operators).symm com_124
    refine ⟨c * c', Subalgebra.mul_mem _ com_124 m', show _ * (c * c' * f') = _ * (f' * (c * y) * f') from ?_⟩
    rw [← mul_assoc f', commute_of_mem_adjoin (gc g₃).2.symm com_124, mul_assoc c, mul_assoc c, mul_assoc c, ← mul_assoc _ c, ← mul_assoc _ c, coordinate_field_const, mul_assoc c,
      mul_assoc c, this]
  obtain ⟨v0, v1⟩ := (mem_fixed_kernel_iff (rational_matrix_to_real_injective ((map_mul rational_matrix_to_real_1 _ _).trans ((IsUnit.of_mul_eq_one _ h_loc_12339.1).mul_left_cancel (by
    rw [← mul_assoc, ← rational_transform_eq, ← scaled_pairing_coeff_square_bound, mul_assoc, ← scaled_pairing_coeff_square_bound, ← mul_assoc, conjugate_idempotent q₁ (u 0)]))))).1 mv
  have ev : ∀ i, (A i * bifiltration_and_deriv_compatibility_of_over (e i) * (A i)⁻¹) *ᵥ H⁻¹ *ᵥ cartier_operator_of_perfect_field v = H⁻¹ *ᵥ cartier_operator_of_perfect_field (e' i *ᵥ v) := fun i => by
    rw [mulVec_mulVec, scaled_pairing_coeff_square_bound, ← mulVec_mulVec, ← lifted_matrix_mul_vec]; rfl
  have := congrArg (· *ᵥ H⁻¹ *ᵥ cartier_operator_of_perfect_field v) e₂
  simp only [mul_one, ← mulVec_mulVec _ (p' * Y), add_mulVec, ← mulVec_mulVec _ w₁, ← mulVec_mulVec _ w₂, sub_mulVec, one_mulVec, ev, v0, v1,
    sub_self, show cartier_operator_of_perfect_field (0 : complex_coordinate_condition m ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero, zero_add] at this
  exact (mulVec_mulVec _ _ f').symm.trans this

end finite_scale_index.is_adjoint_weight_basis.MinimalPolynomial_2
