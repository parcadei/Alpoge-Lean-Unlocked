import P.ExistsFieldExtensionOfIntegral_M28045

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.period_block_projection
open SiegelGeometry Matrix MvPolynomial differentiable_function_integral_estimate
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E is_relative_polynomial_zero_locus CommonFormallyEtaleHypersurfaceChart Le con_101 valuation_comparison_of_relations le_expansion exp_bound_mono exp_iterate_add)
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem value_direct_sum_ge_log_card (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (b : ComplexMatrixHypotheses) (bl' : local_basis_condition) (al : polynomial_sum_rank_comparison) {j M M' v D : ℕ} (L : SeparatingLevelCoordinates g M) (L' : SeparatingLevelCoordinates g M')
    (h_le_3440 : ∀ i ≤ j, SeparatingLevelCoordinates (g * i) M') {ι : is_admissible_complex_matrix g r M → is_admissible_complex_matrix g r M'} (hι : ∀ T k, co M T k = co M' T (ι k)) {V : Set (WittCoordinateLift (g + r))}
    {𝔩 : Lie (g + r)} {τ₀} (n : lie_subspace_compatible 𝔩 τ₀) (hV : V ⊆ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀)) (K : Subfield ℂ) [Countable K]
    {y : WittCoordinateLift (g + r) → Fin v → ℂ} {ok : WittCoordinateLift (g + r) → Prop} (prime_measure_cutoff : ∀ φ, matrix_function_bound D φ → (∃ u, φ u ≠ 0) → ∃ W, valuation_tuple_equivalent M W ∧ W ⊆ V ∧
      transfer_definable_iff_from_distinguished_model M W < transfer_definable_iff_from_distinguished_model M V ∧ ∃ (Θ : MvPolynomial (is_admissible_complex_matrix g r M) ℂ) (e : ℕ), Θ.IsHomogeneous e ∧ (∃ T ∈ W, eval (co M T) Θ ≠ 0) ∧
        ∀ T, eval (co M T) Θ ≠ 0 → ok T ∧ φ (y T) ≠ 0) : ∀ m ≤ j, ∀ Φ : (Fin m × Fin v → ℂ) → ℂ, matrix_function_bound D Φ → (∃ u, Φ u ≠ 0) →
      ∃ p : Fin m → WittCoordinateLift (g + r), (∀ i, p i ∈ V ∧ p i ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ ∧ ok (p i)) ∧ Φ (fun x => y (p x.1) x.2) ≠ 0 ∧
        ∑ i, dyadic_quadratic_valuation_bound (𝔩 ⊓ subobject_of_weighted_submodule (p i)) (p i) + m * (mollify_support_and_fderiv M V + 1) ≤ m * dyadic_quadratic_valuation_bound 𝔩 τ₀ + exi_111 K (co M' (block_diagonal_adjoint m p)) := by
  obtain ⟨⟨𝒯, local_congruence_of_intertwining⟩, -⟩ := b.finite_index_condition_24 g r M _ _ L.good
  obtain ⟨⟨h_arg_14064, exists_projective_image_data⟩, -⟩ := b.finite_index_condition_24 g r M' _ _ L'.good
  intro m
  induction m with
  | zero => exact fun _ Φ _ ⟨u, hu⟩ => ⟨Fin.elim0, fun i => i.elim0, (congrArg Φ (funext fun x => x.1.elim0)).trans_ne hu, by simp⟩
  | succ m ih =>
    rintro hm Φ hΦ ⟨u, hu⟩
    obtain ⟨p, p1, p2, projection_eq_of_bracket_eq_zero⟩ := ih (by omega) _ ((matrix_function_bound_slices hΦ).1 _) ⟨_, (congrArg Φ (reassemble_last_row u)).trans_ne hu⟩
    obtain ⟨W, tez_100, twm_100, analytic_tensor_entry, Θ, e, t1, ⟨T, t2, matrix_submodule_bound_combined⟩, integral_base_of_positive_level⟩ := prime_measure_cutoff _ ((matrix_function_bound_slices hΦ).2 _) ⟨_, p2⟩
    obtain ⟨π, hπ⟩ := (bl' g r m M').1
    have ms := (hπ p fun i => (p1 i).2.1.1).1
    have := C.countable_conjugate_fields_1 K (co M' (block_diagonal_adjoint m p))
    have submodule_size_bound := countable_algebraic_closure (K := exists_bounded_conjugate_fields K (co M' (block_diagonal_adjoint m p))) (Set.countable_range fun d => Θ.coeff d)
    obtain ⟨q', bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (G.f.binary_polynomial_1 _ _ _ _ _ local_congruence_of_intertwining).1 W _ tez_100 (Set.countable_coe_iff.1 submodule_size_bound)
    obtain ⟨γ, hγ, q, hq, rfl⟩ := hV (twm_100 bracket_quadratic_form_le)
    have pr := (((b.adm_100 g r M _ _ L.good).mem γ).1 hγ).2 q hq.1
    rw [projective_choice_eq _ pr] at definable_formula_exists_arrays
    have eva_104 := (is_admissible_matrix.subfield_descent.mem_of_closed_of_elimination tez_100.1 hq.1 (is_admissible_matrix.subfield_descent.combine_coordinate_families tez_100.1 bracket_quadratic_form_le) pr).1 bracket_quadratic_form_le
    obtain ⟨def_101, ist_100⟩ := integral_base_of_positive_level q fun z => matrix_submodule_bound_combined ((definable_formula_exists_arrays t2).2 _ ⟨e, Θ, t1, fun d => mem_closure_of_mem_1 ⟨d, rfl⟩, rfl⟩ z)
    obtain ⟨-, g2, lift_compatibility_of_intertwining⟩ := L.gen r (exists_countable_algebraic_closure (exists_bounded_conjugate_fields K (co M' (block_diagonal_adjoint m p))) (Set.range fun d => Θ.coeff d)) inferInstance q hq.1
    have r1 := lift_compatibility_of_intertwining W eva_104 definable_formula_exists_arrays
    have r2 : mollify_support_and_fderiv M W ≤ _ := ((G.f.symplectic_shift _ _ _ (G.f.siegel_finiteness _ _ _ _ _ local_congruence_of_intertwining).1).2.2.2.1 _ _ definable_formula_exists_arrays).trans (g2.le.trans
      ((((k.hRK _ _ _ _ _ (local_congruence_of_intertwining.ne q hq.1) (local_congruence_of_intertwining.ne q hq.1)).2.2.2 _ le_countable_algebraic_closure).1).trans
      (rank_le_of_algebraic_relation k.hRK (exists_projective_image_data.ne q hq.1) (local_congruence_of_intertwining.ne q hq.1) fun c c' => is_algebraic_of_mem_intermediate_field (by rw [hι, hι]; exact map_rat_mem_of_inv_nat_mem _ _ _ _))))
    have add_le_mul_add_div := al.2 _ _ g r M' K (h_le_3440 m (by omega)) L' _ ms q hq.1
    have mul_pow_add_sq_le := slice_intersection_dimension_bound l L n hV hq
    refine ⟨Fin.snoc p q, fun i => ?_, ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact ⟨twm_100 eva_104, hq, def_101⟩
      | cast i => rw [Fin.snoc_castSucc]; exact p1 i
    · rw [← reassemble_last_row fun x => _]
      simpa only [Fin.snoc_last, Fin.snoc_castSucc] using ist_100
    · have : block_diagonal_adjoint (m + 1) (Fin.snoc p q) = polynomial_sum_bound (block_diagonal_adjoint m p) q := by rw [block_diagonal_adjoint, Fin.init_snoc, Fin.snoc_last]
      have polynomial_comparison : exi_111 K (co M' (block_diagonal_adjoint m p)) + exi_111 (exists_bounded_conjugate_fields K (co M' (block_diagonal_adjoint m p))) (co M' q) ≤ exi_111 K (co M' (block_diagonal_adjoint (m + 1) (Fin.snoc p q))) := by
        rw [this]; exact add_le_mul_add_div
      simp only [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc,    Nat.succ_mul]
      omega

end is_admissible_matrix.period_block_projection
