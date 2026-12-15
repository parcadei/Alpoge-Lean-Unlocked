import P.ExistsUniversalSupportPolynomial_M76249

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace finite_scale_index.monomial_parameter_count_condition.K
open Matrix Polynomial finite_scale_index.L
open Lie (exists_integral_commutator_expansion ProductFieldAutomorphism)
open NormedSpace (exp)
open Lie Top Top.U
variable {D G H : IsHypersurfacePresentation}

theorem matrix_relation_refl : hypersurface_matrix_compatibility D D 1 := fun x h h' _ c e _ => by
  rw [transform_single_one] at c e
  rw [mul_one, one_mul] at e
  exact ad_injective_1 D.mem e ▸ one_mulVec x ▸ c
theorem matrix_condition_of_range (definable_coordinate_bounds : exists_ad_intertwining_left_inverse) {α β} (r : hypersurface_matrix_compatibility D G α) (l : rectangular_matrix_condition G.L H.L β) (i : Function.Injective β.mulVec)
    (f : CommonFormallyEtaleHypersurfaceChart H (LinearMap.range β.mulVecLin)) : hypersurface_matrix_compatibility D H (β * α) := fun x h h' a c e z => by
  obtain ⟨γ, u, k⟩ := definable_coordinate_bounds G H β l i f
  have l' : rectangular_matrix_condition G.L H.L (intermediate_field_of_polynomial_hypotheses β) := l.derivation_valuation_bound_mono ℂ
  have v : ∀ y, γ *ᵥ intermediate_field_of_polynomial_hypotheses β *ᵥ y = y := fun y => by rw [mulVec_mulVec, u, one_mulVec]
  rw [matrix_lift_mul_2] at a c e z
  rw [← mulVec_mulVec] at a c
  refine r x h (γ *ᵥ h') (complex_blocks_pullback u (l' _).symm a) (v _ ▸ local_matrix_data_mul_vec k c :) ?_ fun b w => ?_
  · simpa only [← Matrix.mul_assoc, k, Matrix.mul_assoc _ γ, u, mul_one, Matrix.one_mul] using congrArg (γ * ·) e
  rw [← v b, exists_integral_commutator_expansion, ← rectangular_matrix_condition.exists_integral_commutator_expansion k, show _ *ᵥ intermediate_field_of_polynomial_hypotheses β *ᵥ b = 0 from z _ (by rw [← Matrix.mul_assoc, ← l', Matrix.mul_assoc, w, Matrix.mul_zero]),
    mulVec_zero]
theorem integral_local_matrix_compatibility {m : ℕ} {F : Fin m → IsHypersurfacePresentation} {ι π} (d : LieDirectSumDecomposition D F ι π) {x y : complex_coordinate_condition D.n ℂ}
    (h : ∀ j, RationalAndLocalMatrixData (exists_integral_commutator_expansion (F j).L ℂ) (intermediate_field_of_polynomial_hypotheses (π j) *ᵥ x) (intermediate_field_of_polynomial_hypotheses (π j) *ᵥ y)) : RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) x y := by
  have o : ∀ i j, j ≠ i → ∀ v, intermediate_field_of_polynomial_hypotheses (π i) *ᵥ intermediate_field_of_polynomial_hypotheses (ι j) *ᵥ v = 0 := fun i j e v => by
    rw [mulVec_mulVec, ← matrix_lift_mul_2, d.mul_vec_eq_zero_iff_of_intertwining i j e, intermediate_field_of_polynomial_hypotheses, Matrix.map_zero _ Rat.cast_zero, zero_mulVec]
  have : ∀ s : Finset (Fin m), RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) x (x + ∑ j ∈ s, intermediate_field_of_polynomial_hypotheses (ι j) *ᵥ intermediate_field_of_polynomial_hypotheses (π j) *ᵥ (y - x)) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using .refl
    | insert i s n k =>
      have S : WeightedIrreducibilityBounds D.L (F i).L (intermediate_field_of_polynomial_hypotheses (ι i)) (intermediate_field_of_polynomial_hypotheses (π i)) := (d.cont_diff_at_smul_fderiv_apply i).derivation_valuation_bound_mono ℂ
      obtain ⟨c, e⟩ : ∃ c, x + ∑ j ∈ s, intermediate_field_of_polynomial_hypotheses (ι j) *ᵥ intermediate_field_of_polynomial_hypotheses (π j) *ᵥ (y - x) = intermediate_field_of_polynomial_hypotheses (ι i) *ᵥ intermediate_field_of_polynomial_hypotheses (π i) *ᵥ x + c := ⟨_, (add_sub_cancel _ _).symm⟩
      have z := congrArg (intermediate_field_of_polynomial_hypotheses (π i) *ᵥ ·) e
      beta_reduce at z
      rw [mulVec_add, mulVec_add, mulVec_sum, Finset.sum_eq_zero fun j a => o i j (ne_of_mem_of_not_mem a n) _,
        mulVec_mulVec _ (intermediate_field_of_polynomial_hypotheses (π i)), S.one, one_mulVec, add_right_inj] at z
      rw [Finset.sum_insert n, add_left_comm, e, ← add_assoc, ← mulVec_add, ← mulVec_add, sub_add_cancel]
      exact (e ▸ k :).trans (rational_local_data_map (intermediate_field_of_polynomial_hypotheses (ι i) *ᵥ · + c) (intermediate_field_of_polynomial_hypotheses (ι i) *ᵥ ·) (fun _ _ => by rw [add_sub_add_right_eq_sub, mulVec_sub])
        (fun a b => by
          rw [exists_integral_commutator_expansion, exists_integral_commutator_expansion, ad_add_3, add_mulVec, mulVec_add, mulVec_add, ad_mul_vec_eq_neg_swap _ c, ad_mul_vec_self_1, S.lie_hom_of_commutator.exists_integral_commutator_expansion]
          simp only [mulVec_mulVec _ (ad D.L ℂ c), S.definable_formula_forall_of_reindex c, ← z, ad_zero_2, Matrix.mul_zero, zero_mulVec, neg_zero, add_zero]) (h i))
  have e : ∑ j, intermediate_field_of_polynomial_hypotheses (ι j) * intermediate_field_of_polynomial_hypotheses (π j) = 1 := by
    simp only [← matrix_lift_mul_2]
    exact (map_sum (Rat.castHom ℂ).mapMatrix _ _).symm.trans ((congrArg intermediate_field_of_polynomial_hypotheses d.sum).trans transform_single_one)
  simpa only [shifted_gaussian_sum_le e, add_sub_cancel] using this .univ

theorem integral_polynomial_of_intermediate_field (ext : exists_full_vector_pair_same_mu) (sp : fib_100.tagged_matrix_inverse_separation_condition) : integral_coefficient_condition_5 := fun hc block_perturbation_estimate exists_integral_matrix_of_real_roots exi_138 up _ definable_coordinate_bounds exists_universal_support_polynomial exists_injective_matrix_extension D inu_100 => by
  obtain ⟨m, F, π, a, b⟩ := Top.U.exists_approx_of_decomposition_invariant hc D
  have not_countable_image_ball : ∀ {G α}, AffineLieMorphism D G α 0 → Function.Injective α.mulVec := fun l => (injective_iff_map_eq_zero (mulVecLin _)).2 fun x e => by
    obtain ⟨⟨U, c, u1, mem_subfield_of_algebraic_sequence⟩, -⟩ := sp D
    exact c.inf_eq_bot.le ⟨(mem_subfield_of_algebraic_sequence _ inu_100.1.1).2.2 _ inu_100 trivial, (u1 x).2 (l.ker x e)⟩
  have one : ∀ j, ∃ G α E, AffineLieMorphism (F j) G α 0 ∧ Function.Injective α.mulVec ∧ Nonempty (FermionicVacuumRelations G E) ∧ Isn_100 G.L ∧ hypersurface_matrix_compatibility (F j) G α := fun j => by
    obtain ⟨J, x, E, r, A, cm, P, y⟩ := block_perturbation_estimate _ _ _ (F j).mem (a j).1
    have x' := connectedComponentIn_subset _ _ x
    have complex_block_matrix : J ≠ 0 := fun z => (a j).2.1 (eq_zero_of_basepoint_zero (D := ⟨_, _, J, x'⟩) hc z
      ((connectedComponentIn_eq x).le (mem_connectedComponentIn (F j).mem)))
    obtain ⟨σ, s⟩ := exists_nonzero_weight_of_nonzero_ideal P x' complex_block_matrix
    by_cases t : Aᵀ = A ∧ 2 ≤ r
    · obtain ⟨n, L, φ, e1, e2, spe_100, Q, f, e⟩ := ext _ _ _ x' _ _ _ P E cm cm le_rfl
      exact ⟨⟨n, L, _, e2⟩, _, E, affine_lie_morphism_of_linear_action hc (rational_matrix_condition_of_tagged_preservation e1) (injective_rat_mul_vec_of_full_rank e1.1) x (graph_coordinates_eq_rational_trace φ ▸ e2) (graph_coordinates_eq_rational_trace φ ▸ mem_connectedComponentIn e2),
        injective_rat_mul_vec_of_full_rank e1.1, ⟨vacuum_relations_of_full (D := ⟨n, L, _, e2⟩) Q cm ⟨f, t.1, t.2, σ, e ▸ s⟩⟩, coordinate_system_nonsingular Q e2, 
        Matrix.mul_one (φ.map (Int.cast : ℤ → ℚ)) ▸ matrix_condition_of_range
          (H := ⟨n, L, _, e2⟩) definable_coordinate_bounds matrix_relation_refl (rational_matrix_condition_of_tagged_preservation e1) (injective_rat_mul_vec_of_full_rank e1.1) ⟨range_mul_vec_is_subalgebra (rational_matrix_condition_of_tagged_preservation e1), spe_100.trans (Submodule.span_mono
            fun _ ⟨ω, v, p, q⟩ => ⟨ω, p, _, ⟨v, rfl⟩, q⟩)⟩⟩
    obtain ⟨G, α, l, i, p, q, k, z⟩ := exists_injective_matrix_extension ⟨_, _, J, x'⟩ E r A P cm complex_block_matrix ((exists_integral_matrix_of_real_roots r A _ P.operator_relations_of_anticommutation.1 (Set.forall_mem_range.2 y)
      ⟨_, ⟨σ, rfl⟩, s⟩).resolve_right fun h => t (h.elim (fun h => (transpose_eq_of_symmetric h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega)
        (·.elim (fun h => (transpose_eq_of_symmetric h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega) fun h =>
          ⟨(transpose_eq_of_symmetric h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩)))
    refine ⟨G, α, E, ⟨l.lie, l.exists_common_valuation_denominator, fun y u => l.mem y ((connectedComponentIn_eq x).le u), fun v e y u => l.ker v e y
      ((connectedComponentIn_eq x).le u)⟩, i, p, q, fun v h h' g c e w => ?_⟩
    have l' : rectangular_matrix_condition (F j).L G.L (intermediate_field_of_polynomial_hypotheses α) := rectangular_matrix_condition.derivation_valuation_bound_mono ℂ l.lie
    obtain ⟨β, u⟩ := uniform_points_of_dehomogenization_2 i
    replace u := (matrix_lift_mul_2 _ _).symm.trans ((congrArg intermediate_field_of_polynomial_hypotheses u).trans transform_single_one)
    obtain rfl := sub_eq_zero.1 (z (h' - intermediate_field_of_polynomial_hypotheses α *ᵥ h) (by rw [ad_sub_1, Matrix.sub_mul, e, l', sub_self]) fun b o => by
      rw [exists_integral_commutator_expansion, ad_sub_1, sub_mulVec, show _ *ᵥ b = 0 from w b o, ad_mul_vec_eq_neg_swap, mulVec_mulVec, o, zero_mulVec, neg_zero, sub_zero])
    exact exists_universal_support_polynomial ⟨_, _, J, x'⟩ E r A P t v h (complex_blocks_pullback u (l' _).symm g) (complex_blocks_pullback u e (exists_equal_ad_square_trace c g).1) fun σ => let ⟨_, d, f⟩ := k σ
      (f v).symm.trans (.trans ⟨mem_of_commutator_relation d (rational_and_local_matrix_data_symm c), mem_of_commutator_relation d c⟩ (f h))
  choose G α E' l i p s r using one
  choose k hk using fun j => up _ _ (p j)
  obtain ⟨G₀, ι, ρ, d⟩ := exists_lie_direct_sum_decomposition G
  obtain ⟨γ, symmetric_shear_conjugation, g⟩ := d.flat_bound_of_surjective_tests (fun j => (a j).2.2.1) b l
  obtain ⟨F₀, ι', ρ', d'⟩ := exists_lie_direct_sum_decomposition F
  obtain ⟨γ', g1, g'⟩ := d'.flat_bound_of_surjective_tests (fun j => (a j).2.2.1) b fun j => affine_lie_morphism_of_linear_action (α := 1) hc (fun x => by simp) (fun _ _ => by simp)
    (mem_connectedComponentIn (F j).mem) (by simpa [trace_ratio_one] using (F j).mem) (by
      rw [trace_ratio_one, one_mulVec]; exact mem_connectedComponentIn (F j).mem)
  simp only [mulVec_zero, Finset.sum_const_zero, Matrix.one_mul] at g g' g1
  choose τ t using fun j => show ∃ τ : Matrix (Fin D.n) (Fin (F j).n) ℚ, π j * τ = 1 from
    let ⟨f, e⟩ := (toLin' (π j)).exists_rightInverse_of_surjective
      (Submodule.eq_top_of_finrank_eq ((a j).2.2.2.trans (Module.finrank_fin_fun ℚ).symm))
    ⟨LinearMap.toMatrix' f, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', e, toLin'_one])⟩
  obtain ⟨β', u', k'⟩ := definable_coordinate_bounds D F₀ γ' g'.lie (not_countable_image_ball g') ⟨range_mul_vec_is_subalgebra g'.lie, fun v _ => shifted_gaussian_sum_le d'.sum v ▸ sum_mem fun j _ =>
    Submodule.subset_span ⟨ι' j * ρ' j, fun z => by rw [Matrix.mul_assoc, (d'.cont_diff_at_smul_fderiv_apply j).proj_comp_smul_add, ← Matrix.mul_assoc, ← (d'.cont_diff_at_smul_fderiv_apply j).definable_formula_forall_of_reindex,
      Matrix.mul_assoc], _, ⟨τ j *ᵥ ρ' j *ᵥ v, rfl⟩, by
        rw [mulVecLin_apply, ← mulVec_mulVec, mulVec_mulVec _ (ρ' j), g1, mulVec_mulVec _ (π j), t, one_mulVec]⟩⟩
  have tendsto_inv_pow_at_top_zero : hypersurface_matrix_compatibility D G₀ γ := fun x h h' q c e z => by
    have v : ∀ y, β' *ᵥ intermediate_field_of_polynomial_hypotheses γ' *ᵥ y = y := fun y => by rw [mulVec_mulVec, u', one_mulVec]
    refine v x ▸ v h ▸ local_matrix_data_mul_vec k' (integral_local_matrix_compatibility d' fun j => ?_)
    have S : WeightedIrreducibilityBounds G₀.L (G j).L (intermediate_field_of_polynomial_hypotheses (ι j)) (intermediate_field_of_polynomial_hypotheses (ρ j)) := (d.cont_diff_at_smul_fderiv_apply j).derivation_valuation_bound_mono ℂ
    have w : intermediate_field_of_polynomial_hypotheses (ρ j) * intermediate_field_of_polynomial_hypotheses γ = intermediate_field_of_polynomial_hypotheses (α j) * intermediate_field_of_polynomial_hypotheses (π j) := by rw [← matrix_lift_mul_2, symmetric_shear_conjugation, matrix_lift_mul_2]
    have w' : intermediate_field_of_polynomial_hypotheses (α j) *ᵥ intermediate_field_of_polynomial_hypotheses (π j) *ᵥ x = intermediate_field_of_polynomial_hypotheses (ρ j) *ᵥ intermediate_field_of_polynomial_hypotheses γ *ᵥ x := by rw [mulVec_mulVec, mulVec_mulVec, w]
    rw [mulVec_mulVec, mulVec_mulVec, ← matrix_lift_mul_2, g1]
    refine r j _ _ (intermediate_field_of_polynomial_hypotheses (ρ j) *ᵥ h') (w' ▸ complex_blocks_pullback S.one (S.definable_formula_forall_of_reindex _) q) (w' ▸ local_matrix_data_mul_vec S.proj_comp_smul_add c) ?_ fun b o => ?_
    · have := congrArg (intermediate_field_of_polynomial_hypotheses (ρ j) * · * intermediate_field_of_polynomial_hypotheses (τ j)) e
      simp only [← Matrix.mul_assoc, S.proj_comp_smul_add h', w] at this
      rwa [Matrix.mul_assoc _ _ (intermediate_field_of_polynomial_hypotheses γ), w, Matrix.mul_assoc (intermediate_field_of_polynomial_hypotheses (α j)), (show rectangular_matrix_condition D.L (F j).L (intermediate_field_of_polynomial_hypotheses (π j)) from rectangular_matrix_condition.derivation_valuation_bound_mono ℂ (a j).2.2.1.1) h,
        Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← matrix_lift_mul_2 (π j), t, transform_single_one, Matrix.mul_one,
        Matrix.mul_one] at this
    rw [← one_mulVec b, ← S.one, ← mulVec_mulVec, exists_integral_commutator_expansion, ← S.proj_comp_smul_add.exists_integral_commutator_expansion, show _ *ᵥ intermediate_field_of_polynomial_hypotheses (ι j) *ᵥ b = 0 from z _ (by
      rw [S.inc, Matrix.mul_assoc, w, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (intermediate_field_of_polynomial_hypotheses (α j)), o]; simp), mulVec_zero]
  classical
  obtain ⟨q, E, r1, r2, cm, sp, e⟩ := exi_138 (Finset.univ.image E') (G₀.n + ∑ j, k j) fun E h => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact (p j).some.cm
  obtain ⟨D', β, x, y, o, w⟩ := exists_alg_hom_of_relations cm (fun j => (d.cont_diff_at_smul_fderiv_apply j).hom (d.frame_residual j)) (fun j x => ⟨_, (d.cont_diff_at_smul_fderiv_apply j).wei_100 x⟩) (fun x h y _ => by
    rw [joint_projections_injective d.sum (x := x) (y := 0) fun j => (h j).trans (mulVec_zero _).symm,
      show cartier_operator_of_perfect_field (0 : complex_coordinate_condition G₀.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]) fun j =>
    have t := e _ (Finset.mem_image_of_mem E' (Finset.mem_univ j))
    hk j E cm t.1 (le_trans (Nat.mul_le_mul_right _ (le_add_left
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))) t.2)
  have c := affine_lie_morphism_comp g x
  rw [mulVec_zero, add_zero] at c
  refine ⟨D', _, _, ⟨c.lie, fun y u => add_zero (exists_positive_trace_ratio (β * γ) *ᵥ y) ▸ c.mem y u⟩, not_countable_image_ball c, ⟨y, E, o, w, q, r1, r2, fun ν n1 power_growth_estimate_of_le_pow f f1 f2 =>
    sp ν n1 power_growth_estimate_of_le_pow f f1 (f2.trans (le_add_right (β.mulVecLin.finrank_range_le.trans_eq (Module.finrank_fin_fun ℚ))))⟩,
    fun v => ⟨_, mulVec_mulVec v β γ⟩, matrix_condition_of_range definable_coordinate_bounds tendsto_inv_pow_at_top_zero x.lie ((injective_iff_map_eq_zero β.mulVecLin).2 fun v (h : β *ᵥ v = 0) =>
      joint_projections_injective d.sum fun j => (eq_zero_of_ad_eq_zero (G j).mem (ext_iff_mulVec.2 fun z => ?_)).trans (mulVec_zero _).symm) y⟩
  have evr_100 : ∀ u z, (β * ι j) *ᵥ ad (G j).L ℚ (ρ j *ᵥ u) *ᵥ z = ad D'.L ℚ (β *ᵥ u) *ᵥ (β * ι j) *ᵥ z := fun u z => by
    rw [mulVec_mulVec, Matrix.mul_assoc, ← (d.cont_diff_at_smul_fderiv_apply j).definable_formula_forall_of_reindex, ← Matrix.mul_assoc, x.lie, Matrix.mul_assoc, mulVec_mulVec]
  rcases (s j).2 (LinearMap.ker (β * ι j).mulVecLin) fun u z h => (((d.cont_diff_at_smul_fderiv_apply j).lie_hom_of_commutator.mul x.lie).exists_integral_commutator_expansion u z).trans (by
    rw [show _ *ᵥ z = 0 from h, mulVec_zero]) with n | n
  · exact (n.le ((evr_100 v z).trans (by rw [h, ad_zero_2, zero_mulVec]))).trans (zero_mulVec z).symm
  refine ((a j).2.1 (IntegralMatrices_2.real_mul_vec_injective_of_full_rank (LinearMap.ker_eq_bot.2 (i j)) ((add_zero _).symm.trans ((eq_zero_of_basepoint_zero hc (eq_zero_of_ad_eq_zero (G j).mem
    (ext_iff_mulVec.2 fun z => (ad_mem_of_mem_derivation_residue (W := ⊥) (fun u _ => ?_) z mem_derivation_residue_set_top).trans (zero_mulVec z).symm))
      ((l j).mem _ (mem_connectedComponentIn (F j).mem))).trans (mulVec_zero _).symm)))).elim
  rw [← d.frame_residual, ← (d.cont_diff_at_smul_fderiv_apply j).wei_100 u, ← lifted_matrix_mul_vec, ← (matrix_condition_base_change_1 (d.cont_diff_at_smul_fderiv_apply j).proj_comp_smul_add).exists_integral_commutator_expansion, x.ker _ ((mulVec_mulVec u β (ι j)).trans (n.ge trivial)) _
    (mem_connectedComponentIn G₀.mem), mulVec_zero]
  exact zero_mem _

end finite_scale_index.monomial_parameter_count_condition.K
