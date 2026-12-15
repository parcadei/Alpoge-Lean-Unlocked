import P.PairedRepresentationBounds_M00384
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.CompatibleRealComplexCoordinates
open Matrix Complex Filter Topology Metric SiegelGeometry.weighted_degree_sequence_condition
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev mul_vec_mem_ideal (j : Bool) : coordinate_linear_map_2 g → coordinate_linear_map_2 (g + g) := Sum.map (exists_map_of_aeval_eq_zero_iff j) (exists_map_of_aeval_eq_zero_iff j)
theorem fin_sum_equiv_initial_term (j : Bool) (a : Fin g) : finSumFinEquiv.symm (exists_map_of_aeval_eq_zero_iff j a) = cond j (.inr a) (.inl a) := Equiv.symm_apply_apply _ _
theorem double_equiv_apply_inclusion (j : Bool) (p : coordinate_linear_map_2 g) : e2 g (mul_vec_mem_ideal j p) = cond j (.inr p) (.inl p) := by
  cases j <;> cases p <;> simp [e2, fin_sum_equiv_initial_term]
theorem initial_term_injective {i j : Bool} {a b : Fin g} : exists_map_of_aeval_eq_zero_iff i a = exists_map_of_aeval_eq_zero_iff j b ↔ i = j ∧ a = b := by
  rw [exists_map_of_aeval_eq_zero_iff, exists_map_of_aeval_eq_zero_iff, Equiv.apply_eq_iff_eq]; cases i <;> cases j <;> simp
theorem exists_block_inclusion (x : coordinate_linear_map_2 (g + g)) : ∃ j p, x = mul_vec_mem_ideal j p := by
  rcases h : e2 g x with p | p
  exacts [⟨false, p, (e2 g).injective (h.trans (double_equiv_apply_inclusion false p).symm)⟩, ⟨true, p, (e2 g).injective (h.trans (double_equiv_apply_inclusion true p).symm)⟩]
section
variable {R : Type} [CommRing R]
theorem combine_period_blocks_single (a : Bool → upper_half_plane_relation g R) (i j : Bool) (p q : coordinate_linear_map_2 g) : combine_period_blocks a (mul_vec_mem_ideal i p) (mul_vec_mem_ideal j q) = if i = j then a j p q else 0 := by
  rw [combine_period_blocks, submatrix_apply, double_equiv_apply_inclusion, double_equiv_apply_inclusion]; cases i <;> cases j <;> simp
theorem matrix_ext_block_entries {A B : upper_half_plane_relation (g + g) R} (h : ∀ i j p q, A (mul_vec_mem_ideal i p) (mul_vec_mem_ideal j q) = B (mul_vec_mem_ideal i p) (mul_vec_mem_ideal j q)) : A = B := by
  ext x y
  obtain ⟨i, p, rfl⟩ := exists_block_inclusion x
  obtain ⟨j, q, rfl⟩ := exists_block_inclusion y
  exact h i j p q
def block_embedding_alg_hom (g : ℕ) (R : Type) [CommRing R] : (Bool → upper_half_plane_relation g R) →ₐ[R] upper_half_plane_relation (g + g) R := .ofLinearMap
  { toFun := combine_period_blocks
    map_add' := fun a b => matrix_ext_block_entries fun i j p q => by simp only [Matrix.add_apply, combine_period_blocks_single]; split_ifs <;> simp
    map_smul' := fun c a => matrix_ext_block_entries fun i j p q => by simp only [Matrix.smul_apply, combine_period_blocks_single]; split_ifs <;> simp }
  (by simp [combine_period_blocks]) fun a b => by simp [combine_period_blocks, fromBlocks_multiply]
theorem transpose_period_blocks (a : Bool → upper_half_plane_relation g R) : (combine_period_blocks a)ᵀ = combine_period_blocks fun j => (a j)ᵀ := by simp [combine_period_blocks, fromBlocks_transpose]
theorem combine_symplectic_forms : combine_period_blocks (fun _ => J (Fin g) R) = J (Fin (g + g)) R := matrix_ext_block_entries fun i j p q => by
  rw [combine_period_blocks_single]; cases p <;> cases q <;> by_cases h : i = j <;> simp [J, Matrix.one_apply, initial_term_injective, h]
theorem exists_quartic_binary_map {R' : Type} [CommRing R'] (f : R → R') (h : f 0 = 0) (a : Bool → upper_half_plane_relation g R) :
    (combine_period_blocks a).map f = combine_period_blocks fun j => (a j).map f := matrix_ext_block_entries fun i j p q => by
  simp only [Matrix.map_apply, combine_period_blocks_single]; split_ifs <;> simp [h]
theorem parameter_pair_mul_iff (a b : Bool → upper_half_plane_relation g R) : combine_period_blocks a * combine_period_blocks b = combine_period_blocks fun j => a j * b j := ((block_embedding_alg_hom g R).map_mul a b).symm
end
def symplectic_block_hom (g : ℕ) : (Bool → GermExpressionBound g) →* GermExpressionBound (g + g) where
  toFun γ := ⟨combine_period_blocks fun j => (γ j).1, SymplecticGroup.mem_iff.2 (by
    rw [← combine_symplectic_forms, transpose_period_blocks, parameter_pair_mul_iff, parameter_pair_mul_iff]; exact congrArg combine_period_blocks (funext fun j => SymplecticGroup.mem_iff.1 (γ j).2))⟩
  map_one' := Subtype.ext (block_embedding_alg_hom g ℤ).map_one
  map_mul' γ δ := Subtype.ext (parameter_pair_mul_iff (fun j => (γ j).1) fun j => (δ j).1).symm

theorem finite_ring_criterion_1 : period_block_hom_condition := fun g => ⟨fun R _ => ⟨block_embedding_alg_hom g R, fun _ => rfl, transpose_period_blocks, combine_symplectic_forms, combine_period_blocks_single⟩, exists_block_inclusion, symplectic_block_hom g, fun _ => rfl⟩

def invariant_form_coordinates_1 (g : ℕ) : invariant_forms_submodule g →ₗ[ℂ] WittCoordinateLift g where
  toFun := sym
  map_add' v w := by ext i j; simp only [sym, of_apply, Matrix.add_apply]; split_ifs <;> rfl
  map_smul' c w := by ext i j; simp only [sym, of_apply, Matrix.smul_apply]; split_ifs <;> rfl
theorem sym_of_symmetric {τ : WittCoordinateLift g} (h : τ.IsSymm) : sym (scalar_tower_polynomial_comparison τ) = τ := by
  ext i j; simp only [sym, of_apply, scalar_tower_polynomial_comparison]; split_ifs; exacts [rfl, h.apply i j]
theorem pos_def_from_blocks_zero_off_diagonal {A B : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef) (hB : B.PosDef) : (fromBlocks A 0 0 B).PosDef := by
  refine .of_dotProduct_mulVec_pos (hA.1.fromBlocks (by simp) hB.1) fun x hx => ?_
  have a := hA.posSemidef.dotProduct_mulVec_nonneg (x ∘ .inl)
  have b := hB.posSemidef.dotProduct_mulVec_nonneg (x ∘ .inr)
  rw [star_trivial, fromBlocks_mulVec, dotProduct_block, zero_mulVec, zero_mulVec, add_zero, zero_add]
  by_cases h : x ∘ .inl = 0
  · exact add_pos_of_nonneg_of_pos a (hB.dotProduct_mulVec_pos fun h' => hx (funext (Sum.rec (congrFun h) (congrFun h'))))
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h) b

theorem analytic_derivative_bound_holds_1 : analytic_differential_principle_of_bounds := by
  intro l1 deriv_eq_sub_base_value tensor_valuation_bound _ g
  have auxiliary_polynomial_substitution_1 := fun {g} v => ((deriv_eq_sub_base_value g).2.1 v).2
  have sd : ∀ v : Bool → invariant_forms_submodule g, sym (pair_invariant_forms v) = _ := fun v => sym_of_symmetric (((auxiliary_polynomial_substitution_1 _).fromBlocks (by simp) (auxiliary_polynomial_substitution_1 _)).submatrix _)
  have hs : ∀ v : Bool → invariant_forms_submodule g, (∀ j, v j ∈ weight_submonoid g) → pair_invariant_forms v ∈ weight_submonoid (g + g) := fun v h => ⟨auxiliary_polynomial_substitution_1 _, by
    have := (pos_def_from_blocks_zero_off_diagonal (h false).2 (h true).2).submatrix finSumFinEquiv.symm.injective
    rw [sd, ← submatrix_map, fromBlocks_map]
    simpa using this⟩
  have differentiable_at_jacobian_det : ∀ v : Bool → invariant_forms_submodule g, (∀ j, v j ∈ weight_submonoid g) → lift_paired_indices (pair_invariant_forms v) = combine_period_blocks fun j => lift_paired_indices (v j) := fun v h => by
    refine ((((l1 _).1 _ (hs v h)).2.2.2.2 _).1 ?_).symm
    have c := fun j => (((l1 _).1 _ (h j)).2.2.2.2 (lift_paired_indices (v j))).2 rfl
    unfold is_compatible_complex_structure_1 at c
    have e : fromRows (sym (pair_invariant_forms v)) (1 : WittCoordinateLift (g + g)) = (fromBlocks (fromRows (sym (v false)) (1 : WittCoordinateLift g)) 0 0
        (fromRows (sym (v true)) (1 : WittCoordinateLift g))).submatrix (e2 g) finSumFinEquiv.symm := by
      ext x y
      obtain ⟨i, p, rfl⟩ := exists_block_inclusion x
      rw [submatrix_apply, double_equiv_apply_inclusion, sd, ← submatrix_one_equiv finSumFinEquiv.symm, ← fromBlocks_one]
      cases i <;> cases p <;> simp only [Sum.map_inl, Sum.map_inr, fromRows_apply_inl, fromRows_apply_inr, submatrix_apply,
        fin_sum_equiv_initial_term] <;> rcases finSumFinEquiv.symm y with _ | _ <;> rfl
    rw [is_compatible_complex_structure_1, e, exists_quartic_binary_map _ ofReal_zero, combine_period_blocks, submatrix_mul_equiv, fromBlocks_multiply, c, c]
    ext x y
    simp only [submatrix_apply, Matrix.smul_apply]
    rcases e2 g x with _ | _ <;> rcases finSumFinEquiv.symm y with _ | _ <;> simp
  refine ⟨fun j => ⟨LinearMap.toContinuousLinearMap
      { toFun := invariant_form_block j
        map_add' := fun v w => congrArg (fun τ : WittCoordinateLift (g + g) => scalar_tower_polynomial_comparison (τ.submatrix (exists_map_of_aeval_eq_zero_iff j) (exists_map_of_aeval_eq_zero_iff j))) ((invariant_form_coordinates_1 _).map_add v w)
        map_smul' := fun v w => congrArg (fun τ : WittCoordinateLift (g + g) => scalar_tower_polynomial_comparison (τ.submatrix (exists_map_of_aeval_eq_zero_iff j) (exists_map_of_aeval_eq_zero_iff j))) ((invariant_form_coordinates_1 _).map_smul v w) },
      fun _ => rfl⟩, ⟨LinearMap.toContinuousLinearMap
      { toFun := pair_invariant_forms
        map_add' := fun v w => funext fun p => ?_
        map_smul' := fun v w => funext fun p => ?_ }, fun _ => rfl⟩, fun j v h => ⟨auxiliary_polynomial_substitution_1 _, ?_⟩,
    fun v => ⟨fun j => ?_, fun h => ⟨hs v h, differentiable_at_jacobian_det v h, fun γ δ e => ?_, fun κ v' h' e j x => ?_⟩⟩⟩
  · have a : ∀ a b : invariant_forms_submodule g, sym (a + b) = sym a + sym b := (invariant_form_coordinates_1 g).map_add
    simp only [pair_invariant_forms, scalar_tower_polynomial_comparison, submatrix_apply, Pi.add_apply, a]
    rcases finSumFinEquiv.symm p.1.1 with _ | _ <;> rcases finSumFinEquiv.symm p.1.2 with _ | _ <;> simp
  · have a : ∀ b : invariant_forms_submodule g, sym (v • b) = v • sym b := (invariant_form_coordinates_1 g).map_smul v
    simp only [pair_invariant_forms, scalar_tower_polynomial_comparison, submatrix_apply, Pi.smul_apply, a]
    rcases finSumFinEquiv.symm p.1.1 with _ | _ <;> rcases finSumFinEquiv.symm p.1.2 with _ | _ <;> simp
  · rw [invariant_form_block, sym_of_symmetric ((auxiliary_polynomial_substitution_1 v).submatrix _)]
    exact h.2.submatrix fun a b e => (initial_term_injective.1 e).2
  · rw [invariant_form_block, sd, ← ((deriv_eq_sub_base_value g).2.1 (v j)).1]
    congr 1; ext a b; cases j <;> simp [fin_sum_equiv_initial_term]
  · obtain rfl : γ = symplectic_block_hom g δ := Subtype.ext e
    have a := fun j => ((deriv_eq_sub_base_value g).2.2.2 (δ j) _ (h j)).2.1
    have s : ∀ δ, integral_matrix_over_ring ℝ (symplectic_block_hom g δ) = combine_period_blocks fun j => integral_matrix_over_ring ℝ (δ j) := fun δ => exists_quartic_binary_map Int.cast Int.cast_zero fun j => (δ j).1
    rw [← ((deriv_eq_sub_base_value _).2.1 (act_on_analytic_coordinates _ _)).1, (l1 _).2.1 ((deriv_eq_sub_base_value _).2.2.2 _ _ (hs v h)).2.1 (hs _ a) ?_, ((deriv_eq_sub_base_value _).2.1 _).1]
    refine (((tensor_valuation_bound _).2.2 _).2 _ (hs v h)).trans (Eq.trans ?_ (differentiable_at_jacobian_det _ a).symm)
    rw [period_relation_action, ← map_inv, s, s, differentiable_at_jacobian_det v h, parameter_pair_mul_iff, parameter_pair_mul_iff]
    exact congrArg combine_period_blocks (funext fun j => (((tensor_valuation_bound _).2.2 _).2 _ (h j)).symm)
  · have q : ∀ v : Bool → invariant_forms_submodule g, (∀ j, v j ∈ weight_submonoid g) → ∀ x y, (Sum.elim x y ∘ e2 g) ⬝ᵥ finite_type_of_open_fiber_point (sym (pair_invariant_forms v)) *ᵥ (Sum.elim x y ∘ e2 g) =
        x ⬝ᵥ finite_type_of_open_fiber_point (sym (v false)) *ᵥ x + y ⬝ᵥ finite_type_of_open_fiber_point (sym (v true)) *ᵥ y := fun v h x y => by
      rw [show finite_type_of_open_fiber_point (sym (pair_invariant_forms v)) = combine_period_blocks fun j => finite_type_of_open_fiber_point (sym (v j)) from (congrArg₂ (fun a b => -(a * b)) combine_symplectic_forms.symm (differentiable_at_jacobian_det v h)).trans
        ((congrArg _ (parameter_pair_mul_iff _ _)).trans (map_neg (block_embedding_alg_hom g ℝ) fun j => J (Fin g) ℝ * lift_paired_indices (v j)).symm), combine_period_blocks, submatrix_mulVec_equiv,
        comp_equiv_dotProduct_comp_equiv]
      simp [Function.comp_assoc, fromBlocks_mulVec]
    cases j
    · simpa [q v h, q v' h'] using e (Sum.elim x 0 ∘ e2 g)
    · simpa [q v h, q v' h'] using e (Sum.elim 0 x ∘ e2 g)

theorem analytic_differential_bound_holds_3 : analytic_differential_bound := by
  intro deriv_eq_sub_base_value _ pulled_back_operator_condition g d e _ _ h S Γ H U
  obtain ⟨evr_100, ⟨ι, hι⟩, -, b⟩ := pulled_back_operator_condition g
  choose π hπ using evr_100
  have inj : Function.Injective (symplectic_block_hom g) := fun γ δ e => funext fun j => Subtype.ext (Matrix.ext fun p q => by
    simpa [symplectic_block_hom, combine_period_blocks_single] using congrArg (fun a : GermExpressionBound (g + g) => a.1 (mul_vec_mem_ideal j p) (mul_vec_mem_ideal j q)) e)
  let E := (Subgroup.pi Set.univ Γ).equivMapOfInjective (symplectic_block_hom g) inj
  have wed_100 : ∀ {p : conjugate_point_condition (g + g) d e} {v : Bool → invariant_forms_submodule g}, (∀ j, (p.1, (v j, p.2.2)) ∈ S j) → ∀ j, v j ∈ weight_submonoid g :=
    fun a j => (H j).2 _ (a j)
  refine ⟨_, fun j => (Pi.evalMonoidHom _ j).comp ((Subgroup.subtype _).comp E.symm.toMonoidHom),
    ⟨(H false).1.ne, fun p ⟨v, a, c⟩ => ⟨((H false).1.mem _ (c false)).1, fun γ _ => ((deriv_eq_sub_base_value _).2.2.2 γ _ (a ▸ ((b v).2 (wed_100 c)).1)).1⟩,
      ?_, fun wei_121 h0 => ?_, fun p ⟨v, a, c⟩ => ?_⟩, fun γ => congrArg (·.1.1) (E.apply_symm_apply γ).symm,
    fun j γ => (E.symm γ).2 j trivial, fun δ a => ⟨E ⟨δ, fun j _ => a j⟩, fun j => congrArg (·.1 j) (E.symm_apply_apply _)⟩⟩
  · rintro _ ⟨δ, a, rfl⟩ p ⟨v, c, c'⟩
    exact ⟨_, (congrArg _ c).trans (((b v).2 (wed_100 c')).2.2.1 _ δ rfl), fun j => (H j).1.der_100 _ (a j trivial) _ (c' j)⟩
  · choose r tendsto_inv_pow_at_top_zero B vector_submodule_of_matrix differential_field_condition_11 block_matrix_data using fun j => (H j).1.loc wei_121 h0
    have matrix_reduction_of_auxiliary_bounds : ∀ j, ∀ σ ∈ B j, ContinuousAt (fun w => (σ w).2) wei_121 := fun j σ a =>
      ((differential_field_condition_11 j σ a).1 wei_121 (mem_ball_self (tendsto_inv_pow_at_top_zero j))).continuousAt.snd
    have block_diagonal_adjoint : ∀ᶠ w in 𝓝 wei_121, ∀ j, w ∈ ball wei_121 (r j) := eventually_all.2 fun j => ball_mem_nhds _ (tendsto_inv_pow_at_top_zero j)
    have fin := Set.Finite.pi' vector_submodule_of_matrix
    have ev : ∀ᶠ w in 𝓝 wei_121, ∀ σ ∈ {σ : Bool → _ | ∀ j, σ j ∈ B j}, ∀ j,
        ((σ j w).2 = (σ false w).2 ↔ (σ j wei_121).2 = (σ false wei_121).2) :=
      (eventually_all_finite fin).2 fun σ a => eventually_all.2 fun j => by
        by_cases c : (σ j wei_121).2 = (σ false wei_121).2
        · obtain ⟨W, tez_100, twm_100⟩ := U (wei_121, (σ false wei_121).2) h0
          filter_upwards [block_diagonal_adjoint, (continuousAt_id.prodMk (matrix_reduction_of_auxiliary_bounds _ _ (a false))).preimage_mem_nhds tez_100,
            (continuousAt_id.prodMk (matrix_reduction_of_auxiliary_bounds _ _ (a j))).preimage_mem_nhds (c ▸ tez_100)] with w x y z
          exact iff_of_true (Prod.ext_iff.1 (twm_100 ⟨z, j, _, (differential_field_condition_11 j _ (a j)).2 w (x j)⟩
            ⟨y, false, _, (differential_field_condition_11 _ _ (a false)).2 w (x false)⟩ rfl)).2 c
        · exact (((matrix_reduction_of_auxiliary_bounds _ _ (a j)).ne_iff_eventually_ne (matrix_reduction_of_auxiliary_bounds _ _ (a false))).1 c).mono fun w x => iff_of_false x c
    obtain ⟨s, s0, hs⟩ := Metric.mem_nhds_iff.1 (block_diagonal_adjoint.and ev)
    refine ⟨s, s0, _, (fin.inter_of_left {σ | ∀ j, (σ j wei_121).2 = (σ false wei_121).2}).image
      fun σ w => (ι fun j => (σ j w).1, (σ false w).2), ?_, fun p ⟨v, a, c⟩ x => ?_⟩
    · rintro _ ⟨σ, ⟨a, c⟩, rfl⟩
      have ana_103 := fun j w x => (differential_field_condition_11 j _ (a j)).1 w ((hs x).1 j)
      refine ⟨fun w x => ((ι.analyticAt _).comp (AnalyticAt.pi fun j => analyticAt_fst.comp (ana_103 j w x))).prod
        (analyticAt_snd.comp (ana_103 false w x)), fun w x => ⟨_, hι _, fun j => ?_⟩⟩
      have := (differential_field_condition_11 j _ (a j)).2 w ((hs x).1 j)
      rwa [← Prod.mk.eta (p := σ j w), ((hs x).2 σ a j).2 (c j)] at this
    · choose δ d1 σ d2 d3 using fun j => block_matrix_data j _ (c j) ((hs x).1 j)
      have u := fun j => congrArg Prod.snd (d3 j)
      refine ⟨symplectic_block_hom g δ, ⟨δ, fun j _ => d1 j, rfl⟩, _, ⟨σ, ⟨d2, fun j => ((hs x).2 σ d2 j).1 ((u j).symm.trans (u false))⟩, rfl⟩,
        Prod.ext (a.trans ?_) (u false)⟩
      refine Eq.trans (congrArg pair_invariant_forms (funext fun j => congrArg Prod.fst (d3 j))) (Eq.trans ?_ (congrArg (act_on_analytic_coordinates _) (hι _).symm))
      exact (((b _).2 fun j => (H j).2 _ ((differential_field_condition_11 j _ (d2 j)).2 _ ((hs x).1 j))).2.2.1 _ δ rfl).symm
  · choose W tez_100 twm_100 using fun j => (H j).1.inj _ (c j)
    have complex_coordinate_components : ∀ {p : conjugate_point_condition (g + g) d e} {v}, p.2.1 = pair_invariant_forms v → ∀ j, π j p.2.1 = v j := fun {p v} a j => by rw [hπ, a, (b v).1]
    refine ⟨{q | ∀ j, (q.1, (π j q.2.1, q.2.2)) ∈ W j}, eventually_all.2 fun j => ContinuousAt.preimage_mem_nhds
      (f := fun q : conjugate_point_condition (g + g) d e => (q.1, (π j q.2.1, q.2.2))) (by fun_prop) (by rw [complex_coordinate_components a]; exact tez_100 j), ?_⟩
    rintro q ⟨⟨x, x1, deformed_anticommutator⟩, cubic_parameter_bound⟩ q' ⟨⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩, h_le_4472⟩ e
    have u := fun j => twm_100 j ⟨deformed_anticommutator j, complex_coordinate_components x1 j ▸ cubic_parameter_bound j⟩ ⟨y2 j, complex_coordinate_components mixed_anticommutator_eq_scaled_delta j ▸ h_le_4472 j⟩ e
    exact Prod.ext e (Prod.ext (x1.trans ((congrArg pair_invariant_forms (funext fun j => congrArg (·.2.1) (u j))).trans mixed_anticommutator_eq_scaled_delta.symm))
      (congrArg (·.2.2) (u false)))

end SiegelGeometry.CompatibleRealComplexCoordinates
