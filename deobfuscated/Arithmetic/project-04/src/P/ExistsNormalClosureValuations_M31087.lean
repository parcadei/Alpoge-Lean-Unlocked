import P.ScaleDominates_M61470
import P.ExistsNormalClosureValuations_M93820
import P.ScaledMulMemFiltration_M23539

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.IntermediateFieldCoordinates_2.C
open IntermediateField Set Submodule ValuedFieldExtensions_3.DifferentialGeneratingSystem.J UniformBounds_1.ValuationSubfield UniformBounds_1.ValuationSupport_2
open UniformBounds_1 (OrthogonalTripotentDecomposition extension_valuation_condition EtaleSolution DualDerivationBasis Box bounded_span_condition GeometricReductionHypotheses ht exists_residue_specialization prime_dvd_of_deriv_eq_zero_of_residue_eq_zero is_transcendence_basis_tower)
open UniformPoints_1.C (power_span valuation_filtration_piece MultiplicativeBifiltration valuation_scale_dominates coordinate_expansion_condition pull euler_derivation_extension)
open DynamicalSetting_1 (base_field)
theorem exists_normal_closure_valuations (valuation_finiteness_of_ideal_condition : UniformBounds_1.box_specialization_span_condition) (integrality_of_measure_bound : UniformPoints_1.C.intertwining_dedekind_field_condition) (valuation_bound_of_finset_bound : UniformPoints_1.C.local_valuation_representation_spec) (valuation_submodule_of_extension : UniformPoints_1.C.scaled_span_power_containment) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (partial_derivative_relations : UniformBounds_1.siegel_family_number_field_valuation_condition) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) {k K M F σ β κ : Type} [Field k] [CharZero k] [Field K] [Field M] [Field F]
    [Algebra k K] [Algebra K M] [Algebra k M] [IsScalarTower k K M] [Algebra k F] [Algebra F M] [IsScalarTower k F M] [Algebra base_field k] [Algebra base_field F] [IsScalarTower base_field k F]
    [Fintype σ] [DecidableEq σ] [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] {z : σ → K} {D : σ → Derivation k K K} {y : M} {E : Option σ → Derivation k M M} (f : OrthogonalTripotentDecomposition z D)
    (top : adjoin K {y} = ⊤) (even_coordinate_form : OrthogonalTripotentDecomposition (Option.elim · y (algebraMap K M ∘ z)) E) (coordinate_bound_of_growth : extension_valuation_condition base_field k) (ge : GeometricReductionHypotheses k K) {μ : ValuationSubring K → ℕ} (group_action_of_lie_data : coordinate_expansion_condition k μ) {n N : ℕ}
    (uniform_arithmetic_bounds : Box k F (power_span D μ y n : Set M) N) {s : β → F} {v : κ → M} {Isr_100 : κ → Derivation F M M} (residue_approximation_of_discrete_norm : IsTranscendenceBasis base_field s) (subspace_discrepancy : OrthogonalTripotentDecomposition v Isr_100) :
    ∃ (S τ : Type) (_ : Field S) (_ : Fintype τ) (_ : DecidableEq τ) (_ : Algebra M S) (_ : Algebra F S) (_ : Algebra base_field S) (_ : IsScalarTower F M S) (_ : IsScalarTower base_field F S)
      (ξ : τ → S) (Δ : β ⊕ τ ⊕ κ → Derivation base_field S S) (a c : M), OrthogonalTripotentDecomposition (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap M S ∘ v))) Δ ∧ a ≠ 0 ∧ (y ^ 2)⁻¹ * c ≠ 0 ∧
      (∀ O, DualDerivationBasis F O → ∀ m g, EtaleSolution E O m g 1 → EtaleSolution Isr_100 O m (g * c ^ m) 1) ∧ ∀ p (x : Fin p → M), ∃ Ψ : ℕ → ℕ → Submodule F S,
        MultiplicativeBifiltration Δ (algebraMap M S ((y ^ 2)⁻¹ * c)) (algebraMap M S ∘ x) Ψ ∧ bounded_span_condition (Ψ n 0) (algebraMap M S a) ξ N ∧ (∀ w, ∀ g ∈ power_span D μ y w, algebraMap M S g ∈ Ψ w 0) ∧
        (IsEmpty κ → ∀ w, (∀ i, ξ i ∈ Ψ w 0) → Algebra.IsAlgebraic (adjoin k (power_span D μ y w : Set M)) M) ∧
        ∀ w, ∀ q ∈ power_span D μ y w, (∀ i, q * x i ∈ power_span D μ y w) → ∀ w' d g, algebraMap M S g ∈ Ψ w' d → q ^ d * g ∈ span F (power_span D μ y (w' + w * d) : Set M) := by
  obtain ⟨Ω, L, S, τ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, O, φ, t, z', ξ, coordinate_values, j, a, fr, tendsto_padic_of_pow_dvd_sub, hξ, top_fg_of_sup_field_range, tt, exists_local_derivation_coordinates, un, exists_injective_matrix_extension, lo, hc, hs, hx, hj, hF, definable_formula_forall_of_reindex, hV, a0, hγ⟩ :=
    valuation_finiteness_of_ideal_condition k F M coordinate_bound_of_growth even_coordinate_form.fg (exists_iterate_stable_prime_subset f.tb ge top even_coordinate_form.tb) _ N uniform_arithmetic_bounds β κ s v residue_approximation_of_discrete_norm subspace_discrepancy.tb
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k Ω
  obtain ⟨polynomial_integrality_principle, pow_mul_pow_mem, -⟩ := (exists_homogeneous_of_bounded_polynomial base_field L top_fg_of_sup_field_range _ _ exists_local_derivation_coordinates.1).1
  obtain ⟨c, E', c0, g', tr, tg⟩ := scalar_tower_of_partial_relations exists_homogeneous_of_bounded_polynomial partial_derivative_relations even_coordinate_form tendsto_padic_of_pow_dvd_sub subspace_discrepancy fr tt hξ pow_mul_pow_mem
  obtain ⟨K', j', fr', h_arg_12738, hj', top'⟩ := fg_adjoin_and_is_transcendence_basis j f.tb top fr.1 (g'.tb.1.comp some (Option.some_injective σ))
  obtain ⟨D', f', -⟩ := (exists_homogeneous_of_bounded_polynomial Ω K' (fg_top_of_adjoin_range j' f.fg fr'.1) _ _ h_arg_12738).1
  obtain ⟨𝒱, I, polynomial_family_relation_of_det_bound, h_loc_11538, mU⟩ := valuation_bound_of_finset_bound Ω K' L σ _ D' (j y) E' f' top' (by rw [opt j j' hj' y z]; exact g') (pull μ j'.toRingHom)
  have R : ∀ w, power_span D' (pull μ j'.toRingHom) (j y) w = span Ω (j '' power_span D μ y w) := con_100 j hj' (fun m => (integrality_of_measure_bound k Ω K' K j' ge fr' σ z D D' f f').1 μ m group_action_of_lie_data) y
  simp only [R] at mU
  have h_ne_zero_998 : (y ^ 2)⁻¹ * c ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero 2 (even_coordinate_form.tb.1.ne_zero none))) c0
  have hY : ∀ i, ∃ h, φ ⟨Sum.elim ξ (j ∘ v) i, h⟩ = Sum.elim coordinate_values (algebraMap M S ∘ v) i := by
    rintro (i | i)
    exacts [hx i, hj _]
  obtain ⟨fg_top_adjoin_finset, h_arg_12873⟩ := valuation_specialization_of_finite_generation dvd_of_frequently_pow_dvd top_fg_of_sup_field_range exists_local_derivation_coordinates exists_injective_matrix_extension lo hc (s := algebraMap F S ∘ s) hs hY
  obtain ⟨Δ, h_finite_45, -⟩ := (exists_homogeneous_of_bounded_polynomial base_field S fg_top_adjoin_finset _ _ h_arg_12873).1
  refine ⟨S, τ, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, coordinate_values, Δ, a, c, h_finite_45, a0, h_ne_zero_998, tr, fun p x => ?_⟩
  obtain ⟨ε, hε⟩ := exists_reduced_coordinate_family (u := algebraMap Ω L ∘ t) (s := algebraMap F S ∘ s) hs hY
  have gj : ∀ g, (j g, algebraMap M S g) ∈ transfer_invariant_valuation_predicate φ := fun g => projection_mem_transfer.2 (hj g)
  obtain ⟨hΘ, h_loc_22041⟩ : ∃ h, φ ⟨algebraMap Ω L (t none) * ((algebraMap Ω L (t none))⁻¹ * j ((y ^ 2)⁻¹ * c)), h⟩ = algebraMap M S ((y ^ 2)⁻¹ * c) :=
    projection_mem_transfer.1 (by rw [mul_inv_cancel_left₀ un.1]; exact gj _)
  obtain ⟨Ψ, norm_bound_operator_action, hΨ⟩ := valuation_submodule_of_extension L S (Option β ⊕ τ ⊕ κ) (β ⊕ τ ⊕ κ) O φ (Sum.elim (algebraMap Ω L ∘ t) (Sum.elim ξ (j ∘ v))) (Sum.inl none) polynomial_integrality_principle ε _ Δ exists_injective_matrix_extension lo hc pow_mul_pow_mem exists_local_derivation_coordinates un hε h_finite_45 𝒱 I ((algebraMap Ω L (t none))⁻¹ * j ((y ^ 2)⁻¹ * c)) (j y) hΘ F (Fin p)
    (fun i => ⟨j (x i), (hj (x i)).1⟩) (fun U m => ⟨UniformBounds_1.DualDerivationBasis.exists_prime_le_of_derivative_det_not_mem (polynomial_family_relation_of_det_bound U m).1, tg U y _ (tt.1.ne_zero none) (polynomial_family_relation_of_det_bound U m).1 (polynomial_family_relation_of_det_bound U m).2⟩) h_loc_11538 (h_loc_22041.trans_ne ((map_ne_zero _).2 h_ne_zero_998))
    (hF.le.trans (image_mono fun g q U m => by
      obtain ⟨r, q⟩ := q
      rw [← q]
      exact (polynomial_family_relation_of_det_bound U m).1.2 r))
  have ex : (φ ∘ fun i => (⟨j (x i), (hj (x i)).1⟩ : O)) = algebraMap M S ∘ x := funext fun i => (hj (x i)).2
  replace norm_bound_operator_action : MultiplicativeBifiltration Δ (algebraMap M S ((y ^ 2)⁻¹ * c)) (algebraMap M S ∘ x) Ψ := by rw [← ex, ← h_loc_22041]; exact norm_bound_operator_action
  have h_iff_17 : ∀ w d b, b ∈ Ψ w d ↔ ∃ g, ((∀ U ∈ 𝒱, U.valuation g ≤ ht (j ∘ x) U ^ d) ∧ I.valuation g ≤ I.valuation (j y) ^ w * ht (j ∘ x) I ^ d) ∧ (g, b) ∈ transfer_invariant_valuation_predicate φ := fun w d b => by
    rw [← SetLike.mem_coe, hΨ, mem_specialization_iff_exists_transfer]
    rfl
  have m0 : ∀ w b, b ∈ Ψ w 0 ↔ ∃ g ∈ span Ω (j '' power_span D μ y w), (g, b) ∈ transfer_invariant_valuation_predicate φ := fun w b => by
    simp only [h_iff_17, pow_zero, mul_one, mU, ValuationSubring.valuation_le_one_iff]
  refine ⟨Ψ, norm_bound_operator_action, ⟨(map_ne_zero _).2 a0, fun γ l => (m0 _ _).2 (mem_specialization_iff_exists_transfer.1 (hγ γ l))⟩, fun w g m => (m0 _ _).2 ⟨j g, subset_span ⟨g, m, rfl⟩, gj g⟩, fun _ w h => ?_, fun w q bracket_quadratic_form_le definable_formula_exists_arrays w' d g h => ?_⟩
  · choose G m e' using fun i => (m0 _ _).1 (h i)
    refine transcendence_basis_embedding_comparison j _ (is_transcendence_basis_tower tendsto_padic_of_pow_dvd_sub subspace_discrepancy.tb) (up (φ := φ) (E := M) (fun c b h => ?_) e' definable_formula_forall_of_reindex) (fun i => canonical_height_of_finite_fibers (m i)) (by simp)
    obtain ⟨d, rfl⟩ := hF.ge (mem_specialization_iff_exists_transfer.2 ⟨_, ⟨c, rfl⟩, h⟩)
    exact ⟨_, (IsScalarTower.algebraMap_apply F M S d).symm⟩
  · obtain ⟨G, ⟨evr_100, blm_100⟩, e'⟩ := (h_iff_17 _ _ _).1 h
    have p1 := (mU w _).1 (subset_span ⟨q, bracket_quadratic_form_le, rfl⟩)
    have p2 := fun i => (mU w (j q * (j ∘ x) i)).1 (subset_span ⟨_, definable_formula_exists_arrays i, map_mul _ _ _⟩)
    refine bounded_generated_family_transfer definable_formula_forall_of_reindex (hV _ (mem_specialization_iff_exists_transfer.2 ⟨j q ^ d * G, (mU _ _).2 ⟨fun U m => (U.valuation_le_one_iff _).1 ?_, ?_⟩, ?_⟩))
    · exact (scaled_mul_mem_filtration ((U.valuation_le_one_iff _).2 (p1.1 U m)) (fun i => (U.valuation_le_one_iff _).2 ((p2 i).1 U m)) ((evr_100 U m).trans_eq (one_mul _).symm)).trans_eq (by rw [one_pow, one_mul])
    · rw [pow_add, pow_mul]
      exact scaled_mul_mem_filtration p1.2 (fun i => (p2 i).2) blm_100
    · rw [map_mul, ← map_pow]
      exact mul_mem (gj (q ^ d)) e'
theorem valuation_specialization_of_local_global_data (valuation_finiteness_of_ideal_condition : UniformBounds_1.box_specialization_span_condition) (integrality_of_measure_bound : UniformPoints_1.C.intertwining_dedekind_field_condition) (valuation_bound_of_finset_bound : UniformPoints_1.C.local_valuation_representation_spec) (valuation_submodule_of_extension : UniformPoints_1.C.scaled_span_power_containment) (bounded_separating_coordinates : UniformPoints_1.C.intermediate_field_valuation_extension_condition_4) (uniform_points_aux : UniformPoints_1.C.scale_dominance_valuation_extension) (canonical_height_box_estimate : UniformPoints_1.C.residue_specialization_principle) (compact_chart_density_gluing : UniformPoints_1.C.padic_complex_absolute_value_condition) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (partial_derivative_relations : UniformBounds_1.siegel_family_number_field_valuation_condition)
    (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) : UniformPoints_1.C.scaled_span_pow_le_power_span := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E f top even_coordinate_form _ μ l F _ _ _ _ coordinate_bound_of_growth ge _ group_action_of_lie_data lw lam W eventually_zero_of_wronskian_eq_zero uniform_arithmetic_bounds
  classical
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k F
  let _ : Algebra base_field F := ((algebraMap k F).comp (algebraMap base_field k)).toAlgebra
  have : IsScalarTower base_field k F := .of_algebraMap_eq fun _ => rfl
  have arithmetic_parameter_bound_3 : extension_valuation_condition k F := by
    obtain ⟨_, _, _, _, _, _, _, _, T, -⟩ := uniform_arithmetic_bounds
    exact T.fg
  have weighted_polynomial_value := UniformBounds_1.extension_valuation_condition.top F even_coordinate_form.fg
  obtain ⟨β, _, s, residue_approximation_of_discrete_norm⟩ := UniformBounds_1.GeneratedSubfields.exists_finite_transcendence_basis (coordinate_bound_of_growth.trans arithmetic_parameter_bound_3)
  have := Fintype.ofFinite β
  refine ⟨fun exists_injective_matrix_extension => ?_, fun ι κ _ _ b g w m m0 hb hh => ?_⟩
  · let v : Empty → M := Empty.elim
    have : Algebra.IsAlgebraic (Algebra.adjoin F (range v)) M := ⟨fun a => by
      obtain ⟨c, rfl⟩ := exists_injective_matrix_extension a
      exact isAlgebraic_algebraMap (algebraMap F (Algebra.adjoin F (range v)) c)⟩
    obtain ⟨Isr_100, subspace_discrepancy, -⟩ := (exists_homogeneous_of_bounded_polynomial F M weighted_polynomial_value _ _ (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F v (by simp))).1
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, c, h_finite_45, a0, h_ne_zero_998, -, H⟩ := exists_normal_closure_valuations valuation_finiteness_of_ideal_condition integrality_of_measure_bound valuation_bound_of_finset_bound valuation_submodule_of_extension exists_homogeneous_of_bounded_polynomial partial_derivative_relations dvd_of_frequently_pow_dvd f top even_coordinate_form coordinate_bound_of_growth ge group_action_of_lie_data uniform_arithmetic_bounds residue_approximation_of_discrete_norm subspace_discrepancy
    obtain ⟨Ψ, norm_bound_operator_action, symplectic_comparison_of_auxiliary_bounds, -, H, -⟩ := H 0 Fin.elim0
    refine H inferInstance _ fun i => ?_
    obtain ⟨g, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := derivation_tower_empty_tail rfl h_finite_45 exists_injective_matrix_extension h_ne_zero_998 eventually_zero_of_wronskian_eq_zero symplectic_comparison_of_auxiliary_bounds.1 symplectic_comparison_of_auxiliary_bounds.2 i
    exact definable_exists_finite_coefficient_data _ (norm_bound_operator_action.ext _ 1 g W 1 lam (lam * W) 0 bracket_quadratic_form_le eventually_zero_of_wronskian_eq_zero rfl 0 (by simp) (by rwa [mul_comm W lam, mul_zero]) eva_104)
  · obtain ⟨κ', _, v, valuation_bound_weighted_family⟩ := UniformBounds_1.GeneratedSubfields.exists_finite_transcendence_basis weighted_polynomial_value
    have := Fintype.ofFinite κ'
    obtain ⟨Isr_100, subspace_discrepancy, -⟩ := (exists_homogeneous_of_bounded_polynomial F M weighted_polynomial_value _ _ valuation_bound_weighted_family).1
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, c, h_finite_45, a0, h_ne_zero_998, tr, H⟩ := exists_normal_closure_valuations valuation_finiteness_of_ideal_condition integrality_of_measure_bound valuation_bound_of_finset_bound valuation_submodule_of_extension exists_homogeneous_of_bounded_polynomial partial_derivative_relations dvd_of_frequently_pow_dvd f top even_coordinate_form coordinate_bound_of_growth ge group_action_of_lie_data uniform_arithmetic_bounds residue_approximation_of_discrete_norm subspace_discrepancy
    obtain ⟨N, x, h_arg_1313⟩ := canonical_height_box_estimate F M weighted_polynomial_value κ' v Isr_100 subspace_discrepancy ι κ _ b g m (uniform_points_aux F M weighted_polynomial_value κ' v Isr_100 subspace_discrepancy ι κ _ b g m m0 h_ne_zero_998 fun O d j h => ⟨fun π u => by
      rw [mul_pow, ← mul_assoc, mul_right_comm]
      exact tr O d _ _ ((hh O d j h).1 π u), fun q => by
      rw [mul_pow, ← mul_assoc]
      exact tr O d _ _ ((hh O d j h).2 q)⟩)
    obtain ⟨Ψ, norm_bound_operator_action, symplectic_comparison_of_auxiliary_bounds, mem, -, H⟩ := H N x
    obtain ⟨d, hd⟩ := bounded_separating_coordinates F M S β τ κ' s ξ v Isr_100 Δ residue_approximation_of_discrete_norm subspace_discrepancy h_finite_45 N x Ψ ι κ _ a b g m w lam W norm_bound_operator_action h_ne_zero_998 h_arg_1313 (fun i => mem _ _ (hb i)) ⟨symplectic_comparison_of_auxiliary_bounds.1, fun γ h => symplectic_comparison_of_auxiliary_bounds.2 γ fun i => (h i).trans (by omega)⟩
    obtain ⟨v1, J₀, -, v2, -⟩ := compact_chart_density_gluing k K M σ z D y E f top even_coordinate_form μ l group_action_of_lie_data lw
    obtain ⟨w₀, q, q0, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := den (U := power_span D μ y) (subset_span ⟨0, le_rfl, 1, subset_span fun O _ π _ => UniformBounds_1.vanishing_of_opposite_linear_forms.2 (by simp), by simp⟩) (fun c c' => (v1 c c').2) v2 x Finset.univ
    refine ⟨w₀ * d, fun J => ⟨q ^ d * a ^ (m * J), mul_ne_zero (pow_ne_zero _ q0) (pow_ne_zero _ a0), fun u h => ?_⟩⟩
    rw [mul_assoc (q ^ d)]
    exact H w₀ q bracket_quadratic_form_le (fun i => definable_formula_exists_arrays i (Finset.mem_univ i)) _ d _ (hd J u h)
end UniformPoints_1.IntermediateFieldCoordinates_2.C
