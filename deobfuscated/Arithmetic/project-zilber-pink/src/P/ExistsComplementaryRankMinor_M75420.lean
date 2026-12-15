import P.AevalPderivPolynomialAeval_M69824

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.C.SubringMatrices
open Matrix Finset Filter Topology finite_scale_index finite_scale_index.valuation_matrix_subring finite_scale_index.valuation_matrix_subring.P
open analytic_matrix_data (ScaledLaurentMonomialData)
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses)
open valuation_polynomial_data_1 (Alg_100 CompatibleLevelOperators ProjectiveRealization Is)
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} {μ : HolomorphicCoordinatePair K} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {C : D.LevelIndexedCoordinateFamily} {m : T.PadicComplexRealization} {ψ : T.F →+* μ.M}
  (hm : Is o 1 C 3 m) (transcendence_basis_specialization_step : ValuationPreservingRealization μ o m ψ)
local notation "scaled_different_family" => algebraMap ℂ (HolomorphicCoordinatePair.M μ)
include hm transcendence_basis_specialization_step

theorem exists_invariant_of_bounded_degree (cn : analytic_on_complex_ball.smooth_continuity_condition_2) {u : T.R} (valuation_ideal_data_of_condition : u ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ) {j : ℕ} (du : T.ideal_tuple_condition j u) {U : μ.M} (hu : AffineLieMorphism μ (coordinate_function o u) U) {f : T.F}
    (fx : ∀ g ∈ m.Γ, ∀ π, μ.ring_lift_compatible (o.mat g) π → π (ψ f) = ψ f) (h : U * ψ f ∈ MonomialPhaseOperator μ) :
    ∃ Φ ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ, T.ideal_tuple_condition j Φ ∧ T.φ f * T.ι u = T.ι Φ := by
  obtain ⟨G, hG, length_sq_le⟩ := h
  have exists_valuation_comparison_family : D.OrthogonalTripotentDecomposition 3 (T.k * j) G := ⟨hG, fun γ k y hy => by
    obtain ⟨g, hg⟩ := (o.inj.2 _).2 (admissible_weight.exists_weighted_pullback_2 k)
    have exists_congruent_lift_of_small_coordinates : g ∈ m.Γ := (hm.norm_kronecker_eq_mul g).2 ⟨γ, k, by rw [Matrix.one_mul, Matrix.mul_one]; exact hg⟩
    obtain ⟨π₀, p₀, -⟩ := (prime_field_principle_holds_1 T).2.1 g
    obtain ⟨π, p, -⟩ := transcendence_basis_specialization_step.pull g π₀ p₀
    obtain ⟨J, hj⟩ := AffineLieMorphism.ex μ (analytic_on_complex_ball.P.automorphy_factor_mem cn (intermediate_field_of_polynomial_hypotheses (o.mat g)))
    have pl : ∀ {f a}, AffineLieMorphism μ f a → AffineLieMorphism μ (fun y => f (exists_positive_trace_ratio (o.mat g) *ᵥ y)) (π a) := fun h y hy =>
      have y' := (ordered_iso_of_group_element o g).2.2.2 y hy
      have mm := ((p _).2 y hy).1.2 (h _ y').1
      ⟨mm, (((p _).2 y hy).2 mm).trans (h _ y').2⟩
    have e : π U = U * J ^ (T.k * j) := (pl hu).eq (hu.mul (hj.pow _)) fun y hy =>
      (coordinate_function_transform g du hy).symm.trans (by rw [valuation_ideal_data_of_condition g⁻¹ (inv_mem exists_congruent_lift_of_small_coordinates)])
    have v := (pl length_sq_le y hy).2
    rw [map_mul, e, fx g exists_congruent_lift_of_small_coordinates π p, mul_right_comm, (length_sq_le.mul (hj.pow _) y hy).2] at v
    have a1 : arithmeticAction_1 γ y = exists_positive_trace_ratio (o.mat g) *ᵥ y := by rw [hg]; exact (admissible_weight.matrix_action_eq_arithmetic_action γ y).symm
    have a2 : γ.1.map (Int.cast : ℤ → ℂ) = intermediate_field_of_polynomial_hypotheses (o.mat g) := by rw [hg]; exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
    rw [a1, a2]
    exact v.symm.trans (mul_comm _ _)⟩
  obtain ⟨l, c, g, hg, e⟩ := (o.exists_valuation_comparison_family 3 j G three_pos).1 exists_valuation_comparison_family
  obtain ⟨j', A, B, dA, h_le_1636, q⟩ := (T.mem_range_iff_exists_quotient _).1 ⟨f, rfl⟩
  by_cases constantZero_1 : B = 0
  · exact ⟨0, fun _ _ => map_zero _, ideal_tuple_condition_zero j, by rw [q, constantZero_1, map_zero, div_zero, zero_mul]⟩
  have exi_122 : T.ι B ≠ 0 := (map_ne_zero_iff _ local_inclusion_injective).2 constantZero_1
  have q' : T.φ f * T.ι B = T.ι A := by rw [q]; exact div_mul_cancel₀ _ exi_122
  obtain ⟨A', hA⟩ := AffineLieMorphism.ex μ (coordinate_function_mem_pullback o (j := j') dA)
  obtain ⟨B', hB⟩ := AffineLieMorphism.ex μ (coordinate_function_mem_pullback o (j := j') h_le_1636)
  have fr := exists_valuation_extension_adjoin transcendence_basis_specialization_step (j := j') dA h_le_1636 q' hA hB
  obtain ⟨r, hr⟩ := bounded_generated_family_transfer T.ev T.ind (u * A) (fun i => g i * B) c fun x => by
    have hy := projection_mem_domain_1 o x
    obtain ⟨s, hs⟩ := exists_common_projective_scalar o x
    have v := (length_sq_le.mul hB _ hy).2
    rw [mul_assoc, fr, (hu.exists_leibniz_correction hA _ hy).2, hs (ideal_tuple_condition_mul_4 du (j' := j') dA)] at v
    refine mul_left_cancel₀ (pow_ne_zero (j + j') s.ne_zero) (v.trans ?_)
    show G (o.pr x) * coordinate_function o B (o.pr x) = _
    rw [e _ hy, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← hs (ideal_tuple_condition_mul_4 (hg i).1 (j' := j') h_le_1636), coordinate_function_mul, mul_assoc]
    rfl
  refine ⟨∑ i, r i • g i, fun γ k => ?_, fun s x => ?_, mul_right_cancel₀ exi_122 ?_⟩
  · obtain ⟨β, b, e⟩ := transcendence_basis_specialization_step.norm_kronecker_eq_mul γ k
    simp only [map_sum, map_smul, fun i => (hg i).2 γ β b e]
  · have := fun i => (hg i).1 s x
    simp only at this ⊢
    simp only [map_sum, map_smul, this, mul_sum, mul_smul_comm]
  · rw [mul_right_comm, q', ← map_mul, ← map_mul, mul_comm A, ← hr, sum_mul]
    simp only [smul_mul_assoc]

theorem exists_complementary_rank_minor (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (exists_alg_equiv_of_fixed_values : section_evaluation_eq_scaled_power) {n : ℕ} (a : ConvexCoordinateChart m n) (c : valuation_matrix_subring.WeightedAutomorphyFactor μ n) {x : T.X} (affine_relation_system_and : a.GeneratedFunctionAlgebra x) (hc : ∀ b, ψ (a.t b) = c.t b) :
    ∃ U ∈ MonomialPhaseOperator μ, AffineLieMorphism μ (coordinate_function o (m.z (a.I 0) * m.J a.I)) U ∧ ∀ w b k, w.length ≤ 3 → TupleClosureAxioms (MonomialPhaseOperator μ) U (6 * n + 8) (c.row w b k) := by
  obtain rfl : n = K.N := a.hn.trans (o.can.2.trans (DominatesAckermann.dimension_eq_base_dimension K).symm)
  obtain ⟨t, -, ht⟩ := exists_alg_equiv_of_fixed_values T D o C m hm K a.hn
  choose Z int_109 using fun i : Fin (K.N + 1) => AffineLieMorphism.ex μ (coordinate_function_mem_pullback o (m.map_zeta_ratio_inv_action (a.I (i.cast (congrArg (· + 1) a.hn)))))
  have lift_residue_coordinates_2 := IntegralValuations.P.transpose_mul_symplectic_form (m := m) a.I
  obtain ⟨J, blo_104⟩ := AffineLieMorphism.ex μ (coordinate_function_mem_pullback o lift_residue_coordinates_2)
  have finite_type_countable_fibre_relations : ∀ i, Z i ∈ MonomialPhaseOperator μ := fun i => ⟨_, coordinate_function_mem_pullback o (m.map_zeta_ratio_inv_action _), int_109 i⟩
  have wei_130 : J ∈ MonomialPhaseOperator μ := ⟨_, coordinate_function_mem_pullback o lift_residue_coordinates_2, blo_104⟩
  have e : J = scaled_different_family t * directional_polynomial_function_condition Z ^ T.k := blo_104.eq ((AffineLieMorphism.const t).mul ((AffineLieMorphism.exists_auxiliary_polynomial_degree_bound int_109).pow _)) (ht a.I)
  have z0 : m.z (a.I 0) ≠ 0 := fun z => affine_relation_system_and (by rw [z, zero_mul, map_zero])
  have bounded_complexity_polynomial_locus : ∀ b : Fin K.N, Z b.succ = c.t b * Z 0 := fun b => hc b ▸ (exists_valuation_extension_adjoin transcendence_basis_specialization_step (m.map_zeta_ratio_inv_action (a.I (b.cast a.hn).succ)) (m.map_zeta_ratio_inv_action (a.I 0))
    (by rw [(a.ht b).1, div_mul_cancel₀ _ ((map_ne_zero_iff _ local_inclusion_injective).2 z0)]) (int_109 b.succ) (int_109 0)).symm
  have lattice_span_locus_mono := mul_mem (finite_type_countable_fibre_relations 0) wei_130
  have t1 : ∀ b, TupleClosureAxioms (MonomialPhaseOperator μ) (Z 0 * J) 1 (c.t b) := fun b => by
    rw [TupleClosureAxioms, pow_one, mul_comm, ← mul_assoc, ← bounded_complexity_polynomial_locus]; exact mul_mem (finite_type_countable_fibre_relations _) wei_130
  have t2 := fun x b => (t1 b).aev_100 (μ.ξ x) lattice_span_locus_mono (xi_mem_phase dyadic_quadratic_valuation_bound x)
  have wei_121 := (isUnit_det_of_left_inverse (coordinate_pairing_mul_eq_one c)).ne_zero
  have d1 : TupleClosureAxioms (MonomialPhaseOperator μ) (Z 0 * J) 1 (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det⁻¹ := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero T.kpos.ne'
    have w : directional_polynomial_function_condition Z * (of fun p j => μ.ξ (K.Bᵀ p) (c.t j)).det⁻¹ = Z 0 ^ (K.N + 1) := by
      rw [directional_polynomial_function_condition, differential_matrix_relation (fun p => μ.ξ (K.Bᵀ p)) Z _ bounded_complexity_polynomial_locus, mul_inv_cancel_right₀ wei_121]
    rw [hk, pow_succ] at e
    rw [TupleClosureAxioms, pow_one, e, ← mul_assoc (scaled_different_family t), ← mul_assoc (Z 0), mul_assoc _ (directional_polynomial_function_condition Z), w]
    exact mul_mem (mul_mem (finite_type_countable_fibre_relations 0) (mul_mem (scaled_family_mem t) (pow_mem (differential_polynomial_mem_phase dyadic_quadratic_valuation_bound finite_type_countable_fibre_relations) k))) (pow_mem (finite_type_countable_fibre_relations 0) _)
  have exists_monic_division_degree_bound : ∀ b p, TupleClosureAxioms (MonomialPhaseOperator μ) (Z 0 * J) (1 + K.N * (1 + 1)) (c.δ b (μ.v p)) := fun b p => by
    have := congrFun₂ (inv_eq_left_inv (coordinate_pairing_mul_eq_one c)) b p
    rw [Matrix.inv_def, Ring.inverse_eq_inv'] at this
    exact (this.subst (motive := TupleClosureAxioms (MonomialPhaseOperator μ) (Z 0 * J) (1 + K.N * (1 + 1)))
      (d1.mul (TupleClosureAxioms.exists_spanning_families_of_power_bound lattice_span_locus_mono (A := of fun p j => μ.ξ (K.Bᵀ p) (c.t j)) (fun p j => t2 _ j) b p)) :)
  have signed_coordinate_entry_1 : ∀ (w : List (Fin K.N)) b k, TupleClosureAxioms (MonomialPhaseOperator μ) (Z 0 * J) (2 + w.length * (2 * K.N + 2)) (c.row w b k) := fun w b k => by
    induction w with
    | nil => exact (t2 _ b).mono lattice_span_locus_mono (by simp)
    | cons i w ih =>
      show TupleClosureAxioms _ _ _ (c.δ i (c.row w b k))
      rw [c.sp]
      exact TupleClosureAxioms.pol_100 fun p _ => ((exists_monic_division_degree_bound i p).mul (ih.aev_100 (μ.ξ _) lattice_span_locus_mono (xi_mem_phase dyadic_quadratic_valuation_bound _))).mono lattice_span_locus_mono (by rw [List.length_cons]; ring_nf; omega)
  exact ⟨_, lattice_span_locus_mono, AffineLieMorphism.exists_leibniz_correction (F := m.z (a.I 0)) (int_109 0) blo_104, fun w b k l => (signed_coordinate_entry_1 w b k).mono lattice_span_locus_mono
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ l) 2).trans (by omega))⟩
omit hm transcendence_basis_specialization_step

theorem jacobian_minor_criterion (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (ge : finite_scale_index.valuation_matrix_subring.product_locus_dimension_bound_1) (ta : continuous_analytic_bound_1) (exists_alg_equiv_of_fixed_values : section_evaluation_eq_scaled_power) (coordinate_evaluation_condition : trace_determinant_and_coordinate_identities) (F : ℕ → ℕ) (transfer_invariant_valuation_predicate : GradedFractionGenerators F) : modular_matrix_property_1 F := by
  have adjoint_commutator_estimate : valuative_chart_principle fun {T D} o m R s E₀ _ μ ψ a c => ∃ (S : Subfield μ.M) (U : μ.M) (n : ℕ) (L : Subring T.F) (P : BoundedMatrixComparison L s.N s.m)
      (𝓔 : Matrix (Fin s.N) (Fin D.n) μ.M), U ∈ MonomialPhaseOperator μ ∧ (n * R ≤ F R ∧ n + n ≤ F R) ∧ Real c P (ψ.comp L.subtype) 𝓔 ∧
      (∀ f, ψ.comp L.subtype f ∈ S) ∧ (∀ i j, (𝓔 * (scaled_mul_mem_filtration D.L μ.M)⁻¹ * 𝓔ᵀ) i j ∈ S) ∧ (∀ i j, (scaled_mul_mem_filtration D.L μ.M)⁻¹ i j ∈ MonomialPhaseOperator μ) ∧
      (∀ w b k, w.length ≤ 3 → TupleClosureAxioms (MonomialPhaseOperator μ) U n (c.row w b k)) ∧
      (∀ l (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) ν 𝒬, HomogeneousMonomialCircuit s H ν 𝒬 → ∃ τ, polynomial_matrix_compatibility τ (ψ.comp L.subtype) 𝓔 𝒬 E₀) ∧
      ∀ z ∈ S, ∀ e ≤ F R, TupleClosureAxioms (MonomialPhaseOperator μ) U e z → ∃ f, ψ f = z ∧ LocalAutomorphismCompatibility (F R) m a (fun _ => True) f := by
    intro T D o C m hm R s E₀ K μ ψ a c cont_diff_at_smul_fderiv_apply finite_closure_of_mul_sub_mul transcendence_basis_specialization_step ⟨x, affine_relation_system_and⟩ hc weierstrass_invariants_and_torsion_mem
    obtain ⟨L, ε, h1, -⟩ := (prime_field_principle_holds_1 T).1 m.Γ x
    have hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z := fun f => ⟨fun h => ⟨_, (h1 _ _).2 ⟨h, rfl⟩⟩, fun ⟨_, v⟩ => ((h1 _ _).1 v).fst⟩
    obtain ⟨P, 𝓔, ok, -, re⟩ := ge T D o m K μ ψ _ a c x L transcendence_basis_specialization_step hc weierstrass_invariants_and_torsion_mem affine_relation_system_and hL s E₀ finite_closure_of_mul_sub_mul
    obtain ⟨U, lattice_span_locus_mono, hU, transformed_chart_value⟩ := exists_complementary_rank_minor hm transcendence_basis_specialization_step dyadic_quadratic_valuation_bound exists_alg_equiv_of_fixed_values a c affine_relation_system_and fun b => (hc b).1
    have norm_sq_mul_pow_le_sum_of_squares := exists_uniform_lattice_bound_1 cont_diff_at_smul_fderiv_apply.2.1.1.1 (a.hn.trans_le cont_diff_at_smul_fderiv_apply.2.1.1.2.2.2.1)
    have hφ : ∀ f, ψ.comp L.subtype f ∈ Subfield.closure (Set.range (ψ.comp L.subtype)) := fun f => Subfield.subset_closure ⟨f, rfl⟩
    refine ⟨_, U, _, L, P, 𝓔, lattice_span_locus_mono, ⟨norm_sq_mul_pow_le_sum_of_squares.1.trans (transfer_invariant_valuation_predicate.le R), norm_sq_mul_pow_le_sum_of_squares.2.trans (transfer_invariant_valuation_predicate.le R)⟩, re, hφ, fun i j => ?_, fun i j => ?_, transformed_chart_value,
      fun l H ν 𝒬 sh => ta D s l H ν 𝒬 E₀ sh finite_closure_of_mul_sub_mul T o m K μ ψ a c x L P 𝓔 transcendence_basis_specialization_step weierstrass_invariants_and_torsion_mem affine_relation_system_and hL ok re, fun z hz e le p => ?_⟩
    · rw [← inv_eq_left_inv (coordinate_evaluation_condition D K μ _ c _ L P _ 𝓔 re).1]
      exact inv_mem' _ (fun i j => hφ (P.c i * P.c j).trace) i j
    · obtain ⟨z, hz⟩ := inv_mem' (algebraMap ℂ μ.M).fieldRange (A := scaled_mul_mem_filtration D.L μ.M) (fun i j => intCast_mem _ (D.L.c i * D.L.c j).trace) i j
      rw [← hz]; exact scaled_family_mem z
    obtain ⟨f, rfl⟩ : z ∈ ψ.fieldRange := Subfield.closure_le.2 (by rintro _ ⟨f, rfl⟩; exact ⟨f.1, rfl⟩) hz
    have d := ideal_tuple_condition_mul_4 (IntegralValuations.P.transpose_mul_symplectic_form (m := m) a.I) (m.map_zeta_ratio_inv_action (a.I 0))
    rw [mul_comm (m.J _)] at d
    obtain ⟨Φ, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_invariant_of_bounded_degree hm transcendence_basis_specialization_step cn (u := (m.z (a.I 0) * m.J a.I) ^ e)
      (fun γ k => by rw [map_pow, map_mul, mem_subgroup_space_of_mem_top _ γ k, m.lift_period_matrix _ γ k]) (total_degree_pow_le_of_mul_le d e) (hU.exists_nonzero_theta_product e)
      (fun g k π q => (Subfield.closure_le (t := RingHom.eqLocusField (π : μ.M →+* μ.M) (.id _))).2 (by
        rintro _ ⟨f, rfl⟩
        obtain ⟨_, v⟩ := (hL _).1 f.2
        exact lift_fixes_value transcendence_basis_specialization_step prime_field_principle_holds_1 k q v) hz) p
    exact ⟨f, rfl, e, le, Φ, f1, trivial, f2, by rw [← map_pow]; exact map_ring_bifiltration_exp_mul_exp⟩
  refine ⟨fun T D o C m hm R s E₀ K μ ψ a c cont_diff_at_smul_fderiv_apply finite_closure_of_mul_sub_mul transcendence_basis_specialization_step affine_relation_system_and hc weierstrass_invariants_and_torsion_mem w b w' b' l l' => ?_,
    fun T D o C m hm R s E₀ K μ ψ a c cont_diff_at_smul_fderiv_apply finite_closure_of_mul_sub_mul transcendence_basis_specialization_step affine_relation_system_and hc weierstrass_invariants_and_torsion_mem l H ν 𝒬 sh w b hw Q hQ e => ?_⟩ <;>
  obtain ⟨S, U, n, L, P, 𝓔, lattice_span_locus_mono, norm_sq_mul_pow_le_sum_of_squares, re, hφ, hG, hκ, transformed_chart_value, hτ, fin⟩ := adjoint_commutator_estimate T D o C m hm R s E₀ K μ ψ a c cont_diff_at_smul_fderiv_apply finite_closure_of_mul_sub_mul transcendence_basis_specialization_step affine_relation_system_and hc weierstrass_invariants_and_torsion_mem
  · refine fin _ ?_ _ norm_sq_mul_pow_le_sum_of_squares.2 (TupleClosureAxioms.gram_form_eq_quadratic_of_sum (fun k => transformed_chart_value w b k l) hκ fun k => transformed_chart_value w' b' k l')
    have := (TupleClosureAxioms.gram_form_eq_quadratic_of_sum (S := S.toSubring) (u := 1) (x := ψ.comp L.subtype ∘ P.exists_glued_residue_data w b) (y := ψ.comp L.subtype ∘ P.exists_glued_residue_data w' b')
      (fun i => .reindex_bounded_family (hφ (P.exists_glued_residue_data w b i))) hG fun i => .reindex_bounded_family (hφ (P.exists_glued_residue_data w' b' i))).differential_elimination_bound
    rwa [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_mulVec _ 𝓔, residue_vector_mul_eq_row re, residue_vector_mul_eq_row re,
      Subfield.mem_toSubring] at this
  obtain ⟨τ, hτ⟩ := hτ l H ν 𝒬 sh.toHomogeneousMonomialCircuit
  have hR : (of fun i => c.row (w i) (b i)) = (of fun i => ψ.comp L.subtype ∘ P.exists_glued_residue_data (w i) (b i)) * 𝓔 :=
    Matrix.ext fun i => congrFun (residue_vector_mul_eq_row re _ _).symm
  refine (fin _ ?_ _ (by simpa using norm_sq_mul_pow_le_sum_of_squares.1) (TupleClosureAxioms.exists_subst_hom_preserving_constant lattice_span_locus_mono (Int.castRingHom μ.M) (fun z => intCast_mem _ z)
    (TupleClosureAxioms.local_number_field_estimate (B := (of fun i => c.row (w i) (b i))ᵀ) (TupleClosureAxioms.local_number_field_estimate (A := E₀.map (algebraMap ℂ μ.M)) (fun i j => .reindex_bounded_family (scaled_family_mem (E₀ i j))) fun i j => .reindex_bounded_family (hκ i j))
      fun k i => transformed_chart_value (w i) (b i) k ((hw i).trans (by norm_num))) Q (sh.sz.2.2.2.2 Q hQ).1 e)).imp fun _ h => h.symm
  have := (TupleClosureAxioms.exists_subst_hom_preserving_constant (S := S.toSubring) (one_mem _) (ψ.comp L.subtype) hφ (TupleClosureAxioms.local_number_field_estimate (B := (of fun i => ψ.comp L.subtype ∘ P.exists_glued_residue_data (w i) (b i))ᵀ)
    (fun i j => .reindex_bounded_family (hG i j)) fun k i => .reindex_bounded_family (hφ (P.exists_glued_residue_data (w i) (b i) k))) (τ Q) le_rfl e).differential_elimination_bound
  show (exists_subst_hom_preserving_constant _ _ Q).coeff e ∈ S
  rw [Matrix.mul_assoc (E₀.map _), subst_mul_3 (Int.castRingHom μ.M), ← hτ Q hQ, ← subst_mul_3, hR, transpose_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  exact this
end PolynomialMethods.C.SubringMatrices
