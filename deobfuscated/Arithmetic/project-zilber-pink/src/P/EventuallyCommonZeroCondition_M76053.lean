import P.ArithmeticAction_M86749
import P.IsUnitOfMatrixBaseChange_M95031
import P.NonemptyInvariantSetFamily_M91548
import P.LieCompatibleIffLeNormalizer_M76348
import P.LatticeProductComparison_M64255
import P.MapExpSubOfIntertwines_M53171
import P.WeightedMonomialMem_M37336
import P.CanonicalHeightEstimate_M54998
import P.CoefficientNormEstimate_M19542

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.R
open Matrix Module finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.E
variable {D D' D'' : IsHypersurfacePresentation} {U V : RootCorootAxioms D.n} {U' : RootCorootAxioms D'.n} {x y : complex_coordinate_condition D.n ℝ} {y' : complex_coordinate_condition D'.n ℝ} {y'' : complex_coordinate_condition D''.n ℝ} {α : ThetaOrbitSeparation D D'} {β : ThetaOrbitSeparation D' D''}

def frame_kernel_comparison (D D' : IsHypersurfacePresentation) (U : RootCorootAxioms D.n) (α : ThetaOrbitSeparation D D') (y : complex_coordinate_condition D.n ℝ) (y' : complex_coordinate_condition D'.n ℝ) : Prop :=
  y' ∈ D'.X ∧ ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
  ad D'.L ℝ y' *ᵥ cartier_operator_of_perfect_field (α *ᵥ x) = exists_positive_trace_ratio α *ᵥ (ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x)
theorem box_parametrization_map {P : complex_coordinate_condition D'.n ℚ → Prop} (h : ∀ a ∈ U, P (α.mulVecLin a)) : ∀ x ∈ U.map α.mulVecLin, P x := fun _ ⟨a, u, e⟩ => e ▸ h a u
theorem frame_kernel_comparison.mono (h : frame_kernel_comparison D D' U α y y') (l : V ≤ U) : frame_kernel_comparison D D' V α y y' :=
  ⟨h.1, fun a u => ⟨fun b v => (h.2 a (l u)).1 b (l v), (h.2 a (l u)).2⟩⟩
theorem frame_kernel_comparison.logarithmic_size_estimate (h : frame_kernel_comparison D D' U α y y') : ∀ w ∈ derivation_residue_set U, ad D'.L ℝ y' *ᵥ exists_positive_trace_ratio α *ᵥ w = exists_positive_trace_ratio α *ᵥ ad D.L ℝ y *ᵥ w := by
  simp only [mulVec_mulVec]
  exact MatrixNorm_1.mul_vec_eq_on_residue fun a u => by rw [← mulVec_mulVec, ← mulVec_mulVec, lifted_matrix_mul_vec, (h.2 a u).2]
theorem frame_kernel_comparison.comp (h : frame_kernel_comparison D D' U α y y') (h' : frame_kernel_comparison D' D'' U' β y' y'') (l : ∀ a ∈ U, α *ᵥ a ∈ U') : frame_kernel_comparison D D'' U (β * α) y y'' :=
  ⟨h'.1, fun a u => by
    simp only [matrix_transform_mul_1, ← mulVec_mulVec]
    exact ⟨fun b v => by rw [(h.2 a u).1 b v, (h'.2 _ (l a u)).1 _ (l b v)], by rw [(h'.2 _ (l a u)).2, (h.2 a u).2]⟩⟩
theorem frame_kernel_comparison.symm (h : frame_kernel_comparison D D' U α y y') (o : D.lie_subspace_compatible U y) (i : ∀ a ∈ U, α *ᵥ a = 0 → a = 0) :
    ∃ β : ThetaOrbitSeparation D' D, (∀ a ∈ U, β *ᵥ α *ᵥ a = a) ∧ frame_kernel_comparison D' D (U.map α.mulVecLin) β y' y := by
  obtain ⟨f, e⟩ := (α.mulVecLin.comp U.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a u =>
    Subtype.ext (i a a.2 u))
  have k : ∀ a ∈ U, LinearMap.toMatrix' (U.subtype.comp f) *ᵥ α *ᵥ a = a := fun a u =>
    (LinearMap.toMatrix'_mulVec _ _).trans (congrArg Subtype.val (LinearMap.congr_fun e ⟨a, u⟩))
  refine ⟨_, k, o.1, box_parametrization_map fun a u => ⟨box_parametrization_map fun b v => ?_, ?_⟩⟩
  · rw [mulVecLin_apply, mulVecLin_apply, ← (h.2 a u).1 b v, k a u, k b v, k _ (o.2.1 a u b v)]
  · rw [mulVecLin_apply, k a u, (h.2 a u).2, mulVec_mulVec (_ *ᵥ _), MatrixNorm_1.mul_vec_eq_on_residue (B := 1) (fun b v => by
      rw [← mulVec_mulVec, lifted_matrix_mul_vec, lifted_matrix_mul_vec, k b v, one_mulVec]) _ (o.2.2 a u), one_mulVec]
theorem frame_kernel_comparison.eq_zero_of_mem_kernel (h : frame_kernel_comparison D D' U α y y') (t : D.ultrafilter_bounded U y) : D'.ultrafilter_bounded (U.map α.mulVecLin) y' := by
  refine ⟨⟨h.1, box_parametrization_map fun a u => box_parametrization_map fun b v => ⟨_, t.1.2.1 a u b v, (h.2 a u).1 b v⟩,
    box_parametrization_map fun a u => (map_mem_of_generators_mem α).ge ⟨_, t.1.2.2 a u, (h.2 a u).2.symm⟩⟩, fun W s l =>
    Submodule.map_le_iff_le_comap.2 ((t.2 (U ⊓ W.comap α.mulVecLin) (fun a u b v => ⟨t.1.2.1 a u.1 b v.1,
      show α *ᵥ _ ∈ W from (h.2 a u.1).1 b v.1 ▸ s _ u.2 _ v.2⟩) fun w m => derivation_residue_inf.ge ⟨m.1, mem_residue_set_comap.2 (l ⟨(map_mem_of_generators_mem α).ge
        ⟨w, m.1, rfl⟩, -(exists_positive_trace_ratio α *ᵥ ad D.L ℝ y *ᵥ w), ?_⟩)⟩).trans inf_le_right)⟩
  rw [map_neg, mulVecLin_apply, h.logarithmic_size_estimate _ (local_approximation_bound.ad_mul_vec_mem_2 t.1 m.1), ad_sq_eq_neg t.1.1 m.2, mulVec_neg, neg_neg]
theorem frame_comparison_mul_vec (h : D.Hom D' α) (u : y ∈ D.X) : frame_kernel_comparison D D' U α y (exists_positive_trace_ratio α *ᵥ y) :=
  have k : ∀ a b, α *ᵥ ad D.L ℚ a *ᵥ b = ad D'.L ℚ (α *ᵥ a) *ᵥ α *ᵥ b := fun a b => by rw [mulVec_mulVec, h.1, mulVec_mulVec]
  ⟨h.2 y u, fun a _ => ⟨fun b _ => k a b, BoundedMatrixComparison.eq_of_rat_linear_forms fun φ => by rw [linear_map_ad_mul_vec, linear_map_comp_rat_mul_vec, linear_map_comp_rat_mul_vec, linear_map_ad_mul_vec, k]⟩⟩
theorem frame_kernel_comparison_one (u : x ∈ D.analytic_sequence_of_auxiliary_hypotheses (D.exists_common_valuation_denominator U) y) : frame_kernel_comparison D D U 1 y x := ⟨u.1, fun a v => by
  simp only [one_mulVec, trace_ratio_one, implies_true, true_and]
  rw [← sub_eq_zero, ← sub_mulVec, ← ad_sub_1, ad_mul_vec_eq_neg_swap, mem_centralizer_iff_ad_mul_vec_eq_zero.1 u.2 _ (rational_cast_mem_real_span v), neg_zero]⟩
theorem galois_compatibility_of_anticommutation (map_ring_bifiltration_exp_mul_exp : binary_cubic_value_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (m0 : integer_exponent_data) (k : K) (matrix_reduction_of_auxiliary_bounds : differential_continuity_condition_35) (canonical_height_estimate : even_theta_number_field_differential_condition) (pc : joint_weight_filtration) {C : D.LevelIndexedCoordinateFamily} {C' : D'.LevelIndexedCoordinateFamily} {σ u v}
    (r : CanonicalAnticommutationRelations D D' U α y y') (m : C.GaloisLevelCompatibility σ y y u) (m' : C'.GaloisLevelCompatibility σ y' y' v) : root_coroot_transform_condition u v U α α := by
  obtain ⟨E, e, P, h, i, co⟩ := pc D D' C C'
  obtain ⟨G, g⟩ := (canonical_height_estimate D D' E e h).1 U α
  have mp := (i σ _ _ fun N => block_diagonal_adjoint e (u N) (v N)).2 ⟨y, y, u, y', y', v, m, m', rfl, rfl, fun _ _ => conjugate_period_lattice_refl⟩
  have c := descends_to_subfield.prefix_permutation_of_compatibility map_ring_bifiltration_exp_mul_exp count_le_succ_height_mul_pi m0 k matrix_reduction_of_auxiliary_bounds co mp ((((canonical_height_estimate D D' E e h).2.2 U α G g).2.2 y y').2 r)
  rw [prefix_permutation_iff (P.wf _ _ _ _ mp).2.2.2.1, int_102.block_adjoint_base_change] at c
  refine (reduction_intertwines_mul_vec (C.wf _ _ _ _ m).2.2.2.1 (C'.wf _ _ _ _ m').2.2.2.1).2 fun z a => And.right ((int_102.mem_transformed_space_iff g).1 ?_)
  rw [← int_102.block_diagonal_mul_vec_1]
  exact c _ ((int_102.mem_transformed_space_iff g).2 ⟨a, rfl⟩)

variable (D U y) in
def BasePointFreeForms : Prop := ∃ (g : ℕ) (ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] SiegelGeometry.upper_half_plane_relation g ℚ) (τ : SiegelGeometry.WittCoordinateLift g), τ ∈ SiegelGeometry.exi_130 g ∧ Set.InjOn ρ U ∧
  (∀ x ∈ U, SiegelGeometry.PlaceSpecialization (ρ x) ∧ ∀ x' ∈ U, ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ ∃ r : complex_coordinate_condition D.n ℝ →ₗ[ℝ] SiegelGeometry.upper_half_plane_relation g ℝ,
    (∀ x, r (cartier_operator_of_perfect_field x) = SiegelGeometry.toR (ρ x)) ∧ ∀ x ∈ derivation_residue_set U, SiegelGeometry.complex_of_rooted_direction_system τ * r x - r x * SiegelGeometry.complex_of_rooted_direction_system τ = (2 : ℝ) • r (ad D.L ℝ y *ᵥ x)
theorem embedded_point_iff_unique_periodic_preimage : embedded_point_condition D U y ↔ D.ultrafilter_bounded U y ∧ U ≤ D.subobject_of_weighted_submodule y ∧ ∀ V ≤ U, V ≠ ⊥ → D.ultrafilter_bounded V y → ¬ BasePointFreeForms D V y :=
  and_congr_right' (and_congr_right' (forall₃_congr fun _ _ _ => ⟨fun h t ⟨g, ρ, τ, r⟩ => h g ρ τ ⟨t, r⟩,
    fun h g ρ τ r => h r.1 ⟨g, ρ, τ, r.2⟩⟩))
theorem frame_kernel_comparison.base_point_free_of_frame_comparison (h : frame_kernel_comparison D D' U α y y') (i : ∀ a ∈ U, α *ᵥ a = 0 → a = 0) (l : ∀ a ∈ U, α *ᵥ a ∈ U') (s : BasePointFreeForms D' U' y') : BasePointFreeForms D U y := by
  obtain ⟨g, ρ, τ, s1, s2, mul_vec_eq_zero_of_det_ne_zero, r, determinant_product_equations_of_pos, det_102⟩ := s
  exact ⟨g, ρ.comp α.mulVecLin, τ, s1, fun a u b v e => sub_eq_zero.1 (i _ (sub_mem u v) ((mulVec_sub _ _ _).trans
    (sub_eq_zero.2 (s2 (l a u) (l b v) e)))), fun a u => ⟨(mul_vec_eq_zero_of_det_ne_zero _ (l a u)).1, fun b v => (congrArg ρ ((h.2 a u).1 b v)).trans
      ((mul_vec_eq_zero_of_det_ne_zero _ (l a u)).2 _ (l b v))⟩, r.comp (exists_positive_trace_ratio α).mulVecLin, fun a => (congrArg r (lifted_matrix_mul_vec α a)).trans (determinant_product_equations_of_pos _), fun w u =>
        (det_102 _ (mem_residue_set_comap.1 (derivation_residue_set_le_iff.2 l u))).trans (congrArg (fun z => (2 : ℝ) • r z) (h.logarithmic_size_estimate w u))⟩
theorem base_point_free_of_quotient_relation (on : Sym_100.local_automorphism_compatibility_criterion) {g m : ℕ} {J : complex_coordinate_condition D.n ℝ} (c : Sym_100.SeparatingFormFamily D.L J g m) (h : y ∈ prime_quotient_substitution_relations D.L J) : BasePointFreeForms D ⊤ y := by
  obtain ⟨c⟩ := Top.U.nonempty_invariant_set_family SiegelGeometry.coefficient_norm_estimate on c h
  let φ : SiegelGeometry.upper_half_plane_relation g ℚ →+* SiegelGeometry.upper_half_plane_relation g ℝ := (Rat.castHom ℝ).mapMatrix
  refine ⟨g, Fintype.linearCombination ℚ c.ρ, c.τ₀, c.mem, ((injective_iff_map_eq_zero _).2 fun a u =>
    funext (Fintype.linearIndependent_iff.1 c.ind a u)).injOn,
    fun a _ => ⟨?_, fun b _ => ad_sum_eq_commutator _ c.lie a b⟩, Fintype.linearCombination ℝ fun k => φ (c.ρ k), fun a => ?_, fun w _ => ?_⟩
  · simp only [SiegelGeometry.PlaceSpecialization, Fintype.linearCombination_apply, transpose_sum, transpose_smul, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add, c.infinitesimally_symplectic, smul_zero, Finset.sum_const_zero]
  · ext; simp [Fintype.linearCombination_apply, φ, SiegelGeometry.toR, cartier_operator_of_perfect_field, Matrix.sum_apply]
  · have := ad_sum_eq_commutator (L := D.L) (fun k => φ (c.ρ k)) (fun i j => by
      rw [← map_mul, ← map_mul, ← map_sub, c.lie]
      ext; simp [φ, Matrix.sum_apply]) y w
    rw [← (((SiegelGeometry.coefficient_norm_estimate g).1 _ c.mem).2.2.2.2 _).1 c.complex_of_rooted_direction_system, Fintype.linearCombination_apply, Fintype.linearCombination_apply, this,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (Commute.sum_left _ _ _ fun k _ => (Commute.sum_right _ _ _ fun i _ =>
        (Commute.map ((c.exists_common_valuation_denominator k).1 i) φ).smul_right _).smul_left _ : Commute (∑ k, c.t k • (c.z k).map Rat.cast) _).eq,
      add_sub_add_right_eq_sub, smul_sub]
    rfl
theorem frame_kernel_comparison.eventually_common_zero_condition (h : frame_kernel_comparison D D' U α y y') (e : embedded_point_condition D U y) (i : ∀ a ∈ U, α *ᵥ a = 0 → a = 0) (l : U.map α.mulVecLin ≤ D'.subobject_of_weighted_submodule y') :
    embedded_point_condition D' (U.map α.mulVecLin) y' := by
  obtain ⟨β, evr_100, blm_100⟩ := h.symm e.1.1 i
  refine embedded_point_iff_unique_periodic_preimage.2 ⟨h.eq_zero_of_mem_kernel e.1, l, fun V u v t s => ?_⟩
  have k : ∀ w ∈ V, β *ᵥ w ∈ U ∧ α *ᵥ β *ᵥ w = w := fun w m => (u m).elim fun a p => by
    rw [← p.2, mulVecLin_apply, evr_100 a p.1]; exact ⟨p.1, rfl⟩
  have l' : V.map β.mulVecLin ≤ U := Submodule.map_le_iff_le_comap.2 fun w m => (k w m).1
  exact (embedded_point_iff_unique_periodic_preimage.1 e).2.2 _ l' (fun z => v (eq_bot_iff.2 fun w m => (k w m).2.symm.trans ((congrArg _ (z.le ⟨w, m, rfl⟩)).trans
    (mulVec_zero _)))) ((blm_100.mono u).eq_zero_of_mem_kernel t) ((h.mono l').base_point_free_of_frame_comparison (fun a m => i a (l' m))
      (box_parametrization_map fun w m => (k w m).2.symm ▸ m) s)
theorem transform_subobject_le_lie (h : D.SmallRangeSequence V y) : D.subobject_of_weighted_submodule y ≤ V := sInf_le h.2
theorem map_submodule_le_transformed (h : D.Hom D' α) (u : y ∈ D.X) : (D.subobject_of_weighted_submodule y).map α.mulVecLin ≤ D'.subobject_of_weighted_submodule (exists_positive_trace_ratio α *ᵥ y) :=
  have a := small_range_sequence_of_det (h.2 y u)
  Submodule.map_le_iff_le_comap.2 (transform_subobject_le_lie ⟨u, fun b v c w => show α *ᵥ _ ∈ D'.subobject_of_weighted_submodule _ from
    ((frame_comparison_mul_vec (U := ⊤) h u).2 b trivial).1 c trivial ▸ a.2.1 _ v _ w, mem_residue_set_comap.2 a.2.2⟩)
theorem mem_centralizer_bot_iff {a : complex_coordinate_condition D.n ℚ} : a ∈ transcendental_div_of_algebraic_independent D U V ↔ ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ V := by
  simp only [transcendental_div_of_algebraic_independent, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, ad_mul_vec_eq_neg_swap a, neg_mem_iff]
theorem small_range_sequence_of_admissible (h : D.lie_subspace_compatible V y) : D.SmallRangeSequence (transcendental_div_of_algebraic_independent D V V) y :=
  ⟨h.1, fun a u b v => mem_centralizer_bot_iff.2 fun c w => by
    rw [← sub_eq_of_eq_add (exists_section_derivative_matrix a b c)]
    exact sub_mem (mem_centralizer_bot_iff.1 u _ (mem_centralizer_bot_iff.1 v c w)) (mem_centralizer_bot_iff.1 v _ (mem_centralizer_bot_iff.1 u c w)),
    mem_real_span_of_rational_duals.2 fun φ => mem_centralizer_bot_iff.2 ((lie_compatible_iff_le_normalizer.1 h).2.2 φ)⟩
theorem self_product_le_sup (h : D.lie_subspace_compatible V y) : transcendental_div_of_algebraic_independent D V V ≤ V ⊔ D.exists_common_valuation_denominator V := fun a u => by
  obtain ⟨v, v1, v2⟩ := exists_orthogonal_projection_1 V (fun _ => local_approximation_bound.eq_zero_of_residue_pairings h) a
  refine Submodule.mem_sup.2 ⟨v, v1, a - v, mem_matrix_centralizer_iff.2 fun b w => local_approximation_bound.eq_zero_of_residue_pairings h ?_ fun c m => ?_, add_sub_cancel _ _⟩
  · rw [mulVec_sub, ad_mul_vec_eq_neg_swap]
    exact sub_mem (neg_mem (mem_centralizer_bot_iff.1 u b w)) (h.2.1 b w v v1)
  · rw [ad_skew_adjoint, v2 _ (h.2.1 b w c m), neg_zero]
abbrev FiniteEvaluationScheme (D : IsHypersurfacePresentation) (y : complex_coordinate_condition D.n ℝ) : RootCorootAxioms D.n → Prop := Minimal fun V => D.ultrafilter_bounded V y ∧ V ≠ ⊥
theorem split (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (t : D.ultrafilter_bounded U y) (l : U ≤ D.subobject_of_weighted_submodule y) (d : U ≠ ⊥) :
    ∃ V V', FiniteEvaluationScheme D y V ∧ D.ultrafilter_bounded V' y ∧ V' ≤ D.exists_common_valuation_denominator V ∧ U = V ⊔ V' ∧ V' < U := by
  obtain ⟨V, v, m⟩ := exists_minimal_le_of_wellFoundedLT (fun V => D.ultrafilter_bounded V y ∧ V ≠ ⊥) U ⟨t, d⟩
  have o := m.1.1.1
  have o' := lie_subspace_compatible_inf t.1 (count_le_succ_height_mul_pi D V y o).2.2.2.1
  obtain ⟨V', a1, a2, a3⟩ := (lie_normalizer_reduction_1 D _ y).1 o'
  have le_one_sub_inv_mul : U ≤ V ⊔ U ⊓ D.exists_common_valuation_denominator V := fun a u => by
    obtain ⟨b, evr_100, c, c1, rfl⟩ := Submodule.mem_sup.1 (self_product_le_sup o (transform_subobject_le_lie (small_range_sequence_of_admissible o) (l u)))
    exact Submodule.add_mem_sup evr_100 ⟨(U.add_mem_iff_right (v evr_100)).1 u, c1⟩
  have iterate_two_pow_le_ack : derivation_residue_set (U ⊓ D.exists_common_valuation_denominator V) ⊓ D.pp y ≤ derivation_residue_set V' := (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (derivation_residue_set_le_iff.2 a1)) (by
    rw [finrank_residue_inf_plane o', finrank_residue_inf_plane a2.1]
    exact Nat.mul_le_mul_left 2 ((polynomial_continuity_2 D _ y o').2.1 V' a2.1 a3.ge).1)).ge.trans inf_le_left
  refine ⟨V, V', m, a2, a1.trans inf_le_right, le_antisymm (t.2 _ (fun a u b w => ?_) fun w u => ?_) (sup_le v (a1.trans inf_le_left)),
    (a1.trans inf_le_left).lt_of_ne fun e => m.1.2 (eq_bot_iff.2 (((lie_normalizer_reduction_1 D V y).2 m.1.1).2.1.ge.trans (Submodule.span_le.2 ?_)))⟩
  · obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 u
    obtain ⟨b, q, b', q', rfl⟩ := Submodule.mem_sup.1 w
    rw [ad_add_3, add_mulVec, mulVec_add, mulVec_add, mem_matrix_centralizer_iff.1 (a1 q').2 a p, ad_mul_vec_eq_neg_swap a' b, mem_matrix_centralizer_iff.1 (a1 p').2 b q, add_zero, neg_zero,
      zero_add]
    exact Submodule.add_mem_sup (o.2.1 a p b q) (a2.1.2.1 a' p' b' q')
  · obtain ⟨b, evr_100, c, c1, rfl⟩ := Submodule.mem_sup.1 (derivation_residue_sup.le (derivation_residue_set_le_iff.2 le_one_sub_inv_mul u.1))
    rw [derivation_residue_sup, ← neg_mem_iff, ← ad_sq_eq_neg o.1 u.2, mulVec_add, mulVec_add]
    exact Submodule.add_mem_sup (local_approximation_bound.ad_mul_vec_mem_2 o (local_approximation_bound.ad_mul_vec_mem_2 o evr_100)) (iterate_two_pow_le_ack ⟨local_approximation_bound.ad_mul_vec_mem_2 o' (local_approximation_bound.ad_mul_vec_mem_2 o' c1), _, rfl⟩)
  · rintro _ ⟨a, p, b, q, rfl⟩
    exact mem_matrix_centralizer_iff.1 (a1 (e.ge (v q))).2 a p
theorem integral_lift_estimate (e : embedded_point_condition D U y) (t : D.ultrafilter_bounded V y) (l : V ≤ U) : embedded_point_condition D V y := ⟨t, l.trans e.2.1, fun W u => e.2.2 W (u.trans l)⟩

end finite_scale_index.indexed_polynomial_row.R
