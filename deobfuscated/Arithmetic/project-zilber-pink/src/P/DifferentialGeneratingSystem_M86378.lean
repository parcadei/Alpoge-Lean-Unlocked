import P.PadicComplexRealization_M34963
import P.CurvePointVanishingOfFiberHypotheses_M37183
import P.DifferentialHeightData_M07810
import P.HeightBoundReduction_M84747
import P.SiegelZilberPinkHeightBound_M91952

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.MatrixModules
open Matrix finite_scale_index.L finite_scale_index.growth_subalgebra finite_scale_index.LT.A RankedValueSpace Complex
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open binary_lie_comparison_property (exi_103 exists_uniform_fixed_space_bounds)
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials)
variable {n N m l l₀ : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket N} {L'' : IntegralLieBracket m} {Q : Matrix (Fin N) (Fin n) ℂ}

theorem projective_realization_bound {c : ℂ} (h : ∀ σ : InvariantTensorStabilizer, σ c = c) : ∃ q : ℚ, (q : ℂ) = c := finite_scale_index.analytic_matrix_data.ProjectiveCoordinates.fixed_of_rational_approximation (SiegelGeometry.F.height_bound_reduction SiegelGeometry.F.siegel_zilber_pink_height_bound_1) h
variable (L L' Q) in
def SeparatingLevelCoordinates : Prop := ∀ x y, Q *ᵥ B L x y = B L' (Q *ᵥ x) (Q *ᵥ y)
theorem local_bounds_iff_integral_multiple : SeparatingLevelCoordinates L L' Q ↔ ∀ x, Q * ad L ℂ x = ad L' ℂ (Q *ᵥ x) * Q := forall_congr' fun x =>
  (ext_iff_mulVec.trans (forall_congr' fun y => by rw [bracket_eq_ad_mul_vec_1, bracket_eq_ad_mul_vec_1, mulVec_mulVec, mulVec_mulVec])).symm
theorem SeparatingLevelCoordinates.mul {Q' : Matrix (Fin m) (Fin N) ℂ} (a : SeparatingLevelCoordinates L' L'' Q') (b : SeparatingLevelCoordinates L L' Q) : SeparatingLevelCoordinates L L'' (Q' * Q) := fun x y => by
  rw [← mulVec_mulVec, b, a, mulVec_mulVec, mulVec_mulVec]
theorem SeparatingLevelCoordinates.map (a : SeparatingLevelCoordinates L L' Q) (σ : InvariantTensorStabilizer) : SeparatingLevelCoordinates L L' (Q.map σ) := fun x y => by
  rw [← action_symm_cancel σ x, ← action_symm_cancel σ y, ← action_map_binary_operation, ← apply_mul_vec, ← apply_mul_vec, ← apply_mul_vec, a, action_map_binary_operation]
theorem SeparatingLevelCoordinates.exi_104 {L' : IntegralLieBracket n} {P P' : transform_compatible n ℂ} (a : SeparatingLevelCoordinates L L' P) (e : P * P' = 1) : SeparatingLevelCoordinates L' L P' := fun x y => by
  rw [← one_mulVec (B L _ _), ← mul_eq_one_comm.1 e, ← mulVec_mulVec, a, mulVec_mulVec x, mulVec_mulVec y, e, one_mulVec, one_mulVec]
theorem stabilizer_preserves_hypersurface {H : WeightedLieBasis N l} {x} (σ : InvariantTensorStabilizer) (h : x ∈ hypersurface_complexity_bound_1 H) : S σ x ∈ hypersurface_complexity_bound_1 H := fun i f => (congrArg σ (h i f)).trans (map_zero σ)
theorem SurjectiveLieIntertwiner.map {H : WeightedLieBasis N l} {H₀ : WeightedLieBasis n l₀} (q : SurjectiveLieIntertwiner H H₀ Q) (σ : InvariantTensorStabilizer) : SurjectiveLieIntertwiner H H₀ (Q.map σ) :=
  ⟨q.σ, q.σ₀, local_bounds_iff_integral_multiple.1 (SeparatingLevelCoordinates.map q.exists_integral_commutator_expansion σ), fun v => let ⟨w, e⟩ := q.lie_bracket_intertwining (S σ.symm v); ⟨S σ w, by rw [← apply_mul_vec, e, action_symm_cancel]⟩,
    fun x h => by rw [← action_symm_cancel σ x, ← apply_mul_vec]; exact stabilizer_preserves_hypersurface σ (q.operator_relations_of_anticommutation _ (stabilizer_preserves_hypersurface _ h))⟩
theorem ConvexCoordinateChart.map {π} (h : ConvexCoordinateChart L π) (σ : InvariantTensorStabilizer) : ConvexCoordinateChart L (π.map σ) := fun x => ext_iff_mulVec.2 fun y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← bracket_eq_ad_mul_vec_1, ← bracket_eq_ad_mul_vec_1, ← action_symm_cancel σ x, ← action_symm_cancel σ y, ← action_map_binary_operation, ← apply_mul_vec, ← apply_mul_vec, h.r, action_map_binary_operation]
theorem ConvexCoordinateChart.exists_alg_equiv_of_fixed_values {π P P' : transform_compatible n ℂ} {L' : IntegralLieBracket n} (h : ConvexCoordinateChart L π) (a : SeparatingLevelCoordinates L L' P) (e : P * P' = 1) : ConvexCoordinateChart L' (P * π * P') :=
  fun x => ext_iff_mulVec.2 fun y => by
    simp only [← mulVec_mulVec, ← bracket_eq_ad_mul_vec_1]
    rw [a.exi_104 e, h.r, a, mulVec_mulVec x, e, one_mulVec]
theorem prime_matrix_condition_holds_2 : local_subgroup_differential_span_certificate := fun D C g => by
  obtain ⟨σ, u, -, hm, c⟩ := g.exists_generators_and_derivations
  have e := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u)
  rw [M.scalar_extension_image_eq_map] at c
  have k : ∀ x, g.P₀ *ᵥ x ∈ exists_uniform_bound_of_small_sq_integral g.𝔱 ↔ x ∈ hypersurface_complexity_bound_1 g.H₀ := fun x => ⟨fun a => mem_of_orthogonal_vanishing σ fun h b => mulVec_injective_of_isUnit u (by
    rw [local_bounds_iff_integral_multiple.2 hm, M.bilinear_form_eq_zero_on_subspace g.exi_138 _ (c h b) _ a, mulVec_zero]), c x⟩
  refine ⟨g.exi_138, σ, u, hm, k, fun τ => ⟨σ, σ, local_bounds_iff_integral_multiple.1 (((local_bounds_iff_integral_multiple.2 hm).exi_104 e).mul ((local_bounds_iff_integral_multiple.2 hm).map τ)), mulVec_surjective_iff_isUnit.2
    ((IsUnit.of_mul_eq_one_right _ e).mul (u.map τ.toRingHom.mapMatrix)), fun x a => (k _).1 ?_⟩⟩
  rw [mulVec_mulVec, ← mul_assoc, e, one_mul, ← action_symm_cancel τ x, ← apply_mul_vec]
  exact M.series_sum_mem τ (c _ (stabilizer_preserves_hypersurface _ a))

variable {D : IsHypersurfacePresentation} {s : RankedValueSpace.HomogeneousMonomialCircuit} {y y' : complex_coordinate_condition D.n ℝ} {E : Matrix (Fin s.s.N) (Fin D.n) ℂ} {g : transform_compatible s.s.N ℂ}
variable (s y E) in
structure DifferentialGeneratingSystem : Prop where
  lie_bracket_intertwining : Function.Surjective E.mulVec
  lm : SeparatingLevelCoordinates D.L s.H.L E
  ker : ∀ x, E *ᵥ x = 0 ↔ ∀ y' ∈ D.X, D.complex_structure_intertwine y' *ᵥ x = 0
  rk : (E * D.exi_101 y).rank = s.s.m
  up : ∀ x, E *ᵥ D.exi_101 y *ᵥ x ∈ integer_relation_submodule s.H ℂ (subgroup_coefficient_ring s.μ) ∧ E *ᵥ (1 - D.pm y) *ᵥ x ∈ integer_relation_submodule s.H ℂ (subgroup_coefficient_ring (-s.μ))ᶜ
theorem frame_iff_differential_system : integral_matrix_polynomial_bound.Frame s.s y E ↔ DifferentialGeneratingSystem s y E := by
  have r : E.rank = s.s.N ↔ Function.Surjective E.mulVec :=
    ⟨fun h => LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin) (h.trans (by simp))),
      fun h => by rw [Matrix.rank, LinearMap.range_eq_top.2 h]; simp⟩
  have v : ∀ (A : transform_compatible D.n ℂ) a, E a ᵥ* A = 0 ↔ ∀ x, (E *ᵥ A *ᵥ x) a = 0 := fun A a =>
    dotProduct_eq_zero_iff.symm.trans (forall_congr' fun x => by rw [← dotProduct_mulVec]; rfl)
  have tez_100 : ∀ a, s.s.w a ≠ 2 ↔ s.H.wt a ∉ subgroup_coefficient_ring s.μ := fun a => by
    have := s.hH.2.2 a; have := (s.s.w a).2
    simp only [subgroup_coefficient_ring, Set.mem_setOf_eq, Ne, Fin.ext_iff]; omega
  have twm_100 : ∀ a, s.s.w a = 0 ↔ s.H.wt a ∉ (subgroup_coefficient_ring (-s.μ))ᶜ := fun a => by
    have := s.hH.2.2 a
    simp only [subgroup_coefficient_ring, Set.mem_compl_iff, Set.mem_setOf_eq, Fin.ext_iff, dotProduct_neg]; omega
  have analytic_tensor_entry : ∀ a, E a ᵥ* D.pm y = E a ↔ E a ᵥ* (1 - D.pm y) = 0 := fun a => by rw [vecMul_sub, vecMul_one, sub_eq_zero, eq_comm]
  simp only [integral_matrix_polynomial_bound.Frame, r, ← s.hH.2.1, ← local_bounds_iff_integral_multiple, tez_100, twm_100, analytic_tensor_entry, v]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, fun x => ⟨fun i f => (e i).1 f x, fun i f => (e i).2 f x⟩⟩,
    fun f => ⟨f.1, f.2, f.3, f.4, fun i => ⟨fun a x => (f.5 x).1 i a, fun a x => (f.5 x).2 i a⟩⟩⟩
theorem DifferentialGeneratingSystem.mul (f : DifferentialGeneratingSystem s y E) (a : Lie.ProductFieldAutomorphism s.H.L g) (r : (g * E * D.exi_101 y').rank = s.s.m)
    (u : ∀ x, (g * E) *ᵥ D.exi_101 y' *ᵥ x ∈ integer_relation_submodule s.H ℂ (subgroup_coefficient_ring s.μ) ∧ (g * E) *ᵥ (1 - D.pm y') *ᵥ x ∈ integer_relation_submodule s.H ℂ (subgroup_coefficient_ring (-s.μ))ᶜ) : DifferentialGeneratingSystem s y' (g * E) :=
  ⟨fun v => by
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 a.1 v
    obtain ⟨w, rfl⟩ := f.lie_bracket_intertwining w
    exact ⟨w, (mulVec_mulVec _ _ _).symm⟩, (local_bounds_iff_integral_multiple.2 a.2).mul f.lm, fun x => by
      rw [← f.ker, ← mulVec_mulVec, (mulVec_injective_of_isUnit a.1).eq_iff' (mulVec_zero _)], r, u⟩
theorem DifferentialGeneratingSystem.exists_alg_equiv_of_fixed_values (f : DifferentialGeneratingSystem s y E) (a : Lie.ProductFieldAutomorphism s.H.L g) {G G' : transform_compatible D.n ℂ} (b : finite_scale_index.L.SurjectiveParabolicLieEndomorphism D.L G) (e : G * G' = 1) (c : block_mem_lie_algebra_iff y' = G *ᵥ block_mem_lie_algebra_iff y)
    (k : g * E = E * G') : DifferentialGeneratingSystem s y' (g * E) := by
  have t : G' * D.complex_structure_intertwine y' = D.complex_structure_intertwine y * G' := by rw [IsHypersurfacePresentation.complex_structure_intertwine, b.exi_104 e, c, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]; rfl
  have t2 : G' * D.complex_structure_intertwine y' ^ 2 = D.complex_structure_intertwine y ^ 2 * G' := SemiconjBy.pow_right t 2
  have p1 : G' * D.exi_101 y' = D.exi_101 y * G' := by simp [IsHypersurfacePresentation.exi_101, mul_add, add_mul, t, t2]
  have p2 : G' * (1 - D.pm y') = (1 - D.pm y) * G' := by simp [IsHypersurfacePresentation.pm, mul_sub, sub_mul, t, t2]
  refine f.mul a (by
    rw [k, Matrix.mul_assoc, p1, ← Matrix.mul_assoc, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse e), f.rk]) fun x => ?_
  rw [k, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec x G', mulVec_mulVec x G', p1, p2, ← mulVec_mulVec, ← mulVec_mulVec]
  exact f.up _
theorem weighted_projection_expansion {H : WeightedLieBasis N l} {E : Matrix (Fin N) (Fin D.n) ℂ} (f : SeparatingLevelCoordinates D.L H.L E) {z} (e : E *ᵥ (-I • block_mem_lie_algebra_iff y) = z) (c : z ∈ hypersurface_complexity_bound_1 H) (x a) :
    (E *ᵥ D.exi_101 y *ᵥ x) a = (exists_bounded_projective_scaling H a z + exists_bounded_projective_scaling H a z ^ 2) / 2 * (E *ᵥ x) a ∧
      (E *ᵥ (1 - D.pm y) *ᵥ x) a = (2 + exists_bounded_projective_scaling H a z - exists_bounded_projective_scaling H a z ^ 2) / 2 * (E *ᵥ x) a := by
  have k : ∀ x, (E *ᵥ D.complex_structure_intertwine y *ᵥ x) a = I * exists_bounded_projective_scaling H a z * (E *ᵥ x) a := fun x => by
    rw [mul_assoc, ← diagonal_action_apply c, ← e, ← f, map_smul, LinearMap.smul_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    simp [bracket_eq_ad_mul_vec_1, IsHypersurfacePresentation.complex_structure_intertwine]
  simp only [IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.pm, sq, neg_mulVec, sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, one_mulVec, mulVec_neg, mulVec_sub,
    mulVec_add, mulVec_smul, Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, k]
  exact ⟨by linear_combination (-(exists_bounded_projective_scaling H a z + exists_bounded_projective_scaling H a z ^ 2) / 2 * (E *ᵥ x) a) * I_mul_I,
    by linear_combination (-(exists_bounded_projective_scaling H a z - exists_bounded_projective_scaling H a z ^ 2) / 2 * (E *ᵥ x) a) * I_mul_I⟩
theorem DifferentialGeneratingSystem.co (f : DifferentialGeneratingSystem s y E) (c : E *ᵥ (-I • block_mem_lie_algebra_iff y) ∈ hypersurface_complexity_bound_1 s.H) : WeightedAutomorphyFactor s.H s.μ (E *ᵥ (-I • block_mem_lie_algebra_iff y)) := by
  generalize e : E *ᵥ (-I • block_mem_lie_algebra_iff y) = z at *
  have k : ∀ a, (s.H.wt a ⬝ᵥ s.μ ≤ 0 → exists_bounded_projective_scaling s.H a z + exists_bounded_projective_scaling s.H a z ^ 2 = 0) ∧ (s.H.wt a ⬝ᵥ s.μ < 0 → exists_bounded_projective_scaling s.H a z = -1) := fun a => by
    obtain ⟨x, u⟩ := f.lie_bracket_intertwining (antilinear_part_eq a)
    obtain ⟨p1, p2⟩ := weighted_projection_expansion f.lm e c x a
    rw [u, show antilinear_part_eq a a = 1 from Pi.single_eq_same _ _] at p1 p2
    have : s.H.wt a ⬝ᵥ s.μ ≤ 0 → exists_bounded_projective_scaling s.H a z + exists_bounded_projective_scaling s.H a z ^ 2 = 0 := fun b => by linear_combination 2 * (f.up x).1 a b.not_gt - 2 * p1
    exact ⟨this, fun b => by linear_combination (f.up x).2 a (not_not.2 (o097893.not_right.2 b.not_ge)) - p2 + this b.le / 2⟩
  refine ⟨c, fun a => ?_⟩
  obtain ⟨b, u⟩ := binary_lie_comparison_property.adj_100 s.hH.1 a
  have v := k b
  rw [binary_lie_comparison_property.weight_dot_eq_neg_of_add_eq_zero u, projective_scaling_sign_change s.hH.1 c u] at v
  have := s.hH.2.2 a
  have := (s.s.w a).2
  rcases lt_trichotomy (s.H.wt a ⬝ᵥ s.μ) 0 with t | t | t
  · rw [(k a).2 t, show s.H.wt a ⬝ᵥ s.μ = -1 by omega]; simp
  · rw [t, Int.cast_zero]; linear_combination (k a).1 t.le / 2 - v.1 (by omega) / 2
  · rw [show s.H.wt a ⬝ᵥ s.μ = 1 by omega, Int.cast_one]; linear_combination -v.2 (by omega)

variable {𝔱 : RootCorootAxioms D.n} {H₀ : WeightedLieBasis D.n l₀} {P : transform_compatible D.n ℂ}
namespace PadicComplexRealization
variable (d : PadicComplexRealization D 𝔱 H₀ P)
include d
theorem r : P * P⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 d.un)
theorem affine_lie_morphism_of_torsion_fixed : P⁻¹ * P = 1 := mul_eq_one_comm.1 d.r
theorem is_analytic_over_of_involution_preserving (x) : P *ᵥ P⁻¹ *ᵥ x = x := by rw [mulVec_mulVec, d.r, one_mulVec]
theorem arithmetic_function_family_of_intertwining (x) : P⁻¹ *ᵥ P *ᵥ x = x := by rw [mulVec_mulVec, d.affine_lie_morphism_of_torsion_fixed, one_mulVec]
theorem period_embedding_of_projective_criterion : SeparatingLevelCoordinates H₀.L D.L P := local_bounds_iff_integral_multiple.2 d.hm
theorem coeff_add_2 {x} (h : x ∈ exists_uniform_bound_of_small_sq_integral 𝔱) : P⁻¹ *ᵥ x ∈ hypersurface_complexity_bound_1 H₀ := (d.operator_relations_of_anticommutation _).1 ((d.is_analytic_over_of_involution_preserving x).symm ▸ h)
theorem frame_residual (c : ℂ) : c • block_mem_lie_algebra_iff D.y₀ ∈ exists_uniform_bound_of_small_sq_integral 𝔱 := Submodule.smul_mem _ _ (M.block_mem_of_residue d.exi_138.1.2.2)
theorem lie_bracket_intertwining (f : DifferentialGeneratingSystem s y E) : Function.Surjective (E * P).mulVec := fun v =>
  let ⟨w, e⟩ := f.lie_bracket_intertwining v; ⟨P⁻¹ *ᵥ w, by rw [← mulVec_mulVec, d.is_analytic_over_of_involution_preserving, e]⟩
theorem surjective_intertwiner_of_projection (f : DifferentialGeneratingSystem s y E) (c : ∀ a ∈ 𝔱, LocalProjectiveCoordinates s.H (E *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a))) : SurjectiveLieIntertwiner s.H H₀ (E * P) :=
  ⟨s.hH.1, d.σ, local_bounds_iff_integral_multiple.1 (f.lm.mul d.period_embedding_of_projective_criterion), d.lie_bracket_intertwining f, fun x a => mulVec_mulVec x E P ▸
    M.linear_map_mem_of_span (W := (hypersurface_complexity_bound_1 s.H).comap E.mulVecLin) (fun t b => LT.rational_coordinate_eq_block t ▸ c t b) ((d.operator_relations_of_anticommutation x).2 a)⟩
theorem mul_vec_mem_weight_bound {H : WeightedLieBasis N l} {E : Matrix (Fin N) (Fin D.n) ℂ} (q : SurjectiveLieIntertwiner H H₀ (E * P)) {x} (h : x ∈ exists_uniform_bound_of_small_sq_integral 𝔱) : E *ᵥ x ∈ hypersurface_complexity_bound_1 H := by
  rw [← d.is_analytic_over_of_involution_preserving x, mulVec_mulVec]; exact q.operator_relations_of_anticommutation _ (d.coeff_add_2 h)
theorem exists_extension_matrix_data (nil : valuation_growth_condition_2) (f : DifferentialGeneratingSystem s D.y₀ E) {b : Fin s.l → _} (hb : ∀ k, s.H.wt (b k) = Pi.single k 1) : ∃ g ∈ G s.H ⊤ (⊤ : Subring ℂ),
    DifferentialGeneratingSystem s D.y₀ (g * E) ∧ SurjectiveLieIntertwiner s.H H₀ (g * E * P) ∧ ∃ t : Fin s.l → _, ∀ k, (g * E * P) (b k) (t k) = 1 := by
  have σ := s.hH.1
  have γ := (exists_uniform_factorial_threshold σ).1
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, q⟩ := exists_surjective_lie_intertwiner nil σ d.σ (local_bounds_iff_integral_multiple.1 (f.lm.mul d.period_embedding_of_projective_criterion)) (d.lie_bracket_intertwining f)
  rw [← Matrix.mul_assoc] at q
  have c := d.mul_vec_mem_weight_bound q (d.frame_residual (-I))
  have lm := (local_bounds_iff_integral_multiple.2 (γ.product_automorphism_of_fixed_vectors shifted_commutator_sandwich_eq_zero).2).mul f.lm
  have exists_injective_matrix_extension : ∀ v, ∃ x, (k * E) *ᵥ x = v := fun v => let ⟨x, e⟩ := q.lie_bracket_intertwining v; ⟨P *ᵥ x, (mulVec_mulVec _ _ _).trans e⟩
  have p := weighted_projection_expansion lm rfl c
  have curve_point_vanishing_of_fiber_hypotheses : ∀ a, exists_bounded_projective_scaling s.H a ((k * E) *ᵥ (-I • block_mem_lie_algebra_iff D.y₀)) ∈ ({0, 1, -1} : Set ℂ) := fun a => by
    obtain ⟨x, e⟩ := exists_injective_matrix_extension (antilinear_part_eq a)
    obtain ⟨m, u, v⟩ := LT.isolate_weight_component D.mem (x := P *ᵥ antilinear_part_eq (q.row a).choose) (fun z => antilinear_part_ne_zero (by rw [← d.arithmetic_function_family_of_intertwining (antilinear_part_eq _), z, mulVec_zero])) (by
      rw [← d.is_analytic_over_of_involution_preserving (block_mem_lie_algebra_iff _), ← bracket_eq_ad_mul_vec_1, ← d.period_embedding_of_projective_criterion, hypersurface_scaling_eq (d.coeff_add_2 (M.block_mem_of_residue d.exi_138.1.2.2)), mulVec_smul])
    rw [← d.is_analytic_over_of_involution_preserving (-I • _), mulVec_mulVec, ← q.exists_uniform_residue_bound (d.coeff_add_2 (d.frame_residual _)) (q.row a).choose_spec, mulVec_smul, map_smul, v, smul_eq_mul, ← mul_assoc]
    obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = -1 := by rw [abs_le] at u; omega
    all_goals simp
  generalize (k * E) *ᵥ (-I • block_mem_lie_algebra_iff D.y₀) = z at *
  obtain ⟨ν, v⟩ := exists_weight_dot_product σ c fun a => by
    rcases curve_point_vanishing_of_fiber_hypotheses a with t | t | t
    exacts [⟨0, by simpa using t⟩, ⟨1, by simpa using t⟩, ⟨-1, by simpa using t⟩]
  replace curve_point_vanishing_of_fiber_hypotheses : ∀ a, s.H.wt a ⬝ᵥ ν = 0 ∨ s.H.wt a ⬝ᵥ ν = 1 ∨ s.H.wt a ⬝ᵥ ν = -1 := fun a => by
    have := curve_point_vanishing_of_fiber_hypotheses a
    simp only [v, Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact_mod_cast this
  obtain ⟨ρ, r1, r2, -⟩ := σ.refine s.μ
  obtain ⟨ρ', add_le_mul_add_div, mul_pow_add_sq_le, -⟩ := σ.refine ν
  obtain ⟨k', mul_106, e⟩ := binary_lie_comparison_property.exists_right_inverse_mem γ.toPairedRepresentationBounds shifted_commutator_sandwich_eq_zero
  obtain ⟨u, u1, w, ⟨tez_100, ω, twm_100, -⟩, u', mem_subfield_of_algebraic_sequence, rfl⟩ := γ.exists_double_coset_factorization (fun a b _ => r1 a b) (fun a b _ => add_le_mul_add_div a b) mul_106
  obtain ⟨x, x1, e1⟩ := binary_lie_comparison_property.exists_right_inverse γ.toPairedRepresentationBounds u1
  obtain ⟨x', deformed_anticommutator, e2⟩ := binary_lie_comparison_property.exists_right_inverse γ.toPairedRepresentationBounds mem_subfield_of_algebraic_sequence
  have mixed_anticommutator_eq_scaled_delta := mem_opposite_coefficient_loci (γ.unipotent_le_weight_submonoid (C := PeriodGrowthBounds s.μ) (fun a _ b => r2 a b.2) x1).2
  have y2 := mem_opposite_coefficient_loci (γ.unipotent_le_weight_submonoid (C := PeriodGrowthBounds ν) (fun a _ b => mul_pow_add_sq_le a b.2) deformed_anticommutator).2
  have key : ∀ a b, x' *ᵥ (k * E) *ᵥ a = (k * E) *ᵥ b → (w * k * E) *ᵥ a = x *ᵥ E *ᵥ b := fun a b t => by
    rw [← one_mulVec (E *ᵥ b), ← mul_eq_one_comm.1 e, ← mulVec_mulVec _ _ k, mulVec_mulVec b, ← t, mulVec_mulVec _ _ x', mul_assoc _ u', e2,
      mul_one, mulVec_mulVec _ x, ← mul_assoc, mul_eq_one_comm.1 e1, one_mul, mulVec_mulVec, Matrix.mul_assoc]
  have a1 := γ.product_automorphism_of_fixed_vectors (mul_mem tez_100 shifted_commutator_sandwich_eq_zero)
  have f1 : DifferentialGeneratingSystem s D.y₀ (w * k * E) := f.mul a1 (by
    rw [Matrix.mul_assoc, rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 a1.1), f.rk]) fun a => by
      obtain ⟨b, t⟩ := exists_injective_matrix_extension (x' *ᵥ (k * E) *ᵥ D.exi_101 D.y₀ *ᵥ a)
      obtain ⟨b', t'⟩ := exists_injective_matrix_extension (x' *ᵥ (k * E) *ᵥ (1 - D.pm D.y₀) *ᵥ a)
      have m := y2.1 ((k * E) *ᵥ D.exi_101 D.y₀ *ᵥ a) fun i j => by
        rcases curve_point_vanishing_of_fiber_hypotheses i with o | o | o <;> simp [(p a i).1, v, o, subgroup_coefficient_ring] at j ⊢
      have m' := y2.2 ((k * E) *ᵥ (1 - D.pm D.y₀) *ᵥ a) fun i j => by
        rcases curve_point_vanishing_of_fiber_hypotheses i with o | o | o <;> simp [o, subgroup_coefficient_ring] at j
        norm_num [(p a i).2, v, o]
      rw [key _ (D.exi_101 D.y₀ *ᵥ b) (funext fun i => by
          have := m i
          rw [(p b i).1, t]
          rcases curve_point_vanishing_of_fiber_hypotheses i with o | o | o <;> simp_all only [subgroup_coefficient_ring, Set.mem_setOf_eq] <;> norm_num at this ⊢ <;> exact this),
        key _ ((1 - D.pm D.y₀) *ᵥ b') (funext fun i => by
          have := m' i
          rw [(p b' i).2, t']
          rcases curve_point_vanishing_of_fiber_hypotheses i with o | o | o <;> simp_all only [subgroup_coefficient_ring, Set.mem_setOf_eq, Set.mem_compl_iff, dotProduct_neg] <;> norm_num at this ⊢ <;>
            exact this)]
      exact ⟨mixed_anticommutator_eq_scaled_delta.1 _ (f.up b).1, mixed_anticommutator_eq_scaled_delta.2 _ (f.up b').2⟩
  have bracket_quadratic_form_le := q.mul (γ.product_automorphism_of_fixed_vectors tez_100) (off_diagonal_corner_vanishing.2 fun a b i j => twm_100 a b fun o => i (by rw [o, show s.H.wt b = 0 from j, map_zero]; rfl))
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at bracket_quadratic_form_le
  choose t ht using bracket_quadratic_form_le.row
  obtain ⟨v', wed_100⟩ : ∃ v : Fin s.l → ℂˣ, ∀ j, v j * (w * k * E * P) (b j) (t (b j)) = 1 :=
    ⟨fun j => (Units.mk0 _ (ht (b j)))⁻¹, fun j => inv_mul_cancel₀ (ht (b j))⟩
  have t1 := binary_lie_comparison_property.unit_parameter_mem_torus (H := s.H) v'
  have a2 := γ.product_automorphism_of_fixed_vectors (mem_group_of_mem_torus (Λ := ⊤) t1)
  have valuation_specialization_of_integral_generator : ∀ T, exists_uniform_fixed_space_bounds s.H v' ∈ preserves_product_and_polynomial s.H ℂ T := fun T => off_diagonal_corner_vanishing.2 fun a b i j =>
    diagonal_apply_ne _ fun o => i (o ▸ j)
  refine ⟨_, mul_mem (mem_group_of_mem_torus t1) (mul_mem tez_100 shifted_commutator_sandwich_eq_zero), ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc _ _ P]
  refine ⟨f1.mul a2 (by rw [Matrix.mul_assoc, rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 a2.1), f1.rk]) fun a => ?_,
    bracket_quadratic_form_le.mul a2 (valuation_specialization_of_integral_generator _), t ∘ b, fun j => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec _ (exists_uniform_fixed_space_bounds _ _)]
    exact ⟨valuation_specialization_of_integral_generator _ _ (f1.up a).1, valuation_specialization_of_integral_generator _ _ (f1.up a).2⟩
  · rw [exists_uniform_fixed_space_bounds, diagonal_mul, hb, binary_lie_comparison_property.unit_product_single]
    exact wed_100 j
theorem tor {g g' : transform_compatible D.n ℂ} (a : SeparatingLevelCoordinates D.L D.L g) (e : g * g' = 1) (f : ∀ x ∈ exists_uniform_bound_of_small_sq_integral 𝔱, g *ᵥ x = x) : ∃ u, g * P = P * exists_uniform_fixed_space_bounds H₀ u := by
  have h := local_bounds_iff_integral_multiple.1 ((d.period_embedding_of_projective_criterion.exi_104 d.r).mul (a.mul d.period_embedding_of_projective_criterion))
  obtain ⟨y, m, -, r⟩ := derivation_frame_base_change d.σ
  obtain ⟨u, -, k⟩ := binary_lie_comparison_property.mem_coordinate_space_iff.1 ((exists_uniform_factorial_threshold d.σ).2.tor (A := ⊤) h (g' := P⁻¹ * (g' * P)) (by
    rw [mul_assoc, mul_assoc, ← mul_assoc P, d.r, one_mul, ← mul_assoc g, e, one_mul, d.affine_lie_morphism_of_torsion_fixed]) (fun i j z => by_contra fun o => z
      (sub_eq_zero.2 (r _ _ ((kernel_bracket_entry (d₀ := (exists_bounded_projective_scaling H₀ · y)) (d := (exists_bounded_projective_scaling H₀ · y))).1 (by
        rw [← adjoint_eq_diagonal m, h, ← mulVec_mulVec, ← mulVec_mulVec, f _ ((d.operator_relations_of_anticommutation y).2 m), d.arithmetic_function_family_of_intertwining]) i j o).symm))) fun _ => trivial)
  exact ⟨u, by rw [← k, ← mul_assoc, d.r, one_mul]⟩
end PadicComplexRealization

end finite_scale_index.period_coordinate_list.MatrixModules
