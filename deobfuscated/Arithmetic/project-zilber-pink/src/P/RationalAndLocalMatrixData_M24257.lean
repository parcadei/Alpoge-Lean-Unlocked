import P.ExistsBoundedIntegerKernelGenerators_M99085
import P.FiniteIndexCondition_M13821
import P.ProjectionEqOfBracketEqZero_M34072

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor
open Matrix Set finite_scale_index.RationalBoxApproximation finite_scale_index.fib_100 MvPolynomial
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (complex_polynomial_ideal_degree_condition FilteredMatrixExpansion)
open finite_scale_index.analytic_on_complex_ball (local_parameter)

section
variable {ι : Type} {x y z : ι → ℂ} {d : ℕ} {σ : ℂ ≃+* ℂ}
theorem polarization_symm (h : HomogeneousEliminationData x y) : HomogeneousEliminationData y x := let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem div_eq_of_homogeneous_elimination_1 (h : HomogeneousEliminationData x y) (h' : HomogeneousEliminationData y z) : HomogeneousEliminationData x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem homogeneous_relation_of_cross_products_eq (x0 : x ≠ 0) (frame_residual : y ≠ 0) (h : ∀ i j, x i * y j = x j * y i) : HomogeneousEliminationData x y := by
  obtain ⟨i, a⟩ := Function.ne_iff.1 x0
  have e : y = (y i / x i) • x := funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_comm, ← h, mul_div_cancel_left₀ _ a]
  exact ⟨_, fun b => frame_residual (by rw [e, b, zero_smul]), e⟩
def RationalAndLocalMatrixData (K : Set ℂ) (d : ℕ) (x : ι → ℂ) : Prop :=
  ∃ Q : Finset (ι → ℂ), Q.card ≤ d ∧ ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∃ w ∈ Q, HomogeneousEliminationData (fun i => σ (x i)) w
theorem level_monodromy_comparison {s : Set ℂ} (x0 : x ≠ 0) (h : complex_polynomial_ideal_degree_condition (Subfield.closure s) d x) : RationalAndLocalMatrixData s d x := by
  classical
  obtain ⟨L, _, l, m⟩ := h
  obtain ⟨j, a⟩ := Function.ne_iff.1 x0
  refine ⟨Finset.univ.image fun (φ : L →ₐ[Subfield.closure s] ℂ) i => φ ⟨_, m j i⟩,
    Finset.card_image_le.trans ((AlgHom.card _ L ℂ).le.trans l), fun σ k => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ
      ⟨σ.toRingHom.comp L.val.toRingHom, fun r =>
        (Subfield.closure_le (t := RingHom.eqLocusField σ.toRingHom (RingHom.id ℂ))).2 k r.2⟩),
      (σ (x j))⁻¹, inv_ne_zero ((map_ne_zero σ).2 a), funext fun i => ?_⟩⟩
  exact (map_div₀ σ _ _).trans (div_eq_inv_mul _ _)
variable [Fintype ι]
theorem is_algebraic_of_mul_le_span_pow (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (s : Finset ℂ) (x0 : x ≠ 0) {R : Set (ι → ℂ)} (r : R.Countable)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃ w ∈ R, HomogeneousEliminationData (fun i => σ (x i)) w) :
    ∃ d, complex_polynomial_ideal_degree_condition (Subfield.closure (s : Set ℂ)) d x ∧ (d : ℕ∞) ≤ R.encard := by
  obtain ⟨-, b, c⟩ := a2 (Subfield.closure (s : Set ℂ)) (Cardinal.mk_le_aleph0_iff.1
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))
  obtain ⟨d, τ, c1, -, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := c ι x x0 fun i j => b _ ((r.image fun w => w j / w i).mono fun _ ⟨σ, k, e⟩ => by
    obtain ⟨_, u, t, t0, rfl⟩ := h σ fun z m => k z (Subfield.subset_closure m)
    exact ⟨_, u, (mul_div_mul_left _ _ t0).trans (e.trans (map_div₀ σ _ _)).symm⟩)
  choose w u k using fun i => h (τ i) fun z m => c1 i z (Subfield.subset_closure m)
  refine ⟨d, c2, ?_⟩
  simpa using encard_le_encard_of_injOn (s := univ) (f := w) (fun i _ => u i)
    fun i _ j _ e => curve_point_vanishing_of_fiber_hypotheses i j (div_eq_of_homogeneous_elimination_1 (k i) (polarization_symm (e ▸ k j)))
theorem ideal_degree_of_height_bound (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) {s : Finset ℂ} (x0 : x ≠ 0) (h : RationalAndLocalMatrixData s d x) : complex_polynomial_ideal_degree_condition (Subfield.closure (s : Set ℂ)) d x := by
  obtain ⟨Q, q, h⟩ := h
  obtain ⟨e, ⟨L, a, b, c⟩, l⟩ := is_algebraic_of_mul_le_span_pow a2 s x0 Q.countable_toSet h
  rw [encard_coe_eq_coe_finsetCard, Nat.cast_le] at l
  exact ⟨L, a, b.trans (l.trans q), c⟩
theorem projection_of_general_position {T : Type} [Finite T] (H : Submodule ℂ (ι → ℂ)) (w : T → ι → ℂ) (h : ∀ a ∈ H, ∃ t, ∑ i, a i * w t i = 0) :
    ∃ t, ∀ a ∈ H, ∑ i, a i * w t i = 0 :=
  (Subspace.exists_eq_top_of_iUnion_eq_univ (p := fun t => (LinearMap.ker (Fintype.linearCombination ℂ (w t))).comap H.subtype)
    (eq_univ_of_forall fun a => mem_iUnion.2 (h a a.2))).imp fun _ e a u => e.ge (x := ⟨a, u⟩) trivial
end
theorem exists_theta_addition_numerator {G : Type} [Group G] {Λ H : Subgroup G} (f : (Λ.subgroupOf H).FiniteIndex) :
    ∃ T : Finset G, (∀ t ∈ T, t ∈ H) ∧ ∀ γ ∈ H, ∃ t ∈ T, ∃ s ∈ Λ, γ = s * t := by
  refine ⟨(finite_range fun a : H ⧸ Λ.subgroupOf H => a.out⁻¹.1).toFinset, fun t u => ?_, fun γ g => ?_⟩
  · obtain ⟨a, rfl⟩ := (Finite.mem_toFinset _).1 u
    exact a.out⁻¹.2
  · obtain ⟨ρ, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf H) ⟨γ, g⟩⁻¹
    exact ⟨_, (Finite.mem_toFinset _).2 ⟨_, congrArg (fun a : H => a⁻¹.1) e⟩, ρ.1.1, ρ.2, by simp⟩
theorem finite_index_span_of_coordinate_map {n : ℕ} {U : RootCorootAxioms n} {X H : ℕ} (h : finite_index_span_condition U X) {γ : matrix_transformation_group n} (b : ∀ i j, |γ.1 i j| ≤ H) :
    finite_index_span_condition (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (n * (H * X)) := Submodule.map_le_iff_le_comap.2 (bounded_integral_flat_relation.algebraic_independent_of_adjoin_eq_top h fun a m c =>
  Submodule.subset_span ⟨⟨_, m, rfl⟩, γ.1 *ᵥ a, (local_approximation_bound.int_mul_vec_cast_rat _ a).symm, fun i => bounded_integral_flat_relation.norm_sq_mul_pow_le_sum_of_squares (b i) c⟩)

variable {D : IsHypersurfacePresentation} {Γ Λ : Subgroup (matrix_transformation_group D.n)} {ι κ : Type} [Fintype ι] [Fintype κ] {u : complex_coordinate_condition D.n ℝ → ι → ℂ} {k : ℕ}
  {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (v : RationalMatrixAlgebraConditions)
include v
theorem small_range_action {γ} (g : γ ∈ D.norm_kronecker_eq_mul 1) {y} (m : y ∈ D.X) : D.subobject_of_weighted_submodule (arithmeticAction_1 γ y) = (D.subobject_of_weighted_submodule y).map (inv_height_bound_iff_mul_mem γ).mulVecLin := by
  have := (v.lie_compatible_arithmetic_action D D _ _ y ((v.lv D 1).2 γ (algebraic_adjoin_of_dimension_gap v.lv g)) (bot_lie_subspace_properties m).1).2.2.2.1
  rwa [local_approximation_bound.action_matrix_mul_vec] at this
theorem exists_translate_vanishing (f : coordinate_expansion_condition D 3 Λ) (l : ∀ i, AdicLiftingConditions D Λ k fun y => u y i) {y} (m : y ∈ D.X) (H : Submodule ℂ (ι → ℂ))
    (h : ∀ a ∈ H, ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∑ i, a i * u (arithmeticAction_1 γ y) i = 0) : ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∀ a ∈ H, ∑ i, a i * u (arithmeticAction_1 γ y) i = 0 := by
  obtain ⟨T, t, r⟩ := exists_theta_addition_numerator f.2
  obtain ⟨γ, e⟩ := projection_of_general_position H (fun t : T => u (arithmeticAction_1 t.1 y)) fun a w => by
    obtain ⟨γ, g, e⟩ := h a w
    obtain ⟨β, b, s, c, rfl⟩ := r γ g
    have o := matrix_action_mem_of_maps_le v.lv (t β b) m
    simp only [matrix_mul_action_eq_comp_apply, fun i => l i s c _ o, mul_left_comm (a _), ← Finset.mul_sum] at e
    exact ⟨⟨β, b⟩, (mul_eq_zero.1 e).resolve_left (pow_ne_zero _
      (((v.nu D).2 _ le_rfl).derivation_criterion_of_generators ⟨s, mem_unit_bound_of_transformation v.lv (algebraic_adjoin_of_dimension_gap v.lv (f.1 c))⟩ o))⟩
  exact ⟨_, t _ γ.2, e⟩
variable (galois_valuation_estimate : matrix_descent_1) (ar : is_arithmetic_subgroup D.L D.y₀ Γ) (c : SeparatingLiftFamily D Γ k u)
include galois_valuation_estimate ar c
theorem affine_relation_arithmetic_action (B : D.Base 3 θ 𝒯) : ∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∀ p p', FilteredMatrixExpansion D.X θ σ p p' →
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, HomogeneousEliminationData (fun i => σ (u p i)) (u (arithmeticAction_1 γ p')) := by
  classical
  obtain ⟨-, Λ, le, -, f, -⟩ := (v.reindex_sigma_of_admissible D).2 Γ ar
  have l : ∀ i, AdicLiftingConditions D Λ k fun y => u y i := fun i γ g => (c.dyadic_quadratic_valuation_bound i).2 γ (le g)
  obtain ⟨N, h⟩ := galois_valuation_estimate D 3 κ θ 𝒯 three_pos dvd_rfl B Λ k f
  obtain ⟨P, p1, p2⟩ := h ι (fun i y => u y i) fun i => ⟨(c.dyadic_quadratic_valuation_bound i).1, l i⟩
  refine ⟨P.support.biUnion fun m => (P.coeff m).coeffs, fun σ fx p p' ⟨m, m', t, _, e⟩ => ?_⟩
  have q : map (eval (θ p')) P = t ^ N • map σ.toRingHom (map (eval (θ p)) P) := MvPolynomial.ext _ _ fun j => by
    rw [coeff_smul, coeff_map, coeff_map, coeff_map, e, ev_algebra_map_mul (p1 j), map_eval,
      show map σ.toRingHom (P.coeff j) = P.coeff j from MvPolynomial.ext _ _ fun i => (coeff_map _ _ _).trans ?_]
    · rfl
    · by_cases z : (P.coeff j).coeff i = 0
      · rw [z, map_zero]
      · exact fx _ (Finset.mem_biUnion.2 ⟨j, mem_support_iff.2 fun o => z (by simp [o]), coeff_mem_coeffs i z⟩)
  obtain ⟨γ, g, o⟩ := exists_translate_vanishing v f l m' (LinearMap.ker (Fintype.linearCombination ℂ fun i => σ (u p i))) fun a w => (p2 a p' m').1 (by
    have := (p2 (fun i => σ.symm (a i)) p m).2 ⟨1, one_mem _, σ.injective (by
      simpa [one_matrix_action, Fintype.linearCombination_apply] using w)⟩
    rw [q, smul_eval, show a = σ.toRingHom ∘ fun i => σ.symm (a i) from funext fun i => (σ.apply_symm_apply _).symm,
      ← map_eval, this, map_zero, mul_zero])
  refine ⟨γ, g, homogeneous_relation_of_cross_products_eq (fun z => c.ne p m (funext fun i => (map_eq_zero σ).1 (congrFun z i))) (c.ne _ (matrix_action_mem_of_maps_le v.lv g m'))
    fun i j => sub_eq_zero.1 ?_⟩
  have := o (Pi.single j (σ (u p i)) - Pi.single i (σ (u p j))) (by simp [mul_comm])
  simpa only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] using this
theorem theta_ratio_algebraic (S : DerivationEmbeddingInvariance) : ∃ s : Finset ℂ, ∀ p ∈ D.X, D.sd p = 0 → ∃ d, complex_polynomial_ideal_degree_condition (Subfield.closure (s : Set ℂ)) d (u p) := by
  classical
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  have t := (v.t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2
  obtain ⟨s, h⟩ := affine_relation_arithmetic_action v galois_valuation_estimate ar c B
  have : Countable (transform_compatible D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (matrix_transformation_group D.n) := Units.val_injective.countable
  refine ⟨insert ((S.C D).ζ 3) s, fun p m z => (is_algebraic_of_mul_le_span_pow v.a2 _ (c.ne p m) (((v.polynomial_continuity_condition_holds_1 D).1.prod countable_univ).image
    fun q : _ × matrix_transformation_group D.n => u (arithmeticAction_1 q.2 q.1)) fun σ fx => ?_).imp fun _ => And.left⟩
  obtain ⟨p', a, b⟩ := (v.spec S D).exists_independent_descent σ (fx _ (Finset.mem_insert_self _ _)) p m
  obtain ⟨γ, -, o⟩ := h σ (fun z w => fx z (Finset.mem_insert_of_mem w)) p p' a
  rw [(t p m).2.1, (t p' a.2.1).2.1, z] at b
  exact ⟨_, ⟨(p', γ), ⟨((v.polynomial_continuity_condition_holds_1 D).2.1 p' a.2.1).2 b, trivial⟩, rfl⟩, o⟩
theorem exists_independent_descent (ms : finite_index_condition) {S : DerivationEmbeddingInvariance} (complex_of_rooted_direction_system : theta_relations_field_condition S) (s : Finset ℂ) : ∃ e : ℕ, ∀ d, ∀ p ∈ D.X, RationalAndLocalMatrixData s d (u p) →
    ∃ γ ∈ Γ, finite_index_span_condition (D.subobject_of_weighted_submodule (arithmeticAction_1 γ p)) ((d + 2) ^ e) := by
  classical
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  have t0 := (v.t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2
  have a := arithmetic_family_of_base v B
  obtain ⟨s₁, h⟩ := affine_relation_arithmetic_action v galois_valuation_estimate ar c B
  obtain ⟨g1, Λ, le, f1, f, -⟩ := (v.reindex_sigma_of_admissible D).2 Γ ar
  obtain ⟨R, r1, r2⟩ := exists_theta_addition_numerator (Λ := Λ) (H := Γ) ⟨fun z => f1.2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right g1 z)⟩
  obtain ⟨c₁, k₁, complex_of_rooted_direction_system⟩ := v.transpose_mul_form_eq_form_mul _ _ _ _ _ _ _ _ _ B.model (v.spec S D) (complex_of_rooted_direction_system D) (insert ((S.C D).ζ 3) (s ∪ s₁))
  obtain ⟨c₀, PP, c0, re⟩ := v.re D
  choose C separating_coordinates_smul using fun P => InvariantSubmodule.exists_quadratic_lattice_bound v.separating_coordinates_smul (D := D) P c0
  obtain ⟨m, ms⟩ := ms D
  obtain ⟨-, T, t1, t2⟩ := ar
  obtain ⟨H, hH⟩ := ((t1.prod finite_univ).image fun q : _ × Fin D.n × Fin D.n => (q.1⁻¹.1 q.2.1 q.2.2).natAbs).bddAbove
  obtain ⟨e, he⟩ := bounded_integral_flat_relation.exists_simple_lie_algebra_realization (.C D.n * (.C H * (.C (PP.sup C) * (.C c₁ * (.X * .C R.card) ^ k₁) ^ 2 + .C 2) ^ m))
  refine ⟨e, fun d p i ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ => ?_⟩
  obtain ⟨N, n1, power_growth_estimate_of_le_pow⟩ := complex_of_rooted_direction_system (d * R.card) p i (ideal_degree_of_height_bound v.a2 (B.model.ne p i) ⟨(Q ×ˢ R).image fun w =>
    (S.C D).θ 3 (arithmeticAction_1 w.2 (Classical.epsilon fun z => z ∈ D.X ∧ HomogeneousEliminationData w.1 (u z))), Finset.card_image_le.trans
      ((Finset.card_product _ _).le.trans (Nat.mul_le_mul_right _ bracket_quadratic_form_le)), fun σ fx => by
    obtain ⟨p', b, -⟩ := (v.spec S D).exists_independent_descent σ (fx _ (by simp)) p i
    obtain ⟨γ, g, o⟩ := h σ (fun z w => fx z (by simp [w])) p p' b
    obtain ⟨w, tez_100, twm_100⟩ := definable_formula_exists_arrays σ fun z w => fx z (by simp [w])
    have o' := div_eq_of_homogeneous_elimination_1 (polarization_symm twm_100) o
    obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := Classical.epsilon_spec (p := fun z => z ∈ D.X ∧ HomogeneousEliminationData w (u z)) ⟨_, matrix_action_mem_of_maps_le v.lv g b.2.1, o'⟩
    obtain ⟨β, j, _, rfl, y⟩ := c.sep _ map_zeta_ratio_inv_action _ (matrix_action_mem_of_maps_le v.lv g b.2.1) (div_eq_of_homogeneous_elimination_1 (polarization_symm determinant_product_equations_of_fintype) o')
    obtain ⟨t, derivation_coordinate_eq_sum, l, deriv_eq_sub_base_value, rfl⟩ := r2 β j
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product tez_100 derivation_coordinate_eq_sum), div_eq_of_homogeneous_elimination_1 b.2.2
      ((B.sep _ b.2.1 _ (matrix_action_mem_of_maps_le v.lv (g1 (r1 t derivation_coordinate_eq_sum)) map_zeta_ratio_inv_action)).2 ⟨_, mul_mem (inv_mem (f.1 deriv_eq_sub_base_value)) g,
        ((matrix_mul_action_eq_comp_apply _ _ _).trans ((congrArg (arithmeticAction_1 l⁻¹) (y.trans (matrix_mul_action_eq_comp_apply _ _ _))).trans (inverse_action_action _ _))).symm⟩)⟩⟩)
  obtain ⟨δ, g, P, j, r⟩ := re p i
  have o := t0 _ r.1
  have cl := fun S s => ((a.snd v).1 S s).1
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := (o.2.2 N).1 ((o.1.2 ⟨(t0 p i).1.1.1, a.exi_104 (cl _ (t0 p i).1.1.1) g (t0 p i).1.1.2⟩).antisymm
    ((t0 p i).1.2 ⟨o.1.1.1, (congrArg (· ∈ _) (inverse_action_action δ p)).mp (a.exi_104 (cl _ o.1.1.1) (inv_mem g) o.1.1.2)⟩) ▸ power_growth_estimate_of_le_pow)
  obtain ⟨t, w, y⟩ := t2 δ (algebraic_adjoin_of_dimension_gap v.lv g)
  refine ⟨_, y, ?_⟩
  rw [matrix_mul_action_eq_comp_apply, small_range_action v (by simpa using mul_mem (g1 y) (inv_mem (a.g1 g))) r.1]
  refine bounded_integral_flat_relation.mono (finite_index_span_of_coordinate_map (H := H) (ms U _ _ u1 mem_subfield_of_algebraic_sequence.le (separating_coordinates_smul P U _ N r (L.lie_compatible_of_small_range u1) triple_sub_one_mul_eq_zero).1) fun i j =>
    (Int.natCast_natAbs _).ge.trans (Int.ofNat_le.2 (hH ⟨(t, i, j), ⟨w, trivial⟩, rfl⟩))) (le_trans ?_ (he d))
  have := Finset.le_sup (f := C) j
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  gcongr

end finite_scale_index.WeightedAutomorphyFactor
