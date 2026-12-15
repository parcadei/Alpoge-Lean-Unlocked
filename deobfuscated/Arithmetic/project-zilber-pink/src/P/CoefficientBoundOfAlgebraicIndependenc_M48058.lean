import P.BlockMatrixCommutatorEq_M23711
import P.DifferentialHeightData_M91580
import P.ConjugateProjectorIntertwining_M42012
import P.MemOfCoordinateExtension_M95504
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.IntegralValuations.MatrixDifferentiation_3
open Matrix Set finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators
variable {D : IsHypersurfacePresentation} {T : CompatibleLevelOperators} (o : ProjectiveRealization T D) {y : complex_coordinate_condition D.n ℝ} {f : T.R} {j : ℕ}

theorem trace_one_ne_zero_of_finite_extension (y : complex_coordinate_condition D.n ℝ) : integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (1 : transform_compatible D.n ℚ) y = y := (congrArg (· *ᵥ y) trace_ratio_one).trans (one_mulVec y)
theorem differentiable_sub_of_equal_dbar (h : T.ideal_tuple_condition j f) : D.DifferentiablePointGerm fun y => T.ev (o.sec y) f := by
  obtain ⟨A, a, b⟩ := T.exists_finite_valuation_neighborhood f
  obtain ⟨M, m, c⟩ := (o.op A).1 a
  exact ((o.exists_valuation_comparison_family M j _ m).2 ⟨1, 1, fun _ => f, fun _ => ⟨h, fun g γ u e => b g (c g γ u e)⟩, fun y _ => by simp⟩).1.1
theorem coefficient_bound_of_algebraic_independence (h : T.ideal_tuple_condition j f) (s : ℂˣ) (x) : T.ev (s • x) f = s.1 ^ j * T.ev x f := h s x
theorem lie_action_mem (x) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem frame_pairing_smul (s : ℂˣ) (x) : o.pr (s • x) = o.pr x := ((o.im.2 _ _).2 ⟨s, rfl⟩).symm
theorem analytic_regularity_of_matrix_identities (x) : ∃ s : ℂˣ, x = s • o.sec (o.pr x) := (o.im.2 _ _).1 (o.sc _ (lie_action_mem o x)).1
theorem section_ne_zero_of_interpolation (m : T.PadicComplexRealization) {x} {s : ℂ} {w : m.κ → ℂ} (h : ∀ i, T.ev x (m.z i) = s * w i) : s ≠ 0 := fun z =>
  (m.scalar_eq_zero_of_tangent_relation x).choose_spec.1 (by rw [map_mul, h, z, zero_mul, zero_mul])

section
variable {R : Type} [Field R] {x : complex_coordinate_condition D.n R}
variable (D) in
def PermutationTripleEncoding (x : complex_coordinate_condition D.n R) : transform_compatible D.n R := (1 - ad D.L R x)⁻¹ * (1 + ad D.L R x)
variable (D) in
def characteristic_locus (R : Type) [Field R] : Set (complex_coordinate_condition D.n R) := {x | (1 - ad D.L R x).det * (1 + ad D.L R x).det ≠ 0}
theorem neg_mem_characteristic_locus (h : x ∈ characteristic_locus D R) : -x ∈ characteristic_locus D R := by
  rwa [characteristic_locus, mem_setOf, ad_neg_2, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
theorem commute_inv_one_sub_ad (h : x ∈ characteristic_locus D R) {w : transform_compatible D.n R} (c : Commute (ad D.L R x) w) : Commute (1 - ad D.L R x)⁻¹ w := by
  have u := (left_ne_zero_of_mul h).isUnit
  have := congrArg (fun M => (1 - ad D.L R x)⁻¹ * M * (1 - ad D.L R x)⁻¹) ((Commute.one_left w).sub_left c).eq
  simp only [← mul_assoc, nonsing_inv_mul _ u, one_mul] at this
  rw [mul_assoc, mul_nonsing_inv _ u, mul_one] at this
  exact this.symm
theorem transform_mul_neg (h : x ∈ characteristic_locus D R) : PermutationTripleEncoding D x * PermutationTripleEncoding D (-x) = 1 := by
  rw [PermutationTripleEncoding, PermutationTripleEncoding, ad_neg_2, sub_neg_eq_add, ← sub_eq_add_neg, mul_assoc, mul_nonsing_inv_cancel_left _ _ (right_ne_zero_of_mul h).isUnit,
    nonsing_inv_mul _ (left_ne_zero_of_mul h).isUnit]
theorem cayley_lie_automorphism {𝔱} (ρ : ArithmeticProjectorData D 𝔱) (φ : R →+* ℂ) (h : x ∈ characteristic_locus D R) : L.SurjectiveParabolicLieEndomorphism D.L (PermutationTripleEncoding D x) := fun u => ext_iff_mulVec.2 fun v => by
  have n := (left_ne_zero_of_mul h).isUnit
  have e : ∀ w, PermutationTripleEncoding D x *ᵥ (1 - ad D.L R x) *ᵥ w = (1 + ad D.L R x) *ᵥ w := fun w => by
    rw [PermutationTripleEncoding, (commute_inv_one_sub_ad h ((Commute.one_right _).add_right (.refl _))).eq, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ n]
  have s : ∀ w, ∃ w', (1 - ad D.L R x) *ᵥ w' = w := fun w => ⟨_⁻¹ *ᵥ w, by rw [mulVec_mulVec, mul_nonsing_inv _ n, one_mulVec]⟩
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (s u) (s v)
  have z : ad D.L R x *ᵥ ad D.L R (ad D.L R x *ᵥ u) *ᵥ ad D.L R x *ᵥ v = 0 := funext fun i => (map_eq_zero φ).1 (by
    have := InvariantTensorStabilizer.matrix_lift_compatibility (e := ρ.e) ρ.wt (φ ∘ x) (φ ∘ u) (φ ∘ v)
    simp only [finite_family_element.map_commutator_expansion] at this
    exact congrFun this i)
  have t : (1 + ad D.L R x) *ᵥ ad D.L R ((1 - ad D.L R x) *ᵥ u) *ᵥ (1 - ad D.L R x) *ᵥ v =
      (1 - ad D.L R x) *ᵥ ad D.L R ((1 + ad D.L R x) *ᵥ u) *ᵥ (1 + ad D.L R x) *ᵥ v := by
    simp only [add_mulVec, sub_mulVec, one_mulVec, ad_add_3, ad_sub_1, mulVec_add, mulVec_sub, z, exists_section_derivative_matrix (L := D.L) x u v]
    abel
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, e, PermutationTripleEncoding, ← mulVec_mulVec, t, mulVec_mulVec, nonsing_inv_mul _ n, one_mulVec]
end
theorem encoding_commutes_with_embedding {x : complex_coordinate_condition D.n ℚ} (h : cartier_operator_of_perfect_field x ∈ characteristic_locus D ℝ) : x ∈ characteristic_locus D ℚ ∧ exists_positive_trace_ratio (PermutationTripleEncoding D x) = PermutationTripleEncoding D (cartier_operator_of_perfect_field x) := by
  have a : 1 - ad D.L ℝ (cartier_operator_of_perfect_field x) = (Rat.castHom ℝ).mapMatrix (1 - ad D.L ℚ x) := by rw [map_sub, map_one, ad_rat_cast_2]; rfl
  have b : 1 + ad D.L ℝ (cartier_operator_of_perfect_field x) = (Rat.castHom ℝ).mapMatrix (1 + ad D.L ℚ x) := by rw [map_add, map_one, ad_rat_cast_2]; rfl
  have c : x ∈ characteristic_locus D ℚ := fun z => h (by rw [a, b, ← RingHom.map_det, ← RingHom.map_det, ← map_mul, z, map_zero])
  refine ⟨c, ?_⟩
  rw [PermutationTripleEncoding, PermutationTripleEncoding, a, b, inv_eq_left_inv ((map_mul (Rat.castHom ℝ).mapMatrix (1 - ad D.L ℚ x)⁻¹ _).symm.trans (by
    rw [nonsing_inv_mul _ (left_ne_zero_of_mul c).isUnit, map_one])), ← map_mul]
  rfl
theorem continuous_ad : Continuous (ad D.L ℝ) := (finite_family_element.matrix_to_derivation_polynomial D.L ℝ).continuous_of_finiteDimensional
theorem continuous_on_encoding_mul_vec (y : complex_coordinate_condition D.n ℝ) : ContinuousOn (fun x => PermutationTripleEncoding D x *ᵥ y) (characteristic_locus D ℝ) := by
  simp only [PermutationTripleEncoding, inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, smul_mulVec]
  exact ((continuous_const.sub continuous_ad).matrix_det.continuousOn.inv₀ fun x h => left_ne_zero_of_mul h).smul
    (((continuous_const.sub continuous_ad).matrix_adjugate.matrix_mul (continuous_const.add continuous_ad)).matrix_mulVec
      continuous_const).continuousOn
theorem imaginary_eigenvector_eq_zero_of_kernel : (0 : complex_coordinate_condition D.n ℝ) ∈ connectedComponentIn (characteristic_locus D ℝ) 0 := mem_connectedComponentIn (by simp [characteristic_locus, ad_zero_2])
theorem connected_component_action_mem {𝔱} (ρ : ArithmeticProjectorData D 𝔱) (h : y ∈ D.X) {x} (a : x ∈ connectedComponentIn (characteristic_locus D ℝ) 0) : PermutationTripleEncoding D x *ᵥ y ∈ D.X :=
  have s := connectedComponentIn_subset (characteristic_locus D ℝ) 0
  (connectedComponentIn_eq h).ge ((isPreconnected_connectedComponentIn.image _ ((continuous_on_encoding_mul_vec y).mono s)).subset_connectedComponentIn
    (F := homogeneous_system_of_integral_extension D.L) ⟨0, imaginary_eigenvector_eq_zero_of_kernel, by simp [PermutationTripleEncoding, ad_zero_2]⟩ (image_subset_iff.2 fun x b => SurjectiveParabolicLieEndomorphism.homogeneous_system_of_integral_extension (cayley_lie_automorphism ρ Complex.ofRealHom (s b)) (transform_mul_neg (s b))
      (connectedComponentIn_subset _ _ h)) ⟨x, a, rfl⟩)
theorem neg_mem_zero_component {x} (a : x ∈ connectedComponentIn (characteristic_locus D ℝ) 0) : -x ∈ connectedComponentIn (characteristic_locus D ℝ) 0 :=
  (isPreconnected_connectedComponentIn.image _ continuous_neg.continuousOn).subset_connectedComponentIn (F := characteristic_locus D ℝ)
    ⟨0, imaginary_eigenvector_eq_zero_of_kernel, neg_zero⟩ (image_subset_iff.2 fun _ b => neg_mem_characteristic_locus (connectedComponentIn_subset _ _ b)) ⟨_, a, rfl⟩
theorem weighted_pullback_of_permutation {𝔱} (ρ : ArithmeticProjectorData D 𝔱) {x} (a : cartier_operator_of_perfect_field x ∈ connectedComponentIn (characteristic_locus D ℝ) 0) : ∃ d, integral_matrix_polynomial_bound.WeightedPullbackData D D d (PermutationTripleEncoding D x) := by
  have s := connectedComponentIn_subset (characteristic_locus D ℝ) 0
  have h : ∀ x, cartier_operator_of_perfect_field x ∈ connectedComponentIn (characteristic_locus D ℝ) 0 → D.Hom D (PermutationTripleEncoding D x) := fun x a =>
    ⟨cayley_lie_automorphism ρ (Rat.castHom ℂ) (encoding_commutes_with_embedding (s a)).1, fun y b => (congrArg (· *ᵥ y ∈ D.X) (encoding_commutes_with_embedding (s a)).2).mpr (connected_component_action_mem ρ b a)⟩
  have i := transform_mul_neg (encoding_commutes_with_embedding (s a)).1
  have k : ∀ (t : ℚ) (d : ℕ), t.den ∣ d → (d * t).den = 1 := by
    rintro t _ ⟨s, rfl⟩
    rw [Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  refine ⟨∏ q : _ × _, (PermutationTripleEncoding D x q.1 q.2).den * (PermutationTripleEncoding D (-x) q.2 q.1).den, Finset.prod_pos fun q _ =>
    mul_pos (Rat.den_pos _) (Rat.den_pos _), h x a, _, h (-x) (mem_of_eq_of_mem (funext fun _ => Rat.cast_neg _) (neg_mem_zero_component a)),
      mul_eq_one_comm.1 i, i, fun i j => ?_⟩
  have := Finset.dvd_prod_of_mem (fun q : _ × _ => (PermutationTripleEncoding D x q.1 q.2).den * (PermutationTripleEncoding D (-x) q.2 q.1).den) (Finset.mem_univ (i, j))
  exact ⟨k _ _ ((dvd_mul_right _ _).trans this), k _ _ ((dvd_mul_left _ _).trans this)⟩

theorem subring_contains_differential_values (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (hc : Lie.bounded_convex_lie_chart_laws) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (polynomial_elimination_of_local_criteria : F.polynomial_elimination_condition_11) (ho : RationalBoxApproximation.analytic_differential_condition_7) : scale_intermediate_field_valuation_condition := fun D 𝔱 ρ C M T o m ⟨b, _⟩ M0 lie_word_functional_list is => by
  have frame_residual := b.1.1
  have mt : D.subobject_of_weighted_submodule D.y₀ ≤ 𝔱 := sInf_le b.1.2
  obtain ⟨a, e, v, -⟩ := is.exists_veronese_factorization
  obtain ⟨s, v⟩ := v (o.sec D.y₀)
  rw [trace_one_ne_zero_of_finite_extension, (o.sc _ frame_residual).1] at v
  obtain ⟨k, com_109 : C.θ M D.y₀ k ≠ 0⟩ := Function.ne_iff.1 ((C.base M M0 lie_word_functional_list).1.model.ne _ frame_residual)
  have p := (frame_pairing_smul o (Units.mk0 _ (mul_ne_zero (section_ne_zero_of_interpolation m v) (pow_ne_zero (a + 1) com_109)))⁻¹ _).trans (o.sc _ frame_residual).1
  refine ⟨_, p, fun i => ?_, fun d f transfer_definable_iff_from_distinguished_model h => by_contra fun pair_eq_code_of_equality => ?_⟩
  · refine (congrArg (· ∈ Alg_100) ?_).mp (prod_mem (t := Finset.univ) fun j _ => fib_100.int_102.theta_ratio_algebraic a2 polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria C M0 lie_word_functional_list
      ⟨frame_residual, Submodule.span_eq_bot.2 (by rintro _ ⟨u, d, w, f, rfl⟩; exact (b.2.1 u).1 (mt d) w (mt f))⟩ (e i j) k)
    have := section_ne_zero_of_interpolation m v
    rw [coefficient_bound_of_algebraic_independence (m.map_zeta_ratio_inv_action i), v, Finset.prod_div_distrib]
    simp
    field_simp
  generalize (_ : ℂˣ) • o.sec D.y₀ = x at p h
  have exists_subst_hom_preserving_constant := connectedComponentIn_subset (characteristic_locus D ℝ) 0
  have z := EqOn.of_subset_closure (f := fun u => T.ev (o.sec (PermutationTripleEncoding D u *ᵥ D.y₀)) f) (g := fun _ => 0)
    (s := connectedComponentIn (characteristic_locus D ℝ) 0 ∩ range cartier_operator_of_perfect_field) (by
    rintro _ ⟨u, w, rfl⟩
    obtain ⟨g, q⟩ := (o.inj.2 _).2 (weighted_pullback_of_permutation ρ u)
    have c : Commute (ad D.L ℚ w) (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le ρ.ω) := Commute.sum_left _ _ _ fun i _ => Commute.smul_left (by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (ρ.exists_common_valuation_denominator.2.1 (Pi.single i 1))
      rw [map_mul, map_mul, show ad D.L ℤ (Pi.single i 1) = D.L.c i by simp [ad, Pi.single_apply]; rfl] at this
      exact this.symm) _
    have := h g (q ▸ (commute_inv_one_sub_ad (encoding_commutes_with_embedding (exists_subst_hom_preserving_constant u)).1 c).mul_left ((Commute.one_left _).add_left c))
    obtain ⟨r, t⟩ := analytic_regularity_of_matrix_identities o (g • x)
    rw [t, coefficient_bound_of_algebraic_independence transfer_definable_iff_from_distinguished_model, o.eqv, p, q, show integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (PermutationTripleEncoding D w) D.y₀ = _ from congrArg (· *ᵥ D.y₀) (encoding_commutes_with_embedding (exists_subst_hom_preserving_constant u)).2] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ r.ne_zero))
    ((((ho D).2.1 _ (differentiable_sub_of_equal_dbar o transfer_definable_iff_from_distinguished_model)).1).comp ((continuous_on_encoding_mul_vec _).mono exists_subst_hom_preserving_constant) fun u => connected_component_action_mem ρ frame_residual) continuousOn_const inter_subset_left
    (Dense.open_subset_closure_inter (s := range cartier_operator_of_perfect_field) (DenseRange.piMap fun _ => Rat.denseRange_cast) (IsOpen.connectedComponentIn (F := characteristic_locus D ℝ)
      (isOpen_ne_fun ((continuous_const.sub continuous_ad).matrix_det.mul (continuous_const.add continuous_ad).matrix_det) continuous_const)))
  refine (T.ind {f} (LinearIndepOn.singleton pair_eq_code_of_equality)).ne_zero (mem_singleton f) (funext fun x => ?_)
  obtain ⟨h1, h2, -⟩ := hc _ _ _ D.mem
  obtain ⟨r, t⟩ := analytic_regularity_of_matrix_identities o x
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := h1.surjOn (lie_action_mem o x)
  show T.ev x f = 0
  rw [t, coefficient_bound_of_algebraic_independence transfer_definable_iff_from_distinguished_model, ← mem_subfield_of_algebraic_sequence]
  refine mul_eq_zero_of_right _ (z (h2.isPreconnected.subset_connectedComponentIn ⟨zero_mem _, ?_⟩ (fun w q => ?_) u1))
  · rw [ad_zero_2, sq, mul_zero, sub_zero, mul_one]; exact D.mem.2
  · have := q.2.det_pos.ne'
    rw [show 1 - ad D.L ℝ w ^ 2 = (1 - ad D.L ℝ w) * (1 + ad D.L ℝ w) by noncomm_ring, det_mul, det_mul] at this
    exact right_ne_zero_of_mul this
end finite_scale_index.IntegralValuations.MatrixDifferentiation_3
