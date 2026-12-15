import P.ExistsUniformLocalOscillationBound_M88074

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix finite_scale_index.L finite_scale_index.indexed_polynomial_row finite_scale_index.E finite_scale_index.E.ArithmeticCoordinates_2 finite_scale_index.Top.U Module NumberField
open finite_scale_index.fib_100 (InvolutionPreservingRepresentation integer_matrix_map_injective int_mul_vec_cast_rat)
open W (bounded_presentation_embedding aeval_eq_zero_iff_of_prime_relation valuative_differential_condition)
variable {F : Type} [Field F] [NumberField F] {D₀ D : IsHypersurfacePresentation}
structure IntegralFieldRealization (ι : ThetaOrbitSeparation D₀ D) (ω : F →+* transform_compatible D.n ℚ) (e : transform_compatible D₀.n F) (P : InvolutionPreservingRepresentation D₀.n D.n F) : Prop where
  cont_diff_at_smul_fderiv_apply : valuative_differential_condition D
  eval_eq_zero_of_aeval_eq_zero_of_indep : ∃ X, bounded_presentation_embedding D₀ D ι 1 X
  exists_common_valuation_denominator : Set.range ω = W.matrix_sequence_congruence D
  exists_kernel_vector_or_bounded_multiplier : ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ Submodule.span ℤ {v | ∃ (b : 𝓞 F) (x : complex_coordinate_condition D₀.n ℤ), v = ω b *ᵥ ι *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x}
  lt : IntegralLieBracketBasis D₀.L e P
  lie_hom_of_commutator : rectangular_matrix_condition D.L D₀.L P
  om : ∀ f, P * minpoly_eq_of_monic_irreducible F (ω f) = f • P
  io : P * minpoly_eq_of_monic_irreducible F ι = e
theorem mem_valuation_subring_of_monic [IsTotallyReal F] (s : valuative_differential_condition D₀) {ε : transform_compatible D₀.n F} (c : ε ∈ eval_two_relation_of_algebraic_coefficients D₀.L F) (id : ε * ε = ε) (ε0 : ε ≠ 0)
    (e2 : ∀ X ∈ eval_two_relation_of_algebraic_coefficients D₀.L F, ∃ t : F, X * ε = t • ε) : ∃ D ι ω P, IntegralFieldRealization (D := D) ι ω ε P := by
  obtain ⟨m, P, hm, h⟩ := exists_kernel_vector_or_bounded_multiplier c id
  obtain ⟨L', l⟩ := h.exists_simple_lie_retract
  obtain ⟨ω, hω⟩ := h.exists_integral_adjoint_separator
  obtain ⟨ι, hι⟩ := h.integer_matrix_extension_factor (k := D₀.n) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at hι
  have pt := fun y (p : y ∈ homogeneous_system_of_integral_extension D₀.L) => h.field_range_le_of_ratios_generate l hι p
  have gen : ∀ f x, P *ᵥ exists_homogeneous_polynomial_over_algebra F (ω f *ᵥ ArithmeticCoordinates_2.pairing_condition_of_abs_det_le ι *ᵥ x) = ε *ᵥ (f • exists_homogeneous_polynomial_over_algebra F x) := fun f x => by
    rw [← rat_matrix_mul_vec_scalar_extension, ← rat_matrix_mul_vec_scalar_extension, mulVec_mulVec, hω, mulVec_mulVec, Matrix.smul_mul, hι, smul_mulVec, mulVec_smul]
  have bounded_polynomial_projection : ∀ x w, P *ᵥ exists_homogeneous_polynomial_over_algebra F x = ε *ᵥ w → x = ∑ i, ω (w i) *ᵥ ArithmeticCoordinates_2.pairing_condition_of_abs_det_le ι *ᵥ Pi.single i 1 := fun x w q => h.eq_of_projected_substitution_eq (by
    rw [show exists_homogeneous_polynomial_over_algebra F (∑ i, ω (w i) *ᵥ ArithmeticCoordinates_2.pairing_condition_of_abs_det_le ι *ᵥ Pi.single i 1) = ∑ i, exists_homogeneous_polynomial_over_algebra F (ω (w i) *ᵥ ArithmeticCoordinates_2.pairing_condition_of_abs_det_le ι *ᵥ Pi.single i 1) from
      funext fun a => by simp only [exists_homogeneous_polynomial_over_algebra, Finset.sum_apply, Rat.cast_sum], mulVec_sum, q, congrArg ε.mulVec (pi_eq_sum_univ' w),
      mulVec_sum]
    simp only [gen, substitution_single_one])
  have dq := fun x => bounded_polynomial_projection x (P *ᵥ exists_homogeneous_polynomial_over_algebra F x) (by rw [mulVec_mulVec, h.exists_base_coordinates_of_galois_stable_line])
  have add_lt_of_lt_1 : ∀ x, P * minpoly_eq_of_monic_irreducible F (ad L' ℚ (ArithmeticCoordinates_2.pairing_condition_of_abs_det_le ι *ᵥ x)) = minpoly_eq_of_monic_irreducible F (ad D₀.L ℚ x) * P := fun x => by
    rw [← ad_base_change_1, l, ← rat_matrix_mul_vec_scalar_extension, mulVec_mulVec, hι, h.ad_projected_mul_eq, ad_base_change_1]
  have lie_hom_of_commutator : ∀ x, ArithmeticCoordinates_2.pairing_condition_of_abs_det_le ι * ad D₀.L ℚ x = ad L' ℚ (ArithmeticCoordinates_2.pairing_condition_of_abs_det_le ι *ᵥ x) * ArithmeticCoordinates_2.pairing_condition_of_abs_det_le ι := fun x => h.vec_mul_injective_mul_representation (by
    rw [map_rational_matrix_mul_1, map_rational_matrix_mul_1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, add_lt_of_lt_1, Matrix.mul_assoc _ P, hι, ← ad_base_change_1, chain_matrix_conditions_iff_descends.1 c])
  have ker := (s.2 (LinearMap.ker (ArithmeticCoordinates_2.pairing_condition_of_abs_det_le ι).mulVecLin) fun x y (e : ArithmeticCoordinates_2.pairing_condition_of_abs_det_le ι *ᵥ y = 0) => show ArithmeticCoordinates_2.pairing_condition_of_abs_det_le ι *ᵥ _ = 0 by
    rw [mulVec_mulVec, lie_hom_of_commutator, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t => ε0 (by
      rw [← hι, ext_iff_mulVec.2 fun v => (show ArithmeticCoordinates_2.pairing_condition_of_abs_det_le ι *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm,
        matrix_lift_zero, Matrix.mul_zero])
  have option_equiv_left_rename_some : ∀ f, ω f ∈ eval_two_relation_of_algebraic_coefficients L' ℚ := fun f => chain_matrix_conditions_iff_descends.2 fun z => h.vec_mul_injective_mul_representation (by
    rw [map_rational_matrix_mul_1, map_rational_matrix_mul_1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, ← ad_base_change_1, Matrix.smul_mul, l, Matrix.mul_assoc, hω, Matrix.mul_smul])
  have exists_common_valuation_denominator : ∀ ψ ∈ eval_two_relation_of_algebraic_coefficients L' ℚ, ∃ f, ω f = ψ := fun ψ a => by
    have b : P * minpoly_eq_of_monic_irreducible F (ψ * ArithmeticCoordinates_2.pairing_condition_of_abs_det_le ι) ∈ eval_two_relation_of_algebraic_coefficients D₀.L F := mem_of_commute_ad fun x => by
      rw [Matrix.mul_assoc, ← map_rational_matrix_mul_1, Matrix.mul_assoc, lie_hom_of_commutator, ← Matrix.mul_assoc ψ, chain_matrix_conditions_iff_descends.1 a, Matrix.mul_assoc, map_rational_matrix_mul_1,
        ← Matrix.mul_assoc, add_lt_of_lt_1, Matrix.mul_assoc]
    obtain ⟨t, q⟩ := e2 _ b
    rw [mul_comm_of_special_dimension D₀.mem b c, ← Matrix.mul_assoc, h.exists_base_coordinates_of_galois_stable_line, ← hι, ← Matrix.smul_mul, ← hω, Matrix.mul_assoc, ← map_rational_matrix_mul_1] at q
    refine ⟨t, ext_iff_mulVec.2 fun x => ?_⟩
    rw [dq x, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec _ ψ, mul_comm_of_special_dimension (pt _ D₀.mem) (option_equiv_left_rename_some t) (option_equiv_left_rename_some _), mul_comm_of_special_dimension (pt _ D₀.mem) a (option_equiv_left_rename_some _), ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ ψ, h.vec_mul_injective_mul_representation q, ← mulVec_mulVec]
  refine ⟨⟨m, L', _, pt _ D₀.mem⟩, ArithmeticCoordinates_2.pairing_condition_of_abs_det_le ι, ω, P, valuative_differential_of_division (fun z => s.1 ?_) fun a u z => ?_, ⟨(scaled_mul_mem_filtration L' ℤ).det.natAbs,
    ⟨1, one_pos, le_rfl, fun i k => (Rat.den_intCast _).dvd⟩, ?_, lie_hom_of_commutator, fun y a => maps_to_substitution_relations pt a, (Int.abs_eq_natAbs _).le,
      fun x _ => ?_⟩, Set.ext fun ψ => ⟨?_, fun a => exists_common_valuation_denominator ψ (chain_matrix_conditions_iff_descends.2 a)⟩, fun x => ?_, h, l, hω, hι⟩
  · have : D₀.y₀ ∈ derivation_residue_set ((⊥ : RootCorootAxioms m).comap (ArithmeticCoordinates_2.pairing_condition_of_abs_det_le ι).mulVecLin) := mem_residue_set_comap.2 ((show exists_positive_trace_ratio (ArithmeticCoordinates_2.pairing_condition_of_abs_det_le ι) *ᵥ D₀.y₀ = 0 from z) ▸ zero_mem _)
    rw [Submodule.comap_bot, ker] at this
    exact (mul_vec_mem_of_generators (W := ⊥)).2 (fun x a => by rw [(Submodule.mem_bot ℚ).1 a]; exact funext fun _ => Rat.cast_zero) this
  · obtain ⟨f, rfl⟩ := exists_common_valuation_denominator a u
    exact ⟨ω f⁻¹, by rw [← map_mul, mul_inv_cancel₀ fun q => z (by rw [q, map_zero]), map_one]⟩
  · exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ker)).trans (finrank_fin_fun ℚ)
  · rw [dq x]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, _, chain_matrix_conditions_iff_descends.1 (option_equiv_left_rename_some _), rfl⟩
  · rintro ⟨f, rfl⟩
    exact chain_matrix_conditions_iff_descends.1 (option_equiv_left_rename_some f)
  · obtain ⟨P₀, q⟩ := h.int
    rw [bounded_polynomial_projection (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x) (extend_integer_vector F ∘ (P₀ *ᵥ fun i => x i)) (by
      rw [map_matrix_mul_vec_1, mulVec_mulVec, ← q]
      exact congrArg _ (funext fun i => (Rat.cast_intCast _).trans (map_intCast (extend_integer_vector F) _).symm))]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, Pi.single i 1, by rw [residue_operator_single_one]; rfl⟩
variable {l : ℕ} [Fact l.Prime] {ι : ThetaOrbitSeparation D₀ D} {ω : F →+* transform_compatible D.n ℚ} {e : transform_compatible D₀.n F} {P : InvolutionPreservingRepresentation D₀.n D.n F} (i : F →+* weighted_integrality_condition l)
variable (P) in
def exists_integral_regular_representation : complex_coordinate_condition D.n ℚ_[l] →ₗ[ℚ_[l]] complex_coordinate_condition D₀.n (weighted_integrality_condition l) :=
  (P.map i).mulVecLin.restrictScalars ℚ_[l] ∘ₗ (Algebra.linearMap ℚ_[l] (weighted_integrality_condition l)).compLeft _
omit [NumberField F] in
theorem regular_representation_apply (b : complex_coordinate_condition D.n ℚ_[l]) : exists_integral_regular_representation P i b = P.map i *ᵥ (ack_lower_bounds l ∘ b) := rfl
variable (P) in
structure EtaleSolution (ε : transform_compatible D.n ℚ_[l]) : Prop where
  c : ε ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ_[l]
  id : ε * ε = ε
  ker : ∀ b, exists_integral_regular_representation P i b = 0 ↔ ε *ᵥ b = 0
variable {i} {ε : transform_compatible D.n ℚ_[l]} {a b : complex_coordinate_condition D.n ℚ_[l]} {V : polynomial_base D.n ℚ_[l]}
omit [NumberField F] in
theorem EtaleSolution.exists_base_coordinates_of_galois_stable_line (t : EtaleSolution P i ε) (b : complex_coordinate_condition D.n ℚ_[l]) : exists_integral_regular_representation P i (ε *ᵥ b) = exists_integral_regular_representation P i b :=
  sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((t.ker _).2 (by rw [mulVec_sub, mulVec_mulVec, t.id, sub_self])))
omit [NumberField F] in
theorem EtaleSolution.inj (t : EtaleSolution P i ε) (u : ε *ᵥ a = a) (v : ε *ᵥ b = b) (h : exists_integral_regular_representation P i a = exists_integral_regular_representation P i b) : a = b := by
  have := (t.ker (a - b)).1 (by rw [map_sub, h, sub_self])
  rwa [mulVec_sub, u, v, sub_eq_zero] at this
namespace IntegralFieldRealization
variable (h : IntegralFieldRealization ι ω e P)
include h
omit [Fact l.Prime] in
theorem option_equiv_left_rename_some (f : F) : ω f ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ := chain_matrix_conditions_iff_descends.2 (h.exists_common_valuation_denominator.le ⟨f, rfl⟩)
omit [Fact l.Prime] in
theorem int (b : 𝓞 F) : ∃ A, ω b = multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A := by
  obtain ⟨P₀, q⟩ := h.lt.int
  obtain ⟨B, r⟩ := h.lt.integer_matrix_extension_factor (b • P₀)
  refine ⟨B, h.lt.vec_mul_injective_mul_representation ((h.om b).trans (Eq.trans ?_ r.symm))⟩
  rw [q, ← Matrix.mul_smul]
  exact congrArg _ (Matrix.ext fun _ _ => (map_mul (extend_integer_vector F) _ _).symm)
omit [Fact l.Prime] in
theorem frobenius_semilinear_generation (a : complex_coordinate_condition D.n ℤ) : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ Submodule.span ℤ {v | ∃ z x, E.matrix_sequence_congruence D ⊤ z ∧ v = multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le z *ᵥ ι *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x} := by
  refine Submodule.span_mono ?_ (h.exists_kernel_vector_or_bounded_multiplier a)
  rintro _ ⟨b, x, rfl⟩
  obtain ⟨A, r⟩ := h.int b
  refine ⟨A, x, fun a _ => ⟨trivial, fun b' _ => integer_matrix_map_injective ?_⟩, by rw [r]⟩
  simp only [int_mul_vec_cast_rat]
  rw [show fib_100.pairing_condition_of_abs_det_le (ad D.L ℤ a) = _ from map_matrix_ad (Int.castRingHom ℚ) a]
  exact ad_mul_vec_coordinates (r ▸ h.option_equiv_left_rename_some b : multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A ∈ _) _ _
theorem exists_integral_commutator_expansion (a b) : exists_integral_regular_representation P i (ad D.L ℚ_[l] a *ᵥ b) = ad D₀.L _ (exists_integral_regular_representation P i a) *ᵥ exists_integral_regular_representation P i b := by
  rw [regular_representation_apply, map_matrix_mul_vec_1, map_matrix_ad, (matrix_norm_condition_map i h.lie_hom_of_commutator).exists_integral_commutator_expansion, regular_representation_apply, regular_representation_apply]
theorem pm {r : ℕ} (A : InvolutionPreservingRepresentation D.n r ℚ) (b) : exists_integral_regular_representation P i (minpoly_eq_of_monic_irreducible ℚ_[l] A *ᵥ b) = (P * minpoly_eq_of_monic_irreducible F A).map i *ᵥ (ack_lower_bounds l ∘ b) := by
  rw [regular_representation_apply, map_matrix_mul_vec_1, map_minpoly_matrix, mulVec_mulVec, Matrix.map_mul, map_minpoly_matrix]
theorem chart_linear_comp_eq_transition (f : F) (b) : exists_integral_regular_representation P i (minpoly_eq_of_monic_irreducible ℚ_[l] (ω f) *ᵥ b) = i f • exists_integral_regular_representation P i b := by
  rw [h.pm, h.om, regular_representation_apply, ← smul_mulVec]
  exact congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_mul i _ _)
theorem wei_100 (b) : exists_integral_regular_representation P i (minpoly_eq_of_monic_irreducible ℚ_[l] ι *ᵥ b) = e.map i *ᵥ (ack_lower_bounds l ∘ b) := by rw [h.pm, h.io]
theorem valuation_bound_polynomial_eval (b) : e.map i *ᵥ exists_integral_regular_representation P i b = exists_integral_regular_representation P i b := by rw [regular_representation_apply, mulVec_mulVec, ← Matrix.map_mul, h.lt.exists_base_coordinates_of_galois_stable_line]
theorem aeval_tower_eq_eval_map : e.map i ∈ eval_two_relation_of_algebraic_coefficients D₀.L (weighted_integrality_condition l) ∧ e.map i * e.map i = e.map i := ⟨coeff_ratio_map i h.lt.cf, by rw [← Matrix.map_mul, h.lt.id]⟩
theorem top {N : polynomial_base D₀.n (weighted_integrality_condition l)} (u : ∀ b, exists_integral_regular_representation P i b ∈ N) (x) : e.map i *ᵥ x ∈ N :=
  complex_coordinates_belong_to_neighborhood (V := N.comap (e.map i).mulVecLin) (fun v => by
    rw [Submodule.mem_comap, mulVecLin_apply, ← homogeneous_substitution_comp (ack_lower_bounds l), ← h.wei_100]; exact u _) x
variable (i) in
theorem exists_etale_solution_of_det_transform : ∃ ε, EtaleSolution P i ε := by
  obtain ⟨ε, c, d, r⟩ := proj_comp_smul_add D.mem (N := LinearMap.ker (exists_integral_regular_representation P i)) (normalizer_eq_top_iff_1.2 fun x b u => by
    rw [LinearMap.mem_ker, h.exists_integral_commutator_expansion, LinearMap.mem_ker.1 u, mulVec_zero])
  refine ⟨1 - ε, sub_mem (one_mem _) c, IsIdempotentElem.one_sub d, fun b => ?_⟩
  rw [← LinearMap.mem_ker, ← r, mem_idempotent_range_iff_fixed d, sub_mulVec, one_mulVec, sub_eq_zero, eq_comm]
theorem trace_span_of_paired_scalars (s : ∀ f, ∀ v ∈ V, minpoly_eq_of_monic_irreducible ℚ_[l] (ω f) *ᵥ v ∈ V) {c} (m : c ∈ Algebra.adjoin ℚ_[l] (Set.range i)) :
    ∀ w ∈ V.map (exists_integral_regular_representation P i), c • w ∈ V.map (exists_integral_regular_representation P i) := by
  induction m using Algebra.adjoin_induction with
  | mem c m => exact fun _ ⟨v, u, q⟩ => m.elim fun f r => ⟨_, s f v u, by rw [h.chart_linear_comp_eq_transition, r, q]⟩
  | algebraMap c => exact fun w u => by rw [algebraMap_smul]; exact Submodule.smul_mem _ c u
  | add a b _ _ p q => exact fun w u => by rw [add_smul]; exact add_mem (p w u) (q w u)
  | mul a b _ _ p q => exact fun w u => by rw [mul_smul]; exact p _ (q w u)
theorem addition_formula_derivatives (t : EtaleSolution P i ε) (s : ∀ f, ∀ v ∈ V, minpoly_eq_of_monic_irreducible ℚ_[l] (ω f) *ᵥ v ∈ V) (m : exists_integral_regular_representation P i b ∈ Submodule.span (weighted_integrality_condition l) (exists_integral_regular_representation P i '' (V : Set _))) :
    ε *ᵥ b ∈ V := by
  let A := Algebra.adjoin ℚ_[l] (Set.range i)
  let E := A.toIntermediateField fun x u => A.inv_mem_of_algebraic (x := ⟨x, u⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨φ, q⟩ := (Algebra.linearMap E (weighted_integrality_condition l)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap E (weighted_integrality_condition l)).injective)
  have en : ∀ b (t : weighted_integrality_condition l), (fun k => (φ ((t • exists_integral_regular_representation P i b) k)).1) = (φ t).1 • exists_integral_regular_representation P i b := fun b t => funext fun k => by
    have : exists_integral_regular_representation P i b k ∈ A := show ∑ j, i (P k j) * ack_lower_bounds l (b j) ∈ A from sum_mem fun j _ =>
      A.mul_mem (Algebra.subset_adjoin (Set.mem_range_self _)) (A.algebraMap_mem _)
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (φ t).1]
    exact congrArg Subtype.val (linear_map_algebra_map_mul φ ⟨_, this⟩ t)
  have k : ∀ w ∈ Submodule.span (weighted_integrality_condition l) (exists_integral_regular_representation P i '' (V : Set _)), ∀ t : weighted_integrality_condition l, (fun k => (φ ((t • w) k)).1) ∈ V.map (exists_integral_regular_representation P i) := fun w u => by
    induction u using Submodule.span_induction with
    | mem w u => exact fun t => by obtain ⟨v, u, rfl⟩ := u; rw [en]; exact h.trace_span_of_paired_scalars s (φ t).2 _ ⟨v, u, rfl⟩
    | zero => exact fun t => by simp only [smul_zero, Pi.zero_apply, map_zero]; exact zero_mem _
    | add x y _ _ p q => exact fun t => by simp only [smul_add, Pi.add_apply, map_add]; exact add_mem (p t) (q t)
    | smul c x _ p => exact fun t => by rw [smul_smul]; exact p _
  obtain ⟨v, u, r⟩ := k _ m 1
  rw [en, show φ 1 = 1 from LinearMap.congr_fun q 1, OneMemClass.coe_one, one_smul, ← sub_eq_zero, ← map_sub, t.ker, mulVec_sub,
    sub_eq_zero] at r
  exact r ▸ invariant_subspace_mul_vec (fun X c => (h.exists_common_valuation_denominator.ge (chain_matrix_conditions_iff_descends.1 c)).elim fun f q => q ▸ s f) t.c v u
theorem lift (t : EtaleSolution P i ε) {w} (u : ∀ k, w k ∈ Submodule.span ℚ_[l] (Set.range i)) (v : e.map i *ᵥ w = w) :
    ∃ b, ε *ᵥ b = b ∧ exists_integral_regular_representation P i b = w := by
  obtain ⟨b, -, q⟩ : w ∈ (⊤ : polynomial_base D.n ℚ_[l]).map (exists_integral_regular_representation P i) := by
    rw [← v, pi_eq_sum_univ' w, mulVec_sum]
    refine sum_mem fun k _ => ?_
    rw [mulVec_smul, ← substitution_single_one, ← homogeneous_substitution_comp (ack_lower_bounds l), ← h.wei_100]
    exact h.trace_span_of_paired_scalars (V := ⊤) (fun _ _ _ => trivial) (Algebra.span_le_adjoin _ _ (u k)) _ ⟨_, trivial, rfl⟩
  exact ⟨ε *ᵥ b, by rw [mulVec_mulVec, t.id], (t.exists_base_coordinates_of_galois_stable_line b).trans q⟩
theorem galois_valuation_estimate (u : a ∈ exists_spanning_field_generators D.L V) : exists_integral_regular_representation P i a ∈ exists_spanning_field_generators D₀.L (Submodule.span (weighted_integrality_condition l) (exists_integral_regular_representation P i '' (V : Set _))) :=
  lie_compatible_iff_le_normalizer.2 ((Submodule.span_le (p := (Submodule.span (weighted_integrality_condition l) (exists_integral_regular_representation P i '' (V : Set _))).comap (ad D₀.L _ (exists_integral_regular_representation P i a)).mulVecLin)).2
    fun _ ⟨v, w, q⟩ => Submodule.subset_span ⟨_, lie_compatible_iff_le_normalizer.1 u v w, q ▸ h.exists_integral_commutator_expansion a v⟩)
theorem exi_101 (pow_le_restrict_scalars : adic_idempotent_span_condition) (t : EtaleSolution P i ε) (d : is_lie_invariant D₀.L (LinearMap.range (e.map i).mulVecLin)) : PadicComplexValuation D ε := by
  refine ⟨⟨t.id, chain_matrix_conditions_iff_descends.1 t.c, ⟨fun z => d.1.1 (eq_bot_iff.2 fun _ ⟨x, q⟩ => q ▸ h.top (N := ⊥) (fun b => (t.ker b).2 (z.le ⟨b, rfl⟩)) x),
    normalizer_eq_top_iff_1.2 fun x _ ⟨b, q⟩ => ⟨_, (ad_mul_vec_coordinates t.c x b).trans (congrArg _ q)⟩⟩, fun V ⟨z, n⟩ le _ ⟨b, q⟩ => ?_⟩,
    pow_le_restrict_scalars F _ ω l ε h.int (mem_of_galois_generators (fun X c => Submodule.subset_span ⟨X, h.exists_common_valuation_denominator.ge (chain_matrix_conditions_iff_descends.1 c), rfl⟩) t.c) t.id⟩
  obtain ⟨η, c, -, r⟩ := proj_comp_smul_add D.mem n
  obtain ⟨v, u, v0⟩ := (Submodule.ne_bot_iff V).1 z
  refine q ▸ h.addition_formula_derivatives t (fun f w m => ?_) ((coordinate_polynomial_base_change (V := Submodule.span (weighted_integrality_condition l) (exists_integral_regular_representation P i '' (V : Set _))) h.aeval_tower_eq_eval_map.1 h.aeval_tower_eq_eval_map.2 d
    ((Submodule.ne_bot_iff _).2 ⟨_, Submodule.subset_span ⟨v, u, rfl⟩,
    fun z => v0 (((mem_idempotent_range_iff_fixed t.id).1 (le u)).symm.trans ((t.ker v).1 z))⟩) (Submodule.span_le.2 fun _ ⟨x, _, q⟩ => ⟨_, q ▸ h.valuation_bound_polynomial_eval x⟩)
    (h.top fun b => h.galois_valuation_estimate (n.ge trivial))).ge ⟨_, h.valuation_bound_polynomial_eval b⟩)
  obtain ⟨x, rfl⟩ := r.ge m
  exact r.le ⟨minpoly_eq_of_monic_irreducible _ (ω f) *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec, mul_comm_of_special_dimension D.mem c (special_dimension_map_mem (h.option_equiv_left_rename_some f))]⟩
open Polynomial in
theorem ske_100 (t : EtaleSolution P i ε) {i' : F →+* weighted_integrality_condition l} (d : ∃ a, ‖i a‖ ≠ ‖i' a‖) (b) : exists_integral_regular_representation P i' (ε *ᵥ b) = 0 := by
  obtain ⟨a, d⟩ := d
  have q : ∀ (j : F →+* weighted_integrality_condition l) (Q : ℚ_[l][X]) b, exists_integral_regular_representation P j (aeval (minpoly_eq_of_monic_irreducible ℚ_[l] (ω a)) Q *ᵥ b) = aeval (j a) Q • exists_integral_regular_representation P j b := fun j Q => by
    induction Q using Polynomial.induction_on with
    | C c =>
      exact fun b => by
        rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, map_smul, algebraMap_smul]
    | add p q u v => exact fun b => by rw [map_add, map_add, add_mulVec, map_add, u, v, add_smul]
    | monomial k c u =>
      exact fun b => by
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ X, aeval_X, aeval_X, ← mulVec_mulVec, u, h.chart_linear_comp_eq_transition, mul_smul]
  have z := (t.ker _).1 ((q i (minpoly _ (i a)) b).trans (by rw [minpoly.aeval, zero_smul]))
  rw [mulVec_mulVec, mul_comm_of_special_dimension D.mem t.c (Algebra.adjoin_le (Set.singleton_subset_iff.2 (special_dimension_map_mem (h.option_equiv_left_rename_some a)))
    (aeval_mem_adjoin_singleton _ _)), ← mulVec_mulVec] at z
  refine (smul_eq_zero.1 ((q i' _ _).symm.trans ((congrArg _ z).trans (map_zero _)))).resolve_left fun r => d ?_
  obtain ⟨σ, s⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic _) r
  rw [← s, IntegralBases.nor_200]
end IntegralFieldRealization
end finite_scale_index.E7
