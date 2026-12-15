import P.PairingConditionOfAbsDetLe_M64287
import P.CoordinateEqZeroOfSingleMemSpan_M10160
import P.PairingRadicalEqZero_M95035
import P.BoundedLatticePairs_M83427

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.E.ArithmeticCoordinates_2
open Matrix Module finite_scale_index.L finite_scale_index.Top.U NumberField
variable {F : Type} [Field F] [NumberField F] {n m k : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket m} {ε : transform_compatible n F}
  {P : Matrix (Fin n) (Fin m) F}

theorem map_rational_transform (f : F →+* ℝ) (A : Matrix (Fin m) (Fin k) ℚ) : (minpoly_eq_of_monic_irreducible F A).map f = minpoly_eq_of_monic_irreducible ℝ A := Matrix.ext fun _ _ => map_ratCast f _
theorem map_ad_intertwiner (f : F →+* ℝ) (l : rectangular_matrix_condition L' L P) : rectangular_matrix_condition L' L (P.map f) := fun y => by
  have e : ∀ i, P.map f * matrix_to_derivation_polynomial L' ℝ (Pi.single i 1) = matrix_to_derivation_polynomial L ℝ (P.map f *ᵥ Pi.single i 1) * P.map f := fun i => by
    have := congrArg (·.map f) (l (Pi.single i 1))
    simp only [Matrix.map_mul, map_matrix_ad, map_matrix_mul_vec_1] at this
    rwa [show f ∘ Pi.single i 1 = Pi.single i 1 from funext fun a => by by_cases q : a = i <;> simp [Pi.single_apply, q]] at this
  rw [ad_eq_structure_matrix, ad_eq_structure_matrix, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem trace_eq_sum_real_embeddings [IsTotallyReal F] : ∃ ρ : (F →ₐ[ℚ] ℂ) → F →+* ℝ, ∀ x, (Algebra.trace ℚ F x : ℝ) = ∑ τ, ρ τ x :=
  ⟨fun τ => (IsTotallyReal.complexEmbedding_isReal τ.toRingHom).embedding, fun x => Complex.ofReal_injective (by
    simp only [Complex.ofReal_sum, ComplexEmbedding.IsReal.coe_embedding_apply, Complex.ofReal_ratCast]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F) (x := x))⟩
theorem IntegralLieBracketBasis.field_range_le_of_ratios_generate [IsTotallyReal F] (h : IntegralLieBracketBasis L ε P) (l : rectangular_matrix_condition L' L P) {ι : Matrix (Fin m) (Fin n) ℚ} (e : P * minpoly_eq_of_monic_irreducible F ι = ε)
    {y : complex_coordinate_condition n ℝ} (p : y ∈ homogeneous_system_of_integral_extension L) : minpoly_eq_of_monic_irreducible ℝ ι *ᵥ y ∈ homogeneous_system_of_integral_extension L' := by
  obtain ⟨ρ, hρ⟩ := trace_eq_sum_real_embeddings (F := F)
  have key : ∀ f : F →+* ℝ, P.map f * ad L' ℝ (minpoly_eq_of_monic_irreducible ℝ ι *ᵥ y) = ad L ℝ y * P.map f := fun f => by
    have c : ε.map f ∈ ArithmeticCoordinates_2.eval_two_relation_of_algebraic_coefficients L ℝ := mem_of_commute_ad fun x => by
      rw [← map_rational_transform f, ← Matrix.map_mul, ← Matrix.map_mul, ← ad_base_change_1, chain_matrix_conditions_iff_descends.1 h.cf]
    rw [map_ad_intertwiner f l, mulVec_mulVec, ← map_rational_transform f, ← Matrix.map_mul, e, ad_rat_cast c, chain_matrix_conditions_iff_descends.1 c, Matrix.mul_assoc, ← Matrix.map_mul, h.exists_base_coordinates_of_galois_stable_line]
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ (f : F →+* ℝ) (s : ℕ), P.map f * ad L' ℝ (minpoly_eq_of_monic_irreducible ℝ ι *ᵥ y) ^ s = ad L ℝ y ^ s * P.map f := fun f s => by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, key, pow_succ, Matrix.mul_assoc]
  have kl : scaled_mul_mem_filtration L' ℝ = ∑ τ, (P.map (ρ τ))ᵀ * scaled_mul_mem_filtration L ℝ * P.map (ρ τ) := Matrix.ext fun i j => by
    have := h.derivation_bound_of_galois l (Pi.single i 1) (Pi.single j 1)
    rw [substitution_single_one, substitution_single_one, mulVec_single_one, mulVec_single_one, mulVec_single_one, single_one_dotProduct] at this
    rw [Matrix.sum_apply, show scaled_mul_mem_filtration L' ℝ i j = ((scaled_mul_mem_filtration L' ℚ).col j i : ℚ) from (Rat.cast_intCast _).symm, this, hρ]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Matrix.mul_assoc]
    simp [mul_apply, mulVec, dotProduct, scaled_mul_mem_filtration]
  have d : (scaled_mul_mem_filtration L' ℝ).det ≠ 0 := fun z => h.det l p ((Int.cast_det (scaled_mul_mem_filtration L' ℤ)).symm.trans
    (Int.cast_eq_zero.2 (Int.cast_eq_zero.1 ((Int.cast_det (R := ℝ) (scaled_mul_mem_filtration L' ℤ)).trans z))))
  have matrix_factor_eq_of_mul_eq : ∀ u, (∀ τ, P.map (ρ τ) *ᵥ u = 0) → u = 0 := fun u z => eq_zero_of_mulVec_eq_zero d (by
    rw [kl, sum_mulVec]
    exact Finset.sum_eq_zero fun τ _ => by rw [← mulVec_mulVec, z, mulVec_zero])
  refine ⟨ext_iff_mulVec.2 fun v => sub_eq_zero.1 (matrix_factor_eq_of_mul_eq _ fun τ => ?_), ?_⟩
  · rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, exists_uniform_valuation_bound_of_is_algebraic, p.1, Matrix.mul_neg, key, Matrix.neg_mul, sub_self]
  have q : -(scaled_mul_mem_filtration L' ℝ * (1 + (2 : ℝ) • ad L' ℝ (minpoly_eq_of_monic_irreducible ℝ ι *ᵥ y) ^ 2)) =
      ∑ τ, (P.map (ρ τ))ᴴ * -(scaled_mul_mem_filtration L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2)) * P.map (ρ τ) := by
    rw [kl, Matrix.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_add (P.map _),
      Matrix.mul_smul, exists_uniform_valuation_bound_of_is_algebraic, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
  rw [q]
  refine posDef_iff_dotProduct_mulVec.2 ⟨(posSemidef_sum _ fun τ _ => p.2.posSemidef.conjTranspose_mul_mul_same _).1, fun u u0 => ?_⟩
  obtain ⟨τ, hτ⟩ := not_forall.1 (mt (matrix_factor_eq_of_mul_eq u) u0)
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_pos' (fun τ _ => (p.2.posSemidef.conjTranspose_mul_mul_same _).dotProduct_mulVec_nonneg u)
    ⟨τ, Finset.mem_univ _, ?_⟩
  have := p.2.dotProduct_mulVec_pos hτ
  rwa [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
theorem IntegralLieBracketBasis.exists_integral_adjoint_separator (h : IntegralLieBracketBasis L ε P) : ∃ ω : F →+* transform_compatible m ℚ, ∀ f, P * minpoly_eq_of_monic_irreducible F (ω f) = f • P := by
  choose ω e using fun f : F => h.exists_rational_functional_and_solution (f • P)
  simp only [Matrix.mul_smul, h.exists_base_coordinates_of_galois_stable_line] at e
  exact ⟨⟨⟨⟨ω, h.vec_mul_injective_mul_representation (by rw [e, one_smul, matrix_invariant_one, Matrix.mul_one])⟩, fun a b => h.vec_mul_injective_mul_representation (by
      rw [e, map_rational_matrix_mul_1, ← Matrix.mul_assoc, e, Matrix.smul_mul, e, smul_smul])⟩, h.vec_mul_injective_mul_representation (by rw [e, zero_smul, matrix_lift_zero, Matrix.mul_zero]),
    fun a b => h.vec_mul_injective_mul_representation (by
      rw [e, show minpoly_eq_of_monic_irreducible F (ω a + ω b) = minpoly_eq_of_monic_irreducible F (ω a) + minpoly_eq_of_monic_irreducible F (ω b) from Matrix.ext fun _ _ => Rat.cast_add _ _, Matrix.mul_add, e, e,
        add_smul])⟩, e⟩
theorem valuative_differential_of_division {D : IsHypersurfacePresentation} (frame_residual : D.y₀ ≠ 0) (c : ∀ a ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ, a ≠ 0 → ∃ b, a * b = 1) : W.valuative_differential_condition D := ⟨frame_residual, fun U s => by
  obtain ⟨N, v, p⟩ := exists_homogeneous_metric_data_2 (U := U) ⟨mem_connectedComponentIn D.mem, fun x _ => s x, fun x a => mem_real_span_of_rational_duals.2 fun φ => by
    rw [linear_map_ad_mul_vec]; exact s _ x a⟩
  obtain ⟨is_compatible_lie_extension, q⟩ := fib_100.sub_mul_vec_mem_coordinate_space.1 p
  have m : fib_100.pairing_condition_of_abs_det_le v ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ := chain_matrix_conditions_iff_descends.2 fun z => ext_iff_mulVec.2 fun a => sub_eq_zero.1 (fib_100.inf_coordinate_kernel_le_bot p ⟨?_, ?_⟩)
  rotate_left
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (q _).1 (s z _ (q a).1)
  · have : (fib_100.pairing_condition_of_abs_det_le v * ad D.L ℚ z) *ᵥ a - (ad D.L ℚ z * fib_100.pairing_condition_of_abs_det_le v) *ᵥ a = ad D.L ℚ z *ᵥ ((N : ℚ) • (1 : transform_compatible D.n ℚ) - fib_100.pairing_condition_of_abs_det_le v) *ᵥ a -
        ((N : ℚ) • (1 : transform_compatible D.n ℚ) - fib_100.pairing_condition_of_abs_det_le v) *ᵥ ad D.L ℚ z *ᵥ a := by
      simp only [sub_mulVec, mulVec_sub, smul_mulVec, mulVec_smul, one_mulVec, ← mulVec_mulVec]
      abel
    rw [this]
    refine sub_mem (fib_100.mem_killing_orthogonal_iff.2 fun x b => ?_) (q _).2
    rw [fib_100.killing_pairing_ne_zero, ad_skew_adjoint]
    exact neg_eq_zero.2 (fib_100.mem_killing_orthogonal_iff.1 (q a).2 _ (s z x b))
  by_cases z : fib_100.pairing_condition_of_abs_det_le v = 0
  · refine .inl (le_bot_iff.1 fun x a => fib_100.inf_coordinate_kernel_le_bot p ⟨a, ?_⟩)
    have := (q x).2
    rw [z, sub_zero, smul_mulVec, one_mulVec] at this
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne')).1 this
  · obtain ⟨b, e⟩ := c _ m z
    exact .inr (top_le_iff.1 fun x _ => by rw [← one_mulVec x, ← e, ← mulVec_mulVec]; exact (q _).1)⟩

theorem prime_specialization_of_uniformizer [IsTotallyReal F] {D₀ : IsHypersurfacePresentation} (s : W.valuative_differential_condition D₀) (j : transform_compatible D₀.n ℚ → F) (derivation_coordinate_eq_sum : j 1 = 1)
    (aeval_homogeneous_map_mul : ∀ a ∈ W.matrix_sequence_congruence D₀, ∀ b ∈ W.matrix_sequence_congruence D₀, j (a + b) = j a + j b ∧ j (a * b) = j a * j b) :
    ∃ (D : IsHypersurfacePresentation) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (X : ℕ) (ω : F →+* transform_compatible D.n ℚ), W.valuative_differential_condition D ∧ D.n ≤ D₀.n * finrank ℚ F ∧
      W.bounded_presentation_embedding D₀ D ι 1 X ∧ X ≤ ((discr F).natAbs * (scaled_mul_mem_filtration D₀.L ℤ).det.natAbs) ^ D.n ∧ Set.range ω = W.matrix_sequence_congruence D ∧
      (∀ a ∈ W.matrix_sequence_congruence D₀, ι * a = ω (j a) * ι) ∧
      Set.range prime_dvd_of_deriv_eq_zero_of_residue_eq_zero = (Submodule.span ℤ {v | ∃ (b : 𝓞 F) (x : complex_coordinate_condition D₀.n ℤ), v = ω b *ᵥ ι *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x} : Set (complex_coordinate_condition D.n ℚ)) := by
  obtain ⟨ε, c, id, ε0, e1, e2⟩ := exists_idempotent_of_prime_components s j derivation_coordinate_eq_sum fun a u b v => aeval_homogeneous_map_mul a (chain_matrix_conditions_iff_descends.1 u) b (chain_matrix_conditions_iff_descends.1 v)
  obtain ⟨m, P, hm, h⟩ := exists_kernel_vector_or_bounded_multiplier c id
  obtain ⟨L', l⟩ := h.exists_simple_lie_retract
  obtain ⟨ω, hω⟩ := h.exists_integral_adjoint_separator
  obtain ⟨ι, hι⟩ := h.integer_matrix_extension_factor (k := D₀.n) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at hι
  have pt := fun y (p : y ∈ homogeneous_system_of_integral_extension D₀.L) => h.field_range_le_of_ratios_generate l hι p
  have gen : ∀ f x, P *ᵥ exists_homogeneous_polynomial_over_algebra F (ω f *ᵥ pairing_condition_of_abs_det_le ι *ᵥ x) = ε *ᵥ (f • exists_homogeneous_polynomial_over_algebra F x) := fun f x => by
    rw [← rat_matrix_mul_vec_scalar_extension, ← rat_matrix_mul_vec_scalar_extension, mulVec_mulVec, hω, mulVec_mulVec, Matrix.smul_mul, hι, smul_mulVec, mulVec_smul]
  have bounded_polynomial_projection : ∀ x w, P *ᵥ exists_homogeneous_polynomial_over_algebra F x = ε *ᵥ w → x = ∑ i, ω (w i) *ᵥ pairing_condition_of_abs_det_le ι *ᵥ Pi.single i 1 := fun x w q => h.eq_of_projected_substitution_eq (by
    rw [show exists_homogeneous_polynomial_over_algebra F (∑ i, ω (w i) *ᵥ pairing_condition_of_abs_det_le ι *ᵥ Pi.single i 1) = ∑ i, exists_homogeneous_polynomial_over_algebra F (ω (w i) *ᵥ pairing_condition_of_abs_det_le ι *ᵥ Pi.single i 1) from
      funext fun a => by simp only [exists_homogeneous_polynomial_over_algebra, Finset.sum_apply, Rat.cast_sum], mulVec_sum, q, congrArg ε.mulVec (pi_eq_sum_univ' w),
      mulVec_sum]
    simp only [gen, substitution_single_one])
  have dq := fun x => bounded_polynomial_projection x (P *ᵥ exists_homogeneous_polynomial_over_algebra F x) (by rw [mulVec_mulVec, h.exists_base_coordinates_of_galois_stable_line])
  have add_lt_of_lt_1 : ∀ x, P * minpoly_eq_of_monic_irreducible F (ad L' ℚ (pairing_condition_of_abs_det_le ι *ᵥ x)) = minpoly_eq_of_monic_irreducible F (ad D₀.L ℚ x) * P := fun x => by
    rw [← ad_base_change_1, l, ← rat_matrix_mul_vec_scalar_extension, mulVec_mulVec, hι, h.ad_projected_mul_eq, ad_base_change_1]
  have lie_hom_of_commutator : ∀ x, pairing_condition_of_abs_det_le ι * ad D₀.L ℚ x = ad L' ℚ (pairing_condition_of_abs_det_le ι *ᵥ x) * pairing_condition_of_abs_det_le ι := fun x => h.vec_mul_injective_mul_representation (by
    rw [map_rational_matrix_mul_1, map_rational_matrix_mul_1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, add_lt_of_lt_1, Matrix.mul_assoc _ P, hι, ← ad_base_change_1, chain_matrix_conditions_iff_descends.1 c])
  have ker := (s.2 (LinearMap.ker (pairing_condition_of_abs_det_le ι).mulVecLin) fun x y (e : pairing_condition_of_abs_det_le ι *ᵥ y = 0) => show pairing_condition_of_abs_det_le ι *ᵥ _ = 0 by
    rw [mulVec_mulVec, lie_hom_of_commutator, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t => ε0 (by
      rw [← hι, ext_iff_mulVec.2 fun v => (show pairing_condition_of_abs_det_le ι *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm,
        matrix_lift_zero, Matrix.mul_zero])
  have option_equiv_left_rename_some : ∀ f, ω f ∈ eval_two_relation_of_algebraic_coefficients L' ℚ := fun f => chain_matrix_conditions_iff_descends.2 fun z => h.vec_mul_injective_mul_representation (by
    rw [map_rational_matrix_mul_1, map_rational_matrix_mul_1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, ← ad_base_change_1, Matrix.smul_mul, l, Matrix.mul_assoc, hω, Matrix.mul_smul])
  have exists_common_valuation_denominator : ∀ ψ ∈ eval_two_relation_of_algebraic_coefficients L' ℚ, ∃ f, ω f = ψ := fun ψ a => by
    have b : P * minpoly_eq_of_monic_irreducible F (ψ * pairing_condition_of_abs_det_le ι) ∈ eval_two_relation_of_algebraic_coefficients D₀.L F := mem_of_commute_ad fun x => by
      rw [Matrix.mul_assoc, ← map_rational_matrix_mul_1, Matrix.mul_assoc, lie_hom_of_commutator, ← Matrix.mul_assoc ψ, chain_matrix_conditions_iff_descends.1 a, Matrix.mul_assoc, map_rational_matrix_mul_1,
        ← Matrix.mul_assoc, add_lt_of_lt_1, Matrix.mul_assoc]
    obtain ⟨t, q⟩ := e2 _ b
    rw [mul_comm_of_special_dimension D₀.mem b c, ← Matrix.mul_assoc, h.exists_base_coordinates_of_galois_stable_line, ← hι, ← Matrix.smul_mul, ← hω, Matrix.mul_assoc, ← map_rational_matrix_mul_1] at q
    refine ⟨t, ext_iff_mulVec.2 fun x => ?_⟩
    rw [dq x, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec _ ψ, mul_comm_of_special_dimension (pt _ D₀.mem) (option_equiv_left_rename_some t) (option_equiv_left_rename_some _), mul_comm_of_special_dimension (pt _ D₀.mem) a (option_equiv_left_rename_some _), ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ ψ, h.vec_mul_injective_mul_representation q, ← mulVec_mulVec]
  refine ⟨⟨m, L', _, pt _ D₀.mem⟩, pairing_condition_of_abs_det_le ι, (scaled_mul_mem_filtration L' ℤ).det.natAbs, ω, valuative_differential_of_division (fun z => s.1 ?_) fun a u z => ?_, hm,
    ⟨⟨1, one_pos, le_rfl, fun i k => (Rat.den_intCast _).dvd⟩, ?_, lie_hom_of_commutator, fun y a => maps_to_substitution_relations pt a, (Int.abs_eq_natAbs _).le,
      fun x _ => ?_⟩, h.bound l D₀.mem, Set.ext fun ψ => ⟨?_, fun a => exists_common_valuation_denominator ψ (chain_matrix_conditions_iff_descends.2 a)⟩, fun a u => h.vec_mul_injective_mul_representation ?_,
    Set.Subset.antisymm ?_ ?_⟩
  · have : D₀.y₀ ∈ derivation_residue_set ((⊥ : RootCorootAxioms m).comap (pairing_condition_of_abs_det_le ι).mulVecLin) := mem_residue_set_comap.2 ((show exists_positive_trace_ratio (pairing_condition_of_abs_det_le ι) *ᵥ D₀.y₀ = 0 from z) ▸ zero_mem _)
    rw [Submodule.comap_bot, ker] at this
    exact (mul_vec_mem_of_generators (W := ⊥)).2 (fun x a => by rw [(Submodule.mem_bot ℚ).1 a]; exact funext fun _ => Rat.cast_zero) this
  · obtain ⟨f, rfl⟩ := exists_common_valuation_denominator a u
    exact ⟨ω f⁻¹, by rw [← map_mul, mul_inv_cancel₀ fun q => z (by rw [q, map_zero]), map_one]⟩
  · exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ker)).trans (finrank_fin_fun ℚ)
  · rw [dq x]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, _, chain_matrix_conditions_iff_descends.1 (option_equiv_left_rename_some _), rfl⟩
  · rintro ⟨f, rfl⟩
    exact chain_matrix_conditions_iff_descends.1 (option_equiv_left_rename_some f)
  · rw [map_rational_matrix_mul_1, map_rational_matrix_mul_1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, Matrix.smul_mul, hι, ← e1 a (chain_matrix_conditions_iff_descends.2 u),
      mul_comm_of_special_dimension D₀.mem c (special_dimension_map_mem (chain_matrix_conditions_iff_descends.2 u))]
  · rintro _ ⟨x, rfl⟩
    obtain ⟨P₀, q⟩ := h.int
    rw [bounded_polynomial_projection (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x) (extend_integer_vector F ∘ (P₀ *ᵥ fun i => x i)) (by
      rw [map_matrix_mul_vec_1, mulVec_mulVec, ← q]
      exact congrArg _ (funext fun i => (Rat.cast_intCast _).trans (map_intCast (extend_integer_vector F) _).symm))]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, Pi.single i 1, by rw [residue_operator_single_one]; rfl⟩
  · refine (Submodule.span_le (p := LinearMap.range ((Int.castAddHom ℚ).compLeft (Fin m)).toIntLinearMap)).2 ?_
    rintro _ ⟨b, x, rfl⟩
    obtain ⟨x', q⟩ := h.exists_theta_mem_mul_with_smul_identity fun i => b * (x i : 𝓞 F)
    refine ⟨x', h.eq_of_projected_substitution_eq (q.trans (Eq.trans (congrArg _ (funext fun i => ?_)) (gen b (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x)).symm))⟩
    simp [exists_homogeneous_polynomial_over_algebra, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]

theorem matrix_estimate_of_smooth_continuity : measure_continuity_condition_5 := fun D₀ s f => ⟨((scaled_mul_mem_filtration D₀.L ℤ).det.natAbs + 1) * (D₀.n * f), fun F _ _ j hf derivation_coordinate_eq_sum aeval_homogeneous_map_mul => by
  obtain ⟨D, ι, X, ω, a, b, c, d, e⟩ := prime_specialization_of_uniformizer s j derivation_coordinate_eq_sum aeval_homogeneous_map_mul
  have b' : D.n ≤ D₀.n * f := b.trans (Nat.mul_le_mul_left _ (by convert hf))
  refine ⟨D, ι, X, ω, a, b'.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), c, d.trans ?_, e⟩
  rw [pow_mul, pow_succ']
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_add_right _ 2) (Nat.lt_pow_self (by omega)).le) _).trans
    (Nat.pow_le_pow_right (by positivity) b')⟩

end finite_scale_index.E.ArithmeticCoordinates_2
