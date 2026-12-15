import P.AbsoluteValueValuationConditionHolds_M36025
import P.ExistsIntegralTupleNonvanishing_M09199
import P.StableUnderFiberExtension_M64580
import P.ExistsQuarticDuplicationMatrix_M59711

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.K
open Matrix Complex SiegelGeometry
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le exists_combined_theta_data weighted_product_bound not_mem_of_residue_relations finite_witness_condition)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion finite_place_sum ClosedProjectiveEmbedding has_normalized_inverse_data Int_100 ist_100)
open MvPolynomial (aeval)
variable {g r M m : ℕ}

theorem valuation_subring_intersection_criterion {A : Type} [CommRing A] (j φ : A →+* ℂ) (hj : Function.Injective j) (w : A) (h1 : j w ≠ 0)
    (h2 : φ w ≠ 0) : ∃ (A' : Subring ℂ) (ψ : A' →+* ℂ),
      (∀ x, (∀ O : ValuationSubring ℂ, (∀ a, j a ∈ O) → (j w)⁻¹ ∈ O → x ∈ O) → x ∈ A') ∧ ∀ a, val ψ (j a) = φ a := by
  let R := Localization.Away w
  let j' : R →+* ℂ := IsLocalization.Away.lift w (g := j) h1.isUnit
  let φ' : R →+* ℂ := IsLocalization.Away.lift w (g := φ) h2.isUnit
  have e1 : ∀ a, j' (algebraMap A R a) = j a := IsLocalization.Away.lift_eq w _
  have e2 : ∀ a, φ' (algebraMap A R a) = φ a := IsLocalization.Away.lift_eq w _
  let eval_to_adjoin : R →+* scalar_extension_condition_1.IC (Set.range j') := j'.codRestrict _ fun x => scalar_extension_condition_1.mem_ic_iff_valuation_subrings.2 fun O h => h _ ⟨x, rfl⟩
  obtain ⟨ψ, hψ⟩ := scalar_extension_condition_1.ApproximateDerivation_1.ext _ _ ℂ eval_to_adjoin φ' (fun b => by
    obtain ⟨Q, hQ, h0⟩ := (scalar_extension_condition_1.mem_integral_closure_range_iff j').1 b.2
    exact ⟨Q, hQ, Subtype.ext ((Polynomial.hom_eval₂ Q eval_to_adjoin (scalar_extension_condition_1.IC _).subtype _).trans h0)⟩) fun x hx => by
      obtain ⟨n, a, h⟩ := IsLocalization.Away.surj w x
      have a1 := congrArg j' h
      have a2 := congrArg φ' h
      rw [map_mul, show j' x = 0 from congrArg Subtype.val hx, zero_mul, e1, ← map_zero j] at a1
      rw [map_mul, map_pow, e2, e2, ← hj a1, map_zero] at a2
      exact (mul_eq_zero.1 a2).resolve_right (pow_ne_zero n h2)
  refine ⟨_, ψ, fun x hx => scalar_extension_condition_1.mem_ic_iff_valuation_subrings.2 fun O h => hx O (fun a => h _ ⟨_, e1 a⟩) (h _ ⟨IsLocalization.Away.invSelf w, ?_⟩),
    fun a => by rw [← e1, ← e2]; exact (scalar_extension_condition_1.val_eq_hom ψ (eval_to_adjoin _)).trans (RingHom.congr_fun hψ _)⟩
  have := congrArg j' (IsLocalization.Away.mul_invSelf (S := R) w)
  rw [map_mul, e1, map_one] at this
  exact eq_inv_of_mul_eq_one_right this

theorem compressed_linear_combination {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h0 : 0 < a) (h1 : a ≤ 1) {k Y : ℕ} (h : k ≤ Y) :
    a ^ Y * a⁻¹ ^ k ≤ 1 :=
  (mul_le_mul' (pow_le_pow_of_le_one zero_le' h1 h) le_rfl).trans_eq (by rw [← mul_pow, mul_inv_cancel₀ h0.ne', one_pow])

theorem even_level_value_mem_valuation_ring {l : ℕ} (hl : 0 < l) (k : ℤ) (O : ValuationSubring ℂ) : not_mem_of_residue_relations (2 * l) k ∈ O :=
  (O.valuation_le_one_iff _).1 ((pow_eq_one_iff_of_nonneg zero_le' (n := 32 * l ^ 2) (by positivity)).1 (by
    rw [← map_pow, matrix_mul_cancel_of_mul_eq_one hl, map_one])).le

theorem uniform_bound_of_nonzero_transform_coefficient (auxiliary_polynomial_substitution_1 : valuation_condition_on_number_field) (tr : monomial_parameter_count_condition) (r : ℕ) : ∃ E : ℕ, ∀ g M m (c₀ : FiniteRelationWitnesses g M), 4 ∣ M → 0 < M → ∀ T₁ ∈ theta_coordinate_value_pow_four_transform g r,
    is_admissible_matrix.co M T₁ (none, c₀) ≠ 0 → ∀ (σ 𝕃 : Type) [Field 𝕃] [CharZero 𝕃] (T : σ → 𝕃) (ξ : Fin m → 𝕃) (j : 𝕃 →+* ℂ)
    (x : is_admissible_complex_matrix g r M → Fin m) (w : 𝕃) (N X D Y : ℕ), (∀ c, j (ξ (x c)) = F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T₁ c) → 0 < N →
    N ≤ 2 ^ X → (∀ i, finite_place_sum T (N * ξ i) X (2 ^ X)) → w ≠ 0 → finite_place_sum T w 1 1 → 0 < D →
    (∃ U, admissible_matrix_set_condition U ∧ ∀ c ∈ U, ∃ f, ClosedProjectiveEmbedding f D (2 ^ D) ∧ ξ (x c) * aeval ξ f = w ^ X) → (D + g + X) * E ≤ Y →
    ∀ (L : ℕ) (a : IntegralLieBracketBasis (g + r)) (y : 𝕃), 0 < L → ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r → j y = lattice_span_locus_mono L c₀ T₁ a →
    (2 * N) ^ Y * w ^ Y * y ∈ mem_valuation_subring_of_over T ∧ finite_place_sum T (w * ((2 * N) ^ Y * w ^ Y * y)) (Y + 1 + X * Y) (2 ^ ((2 * X + 3) * Y)) := by
  obtain ⟨e, exists_uniform_exponent_for_matrix_coefficients⟩ := exists_uniform_exponent_for_matrix_coefficients auxiliary_polynomial_substitution_1 tr
  obtain ⟨e', gb⟩ := exists_uniform_coefficient_exponent auxiliary_polynomial_substitution_1 tr
  refine ⟨(e + e') * (r ^ 2 + 1), ?_⟩
  rintro g M m c₀ h4 hM T₁ hT n0 σ 𝕃 _ _ T ξ j x w N X D Y hx is_compatible_lie_extension h_arg_234 hξ wei_121 hw padic_field_derivation ⟨U, hU, inv⟩ hY L a y hL ha hy
  have augmented_inverse_family : j w ≠ 0 := (map_ne_zero j).2 wei_121
  have ja : ∀ f : MvPolynomial (Fin m) ℤ, j (aeval ξ f) = eval_int_mv_polynomial (fun i => j (ξ i)) f := fun f =>
    MvPolynomial.comp_aeval_apply ξ j.toIntAlgHom f
  have pos : ∀ (O : ValuationSubring ℂ) {z : ℂ}, z ≠ 0 → 0 < O.valuation z := fun O z h =>
    zero_lt_iff.2 (O.valuation.ne_zero_iff.2 h)
  have exists_symplectic_action_with_shift : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'
  have vb := fun (O : ValuationSubring ℂ) (h1 : ∀ i, j (N * ξ i) ∈ O) (h2 : j w ∈ O) => by
    have evr_100 : 1 ≤ (O.valuation N)⁻¹ := (one_le_inv₀ (pos O exists_symplectic_action_with_shift)).2 (scalar_extension_condition_1.valuation_nat_le_one _ N)
    have blm_100 : 1 ≤ (O.valuation (j w))⁻¹ ^ X :=
      one_le_pow₀ ((one_le_inv₀ (pos O augmented_inverse_family)).2 ((O.valuation_le_one_iff _).2 h2))
    have def_100 : ∀ i, O.valuation (j (ξ i)) ≤ (O.valuation N)⁻¹ := fun i => by
      rw [← mul_one (O.valuation N)⁻¹, le_inv_mul_iff₀ (pos O exists_symplectic_action_with_shift), ← map_mul, ← map_natCast j, ← map_mul]
      exact (O.valuation_le_one_iff _).2 (h1 i)
    exact exists_uniform_exponent_for_matrix_coefficients g r M c₀ h4 hM T₁ hT n0 L hL O ((O.valuation N)⁻¹ ^ D * (O.valuation (j w))⁻¹ ^ X)
      (one_le_mul (one_le_pow₀ evr_100) blm_100) (fun c => hx c ▸ (def_100 _).trans
        ((le_self_pow₀ evr_100 padic_field_derivation.ne').trans (le_mul_of_one_le_right' blm_100))) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, lie_generators_eq_smul⟩ := inv c hc
      rw [mul_comm (_ ^ D), mul_assoc, inv_pow _ X, le_inv_mul_iff₀ (pow_pos (pos O augmented_inverse_family) X), mul_one, ← map_pow,
        ← map_pow j, ← lie_generators_eq_smul, map_mul j, map_mul, hx, mul_comm, ja]
      exact mul_le_mul' (scalar_extension_condition_1.valuation_eval_le_pow_1 evr_100 def_100 (scalar_extension_condition_1.level_subgroup.analytic_composition_bound _ _ _ _ sf).1) le_rfl⟩
  rw [add_mul e, mul_add, add_mul, add_mul, add_mul, add_mul] at hY
  generalize hE : e * (r ^ 2 + 1) = E at hY
  generalize hle_121 : e' * (r ^ 2 + 1) = E' at hY
  have coordinate_hermitian_representation : (2 * N) ^ Y * w ^ Y * y ∈ mem_valuation_subring_of_over T := scalar_extension_condition_1.mem_valuation_intersection_iff.2 fun O hO => by
    obtain ⟨O, rfl⟩ := ArithmeticMatrixTheory.exists_valuation_subring_comap j O
    have h2 : j w ∈ O := scalar_extension_condition_1.mem_valuation_intersection_iff.1 hw.1 _ hO
    have := (vb O (fun i => scalar_extension_condition_1.mem_valuation_intersection_iff.1 (hξ i).1 _ hO) h2 _ r (sum_abs_zsmul_le M ha)).1
    rw [lattice_span_scale_cancel hM, hE, ← hy] at this
    rw [ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
    simp only [map_mul, map_pow, mul_pow, map_natCast, map_ofNat j, ← pow_mul] at this ⊢
    refine (mul_le_mul' le_rfl this).trans (le_of_eq_of_le (by ac_rfl) (mul_le_one' (mul_le_one'
      (compressed_linear_combination (pos O two_ne_zero) ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)) (show g * E ≤ Y by omega))
      (compressed_linear_combination (pos O exists_symplectic_action_with_shift) (scalar_extension_condition_1.valuation_nat_le_one _ N) (show D * E ≤ Y by omega)))
      (compressed_linear_combination (pos O augmented_inverse_family) ((O.valuation_le_one_iff _).2 h2) (show X * E ≤ Y by omega))))
  refine ⟨coordinate_hermitian_representation, mul_mem hw.1 coordinate_hermitian_representation, fun φ ρ r1 r2 => ?_⟩
  by_cases pair_eq_code_of_equality : val φ w = 0
  · rw [scalar_extension_condition_1.residue_congr_mul φ hw.matrix_relation_of_mem (scalar_extension_condition_1.mem_field_of_mem_valuation_set coordinate_hermitian_representation), pair_eq_code_of_equality, zero_mul, norm_zero]; positivity
  obtain ⟨A, ψ, mem, hψ⟩ := valuation_subring_intersection_criterion (j.comp (divisor_section_space_1 T).subtype) φ (j.injective.comp Subtype.val_injective) ⟨w, hw.matrix_relation_of_mem⟩ augmented_inverse_family
    (by rwa [← scalar_extension_condition_1.val_of_cross_mul])
  replace hψ : ∀ b ∈ divisor_section_space_1 T, j b ∈ A ∧ val ψ (j b) = val φ b := fun b hb =>
    ⟨mem _ fun O h _ => h ⟨b, hb⟩, (hψ ⟨b, hb⟩).trans (scalar_extension_condition_1.val_of_cross_mul φ hb).symm⟩
  have analytic_at_of_local_condition : 0 < M * L := Nat.mul_pos hM hL
  have one : ∀ (O : ValuationSubring ℂ), (∀ b : divisor_section_space_1 T, j b ∈ O) → (j w)⁻¹ ∈ O → ∀ a : IntegralLieBracketBasis (g + r), lattice_span_locus_mono (M * L) c₀ T₁ a ∈ O ∧
      ∃ m : IntegralLieBracketBasis g, 1 ≤ O.valuation (lattice_span_locus_mono (M * L) c₀ T₁ (a + ((M * L : ℕ) : ℤ) • det_rename_update_eq_update_row m)) := fun O h1 h2 a => by
    have u : ∀ n : ℕ, n ≠ 0 → O.valuation n = 1 := fun n hn => scalar_extension_condition_1.valuation_eq_one_of_inv_mem_1 (Nat.cast_ne_zero.2 hn) (natCast_mem O n)
      (by simpa using h1 ⟨_, scalar_extension_condition_1.rat_cast_mem T (n : ℚ)⁻¹⟩)
    have := vb O (fun i => h1 ⟨_, (hξ i).matrix_relation_of_mem⟩) (h1 ⟨w, hw.matrix_relation_of_mem⟩) a (∑ j, |a (.inr (Fin.natAdd g j))|).toNat
      ((Int.self_le_toNat _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ 4 * (M * L)))))
    simp only [u N is_compatible_lie_extension.ne', show O.valuation 2 = 1 by exact_mod_cast u 2 two_ne_zero,
      scalar_extension_condition_1.valuation_eq_one_of_inv_mem_1 augmented_inverse_family (h1 ⟨w, hw.matrix_relation_of_mem⟩) h2, inv_one, one_pow, one_mul] at this
    exact ⟨(O.valuation_le_one_iff _).1 this.1, this.2⟩
  have eval_det_mul_det_mem : ∀ a, lattice_span_locus_mono (M * L) c₀ T₁ a ∈ A := fun a => mem _ fun O h1 h2 => (one O h1 h2 a).1
  have h_mem_1825 : ∀ i, ξ i ∈ divisor_section_space_1 T := fun i => scalar_extension_condition_1.mem_divisor_space_of_nat_mul_mem is_compatible_lie_extension (hξ i).matrix_relation_of_mem
  have t0 : 0 < ‖val φ w‖ := norm_pos_iff.2 pair_eq_code_of_equality
  have t1 : ‖val φ w‖ ≤ ρ := by simpa using hw.2 φ ρ r1 r2
  have h_le_6287 : 1 ≤ 2 ^ X * ρ ^ X := one_le_mul_of_one_le_of_one_le (ist_100 X) (one_le_pow₀ r1)
  have h_le_977 : ∀ i, ‖val φ (ξ i)‖ ≤ 2 ^ X * ρ ^ X := fun i => (scalar_extension_condition_1.valuation_aeval_le φ is_compatible_lie_extension (h_mem_1825 i)).trans ((hξ i).2 φ ρ r1 r2)
  obtain ⟨ω, omega_inl, hω⟩ : ∃ ω, 1 ≤ ω ∧ ω * ‖val φ w‖ = ρ := ⟨_, (one_le_div t0).2 t1, div_mul_cancel₀ _ t0.ne'⟩
  obtain ⟨B, hB⟩ : ∃ B : NNReal, (B : ℝ) = 2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X := ⟨⟨_, by positivity⟩, rfl⟩
  have h_le_4920 : 2 ^ X * ρ ^ X ≤ B := hB ▸ ((le_self_pow₀ h_le_6287 padic_field_derivation.ne').trans (le_mul_of_one_le_left (by positivity) (ist_100 D))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ omega_inl))
  have := (gb g r M c₀ h4 hM T₁ hT n0 L hL NNReal (fun z => ‖val ψ z‖₊) A (2 ^ g) B (one_le_pow₀ one_le_two)
    (NNReal.coe_le_coe.1 (h_le_6287.trans h_le_4920)) eval_det_mul_det_mem (fun k => by
      have projective_filtration_family := mem _ fun O _ _ => even_level_value_mem_valuation_ring analytic_at_of_local_condition k O
      exact ⟨projective_filtration_family, NNReal.eq (norm_eq_one_of_pow_eq_one (n := 32 * (M * L) ^ 2)
        (by rw [← scalar_extension_condition_1.valuation_bound_of_curve_expansion ψ projective_filtration_family, matrix_mul_cancel_of_mul_eq_one analytic_at_of_local_condition, scalar_extension_condition_1.val_100]) (by positivity))⟩)
    (fun p hp q hq => by simp only [scalar_extension_condition_1.residue_congr_mul ψ hp hq, nnnorm_mul]) (fun p hp f hf e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖val ψ (f i)‖₊
      have := congrArg (fun z => ‖val ψ z‖₊) e
      simp only [show (2 : ℂ) ^ g = (2 ^ g : ℕ) by push_cast; rfl, scalar_extension_condition_1.residue_congr_mul ψ (natCast_mem A _) hp, scalar_extension_condition_1.val_nat_cast,
        scalar_extension_condition_1.place_val_linear_combination ψ _ fun i _ => hf i, nnnorm_mul, Complex.nnnorm_natCast] at this
      refine ⟨i, le_of_mul_le_mul_left (this.trans_le ((nnnorm_sum_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun k _ => hi k).trans_eq ?_))) (by positivity)⟩
      simp [pow_add, mul_assoc]) (fun a => by
      obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker ψ) (RingHom.ker_ne_top ψ)
      obtain ⟨m, hm⟩ := (one O (fun b => h1 (hψ b b.2).1) (h1 (mem _ fun _ _ h => h)) a).2
      exact ⟨m, fun h => absurd (O.mem_nonunits_iff.1 (h2 ⟨⟨_, eval_det_mul_det_mem _⟩,
        (scalar_extension_condition_1.val_of_cross_mul ψ (eval_det_mul_det_mem _)).symm.trans (nnnorm_eq_zero.1 h), rfl⟩)) (not_lt.2 hm)⟩)
    (fun c => NNReal.coe_le_coe.1 (by rw [← hx, (hψ _ (h_mem_1825 _)).2]; exact (h_le_977 _).trans h_le_4920)) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, lie_generators_eq_smul⟩ := inv c hc
      have := congrArg (fun z => ‖val φ z‖) lie_generators_eq_smul
      simp only [scalar_extension_condition_1.residue_congr_mul φ (h_mem_1825 _) (scalar_extension_condition_1.aeval_mem_of_integral_coeffs _ h_mem_1825 f), scalar_extension_condition_1.place_aeval φ h_mem_1825, scalar_extension_condition_1.valuation_bound_of_curve_expansion φ hw.matrix_relation_of_mem, norm_mul,
        norm_pow] at this
      rw [← NNReal.coe_le_coe, ← hx, (hψ _ (h_mem_1825 _)).2, NNReal.coe_mul, hB, coe_nnnorm, NNReal.coe_one]
      refine (one_le_pow₀ r1 (n := X)).trans ?_
      conv_lhs => rw [← hω, mul_pow, ← this, ← mul_assoc, mul_comm, ← mul_assoc]
      gcongr
      exact sf _ _ h_le_6287 h_le_977⟩ _ r (sum_abs_zsmul_le M ha)).1
  have shi_101 := eval_det_mul_det_mem ((M : ℤ) • a)
  rw [lattice_span_scale_cancel hM, ← hy] at this shi_101
  rw [hle_121, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_pow, NNReal.coe_mul, hB, NNReal.coe_pow, NNReal.coe_two] at this
  have isa_101 : w * (((2 * N) ^ Y : ℕ) * w ^ Y) ∈ divisor_section_space_1 T := mul_mem hw.matrix_relation_of_mem (mul_mem (natCast_mem _ _) (pow_mem hw.matrix_relation_of_mem Y))
  rw [← (hψ _ (mul_mem hw.matrix_relation_of_mem (scalar_extension_condition_1.mem_field_of_mem_valuation_set coordinate_hermitian_representation))).2, show w * ((2 * N) ^ Y * w ^ Y * y) = w * (((2 * N) ^ Y : ℕ) * w ^ Y) * y
    by push_cast; ring, map_mul, scalar_extension_condition_1.residue_congr_mul ψ (hψ _ isa_101).1 shi_101, (hψ _ isa_101).2, scalar_extension_condition_1.residue_congr_mul φ hw.matrix_relation_of_mem (mul_mem (natCast_mem _ _)
    (pow_mem hw.matrix_relation_of_mem Y)), scalar_extension_condition_1.residue_congr_mul φ (natCast_mem _ _) (pow_mem hw.matrix_relation_of_mem Y), scalar_extension_condition_1.valuation_bound_of_curve_expansion φ hw.matrix_relation_of_mem, scalar_extension_condition_1.val_nat_cast, norm_mul,
    norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have a1 : (((2 * N) ^ Y : ℕ) : ℝ) ≤ (2 * 2 ^ X) ^ Y := by exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h_arg_234) Y
  have a2 : (2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X * 2 ^ g) ^ E' ≤ 2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y := by
    generalize 2 ^ X * ρ ^ X = β at h_le_6287
    simp only [mul_pow, ← pow_mul]
    gcongr <;> first | exact one_le_two | omega
  calc _ ≤ ‖val φ w‖ * ((2 * 2 ^ X) ^ Y * ‖val φ w‖ ^ Y) * (2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y) :=
        mul_le_mul (by gcongr) (this.trans a2) (norm_nonneg _) (by positivity)
    _ = 2 ^ ((2 * X + 3) * Y) * ((ω * ‖val φ w‖) ^ (Y + 1) * ρ ^ (X * Y)) := by ring
    _ = _ := by rw [hω, ← pow_add]

end is_admissible_matrix.galois_equivariant_correspondence_growth.K
