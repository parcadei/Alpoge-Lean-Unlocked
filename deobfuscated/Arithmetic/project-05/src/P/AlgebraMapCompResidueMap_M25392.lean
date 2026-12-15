module
public import P.Bounded_M83086
public import P.LocalFactorCongruence_M77189
public import P.LinearHeightEstimate_M70783
public import P.AlgebraMapCompResidueMap_M91358
public import P.WeightedMonomialMem_M73043

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc
open Polynomial NumberField w_arith.exists_symplectic_action_with_shift.Core

def auxiliary_degree_condition_1 (δ k₁ k₂ cN : ℕ) : Prop :=
  ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : PolynomialListBounds ℚ η ζ)
    (S : 𝒞.WeightFiltrationSplitting (algebraMap ℚ L) A E) (a₀ : A) (ideal_multiplicity_le : Bool) (Ps : Finset ℕ) (w : ℕ → IntegralFieldRealization L) (matrix_radius_condition : ℕ → ℕ),
    Nat.card (L ≃ₐ[ℚ] L) ≤ δ → Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → 𝒞.D ≠ 0 →
    let v : ℚ[X] → L → L := fun a x => aeval x a / (𝒞.D : L)
    (∀ q ∈ Ps, Over (w q) q ∧ Bounded_1 S.Θ (w q) q (matrix_radius_condition q) ∧ (∀ i, Bounded_1 (S.ρ i) (w q) q (matrix_radius_condition q)) ∧
      (∀ a, domain_vector_condition (w q) q (-matrix_radius_condition q) (v 𝒞.be (S.Θ a)) ∧ ∀ j, domain_vector_condition (w q) q (-matrix_radius_condition q) (v (𝒞.y j) (S.Θ a))) ∧
      (∀ i σ, domain_vector_condition (w q) q (-matrix_radius_condition q) (v (𝒞.adjoint_conjugate_bracket_coordinates i) (S.ρ i σ))) ∧
      (∀ j, domain_vector_condition (w q) q 0 (v (𝒞.y j) (S.Θ a₀))) ∧ (∀ i, domain_vector_condition (w q) q 0 (v (𝒞.adjoint_conjugate_bracket_coordinates i) (S.ρ i (S.s i a₀)))) ∧
      (w q).valuation L ((q : L) ^ matrix_radius_condition q) ≤ (w q).valuation L (v 𝒞.be (S.Θ a₀)) ∧
      (ideal_multiplicity_le = false → δ < q ∧ ∀ i, mem_and_fixed_by_compatible_automorphisms (w q) (S.ρ i (S.s i a₀)))) →
    ∃ θ e' e vp β, projective_point_field_condition δ (cN * (1 + ∑ q ∈ Ps, (matrix_radius_condition q + 1) * Real.log q)) θ e' e vp β ∧
      (S.filtration_polynomial_data θ e' e vp β).GeneralPosition_1 k₂ ∧ ∀ q ∈ Ps,
        (∀ T, (S.filtration_polynomial_data θ e' e vp β).AuxiliarySizeBounds T → T.AffineRelationSystem k₁ k₂ → ∀ t ∈ T.filtered_piece_le_homogeneous_image, domain_vector_condition (w q) q 0 t) ∧
        exists_invariant_of_bounded_degree (w q) q (v 𝒞.be (S.Θ a₀)) - 1 - complex_structure_intertwine δ ideal_multiplicity_le * (k₁ + 1) ≤ padicValRat q β

def uniform_polynomial_bounds (δ k₁ k₂ c cN : ℕ) : Prop :=
  ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : PolynomialListBounds ℚ η ζ)
    (S : 𝒞.WeightFiltrationSplitting (algebraMap ℚ L) A E) (a₀ : A) (τ : L →+* ℂ) (B h : ℝ),
    Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → Fintype.card η + Fintype.card ζ ≤ c → 𝒞.D ≠ 0 →
    0 ≤ B → 0 ≤ h →
    let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / (𝒞.D : L))‖
    (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp B ∧ v 𝒞.be (S.Θ a) ≤ Real.exp B ∧ (∀ j, v (𝒞.y j) (S.Θ a) ≤ Real.exp B) ∧
      ∀ a' ≠ a, Real.exp (-B) ≤ ‖τ (S.Θ a - S.Θ a')‖) →
    (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp B ∧ v (𝒞.adjoint_conjugate_bracket_coordinates i) (S.ρ i σ) ≤ Real.exp B ∧
      ∀ σ' ≠ σ, Real.exp (-B) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) →
    Real.exp (-B) ≤ v 𝒞.be (S.Θ a₀) → (∀ j, v (𝒞.y j) (S.Θ a₀) ≤ Real.exp h) →
    (∀ i, v (𝒞.adjoint_conjugate_bracket_coordinates i) (S.ρ i (S.s i a₀)) ≤ Real.exp h) →
    ∃ θ e' e vp β, projective_point_field_condition δ (cN * (B + 1)) θ e' e vp β ∧ (S.filtration_polynomial_data θ e' e vp β).GeneralPosition_1 k₂ ∧
      (∀ T, (S.filtration_polynomial_data θ e' e vp β).AuxiliarySizeBounds T → T.AffineRelationSystem k₁ k₂ → ∀ t ∈ T.filtered_piece_le_homogeneous_image, ‖τ t‖ ≤ Real.exp (cN * (h + 1))) ∧
      |(β : ℝ)| ≤ 2 * v 𝒞.be (S.Θ a₀)

open LocalIntegralPolynomial in
theorem galois_bound_of_pos (h_lt_879 : admissible_sequence_family) (h_loc_3615 : dedekind_norm_bound) (h_arg_12106 : dedekind_ideal_condition_15) (h_arg_9487 : dedekind_prime_condition_2) (δ k₁ : ℕ) {k₂ : ℕ}
    (hk₂ : 0 < k₂) : auxiliary_degree_condition_1 δ k₁ k₂ (degree_iteration_bound δ k₁) := by
  intro L η ζ A E _ _ _ _ _ _ _ _ 𝒞 S a₀ ideal_multiplicity_le Ps w B hn hA hE hD v h
  have hδ : 0 < δ := (Fintype.card_pos_iff.2 ⟨a₀⟩).trans_le hA
  have hs : ∀ q ∈ Ps, q.Prime := fun q hq => (h q hq).1.1
  have hDL : algebraMap ℚ L 𝒞.D ≠ 0 := (_root_.map_ne_zero _).2 hD
  obtain ⟨C₀, hC, hC₁, hC₂⟩ : ∃ C₀ : ℕ, (C₀ = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨ C₀ = 0 ∧ ideal_multiplicity_le = false) ∧
      C₀ ≤ (δ + 1) ^ 4 ∧ δ * C₀ ≤ complex_structure_intertwine δ ideal_multiplicity_le := by
    cases ideal_multiplicity_le
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩, Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨_, Or.inl rfl, by gcongr, by rw [complex_structure_intertwine, if_pos rfl]; gcongr⟩
  have ha : ∀ q ∈ Ps, δ ≤ complex_structure_intertwine δ ideal_multiplicity_le ∨ δ < q := fun q hq => by
    rcases Bool.eq_false_or_eq_true ideal_multiplicity_le with hc | hc
    · exact Or.inl (by rw [complex_structure_intertwine, if_pos hc]; exact Nat.le_mul_of_pos_right _ (by positivity))
    · exact Or.inr ((h q hq).2.2.2.2.2.2.2.2 hc).1
  have hsep : ∀ i q, C₀ + 1 + Fintype.card (E i) ^ 2 * (2 * B q + 1) ≤ quartic_degree_height_bound δ (B q) := fun i q => by
    have := hE i
    rw [quartic_degree_height_bound]
    gcongr
  choose θ h_loc_20070 h_loc_5006 _ h_loc_9351 hθ using fun i => normalized_inverse_family_bounds h_loc_3615 h_lt_879 h_arg_9487 (S.equivariant_filtration_at i (S.s i a₀)) Ps w B
    (fun _ => C₀) fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i, hC.imp_right fun hc =>
      ⟨hc.1, hn.trans_lt ((h q hq).2.2.2.2.2.2.2.2 hc.2).1, ((h q hq).2.2.2.2.2.2.2.2 hc.2).2 i⟩⟩
  choose e' hed h_le_7546 he0 lie_bracket_eq_zero_of_ne using fun i => exists_rat_poly_of_normalized_inverse h_arg_12106 h_arg_9487 (S.equivariant_filtration_at i (S.s i a₀)) Ps w B
    fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i⟩
  have psum := fun (e : ℚ[X]) q hq => local_vector_approximation (h q hq).1 (fun a => aeval (S.Θ a) e)
    ((S.filtration_of_element a₀).SquareCornerBounds (w q)) (a₀ := a₀) ⟨AlgEquiv.refl, fun _ => rfl, rfl⟩ (N := residue_degree_bound_2 δ (B q)) hA
    (by rw [residue_degree_bound_2]; omega) (ha q hq) hk₂
  obtain ⟨e, hd, hh, eva_108, he⟩ : ∃ e : ℚ[X], e.degree < δ ∧
      (∀ k, Height.logHeight₁ (e.coeff k) ≤ degree_iteration_bound δ k₁ * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q)) ∧
      ∑ a, aeval (S.Θ a) e ^ k₂ ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, domain_vector_condition (w q) q 0 (aeval (S.Θ a) e) ∧
        ((S.filtration_of_element a₀).SquareCornerBounds (w q) a → domain_vector_condition (w q) q (residue_degree_bound_2 δ (B q)) (aeval (S.Θ a) e - 1)) ∧
        (¬ (S.filtration_of_element a₀).SquareCornerBounds (w q) a → domain_vector_condition (w q) q (residue_degree_bound_2 δ (B q)) (aeval (S.Θ a) e)) := by
    rcases Ps.eq_empty_or_nonempty with hP | ⟨q, hq⟩
    · refine ⟨1, by rw [degree_one]; exact_mod_cast hδ, fun k => ?_, ?_, by simp [hP]⟩
      · rw [coeff_one, hP]
        split_ifs <;> simp
      · simpa using (Fintype.card_pos_iff.2 ⟨a₀⟩).ne'
    · obtain ⟨e, hd, hh, he⟩ := exists_rat_poly_with_precision h_arg_12106 h_arg_9487 (S.filtration_of_element a₀) Ps w B (fun q => residue_degree_bound_2 δ (B q))
        fun q hq => ⟨(h q hq).1, (h q hq).2.1⟩
      exact ⟨e, hd.trans_le (by exact_mod_cast hA), log_height_coeff_bound k₁ hA (fun _ => le_rfl) hh,
        (psum e q hq (he q hq)).local_factor_congruence (h q hq).1, he⟩
  let m : ℕ → ℤ := fun q => ⌊exists_invariant_of_bounded_degree (w q) q (v 𝒞.be (S.Θ a₀))⌋
  have hm : ∀ q ∈ Ps, domain_vector_condition (w q) q (m q) (v 𝒞.be (S.Θ a₀)) ∧ -(B q : ℤ) ≤ m q ∧ m q ≤ B q := fun q hq => by
    have h1 : integral_lift_condition (w q) q (B q) (v 𝒞.be (S.Θ a₀)) := by
      rw [integral_lift_condition, zpow_natCast, ← map_pow]
      exact (h q hq).2.2.2.2.2.2.2.1
    have h2 := valuation_le_pow_floor_order (h q hq).1 (h1.local_factor_congruence (h q hq).1)
    refine ⟨domain_condition_iff_valuation_le.2 h2, le_floor_order_of_domain_vector (h q hq).1 (h1.local_factor_congruence (h q hq).1) ((h q hq).2.2.2.1 a₀).1, ?_⟩
    by_contra hlt
    exact (zpow_lt_of_lt_one (valuation_over_ne_zero (h q hq).1) (valuation_norm_prime_lt_one (h q hq).1)
      (not_le.1 hlt)).not_ge (le_trans h1 h2)
  have hK : (complex_structure_intertwine δ ideal_multiplicity_le : ℤ) * (k₁ + 1) + 1 ≤ degree_iteration_bound δ k₁ := by exact_mod_cast corner_size_le_auxiliary_bound δ k₁ ideal_multiplicity_le
  have ha0 : (0 : ℤ) ≤ complex_structure_intertwine δ ideal_multiplicity_le := Int.natCast_nonneg _
  have hak : (0 : ℤ) ≤ complex_structure_intertwine δ ideal_multiplicity_le * k₁ := by positivity
  have h_le_6544 : ∀ q, (B q : ℤ) ≤ degree_iteration_bound δ k₁ * B q := fun q =>
    le_mul_of_one_le_left (Int.natCast_nonneg _) (by linarith)
  have hP0 := fun n => (_root_.map_ne_zero (algebraMap ℚ L)).2 (prime_power_product_ne_zero (fun q hq => (hs q hq).ne_zero) n)
  refine ⟨θ, e', e, ideal_component_at_place Ps fun _ => complex_structure_intertwine δ ideal_multiplicity_le, ideal_component_at_place Ps fun q => m q - complex_structure_intertwine δ ideal_multiplicity_le * (k₁ + 1),
    ⟨?_, prime_power_product_height_le hs fun q _ => ?_, prime_power_product_height_le hs fun q hq => ?_⟩,
    ⟨hDL, hP0 _, hP0 _, h_loc_9351, he0, eva_108⟩, fun q hq => ⟨fun T hF hT => ?_, ?_⟩⟩
  · rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl)
    · exact ⟨(h_loc_20070 i).trans_le (by exact_mod_cast hE i), log_height_coeff_bound k₁ (hE i) (fun q => (hsep i q).trans (by
        have := Nat.le_mul_of_pos_left (quartic_degree_height_bound δ (B q)) hδ
        rw [residue_degree_bound_2]
        omega)) (h_loc_5006 i)⟩
    · exact ⟨(hed i).trans_le (by exact_mod_cast hE i), log_height_coeff_bound k₁ (hE i) (fun q => by
        rw [residue_degree_bound_2]
        omega) (h_le_7546 i)⟩
    · exact ⟨hd, hh⟩
  · rw [abs_of_nonneg ha0]
    linarith [h_le_6544 q, Int.natCast_nonneg (B q)]
  · obtain ⟨-, h1, h2⟩ := hm q hq
    rw [abs_le]
    constructor <;> linarith [h_le_6544 q]
  · obtain ⟨hq', -, -, hb, h_loc_20426, hy₀, hz₀, -⟩ := h q hq
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := hF
    have div : ∀ {x y : L}, algebraMap ℚ L 𝒞.D * x = y → x = y / (𝒞.D : L) := fun hxy => by
      rw [← hxy, ← eq_ratCast (algebraMap ℚ L), mul_div_cancel_left₀ _ hDL]
    have h_loc_8103 : ∀ i σ, T.exists_rational_intertwiner_of_weight_vanishing i σ = aeval (S.ρ i σ) (θ i) := fun i σ => (f₄ i σ).1
    have h_loc_22782 : ∀ i σ, T.ep' i σ = aeval (S.ρ i σ) (e' i) := fun i σ => (f₄ i σ).2.1
    have specialize_integer_variables : ∀ i σ, T.z i σ = v (𝒞.adjoint_conjugate_bracket_coordinates i) (S.ρ i σ) := fun i σ => div (f₄ i σ).2.2
    have h_loc_10273 : ∀ a, T.f670928 a = aeval (S.Θ a) e := fun a => (f₅ a).1
    have h_loc_17589 : ∀ a, T.be a = v 𝒞.be (S.Θ a) := fun a => div (f₅ a).2.1
    have specialize_coefficients : ∀ j a, T.y j a = v (𝒞.y j) (S.Θ a) := fun j a => div ((f₅ a).2.2 j)
    have map_eval_rename_1 : (w q).valuation L T.vp = (w q).valuation L (q : L) ^ (complex_structure_intertwine δ ideal_multiplicity_le : ℤ) :=
      f₂ ▸ valuation_prime_power_product hs _ hq' hq
    have eβ : (w q).valuation L T.β = (w q).valuation L (q : L) ^ (m q - complex_structure_intertwine δ ideal_multiplicity_le * (k₁ + 1)) :=
      f₃ ▸ valuation_prime_power_product hs _ hq' hq
    refine integral_weight_estimate T hq' hT (a := complex_structure_intertwine δ ideal_multiplicity_le) (B := B q) (G := δ * quartic_degree_height_bound δ (B q))
      (N := residue_degree_bound_2 δ (B q)) (m := m q) ((S.filtration_of_element a₀).SquareCornerBounds (w q)) (fun i => (S.equivariant_filtration_at i (S.s i a₀)).SquareCornerBounds (w q))
      (fun i a ha => by rw [f₁]; exact S.square_corner_bounds_restrict ha i) (by rw [residue_degree_bound_2]; omega) (hm q hq).2.2
      (fun i σ => h_loc_8103 i σ ▸ (hθ i q hq).1 σ) (fun i σ => h_loc_22782 i σ ▸ lie_bracket_eq_zero_of_ne i q hq σ)
      (fun i σ => specialize_integer_variables i σ ▸ ⟨fun hn => domain_vector_of_integral _ hn _ _ (hz₀ i), h_loc_20426 i σ⟩) (fun i σ => ⟨fun hn => ?_, ?_⟩)
      (fun a => h_loc_10273 a ▸ ⟨(he q hq a).1, (he q hq a).2.2⟩)
      (fun j a => specialize_coefficients j a ▸ ⟨fun hn => domain_vector_of_integral _ hn _ _ (hy₀ j), (hb a).2 j⟩)
      (fun a => h_loc_17589 a ▸ ⟨fun hn => domain_vector_of_integral _ hn _ _ (hm q hq).1, (hb a).1⟩) (domain_condition_iff_valuation_le.2 map_eval_rename_1.le) ?_ ?_
    · refine integral_lift_prod_erase hq' _ σ (hE i) hC₂ fun j hj => ?_
      rw [h_loc_8103, h_loc_8103]
      exact integral_lift_sub _ hn hj _ (hθ i q hq).2.2
    · refine integral_lift_prod_erase hq' _ σ (hE i) (Nat.mul_le_mul_left δ (hsep i q)) fun j hj => ?_
      rw [h_loc_8103, h_loc_8103]
      exact (not_le.1 (mt domain_condition_iff_valuation_le.2 ((hθ i q hq).2.1 σ j hj.symm))).le
    · rw [integral_lift_condition, map_mul, map_pow, map_eval_rename_1, eβ, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ (valuation_over_ne_zero hq')]
      exact valuation_prime_zpow_antitone hq' (by push_cast; omega)
    · simp only [h_loc_10273]
      exact psum e q hq (he q hq)
  · rw [padic_val_prime_product hs _ hq]
    push_cast
    linarith [Int.sub_one_lt_floor (exists_invariant_of_bounded_degree (w q) q (v 𝒞.be (S.Θ a₀)))]

variable {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ] {𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ} {δ k k₁ k₂ M N : ℕ}
  {D' : MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ} {b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ}

theorem polynomial_bound_without_auxiliary {eval_sum_smul_basis cN : ℕ} (uniform_points_of_dehomogenization : parametric_coefficient_condition 𝒜 δ k 𝒜.inf eval_sum_smul_basis) (hle_103 : uniform_polynomial_bounds δ k₁ k₂ (Fintype.card η + Fintype.card ζ) cN)
    (h_arg_4990 : polynomial_list_bound (period_polynomial_bounds 𝒜 δ none) k₁ k₂ D' N b) : nilpotent_parameter_condition 𝒜 δ k N D' b (cN * (eval_sum_smul_basis + 1)) := by
  intro J c t L _ _ _ ϑ τ h exists_ad_nilpotent_eigenvector_of_row_pairings hh hy hz
  obtain ⟨A, E, _, _, _, S, a₀, _, hΘ, hA, hE, -, -, -, hτ⟩ := uniform_points_of_dehomogenization J c t L ϑ exists_ad_nilpotent_eigenvector_of_row_pairings
  obtain ⟨h_arg_8609, h_loc_14146, h_arg_5759⟩ := hτ τ
  have blo_104 : 1 ≤ J := exists_ad_nilpotent_eigenvector_of_row_pairings.size.1
  have hD : (exists_finite_lie_representatives 𝒜 𝒜.inf c t).D ≠ 0 := exists_ad_nilpotent_eigenvector_of_row_pairings.statement_proved_2.2.1
  have hxi : ∀ i, S.ρ i (S.s i a₀) = 𝒜.definable_exists_coordinates c t ϑ 𝒜.inf i := by
    intro i
    rw [← S.exists_rational_intertwiner_of_weight_vanishing i a₀, hΘ]
    exact evaluation_residue_compatibility c t _ ϑ
  have com_102 : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (x : L),
      aeval x (P.map (normalized_residue_map c t)) / (((exists_finite_lie_representatives 𝒜 𝒜.inf c t).D : ℚ) : L) =
        residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) x P / normalized_residue_map c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) 𝒜.D := fun P x =>
    congrArg₂ (· / ·) (by rw [aeval_def]; exact evaluation_residue_compatibility c t P x) (cast_normalized_residue_map c t 𝒜.D)
  have shi_101 : ∀ j, ‖τ (aeval (S.Θ a₀) ((exists_finite_lie_representatives 𝒜 𝒜.inf c t).y j) / (((exists_finite_lie_representatives 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤
      Real.exp h := fun j => by
    rw [hΘ]; exact (congrArg (fun z => ‖τ z‖) (com_102 _ ϑ)).le.trans (hy j)
  have projective_filtration_family : ∀ i, ‖τ (aeval (S.ρ i (S.s i a₀)) ((exists_finite_lie_representatives 𝒜 𝒜.inf c t).adjoint_conjugate_bracket_coordinates i) /
      (((exists_finite_lie_representatives 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤ Real.exp h := fun i => by
    rw [hxi i]; exact (congrArg (fun z => ‖τ z‖) (com_102 _ _)).le.trans (hz i)
  have hbe : aeval (S.Θ a₀) (exists_finite_lie_representatives 𝒜 𝒜.inf c t).be / (((exists_finite_lie_representatives 𝒜 𝒜.inf c t).D : ℚ) : L) =
      𝒜.bilinear_map_mem_of_compatible c t ϑ 𝒜.inf := by
    rw [hΘ]; exact com_102 _ ϑ
  obtain ⟨θ, e', e, vp, β, h_loc_5159, h_loc_8050, h_loc_2306, hβ⟩ :=
    hle_103 L η ζ A E (exists_finite_lie_representatives 𝒜 𝒜.inf c t) S a₀ τ (eval_sum_smul_basis * J) h hA hE le_rfl hD
      (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hh h_arg_8609 h_loc_14146 h_arg_5759 shi_101 projective_filtration_family
  have exists_weighted_homogeneous_monic_relation : ∀ p ∈ Set.range θ ∪ Set.range e' ∪ {e}, p.degree < δ := fun p hp => (h_loc_5159.1 p hp).1
  have key : (cN : ℝ) * (eval_sum_smul_basis * J + 1) ≤ ((cN * (eval_sum_smul_basis + 1) : ℕ) : ℝ) * J := by
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg eval_sum_smul_basis : (0 : ℝ) ≤ eval_sum_smul_basis)]
  have h_ne_zero_1056 : β ≠ 0 := fun h0 => h_loc_8050.2.2.1 (by
    change algebraMap ℚ L β = 0
    rw [h0, map_zero])
  refine ⟨extended_coefficient_vector θ e' e vp β, fun v => ?_, by simpa [extended_coefficient_vector] using h_ne_zero_1056, ?_, fun t' valuation_transfer_of_weights h_loc_14439 => ?_⟩
  · rcases v with ⟨i, j, l⟩ | l | j
    · simp only [extended_coefficient_vector]
      split_ifs
      · exact ((h_loc_5159.1 (θ i) (by simp)).2 l).trans key
      · exact ((h_loc_5159.1 (e' i) (by simp)).2 l).trans key
    · exact ((h_loc_5159.1 e (by simp)).2 l).trans key
    · simp only [extended_coefficient_vector]
      split_ifs
      · exact h_loc_5159.2.1.trans key
      · exact h_loc_5159.2.2.trans key
  · have : |(β : ℝ)| ≤ 2 * ‖τ (𝒜.bilinear_map_mem_of_compatible c t ϑ 𝒜.inf)‖ := by rw [← hbe]; exact hβ
    simpa [extended_coefficient_vector] using this
  · have h_le_4758 := parametric_polynomial_specialization (L := L) 𝒜 δ c t θ e' e vp β
      (fun i => exists_weighted_homogeneous_monic_relation _ (by simp)) (fun i => exists_weighted_homogeneous_monic_relation _ (by simp)) (exists_weighted_homogeneous_monic_relation _ (by simp)) t' valuation_transfer_of_weights h_loc_14439
    obtain ⟨-, hCS⟩ := h_arg_4990 L (normalized_residue_map c fun l => (t' l : L))
    obtain ⟨h_arg_692, hunit⟩ := hCS A E (h_le_4758.weighted_monomial_mem (S.filtration_polynomial_data θ e' e vp β))
    have h_loc_8857 : normalized_residue_map c (fun l => (t' l : L)) D' ≠ 0 := h_arg_692 ((h_le_4758.general_position_iff _ k₂).2 h_loc_8050)
    refine ⟨fun h0 => h_loc_8857 (by rw [← cast_normalized_residue_map, h0, Rat.cast_zero]), fun a => ?_⟩
    obtain ⟨T, r, h_loc_15316, h_loc_2816, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.2 h_loc_8857)
    have h_mem_771 : r a ∈ T.filtered_piece_le_homogeneous_image := hrange ▸ Set.mem_range_self a
    have hb := h_loc_2306 T ((h_le_4758.auxiliary_size_bounds_iff _ T).1 h_loc_15316) h_loc_2816 (r a) h_mem_771
    have hra : ((normalized_residue_map c t' (b a) / normalized_residue_map c t' D' ^ N : ℚ) : L) = r a := by
      rw [Rat.cast_div, Rat.cast_pow, cast_normalized_residue_map, cast_normalized_residue_map, ← hr a]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ h_loc_8857)
    have hnorm : ∀ x : ℚ, ‖τ (x : L)‖ = |(x : ℝ)| := fun x => by
      rw [map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, hra]
    refine hb.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg eval_sum_smul_basis : (0 : ℝ) ≤ eval_sum_smul_basis)]

namespace Sized_1

theorem algebra_map_comp_residue_map {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ) :
    (algebraMap ℚ L).comp (normalized_residue_map c t) = normalized_residue_map c (fun l => (t l : L)) := by
  rw [comp_normalized_residue_map]; congr 1

theorem evaluation_residue_compatibility {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (x : L) :
    (P.map (normalized_residue_map c t)).eval₂ (algebraMap ℚ L) x = residue_weighted_subobject c (fun l => (t l : L)) x P := by
  rw [eval₂_map, algebra_map_comp_residue_map]; rfl

theorem normalized_residue_rename {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t : σ ⊕ ν → ℚ) (t' : σ ⊕ NilpotentPeriodMap ν ζ φ δ → ℚ) (ht : t' ∘ padic_complex_valuation_partial_deriv = t) :
    (normalized_residue_map c fun l => (t' l : L)).comp
        (MvPolynomial.rename (R := ℤ) (Sum.map id (padic_complex_valuation_partial_deriv (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      (algebraMap ℚ L).comp (normalized_residue_map c t) := by
  subst ht
  rw [algebra_map_comp_residue_map]
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [normalized_residue_map]
  · rcases i with g | l <;> simp [normalized_residue_map, padic_complex_valuation_partial_deriv]

theorem polynomial_bound_with_auxiliary (h_arg_11715 : prime_weight_threshold_condition) (h_arg_6723 : domain_vector_iff_le_padic_val_rat) {g : φ} {logarithmic_error_bound_1 cN : ℕ} (hS : parametric_coefficient_condition 𝒜 δ k g logarithmic_error_bound_1)
    (hN : auxiliary_degree_condition_1 δ k₁ k₂ cN) (h_arg_4990 : polynomial_list_bound (period_polynomial_bounds 𝒜 δ (some g)) k₁ k₂ D' N b) :
    local_nilpotent_parameter_condition 𝒜 δ k k₁ N g D' b (cN * (1 + logarithmic_error_bound_1 + k)) := by
  intro J c t L _ _ _ ϑ Ps w exists_ad_nilpotent_eigenvector_of_row_pairings h_loc_1950 hPs
  obtain ⟨A, E, _, _, _, S, a₀, V, hΘ, hA, hE, hV0, h_mem_788, hfin, -⟩ := hS J c t L ϑ exists_ad_nilpotent_eigenvector_of_row_pairings
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ → IntegralFieldRealization L, ∀ p : Nat.Primes, w' p = w p :=
    ⟨fun n => if h : n.Prime then w ⟨n, h⟩ else w ⟨2, Nat.prime_two⟩, fun p => dite_eq_left p.2⟩
  have hx : ∀ i, S.ρ i (S.s i a₀) = 𝒜.definable_exists_coordinates c t ϑ g i := fun i => by
    rw [← S.exists_rational_intertwiner_of_weight_vanishing i a₀, hΘ]; exact evaluation_residue_compatibility c t (𝒜.exists_rational_intertwiner_of_weight_vanishing g i) ϑ
  obtain ⟨θ, e', e, vp, β, h_loc_22687, h_loc_8050, hq⟩ := hN L η ζ A E (exists_finite_lie_representatives 𝒜 g c t) S a₀ (𝒜.ideal_multiplicity_le g)
    (Ps.image fun p : Nat.Primes => (p : ℕ)) w' (fun q => padicValNat q V) exists_ad_nilpotent_eigenvector_of_row_pairings.field.1 hA hE
    exists_ad_nilpotent_eigenvector_of_row_pairings.statement_proved_2.2.1 (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨h_iff_29, hyv, bounded_specialize_integer_variables, h_loc_16502⟩ := hPs p hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := hfin (w p) p h_iff_29
      rw [hw' p]
      refine ⟨h_iff_29, h1, h2, h3, h4, fun j => ?_, fun i => ?_, h5, fun hc => ⟨(h_loc_16502 hc).1, fun i => ?_⟩⟩
      · show (w p).valuation L (aeval (S.Θ a₀) ((𝒜.y g j).map (normalized_residue_map c t)) / ((normalized_residue_map c t 𝒜.D : ℚ) : L)) ≤
          (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hΘ, cast_weighted_residue, zpow_zero, map_one]; exact hyv j
      · show (w p).valuation L (aeval (S.ρ i (S.s i a₀)) ((𝒜.adjoint_conjugate_bracket_coordinates g i).map (normalized_residue_map c t)) /
          ((normalized_residue_map c t 𝒜.D : ℚ) : L)) ≤ (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hx i, cast_weighted_residue, zpow_zero, map_one]; exact bounded_specialize_integer_variables i
      · rw [hx i]; exact (h_loc_16502 hc).2 i)
  have hH : (cN : ℝ) * (1 + ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)),
      ((padicValNat q V : ℝ) + 1) * Real.log q) ≤ ((cN * (1 + logarithmic_error_bound_1 + k) : ℕ) : ℝ) * J := by
    have h_loc_3728 := h_arg_11715 V (Ps.image fun p : Nat.Primes => (p : ℕ)) hV0 fun q hq => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hq; exact p.2
    have hsum : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q ≤ k * J := by
      rw [Finset.sum_image (g := fun p : Nat.Primes => (p : ℕ)) fun a _ b _ h => Subtype.ext h]; exact h_loc_1950
    rw [← sub_nonneg]
    have blo_104 := exists_ad_nilpotent_eigenvector_of_row_pairings.size.1
    have hle_103 : (0 : ℝ) ≤ cN := Nat.cast_nonneg _
    have hsplit : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), ((padicValNat q V : ℝ) + 1) * Real.log q =
        ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), (padicValNat q V : ℝ) * Real.log q +
          ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (h_loc_3728.trans h_mem_788) hsum) hle_103,
      mul_le_mul_of_nonneg_left blo_104 hle_103]
  refine ⟨parameter_coeff_vector δ θ e' e vp β, fun v => ?_,
    fun h0 => h_loc_8050.2.2.1 (by show algebraMap ℚ L β = 0; rw [show β = 0 from h0, map_zero]),
    fun p hp => ?_, fun t' ht hY => ?_⟩
  · rcases v with ⟨i, j, k⟩ | k | j
    · fin_cases j
      · exact ((h_loc_22687.1 (θ i) (by simp)).2 k).trans hH
      · exact ((h_loc_22687.1 (e' i) (by simp)).2 k).trans hH
    · exact ((h_loc_22687.1 e (by simp)).2 k).trans hH
    · fin_cases j
      · exact h_loc_22687.2.1.trans hH
      · exact h_loc_22687.2.2.trans hH
  · have hbv : aeval (S.Θ a₀) ((𝒜.be g).map (normalized_residue_map c t)) / ((normalized_residue_map c t 𝒜.D : ℚ) : L) = 𝒜.bilinear_map_mem_of_compatible c t ϑ g := by
      rw [hΘ]; exact cast_weighted_residue c t (𝒜.be g) 𝒜.D ϑ
    have h_loc_8341 := (hq p (Finset.mem_image_of_mem _ hp)).2
    rw [hw' p] at h_loc_8341
    rw [← hbv]; exact h_loc_8341
  · have exists_weighted_homogeneous_monic_relation : ∀ a ∈ Set.range θ ∪ Set.range e' ∪ {e}, a.degree < δ := fun a ha => (h_loc_22687.1 a ha).1
    have hSI : (period_polynomial_bounds 𝒜 δ (some g)).PolynomialDataAgreement (normalized_residue_map c fun l => (t' l : L))
        ((exists_finite_lie_representatives 𝒜 g c t).filtration_polynomial_data θ e' e vp β) (algebraMap ℚ L) :=
      { D := RingHom.congr_fun (normalized_residue_rename c t t' ht) 𝒜.D
        vp := (eval_slice_variable c t' (some g) (.inr (.inr 0))).trans (by rw [hY]; rfl)
        β := (eval_slice_variable c t' (some g) (.inr (.inr 1))).trans (by rw [hY]; rfl)
        W := eval_rename_of_comp_eq c t t' ht 𝒜.W
        be := eval_rename_of_comp_eq c t t' ht (𝒜.be g)
        e := map_sum_monomials_eq_map _ _ (fun k => MvPolynomial.X (Sum.inr (slice_intersection_dimension_bound (σ := σ) (some g) (.inr (.inl k)))))
          e (exists_weighted_homogeneous_monic_relation e (by simp)) fun k => (eval_slice_variable c t' (some g) (.inr (.inl k))).trans (by rw [hY]; rfl)
        y := fun j => eval_rename_of_comp_eq c t t' ht (𝒜.y g j)
        exists_rational_intertwiner_of_weight_vanishing := fun i => eval_rename_of_comp_eq c t t' ht (𝒜.exists_rational_intertwiner_of_weight_vanishing g i)
        prime_ideal_matrix_lift := fun i => eval_rename_of_comp_eq c t t' ht (𝒜.prime_ideal_matrix_lift g i)
        adjoint_conjugate_bracket_coordinates := fun i => eval_rename_of_comp_eq c t t' ht (𝒜.adjoint_conjugate_bracket_coordinates g i)
        θ := fun i => map_sum_monomials_eq_map _ _
          (fun k => MvPolynomial.X (Sum.inr (slice_intersection_dimension_bound (σ := σ) (some g) (.inl (i, 0, k))))) (θ i) (exists_weighted_homogeneous_monic_relation _ (by simp))
          fun k => (eval_slice_variable c t' (some g) (.inl (i, 0, k))).trans (by rw [hY]; rfl)
        e' := fun i => map_sum_monomials_eq_map _ _
          (fun k => MvPolynomial.X (Sum.inr (slice_intersection_dimension_bound (σ := σ) (some g) (.inl (i, 1, k))))) (e' i) (exists_weighted_homogeneous_monic_relation _ (by simp))
          fun k => (eval_slice_variable c t' (some g) (.inl (i, 1, k))).trans (by rw [hY]; rfl) }
    obtain ⟨-, hC⟩ := h_arg_4990 L (normalized_residue_map c fun l => (t' l : L))
    obtain ⟨hgen, hunit⟩ := hC A E ((S.filtration_polynomial_data θ e' e vp β).transport_weight_filtration_splitting hSI)
    have h_loc_21215 := hgen (PolynomialListBounds.WeightFiltrationSplitting.general_position_of_certificate hSI _ h_loc_8050)
    have hχ : ∀ P, normalized_residue_map c (fun l => (t' l : L)) P = ((normalized_residue_map c t' P : ℚ) : L) := fun P => by
      rw [← map_normalized_residue_1, eq_ratCast]
    have h_ne_zero_9 : normalized_residue_map c t' D' ≠ 0 := fun h => h_loc_21215 (by rw [hχ, h, Rat.cast_zero])
    obtain ⟨T, r, h_loc_9256, h_loc_852, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.mpr h_loc_21215)
    refine ⟨h_ne_zero_9, fun p hp a => ?_⟩
    have h_loc_10555 := (hq p (Finset.mem_image_of_mem _ hp)).1 T (PolynomialListBounds.WeightFiltrationSplitting.auxiliary_size_bounds_of_certificate hSI _ h_loc_9256) h_loc_852 (r a)
      (by rw [← hrange]; exact Set.mem_range_self a)
    rw [hw' p] at h_loc_10555
    have hra : r a = ((normalized_residue_map c t' (b a) / normalized_residue_map c t' D' ^ N : ℚ) : L) := by
      have h1 := hr a
      rw [hχ, hχ] at h1
      rw [Rat.cast_div, Rat.cast_pow, eq_div_iff (pow_ne_zero _ (by exact_mod_cast h_ne_zero_9)), mul_comm]
      exact h1
    rw [hra] at h_loc_10555
    by_cases hx0 : normalized_residue_map c t' (b a) / normalized_residue_map c t' D' ^ N = 0
    · simp [hx0]
    · exact (h_arg_6723 L (w p) p 0 _ (hPs p hp).1 hx0).mp h_loc_10555

def number_field_exponent_bound (e : ℕ → ℕ) (G : ℕ) : ℕ := degree_iteration_bound G G * (1 + e G + G)
def number_field_growth_bound_2 (e : ℕ → ℕ) (G : ℕ) : ℕ := linear_height_polynomial_bound G G G * (e G + 1)

theorem polynomial_condition_of_finite_growth (h_arg_11715 : prime_weight_threshold_condition) (h_arg_6723 : domain_vector_iff_le_padic_val_rat) (h_lt_879 : admissible_sequence_family) (h_loc_3615 : dedekind_norm_bound) (h_arg_12106 : dedekind_ideal_condition_15)
    (h_arg_9487 : dedekind_prime_condition_2) {e : ℕ → ℕ} (hS : admissible_exponent_sequence e) : number_field_exponent_condition (number_field_exponent_bound e) := by
  intro γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N G g D' b hA hG hk₂ h_arg_4990 J c t L _ _ _ ϑ Ps w exists_ad_nilpotent_eigenvector_of_row_pairings hsum hPs
  obtain ⟨Y, h₁, h₂⟩ := polynomial_bound_with_auxiliary h_arg_11715 h_arg_6723 (hS γ σ ν η ζ φ 𝒜 δ k G g hA (by omega))
    (galois_bound_of_pos h_lt_879 h_loc_3615 h_arg_12106 h_arg_9487 δ k₁ hk₂) h_arg_4990 J c t L ϑ Ps w exists_ad_nilpotent_eigenvector_of_row_pairings hsum hPs
  refine ⟨Y, fun v => (h₁ v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (zero_le_one.trans exists_ad_nilpotent_eigenvector_of_row_pairings.size.1)), h₂⟩
  unfold number_field_exponent_bound degree_iteration_bound
  gcongr <;> omega

theorem polynomial_relation_of_finite_growth (h_le_1577 : dedekind_ideal_condition_3) {e : ℕ → ℕ} (hS : admissible_exponent_sequence e) : polynomial_exponent_bound_1 (number_field_growth_bound_2 e) := by
  intro γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N G D' b hA hG hk₂ h_arg_4990 J c t L _ _ _ ϑ τ h exists_ad_nilpotent_eigenvector_of_row_pairings hh hy hz
  obtain ⟨Y, h₁, h₂, h₃, h₄⟩ := polynomial_bound_without_auxiliary (hS γ σ ν η ζ φ 𝒜 δ k G _ hA (by omega)) (galois_family_bound h_le_1577 δ k₁ k₂ _ hk₂) h_arg_4990
    J c t L ϑ τ h exists_ad_nilpotent_eigenvector_of_row_pairings hh hy hz
  have le : ((linear_height_polynomial_bound δ k₂ (Fintype.card η + Fintype.card ζ) * (e G + 1) : ℕ) : ℝ) ≤ number_field_growth_bound_2 e G := by
    refine Nat.cast_le.2 ?_
    unfold number_field_growth_bound_2 linear_height_polynomial_bound
    gcongr <;> omega
  exact ⟨Y, fun v => (h₁ v).trans (mul_le_mul_of_nonneg_right le (zero_le_one.trans exists_ad_nilpotent_eigenvector_of_row_pairings.size.1)), h₂, h₃, fun t' a a' =>
    ⟨(h₄ t' a a').1, fun i => ((h₄ t' a a').2 i).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right le (by positivity)))⟩⟩

end Sized_1
end w_arith.exists_symplectic_action_with_shift.Loc
