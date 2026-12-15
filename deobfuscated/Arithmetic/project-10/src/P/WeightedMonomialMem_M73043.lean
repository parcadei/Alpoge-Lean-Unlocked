module
public import P.AuxiliaryCondition_M10469

@[expose] public section

open scoped BigOperators

noncomputable section

namespace w_arith.exists_symplectic_action_with_shift.Loc

open Polynomial NumberField w_arith.exists_symplectic_action_with_shift.Core

theorem algebra_map_comp_residue_map {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ) :
    (algebraMap ℚ L).comp (normalized_residue_map c t) = normalized_residue_map c fun l => (t l : L) := by
  refine MvPolynomial.ringHom_ext (fun r => by simp [normalized_residue_map]) fun i => ?_
  cases i <;> simp [normalized_residue_map, eq_ratCast]

theorem normalized_residue_rename {γ σ ν ζ φ S : Type} [CommRing S] {δ : ℕ} (c : γ → ℤ)
    (x : σ ⊕ NilpotentPeriodMap ν ζ φ δ → S) :
    (normalized_residue_map c x).comp (MvPolynomial.rename (R := ℤ) (Sum.map id (padic_complex_valuation_partial_deriv (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      normalized_residue_map c (x ∘ padic_complex_valuation_partial_deriv) := by
  refine MvPolynomial.ringHom_ext (fun r => by simp [normalized_residue_map]) fun i => ?_
  cases i <;> simp [normalized_residue_map, padic_complex_valuation_partial_deriv]

theorem eval_two_eq_sum_fin {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) {p : R[X]} {n : ℕ}
    (hp : p.degree < n) (x : S) : p.eval₂ f x = ∑ k : Fin n, f (p.coeff k) * x ^ (k : ℕ) := by
  by_cases h0 : p = 0
  · simp [h0]
  · rw [eval₂_eq_sum_range' f ((natDegree_lt_iff_degree_lt h0).2 hp) x,
      Fin.sum_univ_eq_sum_range (fun k => f (p.coeff k) * x ^ k) n]

def extended_coefficient_vector {ζ : Type} {δ : ℕ} (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ) : upper_half_plane_quadruple ζ δ → ℚ
  | .inl (i, j, k) => if j = 0 then (θ i).coeff k else (e' i).coeff k
  | .inr (.inl k) => e.coeff k
  | .inr (.inr j) => if j = 0 then vp else β

structure PolynomialListCompatibility {B B' R η ζ : Type} [CommRing B] [CommRing B'] [CommRing R] (𝒞 : PolynomialListBounds B η ζ) (χ : B →+* R)
    (𝒞' : PolynomialListBounds B' η ζ) (χ' : B' →+* R) : Prop where
  D : χ 𝒞.D = χ' 𝒞'.D
  vp : χ 𝒞.vp = χ' 𝒞'.vp
  β : χ 𝒞.β = χ' 𝒞'.β
  W : 𝒞.W.map χ = 𝒞'.W.map χ'
  prime_ideal_matrix_lift : ∀ i, (𝒞.prime_ideal_matrix_lift i).map χ = (𝒞'.prime_ideal_matrix_lift i).map χ'
  be : ∀ x, 𝒞.be.eval₂ χ x = 𝒞'.be.eval₂ χ' x
  e : ∀ x, 𝒞.e.eval₂ χ x = 𝒞'.e.eval₂ χ' x
  y : ∀ j x, (𝒞.y j).eval₂ χ x = (𝒞'.y j).eval₂ χ' x
  exists_rational_intertwiner_of_weight_vanishing : ∀ i x, (𝒞.exists_rational_intertwiner_of_weight_vanishing i).eval₂ χ x = (𝒞'.exists_rational_intertwiner_of_weight_vanishing i).eval₂ χ' x
  adjoint_conjugate_bracket_coordinates : ∀ i x, (𝒞.adjoint_conjugate_bracket_coordinates i).eval₂ χ x = (𝒞'.adjoint_conjugate_bracket_coordinates i).eval₂ χ' x
  θ : ∀ i x, (𝒞.θ i).eval₂ χ x = (𝒞'.θ i).eval₂ χ' x
  e' : ∀ i x, (𝒞.e' i).eval₂ χ x = (𝒞'.e' i).eval₂ χ' x

section Agree

variable {B B' R η ζ A : Type} {E : ζ → Type} [CommRing B] [CommRing B'] [CommRing R] [Fintype A]
  [∀ i, Fintype (E i)] {𝒞 : PolynomialListBounds B η ζ} {χ : B →+* R} {𝒞' : PolynomialListBounds B' η ζ} {χ' : B' →+* R}

def PolynomialListCompatibility.weighted_monomial_mem (h : PolynomialListCompatibility 𝒞 χ 𝒞' χ') (S : 𝒞'.WeightFiltrationSplitting χ' A E) : 𝒞.WeightFiltrationSplitting χ A E where
  Θ := S.Θ
  ρ := S.ρ
  s := S.s
  inj := S.inj
  weighted_monomial_mem := ⟨h.W.trans S.weighted_monomial_mem.1, fun i => (h.prime_ideal_matrix_lift i).trans (S.weighted_monomial_mem.2 i)⟩
  exists_rational_intertwiner_of_weight_vanishing := fun i a => (h.exists_rational_intertwiner_of_weight_vanishing i _).trans (S.exists_rational_intertwiner_of_weight_vanishing i a)

theorem PolynomialListCompatibility.auxiliary_size_bounds_iff (h : PolynomialListCompatibility 𝒞 χ 𝒞' χ') (S : 𝒞'.WeightFiltrationSplitting χ' A E) (T : RootEnumerationCertificate R η ζ A E) :
    (h.weighted_monomial_mem S).AuxiliarySizeBounds T ↔ S.AuxiliarySizeBounds T := by
  simp only [PolynomialListBounds.WeightFiltrationSplitting.AuxiliarySizeBounds, PolynomialListCompatibility.weighted_monomial_mem, h.D, h.vp, h.β, h.be, h.e, h.y, h.θ, h.e', h.adjoint_conjugate_bracket_coordinates]

theorem PolynomialListCompatibility.general_position_iff (h : PolynomialListCompatibility 𝒞 χ 𝒞' χ') (S : 𝒞'.WeightFiltrationSplitting χ' A E) (k₂ : ℕ) :
    (h.weighted_monomial_mem S).GeneralPosition_1 k₂ ↔ S.GeneralPosition_1 k₂ := by
  simp only [PolynomialListBounds.WeightFiltrationSplitting.GeneralPosition_1, PolynomialListCompatibility.weighted_monomial_mem, h.D, h.vp, h.β, h.e, h.θ, h.e']

end Agree

theorem evaluation_residue_compatibility {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (x : L) :
    (P.map (normalized_residue_map c t)).eval₂ (algebraMap ℚ L) x = P.eval₂ (normalized_residue_map c fun l => (t l : L)) x := by
  rw [eval₂_map, algebra_map_comp_residue_map]

theorem cast_normalized_residue_map {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : ((normalized_residue_map c t P : ℚ) : L) = normalized_residue_map c (fun l => (t l : L)) P := by
  rw [← algebra_map_comp_residue_map c t, RingHom.comp_apply, eq_ratCast]

theorem parametric_polynomial_specialization {γ σ ν η ζ φ L : Type} [Field L] [NumberField L] (𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ)
    (δ : ℕ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ)
    (hθ : ∀ i, (θ i).degree < δ) (lie_bracket_eq_zero_of_ne : ∀ i, (e' i).degree < δ) (he : e.degree < δ)
    (t' : σ ⊕ NilpotentPeriodMap ν ζ φ δ → ℚ) (valuation_transfer_of_weights : t' ∘ padic_complex_valuation_partial_deriv = t) (h_loc_14439 : ∀ v, t' (slice_intersection_dimension_bound none v) = extended_coefficient_vector θ e' e vp β v) :
    PolynomialListCompatibility (period_polynomial_bounds 𝒜 δ none) (normalized_residue_map c fun l => (t' l : L)) ((exists_finite_lie_representatives 𝒜 𝒜.inf c t).filtration_polynomial_data θ e' e vp β)
      (algebraMap ℚ L) := by
  have hχ : (normalized_residue_map c fun l => (t' l : L)).comp
      (MvPolynomial.rename (R := ℤ) (Sum.map id (padic_complex_valuation_partial_deriv (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      (algebraMap ℚ L).comp (normalized_residue_map c t) := by
    rw [normalized_residue_rename, algebra_map_comp_residue_map, ← valuation_transfer_of_weights]
    rfl
  have hV : ∀ v, (normalized_residue_map c fun l => (t' l : L)) (MvPolynomial.X (Sum.inr (slice_intersection_dimension_bound none v))) =
      algebraMap ℚ L (extended_coefficient_vector θ e' e vp β v) := by
    intro v
    simp [normalized_residue_map, h_loc_14439, eq_ratCast]
  have hsum : ∀ (p : ℚ[X]), p.degree < δ → ∀ (V : Fin δ → upper_half_plane_quadruple ζ δ),
      (∀ k, extended_coefficient_vector θ e' e vp β (V k) = p.coeff k) → ∀ x : L,
      (∑ k : Fin δ, C (MvPolynomial.X (R := ℤ) (Sum.inr (slice_intersection_dimension_bound (σ := σ) (ν := ν) none (V k)) : γ ⊕ _)) *
        X ^ (k : ℕ)).eval₂ (normalized_residue_map c fun l => (t' l : L)) x = p.eval₂ (algebraMap ℚ L) x := by
    intro p hp V h_loc_13578 x
    rw [eval_two_eq_sum_fin _ hp x, eval₂_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, hV, h_loc_13578]
  simp only [period_polynomial_bounds, exists_finite_lie_representatives, PolynomialListBounds.filtration_polynomial_data, Option.getD_none]
  refine ⟨RingHom.congr_fun hχ 𝒜.D, by simpa [extended_coefficient_vector] using hV (.inr (.inr 0)),
    by simpa [extended_coefficient_vector] using hV (.inr (.inr 1)), ?_, fun i => ?_, fun x => ?_, fun x => ?_, fun j x => ?_,
    fun i x => ?_, fun i x => ?_, fun i x => ?_, fun i x => ?_⟩
  · rw [Polynomial.map_map, Polynomial.map_map, hχ]
  · rw [Polynomial.map_map, Polynomial.map_map, hχ]
  · rw [eval₂_map, eval₂_map, hχ]
  · exact hsum e he (fun k => .inr (.inl k)) (fun k => by simp [extended_coefficient_vector]) x
  · rw [eval₂_map, eval₂_map, hχ]
  · rw [eval₂_map, eval₂_map, hχ]
  · rw [eval₂_map, eval₂_map, hχ]
  · exact hsum (θ i) (hθ i) (fun k => .inl (i, 0, k)) (fun k => by simp [extended_coefficient_vector]) x
  · exact hsum (e' i) (lie_bracket_eq_zero_of_ne i) (fun k => .inl (i, 1, k)) (fun k => by simp [extended_coefficient_vector]) x

theorem number_field_measure_criterion : polynomial_degree_of_modulus_approximation := by
  intro h_arg_14732 finite_point_modification γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N D' b hk₂ h_arg_4990
  obtain ⟨eval_sum_smul_basis, uniform_points_of_dehomogenization⟩ := h_arg_14732 γ σ ν η ζ φ 𝒜 δ k 𝒜.inf
  obtain ⟨cN, hle_103⟩ := finite_point_modification δ k₁ k₂ (Fintype.card η + Fintype.card ζ) hk₂
  refine ⟨cN * (eval_sum_smul_basis + 1), ?_⟩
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

end w_arith.exists_symplectic_action_with_shift.Loc
