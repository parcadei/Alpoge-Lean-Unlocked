import P.ActionMulApply_M39542
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le not_mem_of_residue_relations finite_witness_condition Isr_100 has_normalized_inverse_data Pol_100 complexify_polynomial_1 rename_option_variables bounded_weighted_family_estimate bounded_orbit_condition PolynomialIdentityWitness difference_eq_sum_self_pairings IsFractionFieldImage exists_residue_specialization complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition reindex_fin_succ_apply mem_of_nat_mul_mem)
variable {g r M m n : ℕ}
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem det_update_tail_eq_zero (η : IntegralLieBracketBasis g) (j : Fin r) : det_rename_update_eq_update_row η (.inr (Fin.natAdd g j)) = 0 := by simp [det_rename_update_eq_update_row, spe_100]
theorem polarized_four_smul_add {L : ℕ} {a : IntegralLieBracketBasis (g + r)} (h : BranchedFiberData L a) (k : ℤ) (η : IntegralLieBracketBasis g) : PolarizedPeriodData L ((4 : ℤ) • a + k • det_rename_update_eq_update_row η) :=
  ⟨a, h, fun j => by simp [det_update_tail_eq_zero]⟩
theorem action_fixes_trailing_coordinate {L : ℕ} {a : upper_half_plane_relation (g + r) ℤ} (h : lie_coordinate_transform L a) (x : IntegralLieBracketBasis (g + r)) (j : Fin r) :
    (a *ᵥ x) (.inr (Fin.natAdd g j)) = x (.inr (Fin.natAdd g j)) := by
  change a _ ⬝ᵥ x = _
  rw [(h.2.2 j).1, single_dotProduct, one_mul]
theorem polarized_mul_vec_iff (hA : coefficient_transformation_condition) (lw : Lw g M) {γ : GermExpressionBound (g + r)} (h : RationalBoxApproximation M γ) {L : ℕ} {x : IntegralLieBracketBasis (g + r)} :
    PolarizedPeriodData L (γ.1 *ᵥ x) ↔ PolarizedPeriodData L x := by
  have := (hA g r M lw (fun _ => ⟨0, level_pos lw⟩) γ h.1 fun a b => dvd_trans (by norm_num) (h.2 a b)).2.1 L
  simp only [PolarizedPeriodData, action_fixes_trailing_coordinate this]
theorem mul_mem_polarized_period_data {l : ℕ} (q : ℕ) {a : IntegralLieBracketBasis (g + r)} (h : PolarizedPeriodData l a) : PolarizedPeriodData (l * q) ((q : ℤ) • a) := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  refine ⟨(q : ℤ) • b, ⟨o, q * μ, ?_, fun j => ?_⟩, fun j => ?_⟩
  · rw [abs_mul, Nat.abs_cast, Nat.cast_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_mul, h2, mul_assoc]
  · simp only [Pi.smul_apply, smul_eq_mul, h3]; ring
theorem lattice_locus_scale_cancel (l : ℕ) {q : ℕ} (hq : 0 < q) (c₀ : FiniteRelationWitnesses g M) (T : WittCoordinateLift (g + r)) (a : IntegralLieBracketBasis (g + r)) :
    lattice_span_locus_mono (l * q) c₀ T ((q : ℤ) • a) = lattice_span_locus_mono l c₀ T a := by
  have : (q : ℚ) ≠ 0 := by positivity
  rw [lattice_span_locus_mono, lattice_span_locus_mono]; congr 2; ext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [← mul_assoc, mul_comm (q : ℚ), mul_div_mul_right _ _ this]

section
variable {E F F' : Type} [Field E] [Field F] [Field F'] (ι : E →+* F) (ι' : E →+* F') {O : ValuationSubring F}
  {O' : ValuationSubring F'} (h : ∀ a, ι a ∈ O ↔ ι' a ∈ O')
include h
theorem comap_valuation_equiv : (O.valuation.comap ι).IsEquiv (O'.valuation.comap ι') :=
  Valuation.isEquiv_iff_val_le_one.2 fun {a} => by
    simp only [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff, h]
theorem exists_simultaneous_coordinate_lifts (hA : coefficient_transformation_condition) (lw : Lw g M) {L : ℕ} {𝓗 : upper_half_plane_relation (g + r) ℤ → Prop} (ω z : E) {U U' : IntegralLieBracketBasis (g + r) → F}
    {V V' : IntegralLieBracketBasis (g + r) → F'} (hU : ∀ x, PolarizedPeriodData L x → (∃ e, ι e = U x ∧ ι' e = V x) ∧ ∃ e, ι e = U' x ∧ ι' e = V' x)
    {t : coordinate_transform_condition g r M} (p : int_102 L 𝓗 (ι ω) (ι z) U U' O t) : int_102 L 𝓗 (ι' ω) (ι' z) V V' O' t := by
  have q := comap_valuation_equiv ι ι' h
  rcases t with t | t
  · obtain ⟨γ, h1, ⟨k, h2⟩, h3⟩ := p
    refine ⟨γ, h1, ⟨k, fun x hx => ?_⟩, h3⟩
    obtain ⟨a, a1, a2⟩ := (hU x hx).1
    obtain ⟨b, evr_100, blm_100⟩ := (hU _ ((polarized_mul_vec_iff hA lw h1).2 hx)).2
    have := h2 x hx
    rw [← a1, ← evr_100, ← map_pow, ← map_mul, ← map_sub] at this
    rw [← a2, ← blm_100, ← map_pow, ← map_mul, ← map_sub]
    exact q.lt_one_iff_lt_one.1 this
  · obtain ⟨N, s, h1, h2, h3, h4⟩ := p
    refine ⟨N, s, h1, h2, h3, fun a ha => ?_⟩
    obtain ⟨η, D, k, ⟨d0, d1⟩, d2⟩ := h4 a ha
    obtain ⟨b, evr_100, blm_100⟩ := (hU _ (polarized_four_smul_add ha (2 * L) η)).2
    refine ⟨η, D, k, ⟨d0, ?_⟩, d2⟩
    rw [← evr_100, ← map_pow, ← map_pow, ← map_zpow₀, ← map_zpow₀] at d1
    rw [← blm_100, ← map_pow, ← map_pow, ← map_zpow₀, ← map_zpow₀]
    exact q.eq_iff.1 d1
end

section
variable {G l : ℕ} {b : Bool} {x y z : upper_half_plane_relation G ℤ}
theorem residue_representation_smul : con_103 l b x y ↔ ∃ s : ℤ, IsCoprime s l ∧ (b = true → s = 1) ∧ number_field_prime_condition_16.lie_representation_of_adjoint_generation l x = (s : ZMod l) • number_field_prime_condition_16.lie_representation_of_adjoint_generation l y :=
  exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ => number_field_prime_condition_16.conjugate_period_lattice_iff_local.trans (by rw [number_field_prime_condition_16.lie_representation_zsmul])
theorem congruent_up_to_unit_refl : con_103 l b x x := residue_representation_smul.2 ⟨1, isCoprime_one_left, fun _ => rfl, by simp⟩
theorem congruent_up_to_unit_trans (h : con_103 l b x y) (h' : con_103 l b y z) : con_103 l b x z := by
  obtain ⟨s, a1, a2, a3⟩ := residue_representation_smul.1 h
  obtain ⟨s', evr_100, blm_100, def_100⟩ := residue_representation_smul.1 h'
  exact residue_representation_smul.2 ⟨s * s', a1.mul_left evr_100, fun e => by rw [a2 e, blm_100 e, mul_one], by rw [a3, def_100, smul_smul, Int.cast_mul]⟩
theorem congruent_up_to_unit_symm (h : con_103 l b x y) : con_103 l b y x := by
  obtain ⟨s, ⟨u, v, a1⟩, a2, a3⟩ := residue_representation_smul.1 h
  cases b
  · refine residue_representation_smul.2 ⟨u, ⟨s, v, by rw [mul_comm s, a1]⟩, by simp, ?_⟩
    have := congrArg (Int.cast : ℤ → ZMod l) a1
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero, Int.cast_one] at this
    rw [a3, smul_smul, this, one_smul]
  · exact residue_representation_smul.2 ⟨1, isCoprime_one_left, fun _ => rfl, by rw [a3, a2 rfl]; simp⟩
theorem congruent_up_to_unit_mul (h : con_103 l b x y) (A B : upper_half_plane_relation G ℤ) : con_103 l b (A * x * B) (A * y * B) := by
  obtain ⟨s, a1, a2, a3⟩ := residue_representation_smul.1 h
  exact residue_representation_smul.2 ⟨s, a1, a2, by simp only [map_mul, a3, mul_smul_comm, smul_mul_assoc]⟩
end
theorem period_comparison_mono {L : ℕ} {𝔲 : Sub r} {T T' : WittCoordinateLift (g + r)} {t : coordinate_transform_condition g r M} (a b : upper_half_plane_relation (g + r) ℤ) (h : con_103 L t.isLeft a b)
    (p : period_comparison_family L 𝔲 T T' t b) : period_comparison_family L 𝔲 T T' t a := by
  obtain ⟨s, -, a2, a3⟩ := residue_representation_smul.1 h
  rcases t with t | t <;> intro A hA <;> obtain ⟨B, evr_100, blm_100⟩ := p A hA <;> replace blm_100 := number_field_prime_condition_16.conjugate_period_lattice_iff_local.1 blm_100
  · rw [a2 rfl, Int.cast_one, one_smul] at a3
    exact ⟨B, evr_100, number_field_prime_condition_16.conjugate_period_lattice_iff_local.2 (by rwa [map_mul, map_mul, a3, ← map_mul, ← map_mul])⟩
  · refine ⟨s • B, ?_, number_field_prime_condition_16.conjugate_period_lattice_iff_local.2 ?_⟩
    · rw [show exists_derivation_over_algebraic_extension (s • B) = (s : ℚ) • exists_derivation_over_algebraic_extension B by
        ext i j; simp only [exists_derivation_over_algebraic_extension, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]]
      exact SMulMemClass.smul_mem _ evr_100
    · rw [number_field_prime_condition_16.lie_representation_zsmul, ← blm_100]
      simp only [map_sub, map_mul, a3, smul_sub, mul_smul_comm, smul_mul_assoc]
theorem graph_matrix_left_translate {Γ : Type} [Group Γ] (ρ : Bool → Γ →* GermExpressionBound (g + r)) (t : coordinate_transform_condition g r M) (x : Γ) : ∃ A B, ∀ κ R γ,
    measure_estimate_of_continuous_graph ρ κ R (x * γ) t = A * measure_estimate_of_continuous_graph ρ κ R γ t * B := by
  rcases t with t | t
  · refine ⟨(ρ true x).1, (ρ false x)⁻¹.1, fun κ R γ => ?_⟩
    simp only [measure_estimate_of_continuous_graph, ← Submonoid.coe_mul, map_mul, _root_.mul_inv_rev, mul_assoc]
  · refine ⟨(ρ true x).1, (ρ true x)⁻¹.1, fun κ R γ => ?_⟩
    simp only [measure_estimate_of_continuous_graph, mul_sub, sub_mul, mul_one, ← Submonoid.coe_mul, map_mul, map_inv, _root_.mul_inv_rev, mul_assoc,
      mul_inv_cancel, Submonoid.coe_one]
theorem fraction_field_image_of_right_translate {Γ : Type} [Group Γ] {K c : ℕ} {lam h_loc_24045 : Γ → Prop} (h : IsFractionFieldImage K c lam) (d : Γ)
    (e : ∀ γ, h_loc_24045 γ → lam (γ * d)) : IsFractionFieldImage K c h_loc_24045 := by
  obtain ⟨w, hw⟩ := h
  exact ⟨fun j => w j * d⁻¹, fun γ => (Set.ncard_le_ncard fun j hj => by simpa [mul_assoc] using e _ hj).trans (hw γ)⟩
theorem total_degree_le_rename_option {LieBracketRetractConditions : MvPolynomial (Fin (n + 1)) ℤ} (h : ¬ MvPolynomial.X 0 ∣ LieBracketRetractConditions) : LieBracketRetractConditions.totalDegree ≤ (rename_option_variables LieBracketRetractConditions).totalDegree := by
  have : MvPolynomial.X 0 * LieBracketRetractConditions = MvPolynomial.rename (finSuccEquiv n).symm (rename_option_variables LieBracketRetractConditions) := by
    rw [rename_option_variables, MvPolynomial.rename_rename, Equiv.symm_comp_self, MvPolynomial.rename_id_apply]
  refine (MvPolynomial.totalDegree_le_of_dvd_of_isDomain (dvd_mul_left LieBracketRetractConditions (MvPolynomial.X 0))
    (mul_ne_zero (MvPolynomial.X_ne_zero _) fun e => h (e ▸ dvd_zero _))).trans ?_
  rw [this]; exact MvPolynomial.totalDegree_rename_le _ _
theorem lattice_spanning_witness_mono {𝔲 : Sub r} {Y Y' : ℝ} {B : ℕ} {T T' : WittCoordinateLift (g + r)} {t : coordinate_transform_condition g r M} (h : LatticeSpanningWitness 𝔲 Y B T T' t) (hY : Y ≤ Y') :
    LatticeSpanningWitness 𝔲 Y' B T T' t := by
  rcases t with t | t
  · obtain ⟨⟨q, N, h1, h2⟩, h3⟩ := h
    exact ⟨⟨q, N, h1.trans hY, h2⟩, h3⟩
  · obtain ⟨γ, N, h1, h2, h3⟩ := h
    exact ⟨γ, N, h1, h2.trans hY, h3⟩

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : ExtendedLieSubalgebraData g r M m} {c₀ : FiniteRelationWitnesses g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
theorem auxiliary_bounds_mono_1 {c Y Y' : ℕ} {LieBracketRetractConditions : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (GermExpressionBound (configuration_permutation_subgroup g r))}
    {ρ : Bool → Γ →* GermExpressionBound (g + r)} (h : ExtendedAuxiliaryPolynomialBounds I c₀ T ξ c Y LieBracketRetractConditions 𝒮 Γ ρ) (hY : Y ≤ Y') : ExtendedAuxiliaryPolynomialBounds I c₀ T ξ c Y' LieBracketRetractConditions 𝒮 Γ ρ := by
  have hR : (Y : ℝ) ≤ Y' := by exact_mod_cast hY
  refine { h with commuting_span_involution_bound := { h.commuting_span_involution_bound with
    size := ⟨h.commuting_span_involution_bound.size.1.trans hR, h.commuting_span_involution_bound.size.2.trans (Real.exp_le_exp.2 hR)⟩
    finite_set_condition_6 := fun w => let ⟨A, a, b⟩ := h.commuting_span_involution_bound.finite_set_condition_6 w; ⟨A, a.trans hR, b⟩
    low := fun p hp R h1 h2 j => ?_
    exists_uniform_integral_span_bound := fun Z int_109 p hp hr => ?_ } }
  · rw [show (Y' : ℝ) * R = Y * R + (Y' - Y) * R by ring, add_smul, ← add_assoc]
    exact (h.commuting_span_involution_bound.low p hp R h1 h2 j).add_posSemidef (PosSemidef.one.smul (mul_nonneg (sub_nonneg.2 hR) (by linarith)))
  · have e : ((Y : ℝ) + Z) ^ c ≤ (Y' + Z) ^ c := pow_le_pow_left₀ (by positivity) (by linarith) c
    obtain ⟨⟨N, a1, a2⟩, a3⟩ := h.commuting_span_involution_bound.exists_uniform_integral_span_bound Z int_109 p hp hr
    exact ⟨⟨N, a1, a2.trans e⟩, fun j => let ⟨α, evr_100, blm_100⟩ := a3 j
      ⟨α, evr_100, fun x y => (blm_100 x y).trans (Real.exp_le_exp.2 e)⟩⟩

variable (G : PlaneCurveParametrizationData g r 𝕃)
def NormalizedMultiplicativeWeight (c₀ : FiniteRelationWitnesses g M) (ξ : Fin m → 𝕃) (l : ℕ) (σ : 𝕃 ≃ₐ[matrix_submodule T] 𝕃) (q : EquivariantFiltrationFamily (configuration_permutation_subgroup g r) (Fin m)) : Prop :=
  (∀ i, G.j (σ (ξ i)) = q.2 i) ∧ (∀ k, G.j (σ (G.ζ l k)) = not_mem_of_residue_relations (2 * l) k) ∧
    ∀ j a, PolarizedPeriodData l a → G.j (σ (cond j (G.U' l a) (G.U l a))) = lattice_span_locus_mono l c₀ (affine_row_derivative j q.1) a
variable {G} {σ σ' : 𝕃 ≃ₐ[matrix_submodule T] 𝕃} {l : ℕ} {q q' : EquivariantFiltrationFamily (configuration_permutation_subgroup g r) (Fin m)}
theorem normalized_weight_of_coordinates {e : ℕ} {p : TM g r n m} (h0 : T 0 ≠ 0) (h : PeriodIsogenyData G c₀ e l T ξ (fun a => G.j (σ a)) p) : NormalizedMultiplicativeWeight G c₀ ξ l σ p.2 := by
  refine ⟨fun i => (h.2.1 i).symm, h.2.2.1, fun j a ha => ?_⟩
  have := h.2.2.2 a ha
  simp only [map_mul, map_pow] at this
  have n0 : G.j (σ (T 0)) ^ e ≠ 0 := pow_ne_zero _ (by simpa using h0)
  cases j
  exacts [mul_left_cancel₀ n0 this.1, mul_left_cancel₀ n0 this.2]
theorem normalized_weight_of_mul {k : ℕ} (ok : G.AffineRelationSystem I c₀ ξ) (hl : Odd l) (hk : Odd k) (h : NormalizedMultiplicativeWeight G c₀ ξ (l * k) σ q) : NormalizedMultiplicativeWeight G c₀ ξ l σ q := by
  obtain ⟨a1, a2⟩ := ok.2 l hl
  obtain ⟨evr_100, blm_100⟩ := ok.2 _ (hl.mul hk)
  refine ⟨h.1, fun i => ?_, fun j a ha => ?_⟩
  · have com_109 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.pos.ne'
    have e : not_mem_of_residue_relations (2 * (l * k)) (k ^ 2 * i) = not_mem_of_residue_relations (2 * l) i := by
      rw [not_mem_of_residue_relations, not_mem_of_residue_relations]; congr 1; push_cast
      rw [show (8 : ℂ) * (2 * (l * k)) ^ 2 = k ^ 2 * (8 * (2 * l) ^ 2) by ring, mul_div_mul_left _ _ (pow_ne_zero _ com_109)]
    rw [G.j.injective ((a1 i).trans ((evr_100 _).trans e).symm), h.2.1, e]
  · rw [← lattice_locus_scale_cancel l hk.pos, ← h.2.2 j _ (mul_mem_polarized_period_data k ha)]
    congr 2
    cases j
    exacts [G.j.injective ((a2 a).1.trans ((blm_100 _).1.trans (lattice_locus_scale_cancel l hk.pos _ _ a)).symm),
      G.j.injective ((a2 a).2.trans ((blm_100 _).2.trans (lattice_locus_scale_cancel l hk.pos _ _ a)).symm)]
theorem coordinate_mem_field_2 (i : Fin m) : ξ i ∈ G.K l T ξ := IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨i, rfl⟩)))
theorem polarized_comparison_mem_subgroup (j : Bool) {a : IntegralLieBracketBasis (g + r)} (h : PolarizedPeriodData l a) : cond j (G.U' l a) (G.U l a) ∈ G.K l T ξ := by
  cases j
  exacts [IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨a, h, rfl⟩)), IntermediateField.subset_adjoin _ _ (.inr ⟨a, h, rfl⟩)]
theorem period_map_eq_of_normalized (h : NormalizedMultiplicativeWeight G c₀ ξ l σ q) (h' : NormalizedMultiplicativeWeight G c₀ ξ l σ' q') : exists_residue_specialization (G.K l T ξ) σ = exists_residue_specialization (G.K l T ξ) σ' ↔
    q.2 = q'.2 ∧ ∀ j a, PolarizedPeriodData l a → lattice_span_locus_mono l c₀ (affine_row_derivative j q.1) a = lattice_span_locus_mono l c₀ (affine_row_derivative j q'.1) a := by
  constructor
  · intro e
    have e' : ∀ x ∈ G.K l T ξ, G.j (σ x) = G.j (σ' x) := fun x hx => congrArg G.j (DFunLike.congr_fun e ⟨x, hx⟩)
    exact ⟨funext fun i => (h.1 i).symm.trans ((e' _ (coordinate_mem_field_2 i)).trans (h'.1 i)),
      fun j a ha => (h.2.2 j a ha).symm.trans ((e' _ (polarized_comparison_mem_subgroup j ha)).trans (h'.2.2 j a ha))⟩
  · intro e
    refine IntermediateField.adjoin_algHom_ext (matrix_submodule T) fun x hx => G.j.injective ?_
    change G.j (σ x) = G.j (σ' x)
    rcases hx with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · rw [h.1, h'.1, e.1]
    · rw [h.2.1, h'.2.1]
    · exact (h.2.2 false a ha).trans ((e.2 false a ha).trans (h'.2.2 false a ha).symm)
    · exact (h.2.2 true a ha).trans ((e.2 true a ha).trans (h'.2.2 true a ha).symm)
theorem valuation_lt_one_iff_of_same_subring (hA : coefficient_transformation_condition) (lw : Lw g M) (I : ExtendedLieSubalgebraData g r M m) {O : ValuationSubring ℂ} (h : NormalizedMultiplicativeWeight G c₀ ξ l σ q)
    (e : ∀ a : G.K l T ξ, σ' a ∈ O.comap G.j ↔ σ a ∈ O.comap G.j) :
    ((O.comap G.j).valuation (σ' (ξ I.z)) < 1 ↔ O.valuation (q.2 I.z) < 1) ∧ ∀ 𝓗 (t : coordinate_transform_condition g r M),
      int_102 l 𝓗 (ξ I.ζ) (ξ I.z) (G.U l) (G.U' l) (SiegelGeometry.weighted_degree_sequence_condition.exi_101 (O.comap G.j) σ') t ↔
        int_102 l 𝓗 (q.2 I.ζ) (q.2 I.z) (lattice_span_locus_mono l c₀ (affine_row_derivative false q.1)) (lattice_span_locus_mono l c₀ (affine_row_derivative true q.1)) O t := by
  let ι := G.j.comp (exists_residue_specialization (G.K l T ξ) σ : G.K l T ξ →+* 𝕃)
  rw [← h.1, ← h.1]
  refine ⟨(comap_valuation_equiv (exists_residue_specialization (G.K l T ξ) σ' : G.K l T ξ →+* 𝕃) ι e).lt_one_iff_lt_one (x := ⟨_, coordinate_mem_field_2 I.z⟩), fun 𝓗 t =>
    ⟨exists_simultaneous_coordinate_lifts (algebraMap (G.K l T ξ) 𝕃) ι e hA lw ⟨_, coordinate_mem_field_2 I.ζ⟩ ⟨_, coordinate_mem_field_2 I.z⟩ fun x hx =>
      ⟨⟨⟨_, polarized_comparison_mem_subgroup false hx⟩, rfl, h.2.2 false x hx⟩, ⟨_, polarized_comparison_mem_subgroup true hx⟩, rfl, h.2.2 true x hx⟩,
    exists_simultaneous_coordinate_lifts ι (algebraMap (G.K l T ξ) 𝕃) (fun a => (e a).symm) hA lw ⟨_, coordinate_mem_field_2 I.ζ⟩ ⟨_, coordinate_mem_field_2 I.z⟩ fun x hx =>
      ⟨⟨⟨_, polarized_comparison_mem_subgroup false hx⟩, h.2.2 false x hx, rfl⟩, ⟨_, polarized_comparison_mem_subgroup true hx⟩, h.2.2 true x hx, rfl⟩⟩⟩
end
end is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
