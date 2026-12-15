import P.WeightedIrreducibilityBounds_M73798

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.ArithmeticMatrixTheory
open Matrix SiegelGeometry SiegelGeometry.ArithmeticMatrixTheory is_admissible_matrix.galois_equivariant_correspondence_growth
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le exists_combined_theta_data weighted_product_bound DerivationEmbeddingInvariance not_mem_of_residue_relations satisfies_hypersurface_equations)
variable {g r : ℕ}

section exists_filtered_section_of_degree_zero
variable {M : ℕ} {c₀ : FiniteRelationWitnesses g M} {T : WittCoordinateLift (g + r)}
abbrev witt_relation_value_2 (c₀ : FiniteRelationWitnesses g M) (T : WittCoordinateLift (g + r)) (c : is_admissible_complex_matrix g r M) : ℂ := F.exists_intermediate_field_with_indep_generators (is_admissible_matrix.co M) (none, c₀) T c
lemma lattice_polynomial_bounds (H : valuation_condition_on_number_field) {L : ℕ} (h_loc_19327 : L ≠ 0) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (h0 : is_admissible_matrix.co M T (none, c₀) ≠ 0) :
    WeightedIrreducibilityBounds (2 * L) (not_mem_of_residue_relations (2 * L)) (lattice_span_locus_mono L c₀ T) ∧ polynomial_family_relation (2 * L) (lattice_span_locus_mono L c₀ T) := by
  have S := H g r (2 * L) (by omega) T hT
  rw [show ((2 * L : ℕ) : ℤ) = 2 * L by push_cast; rfl] at S
  have e : lattice_span_locus_mono L c₀ T = fun a => (is_admissible_matrix.co M T (none, c₀))⁻¹ * exists_bounded_rational_witness T fun i => (a i : ℚ) / (2 * (2 * L : ℕ)) := by
    ext a; rw [lattice_span_locus_mono, div_eq_inv_mul]; congr 2; ext i; push_cast; ring
  rw [e]
  exact ⟨(analytic_bound_of_valuation_estimates S).smul _, fun a => (S.nz a).imp fun m hm => mul_ne_zero (inv_ne_zero h0) hm⟩
lemma lattice_expression_rescale {k : ℕ} (com_109 : k ≠ 0) (L : ℕ) (y : IntegralLieBracketBasis (g + r)) : lattice_span_locus_mono (k * L) c₀ T ((k : ℤ) • y) = lattice_span_locus_mono L c₀ T y := by
  rw [lattice_span_locus_mono, lattice_span_locus_mono]; congr 2; ext i
  have : (k : ℚ) ≠ 0 := by exact_mod_cast com_109
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [mul_left_comm, mul_div_mul_left _ _ this]
lemma weighted_presentation_cancel {k L : ℕ} (hM : M = 4 * k) (h_loc_19327 : L ≠ 0) (o : analytic_index_space r) (c : FiniteRelationWitnesses g M) (com_109 : k ≠ 0) :
    lattice_span_locus_mono (k * L) c₀ T ((L : ℤ) • det_rename_update_eq_update_row (fun i => ((c i : ℕ) : ℤ)) + (4 * (k * L) : ℤ) • -weighted_idempotent_presentation g (mem_zero_locus_iff o)) = witt_relation_value_2 c₀ T (o, c) := by
  rw [lattice_span_locus_mono, witt_relation_value_2, F.exists_intermediate_field_with_indep_generators]; congr 1
  rw [is_admissible_matrix.co]; congr 1; ext i
  have h1 : (L : ℚ) ≠ 0 := by exact_mod_cast h_loc_19327
  have h2 : (k : ℚ) ≠ 0 := by exact_mod_cast com_109
  have h3 : (M : ℚ) = 4 * k := by exact_mod_cast hM
  obtain ⟨i, rfl⟩ := (spe_100 g r).surjective i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, det_rename_update_eq_update_row, weighted_idempotent_presentation, Function.comp_apply, Equiv.symm_apply_apply]
  rcases i with (i | i) | j | j
  · simp [spe_100, h3]; field_simp
  · simp [spe_100, h3]; field_simp
  · simp [spe_100]
  · rcases o with _ | p
    · simp [spe_100, mem_zero_locus_iff]
    · by_cases c : j = p.1.1 ∨ j = p.1.2
      · simp [spe_100, mem_zero_locus_iff, c]; field_simp
      · simp [spe_100, mem_zero_locus_iff, c]
lemma exists_finite_lattice_relation (H : valuation_condition_on_number_field) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (h0 : is_admissible_matrix.co M T (none, c₀) ≠ 0) {k L : ℕ} (hM : M = 4 * k) (h_loc_19327 : L ≠ 0)
    (com_109 : k ≠ 0) (o : analytic_index_space r) (c : IntegralLieBracketBasis g) : ∃ (c' : FiniteRelationWitnesses g M) (n : ℕ), n ≠ 0 ∧
      lattice_span_locus_mono (k * L) c₀ T ((L : ℤ) • det_rename_update_eq_update_row c + (4 * (k * L) : ℤ) • -weighted_idempotent_presentation g (mem_zero_locus_iff o)) ^ n = witt_relation_value_2 c₀ T (o, c') ^ n := by
  have S := (lattice_polynomial_bounds H (mul_ne_zero com_109 h_loc_19327) hT h0).1
  have M0 : (0 : ℤ) < M := by omega
  let c' : FiniteRelationWitnesses g M := fun i => ⟨(c i % M).toNat, by
    have := Int.emod_lt_of_pos (c i) M0
    have := Int.emod_nonneg (c i) M0.ne'
    omega⟩
  have e : c = (fun i => ((c' i : ℕ) : ℤ)) + (4 * k : ℤ) • fun i => c i / M := by
    ext i
    simp only [c', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.toNat_of_nonneg (Int.emod_nonneg (c i) M0.ne')]
    rw [show (4 * k : ℤ) = M by omega, Int.emod_add_mul_ediv]
  refine ⟨c', 8 * (2 * ((k * L : ℕ) : ℤ)).natAbs ^ 2, ?_, ?_⟩
  · have : 0 < (2 * ((k * L : ℕ) : ℤ)).natAbs := by have := mul_ne_zero com_109 h_loc_19327; omega
    positivity
  · have : (L : ℤ) • det_rename_update_eq_update_row c + (4 * (k * L) : ℤ) • -weighted_idempotent_presentation g (mem_zero_locus_iff o) = (L : ℤ) • det_rename_update_eq_update_row (fun i => ((c' i : ℕ) : ℤ)) +
        (4 * (k * L) : ℤ) • -weighted_idempotent_presentation g (mem_zero_locus_iff o) + (2 * (2 * ((k * L : ℕ) : ℤ))) • det_rename_update_eq_update_row fun i => c i / M := by
      conv_lhs => rw [e]
      push_cast; (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module
    rw [this, S.eve_101, mul_pow, theta_phase_pow_eq_one S.pure, one_mul, weighted_presentation_cancel hM h_loc_19327 o c' com_109]
lemma exists_nonzero_lattice_multiple (H : valuation_condition_on_number_field) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (h0 : is_admissible_matrix.co M T (none, c₀) ≠ 0) {k L : ℕ} (hM : M = 4 * k) (h_loc_19327 : L ≠ 0)
    (com_109 : k ≠ 0) (o : analytic_index_space r) (c : IntegralLieBracketBasis g) : ∃ (c' : FiniteRelationWitnesses g M) (n : ℕ), n ≠ 0 ∧
      lattice_span_locus_mono L c₀ T ((L : ℤ) • det_rename_update_eq_update_row c + (L : ℤ) • (4 : ℤ) • -weighted_idempotent_presentation g (mem_zero_locus_iff o)) ^ n = witt_relation_value_2 c₀ T (o, c') ^ n := by
  have := exists_finite_lattice_relation H hT h0 hM h_loc_19327 com_109 o ((k : ℤ) • c)
  rwa [show (L : ℤ) • det_rename_update_eq_update_row ((k : ℤ) • c) + (4 * (k * L) : ℤ) • -weighted_idempotent_presentation g (mem_zero_locus_iff o) =
    (k : ℤ) • ((L : ℤ) • det_rename_update_eq_update_row c + (L : ℤ) • (4 : ℤ) • -weighted_idempotent_presentation g (mem_zero_locus_iff o)) by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module, lattice_expression_rescale com_109] at this
lemma zero_locus_basepoint : weighted_idempotent_presentation g (mem_zero_locus_iff (none : analytic_index_space r)) = 0 := eq_of_agree_on_eigenspaces (by simp) (by simp) (by rw [weight_presentation_eq_self, map_zero]; rfl)
lemma valuation_eq_of_pow_eq {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {a b : F} {n : ℕ}
    (n0 : n ≠ 0) (e : a ^ n = b ^ n) : v a = v b :=
  (pow_left_inj₀ zero_le' zero_le' n0).1 (by rw [← map_pow, ← map_pow, e])

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
def witt_relation_condition (c₀ : FiniteRelationWitnesses g M) (T : WittCoordinateLift (g + r)) : Prop := ∀ L : ℕ, L ≠ 0 → SiegelGeometry.weighted_degree_sequence_condition.Num_100 v L fun a => lattice_span_locus_mono L c₀ T (det_rename_update_eq_update_row a)
lemma witt_relation_evaluation (H : valuation_condition_on_number_field) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (h0 : is_admissible_matrix.co M T (none, c₀) ≠ 0) {k L : ℕ} (hM : M = 4 * k) (h_loc_19327 : L ≠ 0)
    (com_109 : k ≠ 0) (c : IntegralLieBracketBasis g) : ∃ c', v (lattice_span_locus_mono L c₀ T (det_rename_update_eq_update_row ((L : ℤ) • c))) = v (witt_relation_value_2 c₀ T (none, c')) := by
  obtain ⟨c', n, n0, e⟩ := exists_nonzero_lattice_multiple H hT h0 hM h_loc_19327 com_109 none c
  rw [zero_locus_basepoint, neg_zero, smul_zero, smul_zero, add_zero, ← extend_zsmul] at e
  exact ⟨c', valuation_eq_of_pow_eq v n0 e⟩
lemma exists_polynomial_list_valuation (H : valuation_condition_on_number_field) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (h0 : is_admissible_matrix.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (com_109 : k ≠ 0)
    (h1 : ∀ c, v (witt_relation_value_2 c₀ T (none, c)) ≤ 1) (h2 : ∀ a, ∃ c, SiegelGeometry.weighted_degree_sequence_condition.PolynomialListBounds a c ∧ v (witt_relation_value_2 c₀ T (none, c)) = 1) :
    witt_relation_condition v c₀ T := fun L h_loc_19327 a => by
  refine ⟨by obtain ⟨c', e⟩ := witt_relation_evaluation v H hT h0 hM h_loc_19327 com_109 a; exact e.trans_le (h1 c'), ?_⟩
  obtain ⟨c, hc, e⟩ := h2 a
  choose m hm using hc
  refine ⟨m, ?_⟩
  have : (fun i => ((c i : ℕ) : ℤ)) = (k : ℤ) • (a + (2 : ℤ) • m) := by
    ext i
    have := hm i
    rw [show (M : ℤ) = 4 * k by omega] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  refine Eq.trans ?_ e
  beta_reduce
  rw [← weighted_presentation_cancel hM h_loc_19327 none c com_109, this, zero_locus_basepoint, ← lattice_expression_rescale com_109 L]
  congr 2; (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module
lemma lattice_span_term_specialization (H : valuation_condition_on_number_field) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (h0 : is_admissible_matrix.co M T (none, c₀) ≠ 0) (h2 : v 2 = 1) (G : witt_relation_condition v c₀ T) {L : ℕ}
    (h_loc_19327 : L ≠ 0) {ψ : IntegralLieBracketBasis (g + r) → Γ} (t : IsTerm (2 * L) (fun a => v (lattice_span_locus_mono L c₀ T a)) ψ) (a : IntegralLieBracketBasis g) : ψ (det_rename_update_eq_update_row a) = 1 := by
  obtain ⟨S, N⟩ := lattice_polynomial_bounds H h_loc_19327 hT h0
  have k := curve_function_field_subspace_bound v S.pure N.integral_factor_of_commuting_transform (by omega) h2 (G L h_loc_19327)
  obtain ⟨m, hm⟩ := t.ex (det_rename_update_eq_update_row a)
  obtain ⟨m', hm'⟩ := (k a).2
  refine le_antisymm ?_ (hm'.symm.le.trans (t.diagonal_exponent_le_add_one (det_rename_update_eq_update_row a) (det_rename_update_eq_update_row (a + (2 * L : ℤ) • m')) m' (by rw [update_add_span_eq_add_multiple, extend_zsmul])))
  rw [← hm, ← extend_zsmul, ← update_add_span_eq_add_multiple]; exact (k _).1
lemma witt_term_valuation (H : valuation_condition_on_number_field) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (h0 : is_admissible_matrix.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (com_109 : k ≠ 0)
    (h2 : v 2 = 1) (G : witt_relation_condition v c₀ T) {L : ℕ} (h_loc_19327 : L ≠ 0) {ψ : IntegralLieBracketBasis (g + r) → Γ}
    (t : IsTerm (2 * L) (fun a => v (lattice_span_locus_mono L c₀ T a)) ψ) (o : analytic_index_space r) (c : FiniteRelationWitnesses g M)
    (hc : ∀ c', v (witt_relation_value_2 c₀ T (o, c')) ≤ v (witt_relation_value_2 c₀ T (o, c))) :
    ψ ((4 : ℤ) • weighted_idempotent_presentation g (mem_zero_locus_iff o)) ^ L ^ 2 = v (witt_relation_value_2 c₀ T (o, c)) := by
  have h_loc_10895 := mul_ne_zero com_109 h_loc_19327
  obtain ⟨S, N⟩ := lattice_polynomial_bounds H h_loc_10895 hT h0
  obtain ⟨ψ', t'⟩ := S.coordinate_field_condition_matrix v N (by omega) h2
  rw [← t.pow (by omega) (lattice_span_term_specialization v H hT h0 h2 G h_loc_19327 t), ← t.exi_106]
  apply le_antisymm
  · obtain ⟨m, hm⟩ := t.ex (-((L : ℤ) • (4 : ℤ) • weighted_idempotent_presentation g (mem_zero_locus_iff o)))
    obtain ⟨c', n, n0, e⟩ := exists_nonzero_lattice_multiple H hT h0 hM h_loc_19327 com_109 o ((2 : ℤ) • m)
    rw [← hm]
    refine le_trans (le_of_eq ?_) ((valuation_eq_of_pow_eq v n0 e).trans_le (hc c'))
    congr 2; (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module
  · rw [← weighted_presentation_cancel hM h_loc_19327 o c com_109]
    refine (t'.diagonal_exponent_le_add_one ((4 * (k * L) : ℤ) • -weighted_idempotent_presentation g (mem_zero_locus_iff o) + det_rename_update_eq_update_row ((L : ℤ) • fun i => ((c i : ℕ) : ℤ))) _ 0 (by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module)).trans ?_
    rw [t'.shift (by omega) (lattice_span_term_specialization v H hT h0 h2 G h_loc_10895 t')]
    obtain ⟨m, hm⟩ := t'.ex ((4 * (k * L) : ℤ) • -weighted_idempotent_presentation g (mem_zero_locus_iff o))
    rw [← hm]
    refine le_trans (le_of_eq ?_) (t.le _ m)
    beta_reduce
    rw [← lattice_expression_rescale com_109 L]
    congr 2; push_cast; module
lemma witt_maximal_coordinate (H : valuation_condition_on_number_field) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (h0 : is_admissible_matrix.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (com_109 : k ≠ 0)
    (h2 : v 2 = 1) (G : witt_relation_condition v c₀ T) (h1 : ∀ o c, (∀ c', v (witt_relation_value_2 c₀ T (o, c')) ≤ v (witt_relation_value_2 c₀ T (o, c))) →
      v (witt_relation_value_2 c₀ T (o, c)) ≠ 0 → v (witt_relation_value_2 c₀ T (o, c)) = 1) {L : ℕ} (h_loc_19327 : L ≠ 0) (a : IntegralLieBracketBasis (g + r)) :
    v (lattice_span_locus_mono L c₀ T a) ≤ 1 ∧ ∃ m, v (lattice_span_locus_mono L c₀ T (a + (2 * L : ℤ) • det_rename_update_eq_update_row m)) = 1 := by
  obtain ⟨S, N⟩ := lattice_polynomial_bounds H h_loc_19327 hT h0
  obtain ⟨ψ, t⟩ := S.coordinate_field_condition_matrix v N (by omega) h2
  have p := lattice_span_term_specialization v H hT h0 h2 G h_loc_19327 t
  have := t.all (by omega) p (fun o => by
    have : Nonempty (FiniteRelationWitnesses g M) := ⟨c₀⟩
    obtain ⟨c, hc⟩ := Finite.exists_max fun c => v (witt_relation_value_2 c₀ T (o, c))
    have e := witt_term_valuation v H hT h0 hM com_109 h2 G h_loc_19327 t o c hc
    rw [h1 o c hc (e ▸ pow_ne_zero _ (t.ne _)), show (4 : ℤ) = (4 : ℕ) from rfl, t.pow (by omega) p, ← pow_mul] at e
    exact (pow_eq_one_iff_of_nonneg zero_le' (by positivity)).1 e) a
  exact ⟨this ▸ t.diagonal_exponent_le_add_one a a 0 (by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module), this ▸ t.ex a⟩
lemma idempotent_coordinate_algebraic (H : valuation_condition_on_number_field) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (h0 : is_admissible_matrix.co M T (none, c₀) ≠ 0) {k : ℕ} (hM : M = 4 * k) (com_109 : k ≠ 0)
    (ha : ∀ c, IsAlgebraic ℚ (witt_relation_value_2 c₀ T c)) {L : ℕ} (h_loc_19327 : L ≠ 0) (a : IntegralLieBracketBasis (g + r)) : IsAlgebraic ℚ (lattice_span_locus_mono L c₀ T a) := by
  have : IsIntegral (algebraicClosure ℚ ℂ) (lattice_span_locus_mono L c₀ T a) :=
    (scalar_extension_condition_1.is_integral_adjoin_iff_monic_eval_eq_zero (algebraMap (algebraicClosure ℚ ℂ) ℂ)).2 fun O hO => by
      have le : ∀ x, IsAlgebraic ℚ x → O.valuation x ≤ 1 := fun x hx =>
        (O.valuation_le_one_iff x).2 (hO ⟨x, mem_algebraicClosure_iff.2 hx⟩)
      have one : ∀ x, IsAlgebraic ℚ x → O.valuation x ≠ 0 → O.valuation x = 1 := fun x hx x0 =>
        le_antisymm (le x hx) ((inv_le_one₀ (zero_lt_iff.2 x0)).1 (map_inv₀ O.valuation x ▸ le _ hx.inv))
      refine (O.valuation_le_one_iff _).1 (witt_maximal_coordinate O.valuation H hT h0 hM com_109 (one 2 (isAlgebraic_nat 2) (by simp))
        (fun L h_loc_19327 c => ⟨?_, ?_⟩) (fun o c _ => one _ (ha _)) h_loc_19327 a).1
      · obtain ⟨c', e⟩ := witt_relation_evaluation O.valuation H hT h0 hM h_loc_19327 com_109 c
        exact e.trans_le (le _ (ha _))
      · obtain ⟨m, hm⟩ := (lattice_polynomial_bounds H h_loc_19327 hT h0).2.integral_factor_of_commuting_transform ((L : ℤ) • c)
        obtain ⟨c', e⟩ := witt_relation_evaluation O.valuation H hT h0 hM h_loc_19327 com_109 (c + (2 : ℤ) • m)
        rw [show (L : ℤ) • (c + (2 : ℤ) • m) = (L : ℤ) • c + (2 * L : ℤ) • m by module] at e
        exact ⟨m, e.trans (one _ (ha _) (by rw [← e]; exact (Valuation.ne_zero_iff _).2 hm))⟩
  exact this.isAlgebraic.restrictScalars ℚ
lemma base_coordinate_ne_zero_2 {O : ValuationSubring ℂ} (G : PairedRepresentationBounds c₀ T O) : is_admissible_matrix.co M T (none, c₀) ≠ 0 := fun e => by
  obtain ⟨-, U, hU, h⟩ := G
  obtain ⟨c, hc⟩ := hU.2 none
  simpa [F.exists_intermediate_field_with_indep_generators, e] using h _ hc
lemma idempotent_coordinate_valuation (H : valuation_condition_on_number_field) (hT : T ∈ theta_coordinate_value_pow_four_transform g r) {k : ℕ} (hM : M = 4 * k) (com_109 : k ≠ 0) {O : ValuationSubring ℂ}
    (h2 : O.valuation 2 = 1) (G : PairedRepresentationBounds c₀ T O) {L : ℕ} (h_loc_19327 : L ≠ 0) (a : IntegralLieBracketBasis (g + r)) :
    O.valuation (lattice_span_locus_mono L c₀ T a) ≤ 1 ∧ ∃ m, O.valuation (lattice_span_locus_mono L c₀ T (a + (2 * L : ℤ) • det_rename_update_eq_update_row m)) = 1 := by
  have h0 := base_coordinate_ne_zero_2 G
  obtain ⟨h1, U, ⟨⟨U₀, q, hq⟩, hU⟩, h⟩ := G
  have le := fun c => (O.valuation_le_one_iff _).2 (h1 c)
  refine witt_maximal_coordinate _ H hT h0 hM com_109 h2 (exists_polynomial_list_valuation _ H hT h0 hM com_109 (fun c => le _) fun a => ?_) (fun o c hc _ => ?_) h_loc_19327 a
  · obtain ⟨c, h1, h2⟩ := q.2 a
    exact ⟨c, h2, h _ (hq c h1)⟩
  · obtain ⟨c', h1⟩ := hU o
    exact le_antisymm (le _) ((h _ h1).symm.le.trans (hc c'))
end exists_filtered_section_of_degree_zero

section inj
variable {F : Type} [Field F] {l : ℤ} {ζ : ℤ → F} {u : IntegralLieBracketBasis (g + r) → F}
def AffineLieDomainMap (ζ : ℤ → F) (u : IntegralLieBracketBasis (g + r) → F) (x : IntegralLieBracketBasis (g + r)) (c : IntegralLieBracketBasis g) : F := ζ (map_aeval_eq_zero_of_ker_le x (det_rename_update_eq_update_row c)) * u (det_rename_update_eq_update_row c + x)
lemma weighted_product_sum_identity (S : WeightedIrreducibilityBounds (2 * l) ζ u) (x y : IntegralLieBracketBasis (g + r)) (a b c s : IntegralLieBracketBasis g) :
    2 ^ g * (AffineLieDomainMap ζ u (x + y) (l • a) * AffineLieDomainMap ζ u (x - y) (l • b) * u (det_rename_update_eq_update_row (l • c)) *
      u (det_rename_update_eq_update_row (l • ((2 : ℤ) • s - a - b - c)))) =
      ∑ m : power_series_order_ideal g → Fin 2, ζ (16 * l ^ 2 * S.riemann_theta_addition.choose m - 4 * l ^ 2 * map_aeval_eq_zero_of_ker_le (det_rename_update_eq_update_row s : IntegralLieBracketBasis (g + r)) (det_rename_update_eq_update_row (weighted_product_bound m))) *
        (AffineLieDomainMap ζ u y (l • (a - s + (2 : ℤ) • weighted_product_bound m)) * AffineLieDomainMap ζ u y (l • (s - b - (2 : ℤ) • weighted_product_bound m)) *
          AffineLieDomainMap ζ u x (l • (s - c - (2 : ℤ) • weighted_product_bound m)) * AffineLieDomainMap ζ u x (l • (a + b + c - s - (2 : ℤ) • weighted_product_bound m))) := by
  have R := S.riemann_theta_addition.choose_spec (det_rename_update_eq_update_row (l • a) + (x + y)) (det_rename_update_eq_update_row (l • b) + (x - y)) (det_rename_update_eq_update_row (l • c))
    (det_rename_update_eq_update_row (l • ((2 : ℤ) • s - a - b - c))) (-(l • det_rename_update_eq_update_row s) - x) (by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module)
  have R' := congrArg (fun t => ζ (map_aeval_eq_zero_of_ker_le (x + y) (det_rename_update_eq_update_row (l • a))) * ζ (map_aeval_eq_zero_of_ker_le (x - y) (det_rename_update_eq_update_row (l • b))) * t) R
  simp only [Finset.mul_sum] at R'
  refine Eq.trans (by simp only [AffineLieDomainMap]; ring) (R'.trans (Finset.sum_congr rfl fun m _ => ?_))
  have e1 : det_rename_update_eq_update_row (l • a) + (x + y) + (-(l • det_rename_update_eq_update_row s) - x) + (2 * l) • det_rename_update_eq_update_row (weighted_product_bound m) =
    det_rename_update_eq_update_row (l • (a - s + (2 : ℤ) • weighted_product_bound m)) + y := by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module
  have e2 : det_rename_update_eq_update_row (l • b) + (x - y) + (-(l • det_rename_update_eq_update_row s) - x) + (2 * l) • det_rename_update_eq_update_row (weighted_product_bound m) =
    -(det_rename_update_eq_update_row (l • (s - b - (2 : ℤ) • weighted_product_bound m)) + y) := by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module
  have spe_100 : det_rename_update_eq_update_row (l • c) + (-(l • det_rename_update_eq_update_row s) - x) + (2 * l) • det_rename_update_eq_update_row (weighted_product_bound m) = -(det_rename_update_eq_update_row (l • (s - c - (2 : ℤ) • weighted_product_bound m)) + x) := by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module
  have finite_prime_condition_of_max_valuation_diff : det_rename_update_eq_update_row (l • ((2 : ℤ) • s - a - b - c)) + (-(l • det_rename_update_eq_update_row s) - x) + (2 * l) • det_rename_update_eq_update_row (weighted_product_bound m) =
    -(det_rename_update_eq_update_row (l • (a + b + c - s - (2 : ℤ) • weighted_product_bound m)) + x) := by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module
  rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, S.even, S.even, S.even]
  have z : ζ (map_aeval_eq_zero_of_ker_le (x + y) (det_rename_update_eq_update_row (l • a))) * ζ (map_aeval_eq_zero_of_ker_le (x - y) (det_rename_update_eq_update_row (l • b))) *
      ζ (4 * (2 * l) ^ 2 * S.riemann_theta_addition.choose m + 2 * (2 * l) * map_aeval_eq_zero_of_ker_le (-(l • det_rename_update_eq_update_row s) - x) (det_rename_update_eq_update_row (weighted_product_bound m))) =
      ζ (16 * l ^ 2 * S.riemann_theta_addition.choose m - 4 * l ^ 2 * map_aeval_eq_zero_of_ker_le (det_rename_update_eq_update_row s : IntegralLieBracketBasis (g + r)) (det_rename_update_eq_update_row (weighted_product_bound m))) *
        ζ (map_aeval_eq_zero_of_ker_le y (det_rename_update_eq_update_row (l • (a - s + (2 : ℤ) • weighted_product_bound m)))) * ζ (map_aeval_eq_zero_of_ker_le y (det_rename_update_eq_update_row (l • (s - b - (2 : ℤ) • weighted_product_bound m)))) *
          ζ (map_aeval_eq_zero_of_ker_le x (det_rename_update_eq_update_row (l • (s - c - (2 : ℤ) • weighted_product_bound m)))) * ζ (map_aeval_eq_zero_of_ker_le x (det_rename_update_eq_update_row (l • (a + b + c - s - (2 : ℤ) • weighted_product_bound m)))) := by
    simp only [← S.pure.normalized_inverse_data_add_1]; congr 1
    simp only [update_add_span_eq_add_multiple, extend_sub, extend_zsmul, chart_pairing_add_left, linearized_chart_add_right, linearized_chart_sub_left, linearized_chart_sub_right, linearized_chart_neg_left, linearized_chart_zsmul_left, chart_pairing_zsmul_right]; ring
  simp only [AffineLieDomainMap]
  linear_combination (u (det_rename_update_eq_update_row (l • (a - s + (2 : ℤ) • weighted_product_bound m)) + y) * u (det_rename_update_eq_update_row (l • (s - b - (2 : ℤ) • weighted_product_bound m)) + y) *
    u (det_rename_update_eq_update_row (l • (s - c - (2 : ℤ) • weighted_product_bound m)) + x) * u (det_rename_update_eq_update_row (l • (a + b + c - s - (2 : ℤ) • weighted_product_bound m)) + x)) * z
lemma affine_lie_of_weight_sub_eq_zero (L : ℕ) (hL : Odd L) (S : WeightedIrreducibilityBounds (2 * L) ζ u) (H : polynomial_family_relation (2 * L) u) (h2 : (2 : F) ≠ 0) (hP : satisfies_hypersurface_equations L ζ)
    {x x' : IntegralLieBracketBasis (g + r)} (hw : wt (x - x') = 0) {κ : F} (hx : ∀ c, AffineLieDomainMap ζ u x ((L : ℤ) • c) = κ * AffineLieDomainMap ζ u x' ((L : ℤ) • c))
    (i : power_series_order_ideal g) : (L : ℤ) ∣ pp (x - x') i := by
  obtain ⟨a, ha⟩ : ∃ a, AffineLieDomainMap ζ u (x + x') ((L : ℤ) • a) ≠ 0 := by
    obtain ⟨m, hm⟩ := H (x + x')
    refine ⟨(2 : ℤ) • m, mul_ne_zero (theta_character_is_unit S.pure _).ne_zero ?_⟩
    rwa [show det_rename_update_eq_update_row ((L : ℤ) • (2 : ℤ) • m) + (x + x') = x + x' + (2 * L : ℤ) • det_rename_update_eq_update_row m by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module]
  have w : ∀ d : IntegralLieBracketBasis (g + r), wt d = 0 → ∀ c, W ζ (fun a => u (det_rename_update_eq_update_row a)) (pp d) c = AffineLieDomainMap ζ u d c := fun d hd c => by
    have := S.low (det_rename_update_eq_update_row (c + pp d)) (d - det_rename_update_eq_update_row (pp d)) (by simp) (by simp [hd])
    rw [linearized_chart_reindex, map_sub, projection_embedding_eq_self, sub_self, linearized_chart_zero_left, S.pure.z0, one_mul,
      show det_rename_update_eq_update_row (c + pp d) + (d - det_rename_update_eq_update_row (pp d)) = det_rename_update_eq_update_row c + d by (try simp only [update_add_span_eq_add_multiple, extend_sub, extend_presentation_neg, extend_zsmul, presentation_map_zero]); module] at this
    rw [W, AffineLieDomainMap, linearized_chart_reindex, this]
  have := inj L hL S.pure H.integral_factor_of_commuting_transform h2 hP (x := pp (x - x')) (x' := pp (x' - x'))
    (κ := κ ^ 2 * AffineLieDomainMap ζ u (x' + x') ((L : ℤ) • a) / AffineLieDomainMap ζ u (x + x') ((L : ℤ) • a)) (fun b => by
      rw [w _ hw, w _ (by simp)]
      obtain ⟨m, hm⟩ := H.integral_factor_of_commuting_transform ((L : ℤ) • (a + b))
      obtain ⟨m', hm'⟩ := H.integral_factor_of_commuting_transform 0
      rw [show (L : ℤ) • (a + b) + (2 * L : ℤ) • m = (L : ℤ) • (a + b + (2 : ℤ) • m) by module] at hm
      rw [show (0 : IntegralLieBracketBasis g) + (2 * L : ℤ) • m' = (L : ℤ) • ((2 : ℤ) • (a + b + m + m') - a - b - (a + b + (2 : ℤ) • m)) by
        module] at hm'
      have R := weighted_product_sum_identity S x x' a b (a + b + (2 : ℤ) • m) (a + b + m + m')
      have R' := congrArg (fun t => κ ^ 2 * t) (weighted_product_sum_identity S x' x' a b (a + b + (2 : ℤ) • m) (a + b + m + m'))
      simp only [Finset.mul_sum] at R'
      have E := R.trans ((Finset.sum_congr rfl fun m _ => by rw [hx, hx]; ring).trans R'.symm)
      rw [div_mul_eq_mul_div, eq_div_iff ha]
      refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero g h2) (mul_ne_zero hm hm')) ?_
      linear_combination E) i
  simpa only [sub_self, map_zero, sub_zero] using this
end inj

end is_admissible_matrix.ArithmeticMatrixTheory
