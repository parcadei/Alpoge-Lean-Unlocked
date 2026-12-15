import P.PeriodMapEqOfNormalized_M55184
import P.AffineLieDomainMap_M21839
import P.DeterminantProductEquationsAdd_M13786
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le not_mem_of_residue_relations finite_witness_condition Isr_100 has_normalized_inverse_data Pol_100 complexify_polynomial_1 rename_option_variables bounded_weighted_family_estimate bounded_orbit_condition PolynomialIdentityWitness difference_eq_sum_self_pairings IsFractionFieldImage exists_residue_specialization complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition reindex_fin_succ_apply mem_of_nat_mul_mem)
variable {g r M m n : ℕ}
open SiegelGeometry.weighted_degree_sequence_condition.R (complex_neighborhood_pow rational_growth_pow)
open is_admissible_matrix.ArithmeticMatrixTheory (wt pp mem_zero_locus_iff)

theorem branched_fiber_of_weight {L : ℕ} (hL : 0 < L) {a : IntegralLieBracketBasis (g + r)} {o : analytic_index_space r} (h : wt a = mem_zero_locus_iff o) : BranchedFiberData L a :=
  ⟨o, 1, by rw [abs_one]; exact_mod_cast hL, fun j => by rw [Int.cast_one, one_mul, ← is_admissible_matrix.ArithmeticMatrixTheory.cast_zero_locus_index, ← h]; rfl⟩
theorem differential_height_of_entry_bound (i : power_series_order_ideal (g + r)) : wt (Pi.single i 1 : IntegralLieBracketBasis (g + r)) = 0 ∨
    ∃ p, i = spe_100 g r (.inr (.inr p)) ∧ wt (Pi.single i 1 : IntegralLieBracketBasis (g + r)) = Pi.single p 1 := by
  by_cases h : ∃ p, i = spe_100 g r (.inr (.inr p))
  · obtain ⟨p, rfl⟩ := h
    exact .inr ⟨p, rfl, by ext j; simp [wt, Pi.single_apply]⟩
  · exact .inl (funext fun j => Pi.single_eq_of_ne (fun e => h ⟨j, e.symm⟩) _)
theorem relative_derivation_of_pairing_divisibility {L : ℕ} (hL : 0 < L) (h2 : IsCoprime (2 : ℤ) L) {A : upper_half_plane_relation (g + r) ℤ}
    (s : Isr_100 L (Aᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * A)) (h : ∀ a, BranchedFiberData L a → (L : ℤ) ∣ map_aeval_eq_zero_of_ker_le (A *ᵥ a) a) : Isr_100 L A := by
  have ope_100 : ∀ a b, (L : ℤ) ∣ map_aeval_eq_zero_of_ker_le (A *ᵥ a) b - map_aeval_eq_zero_of_ker_le (A *ᵥ b) a := fun a b => by
    have : map_aeval_eq_zero_of_ker_le (A *ᵥ a) b - map_aeval_eq_zero_of_ker_le (A *ᵥ b) a = a ⬝ᵥ (Aᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * A) *ᵥ b := by
      rw [SiegelGeometry.ArithmeticMatrixTheory.linearized_chart_skew a, sub_neg_eq_add, map_aeval_eq_zero_of_ker_le, map_aeval_eq_zero_of_ker_le, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec a Aᵀ, vecMul_transpose]
    rw [this]
    exact Finset.dvd_sum (s := Finset.univ) fun i _ =>
      (Finset.dvd_sum (s := Finset.univ) fun j _ => (s i j).mul_right (b j)).mul_left (a i)
  have l1 : ∀ i, BranchedFiberData L (Pi.single i 1 : IntegralLieBracketBasis (g + r)) := fun i => by
    rcases differential_height_of_entry_bound i with e | ⟨p, -, e⟩
    · exact branched_fiber_of_weight (o := none) hL e
    · obtain ⟨o, ho⟩ := is_admissible_matrix.ArithmeticMatrixTheory.exists_single_preimage p; exact branched_fiber_of_weight hL (e.trans ho.symm)
  have exists_square_decomposition_of_quartic : ∀ i j, i ≠ j → BranchedFiberData L (Pi.single i 1 + Pi.single j 1 : IntegralLieBracketBasis (g + r)) := fun i j hij => by
    rcases differential_height_of_entry_bound i with e | ⟨p, rfl, e⟩ <;> rcases differential_height_of_entry_bound j with e' | ⟨p', rfl, e'⟩
    · exact branched_fiber_of_weight (o := none) hL (by rw [map_add, e, e', add_zero]; rfl)
    · obtain ⟨o, ho⟩ := is_admissible_matrix.ArithmeticMatrixTheory.exists_single_preimage p'; exact branched_fiber_of_weight hL (by rw [map_add, e, e', zero_add, ho])
    · obtain ⟨o, ho⟩ := is_admissible_matrix.ArithmeticMatrixTheory.exists_single_preimage p; exact branched_fiber_of_weight hL (by rw [map_add, e, e', add_zero, ho])
    · obtain ⟨o, ho⟩ := is_admissible_matrix.ArithmeticMatrixTheory.exists_coordinate_sum_of_two_singletons (i := p) (i' := p') fun e => hij (e ▸ rfl)
      exact branched_fiber_of_weight hL (by rw [map_add, e, e', ho])
  have b : ∀ i j, (L : ℤ) ∣ map_aeval_eq_zero_of_ker_le (A *ᵥ Pi.single j 1) (Pi.single i 1) := fun i j => by
    by_cases e : j = i
    · rw [e]; exact h _ (l1 i)
    have k := dvd_add (dvd_sub (dvd_sub (h _ (exists_square_decomposition_of_quartic j i e)) (h _ (l1 i))) (h _ (l1 j))) (ope_100 (Pi.single j 1) (Pi.single i 1))
    refine h2.symm.dvd_of_dvd_mul_left ?_
    convert k using 1
    simp only [mulVec_add, SiegelGeometry.ArithmeticMatrixTheory.chart_pairing_add_left, SiegelGeometry.ArithmeticMatrixTheory.linearized_chart_add_right]
    ring
  intro i j
  have := SiegelGeometry.ArithmeticMatrixTheory.dvd_coeff_of_dvd_chart (l := L) (d := A *ᵥ Pi.single j 1) (fun x => by
    rw [SiegelGeometry.ArithmeticMatrixTheory.linearized_chart_skew, dvd_neg, map_aeval_eq_zero_of_ker_le, dotProduct_mulVec]
    refine Finset.dvd_sum (s := Finset.univ) fun i _ => Dvd.dvd.mul_right ?_ _
    have := b i j
    rwa [map_aeval_eq_zero_of_ker_le, dotProduct_mulVec, dotProduct_single, mul_one] at this) i
  simpa using this

theorem unipotent_period_congruence_estimate (hA : coefficient_transformation_condition) (H : valuation_condition_on_number_field) (lw : Lw g M) {c₀ : FiniteRelationWitnesses g M} {τ : ℂ → WittCoordinateLift (g + r)} {R : GermExpressionBound (g + r)} {e L : ℕ}
    (hR : RationalBoxApproximation M R) (sq : (R.1 - 1) * (R.1 - 1) = 0) (analytic_at_of_local_condition : 0 < L) (scaled_observable_family : IsCoprime (2 * M : ℤ) L)
    (hu : ∀ u ∈ matrix_point_compatibility, τ u ∈ theta_coordinate_value_pow_four_transform g r ∧ is_admissible_matrix.co M (τ u) (none, c₀) ≠ 0 ∧ τ (u + e) = arithmeticAction_1 R.1 (τ u)) {s₀ ρ : ℚ} {μ k : ℤ} {D : ℕ}
    (hm : s₀ * e = μ) {a : IntegralLieBracketBasis (g + r)} {η : IntegralLieBracketBasis g} (h_arg_7714 : rational_growth_condition (fun u => lattice_span_locus_mono L c₀ (τ u) ((4 : ℤ) • a + (2 * L : ℤ) • det_rename_update_eq_update_row η)) ρ)
    (e1 : D * ρ = k * s₀) : integral_transform_congruence L (R.1 - 1) (-2 * μ) a D k := by
  have M0 := level_pos lw
  obtain ⟨q, hq⟩ : 4 ∣ M := Dvd.dvd.trans (by norm_num) lw.1
  obtain ⟨-, pm, κ, hκ⟩ := hA g r M lw c₀ R hR.1 fun a b => dvd_trans (by norm_num) (hR.2 a b)
  have wei_121 : ∀ x, wt ((R.1 - 1) *ᵥ x) = 0 := fun x => funext fun j => by
    rw [sub_mulVec, one_mulVec]; exact sub_eq_zero.2 (action_fixes_trailing_coordinate (pm L) x j)
  obtain ⟨ν, hν⟩ : ∃ ν, R.1 = 1 + ν := ⟨R.1 - 1, by abel⟩
  rw [hν, add_sub_cancel_left] at sq wei_121 ⊢
  have up : ∀ n : ℕ, ∀ u ∈ matrix_point_compatibility, u + n ∈ matrix_point_compatibility := fun n u a => by
    change 0 < (u + n).im
    rw [add_im, natCast_im, add_zero]; exact a
  have it : ∀ (n : ℕ) x, ∀ u ∈ matrix_point_compatibility, lattice_span_locus_mono L c₀ (τ u) x =
      (galois_equivariant_correspondence_growth.dou_100 M ^ κ) ^ n * lattice_span_locus_mono L c₀ (τ (u + (n * e : ℕ))) (x + (n : ℤ) • ν *ᵥ x) := fun n x u a => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨evr_100, blm_100, def_100⟩ := hu _ (up (n * e) u a)
      rw [ih, (hκ _ evr_100 blm_100 L analytic_at_of_local_condition).1, ← def_100, ← mul_assoc, ← pow_succ, hν]
      congr 2
      · congr 1; push_cast; ring
      · rw [add_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec, sq, zero_mulVec]
        push_cast; module
  have map_zeta_ratio_inv_action : galois_equivariant_correspondence_growth.dou_100 M ^ (8 * M ^ 2) = 1 := SiegelGeometry.weighted_degree_sequence_condition.R.ex_reciprocal_pow_eq_one M0
  generalize hx : (4 : ℤ) • a + (2 * L : ℤ) • det_rename_update_eq_update_row η = x at h_arg_7714
  have l1 : (L : ℂ) ≠ 0 := by exact_mod_cast analytic_at_of_local_condition.ne'
  obtain ⟨c, hc⟩ := MatrixSpecialization.exists_integer_of_phase_translation (w := (4 * q ^ 2 * map_aeval_eq_zero_of_ker_le (ν *ᵥ x) x : ℤ) / L) (T := 8 * M ^ 2 * L * e) h_arg_7714 fun u a => by
    obtain ⟨evr_100, blm_100, -⟩ := hu _ (up (8 * M ^ 2 * L * e) u a)
    rw [it (8 * M ^ 2 * L) x u a, pow_right_comm, pow_mul, map_zeta_ratio_inv_action, one_pow, one_pow, one_mul,
      (is_admissible_matrix.ArithmeticMatrixTheory.lattice_polynomial_bounds H analytic_at_of_local_condition.ne' evr_100 blm_100).1.addition_formula_derivatives x (((M : ℤ) ^ 2) • pp (ν *ᵥ x)) (by rw [map_smul]; push_cast; module)
        (by rw [map_smul, wei_121, smul_zero]), SiegelGeometry.ArithmeticMatrixTheory.linearized_chart_zsmul_left, not_mem_of_residue_relations]
    congr 2
    rw [hq]; push_cast; field_simp; ring
  have spe_100 : 8 * M ^ 2 * μ * L ^ 2 * k = D * (L * c - 4 * q ^ 2 * map_aeval_eq_zero_of_ker_le (ν *ᵥ x) x) := by
    have l1 : (L : ℚ) ≠ 0 := by positivity
    field_simp at hc
    rw [← Int.cast_inj (α := ℚ)]
    push_cast at hc ⊢
    linear_combination D * hc - 8 * M ^ 2 * L ^ 2 * e * e1 - 8 * M ^ 2 * L ^ 2 * k * hm
  refine ⟨4 * q ^ 2 * (8 * map_aeval_eq_zero_of_ker_le (ν *ᵥ a) (det_rename_update_eq_update_row η) + 8 * map_aeval_eq_zero_of_ker_le (ν *ᵥ det_rename_update_eq_update_row η) a + 4 * L * map_aeval_eq_zero_of_ker_le (ν *ᵥ det_rename_update_eq_update_row η) (det_rename_update_eq_update_row η)) - c,
    (2 * M) ^ 2, scaled_observable_family.pow_left, ?_⟩
  rw [← hx] at spe_100
  simp only [mulVec_add, mulVec_smul, SiegelGeometry.ArithmeticMatrixTheory.chart_pairing_add_left, SiegelGeometry.ArithmeticMatrixTheory.linearized_chart_add_right, SiegelGeometry.ArithmeticMatrixTheory.linearized_chart_zsmul_left, SiegelGeometry.ArithmeticMatrixTheory.chart_pairing_zsmul_right, hq] at spe_100 ⊢
  push_cast at spe_100 ⊢
  linear_combination -spe_100
theorem dvd_pairing_of_transform_congruences {L D : ℕ} {N N' : upper_half_plane_relation (g + r) ℤ} {s s' k : ℤ} {a : IntegralLieBracketBasis (g + r)} (padic_field_derivation : 0 < D) (h : integral_transform_congruence L N s a D k)
    (h' : integral_transform_congruence L N' s' a D k) : (L : ℤ) ∣ map_aeval_eq_zero_of_ker_le ((s' • N - s • N') *ᵥ a) a := by
  obtain ⟨b, t, h1, h2⟩ := h
  obtain ⟨b', t', shifted_commutator_sandwich_eq_zero, mul_106⟩ := h'
  refine (h1.mul_left shifted_commutator_sandwich_eq_zero).symm.dvd_of_dvd_mul_left ⟨t * s * b' - t' * s' * b, mul_left_cancel₀
    (show (D : ℤ) ≠ 0 by positivity) ?_⟩
  simp only [sub_mulVec, smul_mulVec, SiegelGeometry.ArithmeticMatrixTheory.linearized_chart_sub_left, SiegelGeometry.ArithmeticMatrixTheory.linearized_chart_zsmul_left]
  linear_combination t * s * mul_106 - t' * s' * h2

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ x z : Γ} {ρ σ : ℚ}
def tuple_valuation_approximation_condition (γ x : Γ) (ρ : ℚ) : Prop := ∃ (d : ℕ) (a : ℤ), 0 < d ∧ d * ρ = a ∧ x ^ d = γ ^ a
theorem pow_eq_zpow_iff_exponents_eq (h0 : 0 < γ) (h1 : γ ≠ 1) (hx : tuple_valuation_approximation_condition γ x ρ) (hz : tuple_valuation_approximation_condition γ z σ) (D : ℕ) (k : ℤ) :
    x ^ D = z ^ k ↔ D * ρ = k * σ := by
  obtain ⟨d, a, d0, e1, e2⟩ := hx
  obtain ⟨d', a', h_loc_19278, f1, f2⟩ := hz
  have p1 : (x ^ D) ^ (d * d') = γ ^ (a * (D * d' : ℕ)) := by
    rw [_root_.zpow_mul, ← e2, _root_.zpow_natCast, ← pow_mul, ← pow_mul]; congr 1; ring
  have p2 : (z ^ k) ^ (d * d') = γ ^ (a' * (k * d)) := by
    rw [_root_.zpow_mul, ← f2, ← _root_.zpow_natCast (z ^ k), ← _root_.zpow_natCast z, ← _root_.zpow_mul,
      ← _root_.zpow_mul]
    congr 1; push_cast; ring
  rw [← pow_left_inj₀ zero_le zero_le (mul_pos d0 h_loc_19278).ne', p1, p2, (zpow_right_injective₀ h0 h1).eq_iff,
    ← Int.cast_inj (α := ℚ)]
  push_cast
  rw [← e1, ← f1, ← mul_right_inj' (show (d : ℚ) * d' ≠ 0 by positivity) (b := D * ρ)]
  constructor <;> intro h <;> linear_combination h
theorem valuation_approximation_cancel_pow (h0 : 0 < γ) {E : ℕ} (h : tuple_valuation_approximation_condition γ (γ ^ E * x) ρ) : tuple_valuation_approximation_condition γ x (ρ - E) := by
  obtain ⟨d, a, d0, e1, e2⟩ := h
  refine ⟨d, a - (E * d : ℕ), d0, by push_cast; linear_combination e1, ?_⟩
  rw [zpow_sub₀ h0.ne', ← e2, mul_pow, ← pow_mul, zpow_natCast, mul_div_cancel_left₀ _ (pow_ne_zero _ h0.ne')]
end
theorem valuation_approximation_of_growth {s : ℝ} {y : Fin n → ℂ} {u₀ : ℂ} {O : ValuationSubring ℂ} (o : valuation_neighborhood_condition s y u₀ O) {f w : ℂ → ℂ} (hw : complex_neighborhood_condition s y w)
    (localize_at_element : rational_growth_condition w 1) (h : complex_neighborhood_condition s y f) {ρ : ℚ} (h0 : 0 ≤ ρ) (a : rational_growth_condition f ρ) : tuple_valuation_approximation_condition (O.valuation (w u₀)) (O.valuation (f u₀)) ρ := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 h0)
  have e : (ρ.den : ℚ) * ρ = k * 1 := by rw [Rat.den_mul_eq_num, hk]; simp
  refine ⟨ρ.den, k, ρ.pos, by simpa using e, ?_⟩
  rw [zpow_natCast, ← map_pow, ← map_pow]
  exact le_antisymm ((o.2.2 _ _ _ _ (complex_neighborhood_pow h _) (complex_neighborhood_pow hw _) (rational_growth_pow a _) (rational_growth_pow localize_at_element _)).2 e.ge)
    ((o.2.2 _ _ _ _ (complex_neighborhood_pow hw _) (complex_neighborhood_pow h _) (rational_growth_pow localize_at_element _) (rational_growth_pow a _)).2 e.le)
theorem rational_growth_cancel_exponential_pow {s : ℝ} (hs : 0 < s) {f : ℂ → ℂ} {E : ℕ} {ρ : ℚ} (h : rational_growth_condition (fun u => (s * ex u) ^ E * f u) ρ) :
    rational_growth_condition f (ρ - E) := by
  obtain ⟨c, c0, h⟩ := h
  have s0 : (s : ℂ) ^ E ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 hs.ne')
  refine ⟨c / s ^ E, div_ne_zero c0 s0, (h.div_const _).congr fun u => ?_⟩
  have e : ex (ρ * u) = ex u ^ E * ex ((ρ - E : ℚ) * u) := by
    rw [MatrixSpecialization.ex_pow_eq_imaginary_unit, ← MatrixSpecialization.determinant_product_equations_add]; congr 1; push_cast; ring
  have a := pow_ne_zero E (MatrixSpecialization.ex_pow_succ_ne_zero u)
  have b := MatrixSpecialization.ex_pow_succ_ne_zero ((ρ - E : ℚ) * u)
  beta_reduce
  rw [e, mul_pow]
  generalize ex ((ρ - E : ℚ) * u) = B at b
  generalize ex u ^ E = A at a
  generalize (s : ℂ) ^ E = C at s0
  field_simp
end is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
