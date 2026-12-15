import P.NormKroneckerEqMul_M15545
import P.FiniteVariableFamily_M16108
import P.IsIntegralOfPrimeLocalTests_M15827

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.ArithmeticMatrixTheory
open Matrix SiegelGeometry SiegelGeometry.ArithmeticMatrixTheory is_admissible_matrix.galois_equivariant_correspondence_growth
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le not_mem_of_residue_relations Isr_100)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma exists_common_matrix_denominator {ι ι' : Type} [Finite ι] [Finite ι'] (f : Matrix ι ι' ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ z : Matrix ι ι' ℤ, ∀ i j, (z i j : ℚ) = d * f i j := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : ι × ι' => f p.1 p.2
  choose z hz using hb
  exact ⟨b, nonZeroDivisors.coe_ne_zero b, fun i j => z (i, j), fun i j => by simpa using hz (i, j)⟩
lemma mem_of_prime_power_congruence {G l : ℕ} (l1 : 1 < l) (U : Submodule ℚ (upper_half_plane_relation G ℚ)) (A : upper_half_plane_relation G ℤ)
    (h : ∀ n, ∃ B, exists_derivation_over_algebraic_extension B ∈ U ∧ congruent_at_prime (l ^ n) A B) : exists_derivation_over_algebraic_extension A ∈ U := by
  by_contra c
  obtain ⟨φ, h1, h2⟩ := U.exists_dual_map_eq_bot_of_notMem c inferInstance
  obtain ⟨d, d0, z, hz⟩ := exists_common_matrix_denominator fun i j => φ (single i j 1)
  have k : ∀ C : upper_half_plane_relation G ℤ, ((∑ i, ∑ j, C i j * z i j : ℤ) : ℚ) = d * φ (exists_derivation_over_algebraic_extension C) := fun C => by
    rw [matrix_eq_sum_single (exists_derivation_over_algebraic_extension C)]
    simp only [map_sum, Finset.mul_sum, Int.cast_sum, Int.cast_mul, hz]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show single i j (exists_derivation_over_algebraic_extension C i j) = (C i j : ℚ) • single i j (1 : ℚ) by simp [exists_derivation_over_algebraic_extension], map_smul, smul_eq_mul]; ring
  have pow_mul_unit_identity := k A
  generalize ∑ i, ∑ j, A i j * z i j = t at pow_mul_unit_identity
  obtain ⟨B, hB, e⟩ := h t.natAbs
  obtain ⟨C, rfl⟩ := congruent_iff_eq_add_smul.1 e
  have b : φ (exists_derivation_over_algebraic_extension B) = 0 := (Submodule.mem_bot ℚ).1 (h2 ▸ Submodule.mem_map_of_mem hB)
  have t0 : t ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (Int.cast_ne_zero.2 d0) h1 (pow_mul_unit_identity.symm.trans Int.cast_zero)
  rw [derivation_extension_subadditive, rational_matrix_int_smul, map_add, b, zero_add, map_smul, smul_eq_mul, mul_left_comm, ← k, ← Int.cast_mul,
    Int.cast_inj] at pow_mul_unit_identity
  have := Nat.le_of_dvd (Int.natAbs_pos.2 t0) (Int.natCast_dvd.1 ⟨_, pow_mul_unit_identity⟩ : l ^ t.natAbs ∣ t.natAbs)
  exact (Nat.lt_pow_self l1).not_ge this

def transfer_of_algebraic_independent_images (g : ℕ) (S : IteratedIdealBounds r ℤ) : upper_half_plane_relation (g + r) ℤ := reindex (spe_100 g r) (spe_100 g r) (fromBlocks 0 0 0 (fromBlocks 0 S 0 0))
lemma transfer_mul_vec_eq_sum (S : IteratedIdealBounds r ℤ) (x : IntegralLieBracketBasis (g + r)) : transfer_of_algebraic_independent_images g S *ᵥ x = ∑ i, (S *ᵥ wt x) i • low ℤ g i := by
  have e : ∀ p, (transfer_of_algebraic_independent_images g S *ᵥ x) (spe_100 g r p) = ∑ q, fromBlocks 0 0 0 (fromBlocks 0 S 0 0) p q * x (spe_100 g r q) := fun p => by
    change ∑ q, transfer_of_algebraic_independent_images g S (spe_100 g r p) q * x q = _
    rw [← (spe_100 g r).sum_comp]; simp [transfer_of_algebraic_independent_images]
  refine eq_of_agree_on_eigenspaces ?_ ?_ ?_
  · simp only [map_sum, map_smul, exists_polynomial_subspace_bound, smul_zero, Finset.sum_const_zero]
    ext i; exact (e (.inl i)).trans (by simp [Fintype.sum_sum_type])
  · simp only [map_sum, map_smul, lower_projection_eq_single]
    rw [← pi_eq_sum_univ']
    ext i; exact (e (.inr (.inl i))).trans (by simp [Fintype.sum_sum_type, mulVec, dotProduct, wt])
  · simp only [map_sum, map_smul, lower_weight_zero, smul_zero, Finset.sum_const_zero]
    ext i; exact (e (.inr (.inr i))).trans (by simp [Fintype.sum_sum_type])
lemma chart_pairing_eq_neg_weight_pairing (S : IteratedIdealBounds r ℤ) (x y : IntegralLieBracketBasis (g + r)) : map_aeval_eq_zero_of_ker_le (transfer_of_algebraic_independent_images g S *ᵥ x) y = -(wt y ⬝ᵥ S *ᵥ wt x) := by
  rw [weighted_dot_difference, transfer_mul_vec_eq_sum]
  simp only [map_sum, map_smul, exists_polynomial_subspace_bound, lower_weight_zero, lower_projection_eq_single, smul_zero, Finset.sum_const_zero]
  rw [← pi_eq_sum_univ', linearized_chart_zero_left, zero_dotProduct, zero_add, zero_sub, dotProduct_comm]
lemma scaled_chart_matrix_identity {S : IteratedIdealBounds r ℤ} {κ : IteratedIdealBounds r ℚ} {d : ℤ} (h : ∀ i j, (S i j : ℚ) = d * κ i j) :
    exists_derivation_over_algebraic_extension (transfer_of_algebraic_independent_images g S) = (d : ℚ) • bounded_aeval_of_common_denominator 0 0 0 κ := by
  ext p q
  obtain ⟨p | p | p, rfl⟩ := (spe_100 g r).surjective p <;> obtain ⟨q | q | q, rfl⟩ := (spe_100 g r).surjective q <;>
    simp [exists_derivation_over_algebraic_extension, transfer_of_algebraic_independent_images, bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul, h]
lemma ad_kernel_stable {G : ℕ} (N : upper_half_plane_relation G ℤ) (x y : IntegralLieBracketBasis G) :
    map_aeval_eq_zero_of_ker_le (N *ᵥ x) y + map_aeval_eq_zero_of_ker_le x (N *ᵥ y) = x ⬝ᵥ (Nᵀ * J (Fin G) ℤ + J (Fin G) ℤ * N) *ᵥ y := by
  rw [map_aeval_eq_zero_of_ker_le, map_aeval_eq_zero_of_ker_le, ← vecMul_transpose N x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, add_mulVec, dotProduct_add]
lemma exists_basis_vector_of_weight (p : power_series_order_ideal (g + r)) : wt (Pi.single p 1) = 0 ∨ ∃ j, p = spe_100 g r (.inr (.inr j)) ∧
    wt (Pi.single p 1) = Pi.single j 1 := by
  obtain ⟨p | p | p, rfl⟩ := (spe_100 g r).surjective p
  · exact .inl (by ext j; simp [wt])
  · exact .inl (by ext j; simp [wt])
  · exact .inr ⟨p, rfl, by ext j; simp [wt, Pi.single_apply]⟩
lemma regular_away_from_pole_criterion {L : ℤ} (c2 : IsCoprime L 2) {N : upper_half_plane_relation (g + r) ℤ} (h1 : ∀ x y, L ∣ map_aeval_eq_zero_of_ker_le (N *ᵥ x) y - map_aeval_eq_zero_of_ker_le (N *ᵥ y) x)
    (h2 : ∀ x o, wt x = mem_zero_locus_iff o → L ∣ map_aeval_eq_zero_of_ker_le (N *ᵥ x) x) (i p : power_series_order_ideal (g + r)) : L ∣ N i p := by
  have one : ∀ p : power_series_order_ideal (g + r), ∃ o, wt (Pi.single p 1 : IntegralLieBracketBasis (g + r)) = mem_zero_locus_iff o := fun p => by
    rcases exists_basis_vector_of_weight p with h | ⟨j, -, h⟩
    · exact ⟨none, h⟩
    · obtain ⟨o, e⟩ := exists_single_preimage j; exact ⟨o, h.trans e.symm⟩
  have k : ∀ q, L ∣ map_aeval_eq_zero_of_ker_le (N *ᵥ Pi.single p 1) (Pi.single q 1) := fun q => by
    obtain ⟨o, ho⟩ := one p
    obtain ⟨o', ho'⟩ := one q
    by_cases c : p = q
    · subst c; exact h2 _ o ho
    obtain ⟨h_arg_10390, h⟩ : ∃ o, wt (Pi.single p 1 + Pi.single q 1 : IntegralLieBracketBasis (g + r)) = mem_zero_locus_iff o := by
      rw [map_add]
      rcases exists_basis_vector_of_weight p with a | ⟨j, a, a'⟩
      · exact ⟨o', by rw [a, zero_add, ho']⟩
      rcases exists_basis_vector_of_weight q with b | ⟨j', b, b'⟩
      · exact ⟨o, by rw [b, add_zero, ho]⟩
      obtain ⟨o, e⟩ := exists_coordinate_sum_of_two_singletons (i := j) (i' := j') (by rintro rfl; exact c (a.trans b.symm))
      exact ⟨o, by rw [a', b', e]⟩
    have := dvd_add (dvd_sub (dvd_sub (h2 _ _ h) (h2 _ _ ho)) (h2 _ _ ho')) (h1 (Pi.single p 1) (Pi.single q 1))
    rw [mulVec_add, chart_pairing_add_left, linearized_chart_add_right, linearized_chart_add_right] at this
    exact c2.dvd_of_dvd_mul_left (by convert this using 1; ring)
  have := dvd_coeff_of_dvd_chart (l := L) (d := N *ᵥ Pi.single p 1) (fun n => by
    rw [map_aeval_eq_zero_of_ker_le]
    refine Finset.dvd_sum fun q _ => dvd_mul_of_dvd_right ?_ _
    have := (k q).neg_right
    rwa [← linearized_chart_skew, map_aeval_eq_zero_of_ker_le, single_one_dotProduct] at this) i
  simpa using this
lemma height_bound_homogeneous_triple {T : WittCoordinateLift (g + r)} (h : (exists_homogeneous_of_bounded_polynomial T).det ≠ 0) (j : Fin r) : transfer_invariant_valuation_predicate T *ᵥ low ℂ g j ≠ 0 := by
  have e : exists_homogeneous_of_bounded_polynomial T *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 = low ℂ g j := by ext a; simp [exists_homogeneous_of_bounded_polynomial]
  have e' : (fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) : upper_half_plane_relation (g + r) ℂ) *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 =
      -Complex.I • Pi.single (.inr (Fin.natAdd g j)) 1 := by
    ext (a | a) <;> simp [one_apply, Pi.single_apply]
    split_ifs <;> simp
  intro c
  rw [← e, mulVec_mulVec, transfer_invariant_valuation_predicate, nonsing_inv_mul_cancel_right _ _ (Ne.isUnit h), ← mulVec_mulVec, e', mulVec_smul, e] at c
  simpa [low] using congrFun c (.inl (Fin.natAdd g j))

theorem exists_integral_lift_of_integer (sys : valuation_condition_on_number_field) (exists_uniform_exponent_for_scaled_adjoint : arithmetic_valuation_growth) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1) : witt_weighted_submodule_membership_condition := by
  intro g M lw r T k _ y O π c κ a homogeneous_system_of_integral_extension h_loc_22997 adjoin_image_eq_top_of_base_change h_loc_16222 h_loc_21154 sym homogeneous_relation_matrix wed_100
  obtain ⟨d, d0, S, hS⟩ := exists_common_matrix_denominator κ
  have theta_relation_value : (d : ℚ) ≠ 0 := by exact_mod_cast d0
  rw [← inv_smul_smul₀ theta_relation_value (bounded_aeval_of_common_denominator 0 0 0 κ), ← scaled_chart_matrix_identity hS]
  refine (is_admissible_matrix.subobject_of_weighted_submodule T).smul_mem _ ?_
  rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨j₀⟩⟩
  · rw [scaled_chart_matrix_identity (κ := κ) (d := 0) fun i => hr.elim i, Int.cast_zero, zero_smul]; exact zero_mem _
  have hT := homogeneous_system_of_integral_extension.1
  have h_loc_22630 : (π : ℂ) ≠ 0 := by exact_mod_cast h_loc_21154
  have h_loc_15336 := (Valuation.ne_zero_iff O.valuation).2 h_loc_22630
  have n0 : is_admissible_matrix.co M T (none, c none) ≠ 0 := fun e => by
    have := (wed_100 ⟨(j₀, j₀), le_rfl⟩).2
    rw [e, div_zero, map_zero] at this
    exact zpow_ne_zero _ h_loc_15336 this.symm
  have valuation_nat_cast_eq_one_of_ne_zero := zero_lt_iff.2 ((Valuation.ne_zero_iff O.valuation).2 n0)
  obtain ⟨κ', h_ne_zero_319, hκ, v2, -, -⟩ := norm_kronecker_eq_mul (L := 1) (O := O) lw.1 (by simpa using h_loc_22997)
  have h_loc_10280 : ∀ o c', O.valuation (witt_relation_value_2 (c none) T (o, c')) ≤ O.valuation (witt_relation_value_2 (c none) T (o, c o)) := fun o c' => by
    simp only [witt_relation_value_2, F.exists_intermediate_field_with_indep_generators, map_div₀]; exact (div_le_div_iff_of_pos_right valuation_nat_cast_eq_one_of_ne_zero).2 (homogeneous_relation_matrix o c')
  have one : O.valuation (witt_relation_value_2 (c none) T (none, c none)) = 1 := by rw [witt_relation_value_2, F.exists_intermediate_field_with_indep_generators, div_self n0, map_one]
  have G := exists_polynomial_list_valuation O.valuation sys hT n0 hκ h_ne_zero_319 (fun c' => (h_loc_10280 none c').trans one.le) fun b => by
    obtain ⟨c', h1, h2⟩ := adjoin_image_eq_top_of_base_change b
    refine ⟨c', h1, le_antisymm ((h_loc_10280 none c').trans one.le) ?_⟩
    rw [witt_relation_value_2, F.exists_intermediate_field_with_indep_generators, map_div₀, one_le_div₀ valuation_nat_cast_eq_one_of_ne_zero]; exact h2 _
  have hv' : ∀ o : analytic_index_space r, ∃ j : ℤ, O.valuation (witt_relation_value_2 (c none) T (o, c o)) = O.valuation (π : ℂ) ^ j ∧
      mem_zero_locus_iff o ⬝ᵥ S *ᵥ mem_zero_locus_iff o = d * j := by
    rintro (_ | o)
    · exact ⟨0, by rw [one, zpow_zero], by rw [mul_zero]; exact zero_dotProduct _⟩
    · refine ⟨a o, (wed_100 o).2, Int.cast_injective (α := ℚ) ?_⟩
      rw [Int.cast_mul, ← (wed_100 o).1]
      simp only [map_mod_principal, dotProduct, mulVec, Int.cast_sum, Int.cast_mul, hS, cast_zero_locus_index, Finset.mul_sum, exi_110,
        Option.elim_some]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have complex_transform : Sᵀ = S := by
    ext i j
    exact Int.cast_injective (α := ℚ) (by rw [transpose_apply, hS, hS, sym.apply])
  obtain ⟨p, p0, vp⟩ := exists_nat_valuation_lt_one O (is_algebraic_of_mem_1 k π.2) h_loc_22630 h_loc_16222
  obtain ⟨u, E⟩ := exists_equivalent_height_one_valuation (O.comap (algebraMap k ℂ)) p0 (by rw [valuation_comap_lt_one_iff_map_lt_one]; simpa using vp)
  obtain ⟨ϖ, hϖ⟩ := u.valuation_exists_uniformizer k
  have lt : ∀ x : k, O.valuation (x : ℂ) < 1 ↔ u.valuation k x < 1 := fun x =>
    (valuation_comap_lt_one_iff_map_lt_one O (algebraMap k ℂ) x).symm.trans E.lt_one_iff_lt_one
  obtain ⟨a₁, a0, ha⟩ : ∃ a₁ : ℕ, 0 < a₁ ∧ u.valuation k π = u.valuation k (ϖ ^ a₁) := by
    have z := (Valuation.ne_zero_iff (u.valuation k)).2 h_loc_21154
    have := (lt π).1 h_loc_16222
    rw [← WithZero.exp_log z, ← WithZero.exp_zero, WithZero.exp_lt_exp] at this
    refine ⟨(-WithZero.log (u.valuation k π)).toNat, by omega, ?_⟩
    rw [map_pow, hϖ, ← WithZero.exp_nsmul, nsmul_eq_mul, Int.toNat_of_nonneg (by omega), mul_neg_one, neg_neg,
      WithZero.exp_log z]
  obtain ⟨l, hl, lp⟩ := Nat.exists_infinite_primes (a₁ + p + M + 2 * (g + r) + 1)
  have eigenvalue_valuation_eq_of_integral_left_mul : O.valuation (l : ℂ) = 1 := le_antisymm (valuation_nat_cast_eq_one_of_base_mem _ l) (not_lt.1 fun c => by
    have := Nat.le_of_dvd (by omega) (prime_dvd_of_valuation_lt_one _ lp c vp); omega)
  have exists_spanning_field_generators : ∀ A : upper_half_plane_relation (g + r) ℤ, exists_derivation_over_algebraic_extension A ∈ arithmetic_lie_lift ⊥ T → exists_derivation_over_algebraic_extension (transfer_of_algebraic_independent_images g S * A - A * transfer_of_algebraic_independent_images g S) ∈ arithmetic_lie_lift ⊥ T := fun A hA =>
    mem_of_prime_power_congruence lp.one_lt (arithmetic_lie_lift ⊥ T).toSubmodule _ fun n => by
      obtain ⟨N, s, cs, ⟨padic_value_prime_zpow, -⟩, galois_valuation_estimate, hq⟩ := exists_uniform_exponent_for_scaled_adjoint g r M lw (c none) T k y ⊥ l n a₁ O π ϖ homogeneous_system_of_integral_extension n0
        (fun S h => by rw [(Submodule.mem_bot ℚ).1 h]; exact isSymm_zero) lp (by omega)
        (by rw [map_mul, h_loc_22997, eigenvalue_valuation_eq_of_integral_left_mul, one_mul]) ϖ.2
        (fun e => WithZero.exp_ne_zero (hϖ.symm.trans (by rw [show ϖ = 0 from Subtype.ext e, map_zero])))
        ((lt ϖ).2 (by rw [hϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num))
        (fun x hx h => (residue_finrank_bound_of_degree O (algebraMap k ℂ) ⟨x, hx⟩ ϖ).1 ((E _ _).2 (by
          simpa [hϖ] using pow_le_exp_neg ((lt ⟨x, hx⟩).1 h) 1)))
        (by simpa using (comap_valuation_eq_iff O (algebraMap k ℂ) _ _).1 (E.eq_iff.2 ha))
        (fun e => by have := Nat.le_of_dvd a0 e; omega)
      have lo : Odd (l ^ n) := (lp.odd_of_ne_two (by omega)).pow
      generalize l ^ n = L at cs padic_value_prime_zpow galois_valuation_estimate hq lo ⊢
      have h_loc_19327 := lo.pos.ne'
      obtain ⟨h_arg_14377, h_arg_5514⟩ := lattice_polynomial_bounds sys h_loc_19327 hT n0
      obtain ⟨ψ, t⟩ := h_arg_14377.coordinate_field_condition_matrix O.valuation h_arg_5514 (by omega) v2
      obtain ⟨C, hC⟩ := (congruent_iff_eq_add_smul (N := L) (A := Nᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N) (B := 0)).1
        fun i j => by rw [sub_zero]; exact padic_value_prime_zpow i j
      have z := regular_away_from_pole_criterion (L := L) (N := d • N + s • transfer_of_algebraic_independent_images g S)
        (by obtain ⟨k, hk⟩ := lo; exact ⟨1, -k, by rw [hk]; push_cast; ring⟩) (fun x y => by
          have := ad_kernel_stable N x y
          rw [hC, zero_add, smul_mulVec, dotProduct_smul, smul_eq_mul, linearized_chart_skew (N *ᵥ y) x] at this
          have s2 : wt y ⬝ᵥ S *ᵥ wt x = wt x ⬝ᵥ S *ᵥ wt y := by
            rw [dotProduct_mulVec, ← mulVec_transpose, complex_transform, dotProduct_comm]
          simp only [add_mulVec, smul_mulVec, chart_pairing_add_left, linearized_chart_zsmul_left, chart_pairing_eq_neg_weight_pairing]
          exact ⟨d * (x ⬝ᵥ C *ᵥ y), by linear_combination d * this - s * s2⟩) fun x o hx => by
          obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := hv' o
          obtain ⟨η, hη⟩ := t.ex ((4 : ℤ) • x)
          obtain ⟨b, t', matrix_reduction_of_auxiliary_bounds, e⟩ := hq x η (L ^ 2) j ⟨by positivity, by
            rw [hη, t.term_eq_of_weight_eq (by omega) (lattice_span_term_specialization _ sys hT n0 v2 G h_loc_19327 t) (b := (4 : ℤ) • weighted_idempotent_presentation g (mem_zero_locus_iff o))
              (by rw [map_smul, map_smul, weight_presentation_eq_self, hx]), witt_term_valuation _ sys hT n0 hκ h_ne_zero_319 v2 G h_loc_19327 t o _ (h_loc_10280 o), derivation_coordinate_eq_sum]⟩
          obtain ⟨w, hw⟩ := matrix_reduction_of_auxiliary_bounds.symm.dvd_of_dvd_mul_left (z := s * j - map_aeval_eq_zero_of_ker_le (N *ᵥ x) x) ⟨b, mul_left_cancel₀
            (pow_ne_zero 2 (by omega : (L : ℤ) ≠ 0)) (by push_cast at e; linear_combination e)⟩
          simp only [add_mulVec, smul_mulVec, chart_pairing_add_left, linearized_chart_zsmul_left, chart_pairing_eq_neg_weight_pairing, hx]
          exact ⟨-(d * w), by linear_combination (-d) * hw - s * deriv_eq_sub_base_value⟩
      obtain ⟨Z, int_109⟩ := (congruent_iff_eq_add_smul (N := L) (A := d • N + s • transfer_of_algebraic_independent_images g S) (B := 0)).1 fun i j => by rw [sub_zero]; exact z i j
      obtain ⟨B, hB, e⟩ := galois_valuation_estimate A hA
      obtain ⟨Y, hY⟩ := congruent_iff_eq_add_smul.1 e
      obtain ⟨α, β, norm_bound_operator_action⟩ := cs
      refine ⟨(-(α * d)) • B, rational_matrix_int_smul _ B ▸ (arithmetic_lie_lift ⊥ T).smul_mem _ hB,
        congruent_iff_eq_add_smul.2 ⟨α • (Z * A - A * Z - d • Y) + β • (transfer_of_algebraic_independent_images g S * A - A * transfer_of_algebraic_independent_images g S), ?_⟩⟩
      have h1 := congrArg (· * A) int_109
      have h2 := congrArg (A * ·) int_109
      simp only [add_mul, mul_add, zero_add, smul_mul_assoc, mul_smul_comm] at h1 h2
      have h3 := congrArg (· • (transfer_of_algebraic_independent_images g S * A - A * transfer_of_algebraic_independent_images g S)) norm_bound_operator_action
      linear_combination (norm := module) α • h1 - α • h2 - (α * d) • hY - h3
  have adm := ((core_condition_22 g r).2.2 T hT).1
  obtain ⟨A', hA', ne⟩ : ∃ A ∈ is_admissible_matrix.subobject_of_weighted_submodule T, A *ᵥ low ℚ g j₀ ≠ 0 := by
    by_contra! c
    refine height_bound_homogeneous_triple (number_field_polynomial_data_2 g r T hT).1 j₀ (Submodule.span_induction (p := fun X _ => X *ᵥ low ℂ g j₀ = 0) ?_ (zero_mulVec _)
      (fun X Y _ _ a b => by rw [add_mulVec, a, b, add_zero]) (fun t X _ a => by rw [smul_mulVec, a, smul_zero]) adm.2.2)
    rintro _ ⟨A, hA, rfl⟩
    ext i
    have := congrFun (c A hA) i
    simpa [low, is_admissible_matrix.toC] using this
  obtain ⟨e, e0, A, hA⟩ := exists_common_matrix_denominator A'
  have eA : exists_derivation_over_algebraic_extension A = (e : ℚ) • A' := by ext i j; exact hA i j
  have image_mem_of_dual_frames : exists_derivation_over_algebraic_extension A ∈ is_admissible_matrix.subobject_of_weighted_submodule T := eA ▸ (is_admissible_matrix.subobject_of_weighted_submodule T).smul_mem _ hA'
  obtain ⟨coordinate_neighborhood_of_valuation, t, ht⟩ := adm.2.1 _ image_mem_of_dual_frames
  have t0 : t ≠ 0 := fun c => ne (by
    have := ht j₀
    rw [c, zero_smul, eA, smul_mulVec, smul_eq_zero] at this
    exact this.resolve_left (by exact_mod_cast e0))
  obtain ⟨t, rfl⟩ : ∃ t' : ℤ, (t' : ℚ) = t :=
    ⟨A (.inl (Fin.natAdd g j₀)) (.inl (Fin.natAdd g j₀)), by simpa [low, exists_derivation_over_algebraic_extension] using congrFun (ht j₀) (.inl (Fin.natAdd g j₀))⟩
  have a1 : ∀ j, A *ᵥ low ℤ g j = t • low ℤ g j := fun j => funext fun i => Int.cast_injective (α := ℚ) (by
    simpa [low, exists_derivation_over_algebraic_extension, Pi.single_apply] using congrFun (ht j) i)
  have exists_uniform_fixed_space_bounds : ∀ X : upper_half_plane_relation (g + r) ℤ, exists_derivation_over_algebraic_extension X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have a2 : Aᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * A = 0 :=
    Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change exists_derivation_over_algebraic_extension _ = exists_derivation_over_algebraic_extension _
      have sec_103 : exists_derivation_over_algebraic_extension (J (Fin (g + r)) ℤ) = J (Fin (g + r)) ℚ := by
        ext (i | i) (j | j) <;> simp [exists_derivation_over_algebraic_extension, J, one_apply]
      rw [exists_uniform_fixed_space_bounds, exists_uniform_fixed_space_bounds, map_add, map_mul, map_mul, map_zero, ← exists_uniform_fixed_space_bounds (J _ _), sec_103]; exact coordinate_neighborhood_of_valuation)
  have a3 : ∀ x, wt (A *ᵥ x) = (-t) • wt x := fun x => funext fun j => by
    have := ad_kernel_stable A x (low ℤ g j)
    rw [a2, zero_mulVec, dotProduct_zero, a1, chart_pairing_zsmul_right] at this
    simp only [weighted_dot_difference, exists_polynomial_subspace_bound, lower_weight_zero, lower_projection_eq_single, linearized_chart_zero, dotProduct_zero, dotProduct_single_one] at this
    rw [Pi.smul_apply, smul_eq_mul]; linear_combination this
  have exists_integral_commutator_expansion : transfer_of_algebraic_independent_images g S * A - A * transfer_of_algebraic_independent_images g S = (-(2 * t)) • transfer_of_algebraic_independent_images g S := ext_iff_mulVec.2 fun x => by
    have evr_100 : A *ᵥ (transfer_of_algebraic_independent_images g S *ᵥ x) = t • transfer_of_algebraic_independent_images g S *ᵥ x := by
      simp only [transfer_mul_vec_eq_sum, mulVec_sum, mulVec_smul, a1, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    have blm_100 : transfer_of_algebraic_independent_images g S *ᵥ (A *ᵥ x) = (-t) • transfer_of_algebraic_independent_images g S *ᵥ x := by
      simp only [transfer_mul_vec_eq_sum, a3, mulVec_smul, Finset.smul_sum, Pi.smul_apply, smul_assoc]
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, evr_100, blm_100, smul_mulVec]; module
  have back : ∀ 𝔥 : Lie (g + r), exists_derivation_over_algebraic_extension (transfer_of_algebraic_independent_images g S * A - A * transfer_of_algebraic_independent_images g S) ∈ 𝔥 → exists_derivation_over_algebraic_extension (transfer_of_algebraic_independent_images g S) ∈ 𝔥 := fun 𝔥 h => by
    have := 𝔥.smul_mem ((-(2 * t) : ℤ) : ℚ)⁻¹ h
    rwa [exists_integral_commutator_expansion, rational_matrix_int_smul, inv_smul_smul₀ (by push_cast; exact neg_ne_zero.2 (mul_ne_zero two_ne_zero t0))] at this
  have mu : witt_lie_lift ⊥ T = is_admissible_matrix.subobject_of_weighted_submodule T := sup_eq_left.2 (LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 h]; simp))
  have shifted_commutator_sandwich_eq_zero := ((LieSubalgebra.mem_inf _ _ _).1 (back _ (exists_spanning_field_generators A ((LieSubalgebra.mem_inf _ _ _).2
    ⟨(witt_lie_lift ⊥ T).le_normalizer (mu.ge image_mem_of_dual_frames), LieSubalgebra.subset_lieSpan (adm.2.1 _ image_mem_of_dual_frames)⟩)))).1
  rw [mu] at shifted_commutator_sandwich_eq_zero
  refine back _ ?_
  rw [exists_uniform_fixed_space_bounds, map_sub, map_mul, map_mul]
  exact (LieSubalgebra.mem_normalizer_iff _ _).1 shifted_commutator_sandwich_eq_zero _ image_mem_of_dual_frames

end is_admissible_matrix.ArithmeticMatrixTheory
