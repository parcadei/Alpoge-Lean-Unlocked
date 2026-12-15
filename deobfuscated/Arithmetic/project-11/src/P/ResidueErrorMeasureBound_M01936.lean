import P.LocalComponentLifting_M78262
import P.EventFunctionalMono_M01722

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain MetricCone
open w_arith.Pri_100 (Ari_100 hom_200)

namespace finite_residue_set_condition

theorem residue_error_measure_bound {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n j : ℕ} (hj : j ≤ n) {E : characteristic_locus → ZMod (p ^ n)}
    {V : characteristic_locus → ℤ} (h : prime_power_residue_family_condition s E V) :
    siegel_uniformization_1 (dist_le_of_rare_residue_error p j ∘ E) ∧ thi_100 (fun ω => (dist_le_of_rare_residue_error p j ∘ E) ω ≠ derivation_residue_set (p ^ j) V ω) ≤ s.J⁻¹ ^ 4 := by
  refine ⟨h.1.comp (residue_map_of_le hj), (ResidueSums.event_functional_mono fun ω eva_108 heq => eva_108 ?_).trans h.2⟩
  simp only [Function.comp_apply, dist_le_of_rare_residue_error, derivation_residue_set] at heq ⊢
  rw [heq, ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow p hj)]

end finite_residue_set_condition

theorem residue_set_of_independent_approximation (h_arg_5223 : residue_configuration_condition_1) (h_arg_8180 : finite_residue_condition)
    (h_arg_5958 : admissible_pair_residue_condition) (h_arg_7815 : independent_approximation_bound) : finite_residue_set_condition := by
  intro K A d C n a s _ _ _ 𝒮 Δ k j Q _ Z x v R B ς e δ b Y hA hs val_151 _ hj hQ wed_100 hR hB hsrc hY hper
  have ok := hs.ok
  have hL : w_arith.Pri_100.CountingScaleBounds s := w_arith.Pri_100.eventually_iff_affine_relations.1 w_arith.Pri_100.eventually_counting_scale_bounds s ok
  obtain ⟨C₁, rfl, height_bound_scaled_monomial⟩ := w_arith.Pri_100.exists_prime_measure_data (C₀ := 10) hA le_rfl 2 (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  obtain ⟨C₂, rfl, h_loc_10773⟩ := w_arith.Pri_100.exists_eventual_scale_bound (n := n) (C₀ := 10) hA le_rfl 3
    (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))
  have hcop := w_arith.Pri_100.eventually_iff_affine_relations.1
    (w_arith.Pri_100.eventually_distance_bound_of_rationality (n := n) (C₀ := 10) hA le_rfl 3 (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))) s ok
  rw [w_arith.Pri_100.eventually_iff_affine_relations] at height_bound_scaled_monomial h_loc_10773
  have h_loc_1912 : ∀ p, Eqv ((Y p).up n) := fun p g E hE => (hY p).1 g _ (hE.comp (residue_map_of_le hj))
  have hJ2 : s.J ≤ s.J ^ 2 := le_self_pow₀ (hL.one_le_log_norm_discr_sum.trans hL.J) two_ne_zero
  have h_le_2706 : s.lam ^ 138 ≤ s.J := (hL.pow_le_span_bounded_monomials (by have := K.exponent_lower_bound; omega)).trans ok.2.2.1
  have h3 : R + s.lam * hom_200 s ^ 2 + 2 ≤ s.lam ^ 3 := by
    linarith [hL.scaled_square_le_lambda_sq, hL.norm_pow_sub_pow_lt_one (show 2 < 3 by omega), hL.one_le_relation_prime_pow 2]
  have hti : s.inu_100 3 ≤ s.inu_100 1 := hL.inverse_unit_intertwines_antitone (by omega)
  have h_loc_13663 := hL.inverse_unit_weight_le_one 3
  have key : ∀ V, EncodingSizeBounds s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.hom_100 n 10 k) →
      ∃ u, IsRat d u (R + s.lam * hom_200 s ^ 2 + 2) (B + s.lam ^ 138) ∧
        w_arith.Pri_100.CompatibleReductionLift 𝒮 (ς + 2 * s.inu_100 1) (e + δ + 4) u (fun p => (Y p).up n) V := by
    intro V h_loc_15316 hV
    rcases isEmpty_or_nonempty (TupleClosureAxioms 10 s.J) with hP | ⟨⟨p₀⟩⟩
    · exact ⟨v, wed_100.mono (by nlinarith [mul_nonneg hL.eventually_lambda_pos.le (sq_nonneg (hom_200 s))]) (by linarith [hL.one_le_relation_prime_pow 138]),
        hol_101.mono hper (by linarith [hL.inverse_unit_bound_pos 1]) fun p => isEmptyElim p⟩
    have int_109 := (hsrc p₀).loc
    obtain ⟨g, -, hind⟩ := h_arg_5958 (T := fun _ : characteristic_locus => ()) (ResidueSums.indep_const_of_loc int_109).symm h_loc_15316.1
    set V' := prime_power_lift_condition_reindex g V
    have h_loc_1474 : Indep V' Z := ResidueSums.indep_of_observable_left hind fun _ _ e => congrArg Prod.fst e
    have h_loc_21717 : Loc V' := h_loc_15316.1.prime_power_lift_condition_reindex g
    have hW : siegel_uniformization_1 (valuation_of_directional_difference (x ∘ Z) V') := uniformization_of_indep (hsrc p₀).eventually_norm_sub_fderiv_le_second_variable (ResidueSums.indep_of_observable_left h_loc_1474.symm fun _ _ e => congrArg x e)
    have h_loc_18716 : w_arith.Pri_100.projective_point_field_condition s Q := by
      have h_loc_8826 := (h_arg_8180 hs).2.2.2.2.2.2.2
      have h_ne_zero_368 : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
      have exh_100 : Real.log Q ≤ Real.log (size n s 0) := Real.log_le_log h_ne_zero_368 (by exact_mod_cast hQ)
      have hlo_200 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast hs.order
      unfold w_arith.Pri_100.projective_point_field_condition
      nlinarith
    obtain ⟨v₁, hv₁, -, residue_affine_eq⟩ := height_bound_scaled_monomial s ok _ v R B hW h_loc_18716 wed_100 (by linarith [hL.one_le_relation_prime_pow 2]) hB
    rw [show 3 * 2 + 11 = 17 from rfl] at hv₁
    obtain ⟨w, hw, -, cast_lift_eq⟩ := h_loc_10773 s ok 𝒮 V' v₁ _ _ (fun p => b p ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (𝒮 p).W (valuation_of_directional_difference (x ∘ Z) V')) h_loc_21717 hv₁
      (by linarith) (by linarith [hL.pow_le_span_bounded_monomials (show 17 ≤ 138 by omega)])
    rw [show 30 * 3 + 47 = 137 from rfl] at hw
    have lift : w_arith.Pri_100.CompatibleReductionLift 𝒮 (ς + 2 * s.inu_100 1) (e + δ + 4) w (fun p => (Y p).up n) V' := by
      refine hol_101.mono ((hper.eve_100 residue_affine_eq).eve_100 cast_lift_eq) (by linarith) ?_
      rintro p ⟨⟨⟨hpe, hpd⟩, hp₁⟩, hp₂⟩ E hE
      obtain ⟨h_loc_22855, h_loc_16582⟩ := finite_residue_set_condition.residue_error_measure_bound hj hE
      have mab_100 := h_arg_7815 ((h_arg_5223 hs) p).1 hj (hsrc p) (hY p) hpd V' h_loc_1474
        (fun ω => by have := hV (g.1.symm ω); simp only [V', prime_power_lift_condition_reindex, Function.comp_apply]; linarith) _ h_loc_22855 h_loc_16582
      have h_loc_1503 : (𝒮 p).exi_102 (b p ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (𝒮 p).W (valuation_of_directional_difference (x ∘ Z) V')) =
          (𝒮 p).exi_102 (b p) ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) (valuation_of_directional_difference (x ∘ Z) V') := by
        rw [EquivariantResidueModel.map_pair_add, EquivariantResidueModel.map_nnreal_smul, EquivariantResidueModel.map_valuation_matrix_of_loc _ hW.1]
      rw [h_loc_1503] at hp₂
      have hb := dist_translate_scaled_sum (A.map_105 p.1 v) (s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) (valuation_of_directional_difference (x ∘ Z) V')) ((𝒮 p).exi_102 (b p))
        (s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) (valuation_of_directional_difference (x ∘ Z) V'))
      rw [dist_self] at hb
      rw [← (𝒮 p).dist_embedding_eq] at mab_100
      have := dist_triangle (A.map_105 p.1 w) ((𝒮 p).exi_102 (scaled_integer_observable Z x (b p) s.height_one_prime_weight V')) ((𝒮 p).exi_102 ((Y p).up n E))
      have := dist_triangle (A.map_105 p.1 v₁) (A.map_105 p.1 v ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) (valuation_of_directional_difference (x ∘ Z) V'))
        ((𝒮 p).exi_102 (b p) ⊞₂ s.height_one_prime_weight • witt_lift_matrix_condition (A.res p.1) (valuation_of_directional_difference (x ∘ Z) V'))
      change dist _ ((𝒮 p).exi_102 (scaled_integer_observable Z x (b p) s.height_one_prime_weight V')) ≤ _ at hp₂
      change dist _ ((𝒮 p).exi_102 ((Y p) (dist_le_of_rare_residue_error p.1 j ∘ E))) ≤ _ at mab_100
      change dist _ ((𝒮 p).exi_102 ((Y p) (dist_le_of_rare_residue_error p.1 j ∘ E))) ≤ _
      linarith
    refine ⟨g⁻¹ • w, (hw.g hA g⁻¹).mono (by linarith) ?_, ?_⟩
    · linarith [hL.abs_add_pow_le (show 17 < 138 by omega) (show 137 < 138 by omega)]
    · have back : prime_power_lift_condition_reindex g⁻¹ V' = V := funext fun ω => congrArg V (g.1.symm_apply_apply ω)
      simpa only [back] using lift.g h_loc_1912 h_loc_21717 g⁻¹
  refine ⟨?_, key⟩
  have : NeZero (s.hom_100 n 10 k) := ⟨by have := s.two_le_homogeneous_vanishing_bound n 10 k; omega⟩
  have h_loc_15316 := (w_arith.Pri_100.eventually_iff_affine_relations.1 (w_arith.Pri_100.geometric_bound_of_generators (C₀ := 10) n le_rfl)) s ok k 0 val_151
  obtain ⟨u, hu, lift⟩ := key _ h_loc_15316 fun ω => by
    have := ZMod.val_lt (exists_geometric_bound_of_generators (s.hom_100 n 10 k) 0 ω)
    rw [exists_uniform_adjoint_residual_bound, abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  choose E₀ h_loc_16118 using w_arith.Pri_100.eventually_iff_affine_relations.1 w_arith.Pri_100.exists_prime_power_residue_map s ok h_loc_15316
  have eventually_distance_bound_of_rationality := hcop 𝒮 u _ _ (fun p => (Y p).up n (E₀ p)) hu h3 (by linarith)
  refine (lift.eve_100 eventually_distance_bound_of_rationality).mono (by linarith) fun p hp E hE => ?_
  obtain ⟨h_loc_22855, -⟩ := finite_residue_set_condition.residue_error_measure_bound hj (h_loc_16118 p)
  obtain ⟨g, rfl⟩ := conj' h_loc_22855.1 hE.1 fun c => (h_loc_22855.2 c).trans (hE.2 c).symm
  rw [← (hY p).1 g _ h_loc_22855, (kernel_projector_smul g _).1]
  have := hp.1 _ (h_loc_16118 p)
  have := hp.2
  linarith

end w_arith.E.PrimePowerResidues
