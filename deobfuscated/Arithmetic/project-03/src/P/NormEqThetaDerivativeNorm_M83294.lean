import P.ExistsLipschitzRemainder_M70543
import P.GramFormEqDivergencePow_M30335
import P.Value_M46320
import P.PeriodQuadraticLatticeBound_M06344
import P.ExistsThetaNormGeHalf_M76659
import P.SymmetricMinorInl_M08303
import P.ValuationReductionInTower_M27034

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1 ArithmeticAnalysis

variable {g M : ℕ}

private theorem finite_characteristic_phase_action (hM : M ≠ 0) : Finite (TwoSidedPhaseData g M) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  refine Finite.of_injective (β := (FiniteRelationWitnesses (Fin g) M → FiniteRelationWitnesses (Fin g) M) × (FiniteRelationWitnesses (Fin g) M → FiniteRelationWitnesses (Fin g) M) ×
    (theta_coordinate_index g M → Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ))) (fun s => (s.left, s.right,
      fun b => ⟨s.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.phase_pow_eq_one b)⟩)) fun s t e => ?_
  exact TwoSidedPhaseData.ext (congrArg (·.1) e) (congrArg (·.2.1) e)
    (funext fun b => congrArg Subtype.val (congrFun (congrArg (·.2.2) e) b))

private theorem norm_eq_theta_derivative_norm (hM : M ≠ 0) (s : TwoSidedPhaseData g M) (P : genus_index_1 g) (r : theta_coordinate_index g M)
    (t : genus_indexed_polynomial_family g) : ‖s.exists_complementary_rank_minor P r t‖ = ‖theta_value_derivative_vector M P (r.map s.left s.right) t‖ := by
  rw [TwoSidedPhaseData.exists_complementary_rank_minor, Pi.smul_apply, norm_smul, norm_eq_one_of_pow_eq_one (s.phase_pow_eq_one r) (by positivity),
    one_mul]

private theorem norm_eq_automorphic_norm (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) (b : FiniteRelationWitnesses (Fin g) M) :
    ‖theta_value_at_level M Ω b‖ = ‖EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate b)‖ := by
  rw [theta_value_factorization h.1, norm_mul, norm_eq_one_of_pow_eq_one (relation_factor_pow_eq_one b) (by positivity),
    one_mul]

private theorem norm_left_coordinate (hM : M ≠ 0) (s : TwoSidedPhaseData g M) {P : genus_index_1 g} (h : Adj_101 P.1)
    (a : FiniteRelationWitnesses (Fin g) M) : ‖s.exists_complementary_rank_minor P (.inl a) (.inl (.inl false))‖ = ‖EvenAutomorphicFunctionConditions P.1 (field_range_le_of_ratios_generate (s.left a))‖ :=
  (norm_eq_theta_derivative_norm hM s P (.inl a) (.inl (.inl false))).trans (norm_eq_automorphic_norm hM h (s.left a))

private theorem has_deriv_at_of_product {F : ℂ → ℂ} {η c x : ℂ} {n : ℕ} (hn : n ≠ 0) (hη : η ^ n = 1)
    (h : HasDerivAt (fun t => η * F t) (c * (η * x)) 0) : HasDerivAt F (c * x) 0 := by
  have h0 : η ≠ 0 := fun e => by simp [e, hn] at hη
  simpa only [mul_left_comm c, inv_mul_cancel_left₀ h0] using h.const_mul η⁻¹

theorem mixed_index_estimate (hL : matrix_dimension_bound_1 g ≤ M) (h₄ : 4 ∣ M) {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → theta_coordinate_index g M) (u : ι → genus_indexed_polynomial_family g) {k m : ℕ} (hk : k ≠ 0) (hm : m ≠ 0)
    (hf : (Finset.univ.filter fun i => (f i).isRight).card = m)
    (law : ∀ (s : TwoSidedPhaseData g M) c d P Q, s.genus_pair_relation c d P Q →
      (of fun i j => theta_value_derivative_vector M P (f i) (u j)).det ^ 4 =
        c ^ (4 * k) * d ^ (4 * m) * (of fun i j => s.exists_complementary_rank_minor Q (f i) (u j)).det ^ 4) :
    genus_function_condition M k m fun P => (of fun i j => theta_value_derivative_vector M P (f i) (u j)).det := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄)
  have := finite_characteristic_phase_action (g := g) hM
  have := Fintype.ofFinite {s : TwoSidedPhaseData g M // s.torsion_phase_transformation}
  rcases Set.eq_empty_or_nonempty {P : genus_index_1 g | Siegel_1 P.1} with e | ⟨P₀, h₀⟩
  · exact ⟨1, Polynomial.monic_one, fun P hP => absurd hP (Set.eq_empty_iff_forall_notMem.1 e P.1)⟩
  obtain ⟨χ, hχ, ne⟩ := holomorphic_norm_ne_zero finite_matrix_principle_2 exists_congruent_automorphic_nonzero hM h₄ h₀
  obtain ⟨o, o₁, o₂⟩ := TwoSidedPhaseData.gram_form_eq_divergence_pow (g := g) (M := M)
  obtain ⟨R, local_pair_relation, hR⟩ := uniform_reduced_theta_quadratic_lower_bound g
  have hC := norm_theta_derivative_vector_le g hM (mul_ne_zero two_ne_zero local_pair_relation)
  generalize ((3 ^ ((g + 4) * (2 * R)) * 4 ^ g : ℕ) : ℝ) = C at hC
  obtain ⟨n, hn⟩ : ∃ n, n = M ^ (8 * Fintype.card ι) := ⟨_, rfl⟩
  have both : ∀ {s t : TwoSidedPhaseData g M} {P Q Z}, s.PrescribedLocalFactors P Q → t.PrescribedLocalFactors P Z → ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.exists_complementary_rank_minor Q (.inl a) (.inl (.inl false))) = c • (fun a => t.exists_complementary_rank_minor Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.exists_complementary_rank_minor Q (.inr b) (.inl (.inl true))) = d • (fun b => t.exists_complementary_rank_minor Z (.inr b) (.inl (.inl true))) ∧
      n * (of fun i j => s.exists_complementary_rank_minor Q (f i) (u j)).det ^ 4 =
        c ^ (4 * k) * d ^ (4 * m) * (n * (of fun i j => t.exists_complementary_rank_minor Z (f i) (u j)).det ^ 4) := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_, funext fun b => ?_, ?_⟩
    · have e : c * _ = c' * _ := (h₁.value_1 (.inl a) false).symm.trans (h₃.value_1 (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.value_1 (.inr b) true).symm.trans (h₃.value_1 (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [mul_left_comm, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div, ← law _ _ _ _ _ h₃, law _ _ _ _ _ h₁,
        mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : ComplexBaseFiberFamily (Sym2 (Fin g) ⊕ Fin g) (FiniteRelationWitnesses (Fin g) M) (FiniteRelationWitnesses (Fin g) M) (FiniteRelationWitnesses (Fin g) 2)
      {s : TwoSidedPhaseData g M // s.torsion_phase_transformation} (4 * k) (4 * m) :=
    { domain := {ξ | Adj_101 (symmetric_coordinate_matrix M ξ).1}
      reduced := {ξ | ReducedThetaPoint M (symmetric_coordinate_matrix M ξ)}
      base := fun s ξ a => s.1.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ => n * (of fun i j => s.1.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) (f i) (u j)).det ^ 4
      denominator := symmetric_exponent_vector g M
      filtered_independent_frame := χ
      isOpen := is_open_symmetric_matrix_domain
      isPreconnected := is_preconnected_symmetric_matrix_domain
      differential_identity := fun ξ hξ => (ReducedThetaPoint.reduced hξ).exi_130
      sub_add_mem_lattice_of_weierstrass_eq := fun ξ hξ t ht => symmetric_matrix_domain_add hξ ht
      left_witness := fun s a => ⟨_, by simpa using s.1.symmetric_minor_inl hM (.inl a) false⟩
      right_witness := fun s b => ⟨_, by simpa using s.1.symmetric_minor_inl hM (.inr b) true⟩
      exists_bound_scaled_gram_form := fun s => ⟨_, hf ▸ hn ▸ s.1.symmetric_coordinate_card_bound hM f u⟩
      conjugate := fun s s' ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨Q, k₁, k₃⟩ := s'.2.1 P h₁
        obtain ⟨coordinate_values, rfl⟩ := exists_symmetric_coordinates hM k₁.1
        exact ⟨coordinate_values, k₁, both h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨t, Q, k₁, k₂, k₃⟩ := exists_curve_with_same_invariant hM h₂ h₁
        obtain ⟨coordinate_values, rfl⟩ := exists_symmetric_coordinates hM k₂.reduced.symm
        exact ⟨⟨t, k₁⟩, coordinate_values, k₂, both h₃ k₃⟩
      upper := by
        refine ⟨M ^ 2 * (4 * g + 8) * R, max C (n * ((Fintype.card ι).factorial • C ^ Fintype.card ι) ^ 4),
          {ξ | ThetaQuadraticLowerBound M (2 * R) (symmetric_coordinate_matrix M ξ)}, fun ξ hξ => (hR M hM _ hξ).exists_auxiliary_constant local_pair_relation,
          fun ξ hξ => ThetaQuadraticLowerBound.exists_combined_theta_data (mul_ne_zero two_ne_zero local_pair_relation) hξ,
          fun ξ hξ B hB t ht => (hR M hM _ hξ).shift local_pair_relation hB ht, fun s ξ hξ => ?_⟩
        have k : ∀ r t, ‖s.1.exists_complementary_rank_minor (symmetric_coordinate_matrix M ξ) r t‖ ≤ C := fun r t =>
          (norm_eq_theta_derivative_norm hM _ _ r t).trans_le (hC _ (ThetaQuadraticLowerBound.exists_combined_theta_data (mul_ne_zero two_ne_zero local_pair_relation) hξ) hξ _ _)
        refine ⟨fun a => le_max_of_le_left (k _ _), fun b => le_max_of_le_left (k _ _), le_max_of_le_right ?_⟩
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        gcongr
        exact det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _
      lower := fun s ξ hξ => by
        obtain ⟨a, ha⟩ := (ReducedThetaPoint.reduced hξ).exists_theta_norm_ge_half_1 hL
        obtain ⟨b, hb⟩ := ReducedThetaPoint.exists_theta_norm_ge_half_1 hξ hL
        obtain ⟨a, rfl⟩ := s.1.left_surjective a
        obtain ⟨b, rfl⟩ := s.1.right_surjective b
        exact ⟨⟨a, ha.trans_eq (norm_left_coordinate hM _ (ReducedThetaPoint.reduced hξ).exi_130 a).symm⟩, b,
          hb.trans_eq (norm_eq_theta_derivative_norm hM s.1 (symmetric_coordinate_matrix M ξ) (.inr b) (.inl (.inl true))).symm⟩
      compact := fun δ hδ => by
        obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
        have t0 : 0 < t := by rw [ht]; positivity
        obtain ⟨K, k₁, k₂, k₃⟩ := exists_compact_reduced_theta_cover (g := g) hM
          (12 ^ (2 * (g + 1).factorial * g) / δ / t)
        refine ⟨_, is_compact_preimage_symmetric_matrix hM k₁, fun ξ hξ => k₂ _ hξ, fun s ξ hξ h => k₃ _ hξ ?_⟩
        obtain ⟨c, hc⟩ := s.1.perturbed_intersection_bound χ hχ (torsion_card_le_degree_pow 4 (1, 0)) ⟨_, sub_zero _⟩
        have e := (h c).trans ((norm_left_coordinate hM _ (ReducedThetaPoint.reduced hξ).exi_130 _).trans_le
          ((ReducedThetaPoint.reduced hξ).period_exponential_decay hc))
        rw [← ht, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ hδ] at e
        rw [le_div_iff₀' t0]
        linarith [Real.add_one_le_exp (t * period_matrix_bound (symmetric_coordinate_matrix M ξ).1)]
      coordinate_pair_ne_zero := by
        obtain ⟨ξ, rfl⟩ := exists_symmetric_coordinates hM h₀.1
        refine ⟨⟨o, o₁⟩, ξ, h₀, fun c => ?_⟩
        rw [o₂, ← norm_ne_zero_iff]
        exact (norm_eq_automorphic_norm hM h₀ _).trans_ne (norm_ne_zero_iff.2 (ne c))
      abs_diff_bound := fun s ξ hξ c d v hc hd => by
        have h4 : 4 * M ^ 2 ≠ 0 := by positivity
        simp only [symmetric_coordinates_add_smul] at hc hd
        refine eq_zero_of_symmetric_matrix_eq_zero hM ((ReducedThetaPoint.reduced hξ).matrix_polynomial_directional_deriv hL
          (symmetric_coordinate_matrix_is_symmetric v) (c := c) (d := d) (fun b => ?_) fun b => ?_)
        · obtain ⟨a, rfl⟩ := s.1.left_surjective b
          exact has_deriv_at_of_product h4 (s.1.phase_pow_eq_one (.inl a)) (hc a)
        · obtain ⟨a, rfl⟩ := s.1.right_surjective b
          exact has_deriv_at_of_product h4 (s.1.phase_pow_eq_one (.inr a)) (hd a) }
  refine polynomial_dependence_on.approximation_of_scaled_pow (n := n) (hn ▸ pow_ne_zero _ hM) four_ne_zero
    ((X.exists_nonvanishing_cone_polynomial (by omega) (by omega) ⟨o, o₁⟩).transfer MvPolynomial.X fun ⟨P, c, d⟩ hP => ?_)
  obtain ⟨ξ, rfl⟩ := exists_symmetric_coordinates (P := P) hM hP.1
  refine ⟨(ξ, c, d), hP, ?_, fun r => ?_⟩
  · simp only [X, o₂]
    ring
  · rw [MvPolynomial.aeval_X]
    cases r <;> simp only [X, o₂] <;> rfl

end NumberFieldEmbeddings_1
