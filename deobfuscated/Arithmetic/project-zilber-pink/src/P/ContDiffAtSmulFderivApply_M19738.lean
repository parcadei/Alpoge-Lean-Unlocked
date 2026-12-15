import P.FilteredRationalSection_M42829
import P.ExistsColumnChoiceForDetProduct_M60624
import P.ExistsComputableThetaLevel_M80572
import P.AlgebraicIndependentOfAdjoinEqTop_M98444
import P.FieldRangeLeOfRatiosGenerate_M57869
import P.FgAdjoinAndIsTranscendenceBasis_M97268

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.DirectSumDecomposition
open Matrix Complex MvPolynomial finite_scale_index ArithmeticMatrix ArithmeticMatrix.exponential_coordinate_list ArithmeticMatrix.S PeriodDomainRepresentation
open is_admissible_matrix (co is_semisimple_ad_of_commuting exists_nonzero_twisted_power_sum)
open finite_scale_index.analytic_on_complex_ball (sum_100)
variable {n g r : ℕ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} {e : TaggedMatrixPreservation D μ₀ r B 𝔲} {W : Set (B.P r)}

theorem analytic_at_matrix_transform (a : EmbeddingWeightHypotheses) (w : W ⊆ B.X r) (M : ℕ) (k) : analytic_on_complex_ball W fun z => co M z.1 k := fun _ _ Φ v h m =>
  (((a.b.hB1 g r).1 _ (w m.self_of_nhds).1).2.2.1 _).comp (f := fun v i j => (Φ v).1 i j)
    (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.1 h (.inl (i, j)))
theorem analytic_comp_snd (y : LieHeightHypotheses) (w : W ⊆ B.X r) {f} (hf : B.D.DifferentiablePointGerm f) : analytic_on_complex_ball W fun z => f z.2 := fun _ _ Φ v h m =>
  let ⟨_, p, q⟩ := ((y.analytic_derivative_condition_holds_2 B.D).2.1 f hf).2.1
  ((p _ ⟨_, (w m.self_of_nhds).2, rfl⟩).comp (f := fun v => B.D.co B.D.y₀ (Φ v).2)
    (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 h (.inr i))).congr (m.mono fun _ m => (q _ (w m).2).symm)
def cont_diff_at_smul_fderiv_apply (T : SiegelGeometry.WittCoordinateLift (g + r)) : ℝ := ∑ p : Fin r × Fin r, |(is_semisimple_ad_of_commuting T p.1 p.2).im|
theorem equivariant_function_estimate (a : EmbeddingWeightHypotheses) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (fx : intermediate_field_valuation_condition_20) (im : polynomial_relation_condition_15) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) {q σ} (N : DeterminantSemiInvariant e q σ) {b δ k : ℕ} (sr : BasePointFreeForms e b) {Γ}
    {s : Finset (complex_coordinate_condition n ℚ)} {f : complex_coordinate_condition n ℚ → DifferentialGeneratingSystem D μ₀ → ℂ} (hf : ∀ χ ∈ s, HeightAxioms δ χ ∧ IsForm_1 D μ₀ Γ k χ (f χ)) : ∃ C c : ℝ, ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∃ F,
      IntegralDifferentialBasis D μ₀ μ F ∧ ‖∑ χ ∈ s, f χ F‖ ≤ C * Real.exp (cont_diff_at_smul_fderiv_apply (e.σ μ).1) ^ (8 * b * δ * b) ∧
        ‖sum_mul_map_sub_sum σ (of F)‖ ^ 2 * (lift_radius (e.σ μ).1 * sum_100 B.D (e.σ μ).2 ^ q) = c := by
  have m₀ : μ₀ ∈ prime_quotient_substitution_relations D μ₀ := mem_connectedComponentIn h₀
  obtain ⟨_, _, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨F, f1⟩ : ∃ F, IntegralDifferentialBasis D μ₀ μ₀ F := let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ m₀).2; ⟨_, l⟩
  choose! C hC using fun χ m => (hf χ m).2.bdd _ _ f1
  refine ⟨(∑ χ ∈ s, C χ) * Real.exp (cont_diff_at_smul_fderiv_apply (e.σ μ₀).1) ^ (8 * b * δ * b), ‖sum_mul_map_sub_sum σ (of F)‖ ^ 2 * (lift_radius (e.σ μ₀).1 * sum_100 B.D (e.σ μ₀).2 ^ q),
    fun μ m => ?_⟩
  obtain ⟨A, t, a1, a2, a3, -, iterate_two_pow_le_ack⟩ := (hi μ m).2
  obtain ⟨le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := iterate_two_pow_le_ack F f1
  have c := (G D ℂ 2).smul_mem I (phase_coefficient_condition a2)
  have sh := matrix_index_condition.shift e a.G.f.coefficient_norm_1 a.l.scalar_field_condition a.l.analytic_matrix_condition_20 weighted_projectors_mul_inverse h₀ le_one_sub_inv_mul.1 c
  rw [add_mulVec, one_mulVec, finite_scale_index.L.ad_mul_vec_eq_neg_swap, PolynomialSubstitution_15.valuation_le_of_power_ratio_mem e a.l.analytic_matrix_condition_20 le_one_sub_inv_mul.1 a.l.scalar_field_condition a.G.f.coefficient_norm_1 c, neg_neg, ← a3] at sh
  obtain ⟨s1, s2, -, mul_vec_eq_zero_of_det_ne_zero⟩ := sh
  refine ⟨_, iterate_two_pow_le_ack, ?_, ?_⟩
  swap
  · erw [N.idx _ _ le_one_sub_inv_mul _ (neg_mem c), lift_radius, s1, s2]
    exact N.nm _ _ f1 _ (product_automorphism_inv a1) _ le_one_sub_inv_mul.1 (by erw [mulVec_mulVec, mul_eq_one_comm.1 (matrix_index_condition.parabolic_automorphism_and_mul_inv a1).2, one_mulVec])
  have p : ∀ T : SiegelGeometry.WittCoordinateLift (g + r), 0 ≤ cont_diff_at_smul_fderiv_apply T := fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have p' : ∀ (T : SiegelGeometry.WittCoordinateLift (g + r)) i j, |(is_semisimple_ad_of_commuting T i j).im| ≤ cont_diff_at_smul_fderiv_apply T := fun T i j =>
    Finset.single_le_sum (f := fun p : Fin r × Fin r => |(is_semisimple_ad_of_commuting T p.1 p.2).im|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j))
  have tb := sr.2.2.2 t a2 _ (add_nonneg (p (e.σ μ₀).1) (p (e.σ μ).1)) fun i j => by
    have k : ∀ i j, |matrix_index_condition.exists_subst_hom_preserving_constant (matrix_index_condition.transformed_chart_value e ℝ t) i j| ≤ cont_diff_at_smul_fderiv_apply (e.σ μ₀).1 + cont_diff_at_smul_fderiv_apply (e.σ μ).1 := fun i j => by
      have u := congrArg Complex.im (congrFun₂ mul_vec_eq_zero_of_det_ne_zero i j)
      have v := congrFun₂ (matrix_index_condition.imaginary_coordinates_transform e a.G.f.coefficient_norm_1 a.l.scalar_field_condition a.l.analytic_matrix_condition_20 a1 m₀) i j
      rw [map_smul, show matrix_index_condition.transformed_chart_value e ℂ (block_mem_lie_algebra_iff t) = _ from (matrix_index_condition.map_transformed_chart_value e ofRealHom.toAddMonoidHom t).symm] at u
      rw [show matrix_index_condition.exists_subst_hom_preserving_constant (matrix_index_condition.transformed_chart_value e ℝ t) i j = (is_semisimple_ad_of_commuting (e.σ μ).1 i j).im - (is_semisimple_ad_of_commuting (e.σ μ₀).1 i j).im by
        rw [u, ← show _ = (is_semisimple_ad_of_commuting (e.σ μ₀).1 i j).im from v]; simp [matrix_index_condition.exists_subst_hom_preserving_constant, exists_nonzero_twisted_power_sum]]
      exact (abs_sub _ _).trans ((add_le_add (p' _ i j) (p' _ i j)).trans_eq (add_comm _ _))
    rw [show ∑ l, _ = matrix_index_condition.transformed_chart_value e ℝ t i j by simp [matrix_index_condition.transformed_chart_value, Fintype.linearCombination_apply, Matrix.sum_apply, minpoly_eq_of_monic_irreducible],
      matrix_index_condition.coefficient_bound_of_algebraic_independence.1 ((matrix_index_condition.transformed_chart_commutator e t).symm.trans ((congrArg _ a2).trans (map_smul _ _ _)))]
    have := add_nonneg (p (e.σ μ₀).1) (p (e.σ μ).1)
    obtain ⟨i | i | i, rfl⟩ := (is_admissible_matrix.spe_100 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (is_admissible_matrix.spe_100 g r).surjective j <;>
      simp [is_admissible_matrix.bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul, k, this]
  rw [mul_assoc, ← mul_pow, ← Real.exp_add, ← Real.exp_nat_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ u => ?_)
  erw [(hf χ u).2.index _ (neg_mem c) _ _ le_one_sub_inv_mul, norm_mul, mul_comm]
  refine mul_le_mul (hC χ u _ (product_automorphism_inv a1)) ((norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)) (norm_nonneg _)
    ((norm_nonneg _).trans (hC χ u _ a1))
  have S0 := add_nonneg (p (e.σ μ₀).1) (p (e.σ μ).1)
  generalize cont_diff_at_smul_fderiv_apply (e.σ μ₀).1 + cont_diff_at_smul_fderiv_apply (e.σ μ).1 = S at tb S0
  rw [norm_mul, show ((8 * b * δ * b : ℕ) : ℝ) * S = 8 * (b * (δ * (b * S))) by push_cast; ring]
  have z : ∀ i, ‖ArithmeticMatrix.derivation_valuation_bound_mono ℂ χ i * (-(I • block_mem_lie_algebra_iff t)) i‖ ≤ δ * (b * S) := fun i => by
    rw [norm_mul]
    refine mul_le_mul ?_ (by simpa [block_mem_lie_algebra_iff] using tb i) (norm_nonneg _) δ.cast_nonneg
    rw [ArithmeticMatrix.derivation_valuation_bound_mono, norm_ratCast]
    exact_mod_cast PolynomialMethods.B.height_discrepancy_bounded ((hf χ u).1 i)
  refine mul_le_mul (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_le_four]) ((norm_sum_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => z i).trans ?_)) (norm_nonneg _) (by norm_num)
  rw [nsmul_eq_mul, Finset.card_fin]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 sr.1) (by positivity)

theorem dynamical_setting_of_local_bounds (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (fx : intermediate_field_valuation_condition_20) (im : polynomial_relation_condition_15) (galois_valuation_estimate : matrix_descent_1) : DynamicalSetting_1 := by
  intro n D μ₀ h₀ g r B 𝔲 e M κ _ t Λ Γ a₁ a₂ j b 𝒥 definable_vector_combination l1 exists_square_decomposition_of_quartic exi_119 sr fs sc lw sp δ F ⟨k, kl, s, f, pair_eq_code_of_equality, f2⟩ μ₁ m₁ fixed_subfield
  obtain ⟨q, σ, N⟩ := galois_valuation_estimate n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨f, hf, f2⟩ : ∃ f : complex_coordinate_condition n ℚ → DifferentialGeneratingSystem D μ₀ → ℂ, (∀ χ ∈ s, HeightAxioms δ χ ∧ IsForm_1 D μ₀ Γ k χ (f χ)) ∧
      ∀ μ F', IntegralDifferentialBasis D μ₀ μ F' → (F μ = 0 ↔ ∑ χ ∈ s, f χ F' = 0) :=
    ⟨f, fun χ m => let ⟨u, v, _⟩ := pair_eq_code_of_equality χ m; ⟨u, v.1, v.2, v.3, v.4, v.5⟩, f2⟩
  obtain ⟨l, _, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨C₀, c₀, fb⟩ := equivariant_function_estimate a weighted_projectors_mul_inverse fx im h₀ N sr hf
  choose! F₁ f1 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine using fb
  have X : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, e.σ μ ∈ B.X r := fun μ m => ((e.pt μ _).1 ⟨m, rfl⟩).1
  obtain ⟨ψ, p⟩ : ∃ ψ : B.P r → ℂ, ∀ μ F, IntegralDifferentialBasis D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * sum_mul_map_sub_sum σ (of F) ^ k := by
    refine ⟨fun z => (∑ χ ∈ s, f χ (F₁ (l (is_admissible_matrix.transfer_invariant_valuation_predicate z.1, block_mem_lie_algebra_iff z.2)))) ^ q * sum_mul_map_sub_sum σ (of (F₁ (l (is_admissible_matrix.transfer_invariant_valuation_predicate z.1, block_mem_lie_algebra_iff z.2)))) ^ k, fun μ F h => ?_⟩
    obtain ⟨u, u0, u1⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ h.1).1 _ _ h (f1 μ h.1)
    simp only [← (hi μ h.1).1]
    rw [← Finset.sum_congr rfl fun χ m => (hf χ m).2.wt μ F h u u0, ← Finset.sum_mul, u1, N.wt, show F₁ μ = (of F * u :) from u1]
    ring
  obtain ⟨k₁, shifted_commutator_sandwich_eq_zero, h, h1, h2, C₁, h3⟩ := fs.scaled_span_pow_mul_mem _ (X _ m₁).1
  obtain ⟨⟨C₂, tez_100⟩, C₃, twm_100⟩ := And.intro fs.low sc.low
  obtain ⟨a2, eventually_eq_of_equal_invariants, blo_104, ht⟩ := sc.integral_of_derivation_valuation_bounds
  have a1 := fs.law.1
  have n0 : ∀ z ∈ B.X r, co M z.1 ≠ 0 ∧ t z.2 ≠ 0 ∧ 𝒥 z.2 ≠ 0 := fun z m => ⟨fun o => (tez_100 _ m.1).not_gt (by simp [o]),
    fun o => (twm_100 _ m.2).not_gt (by simp [o, a2.ne']), fun o => (twm_100 _ m.2).not_gt (by simp [o])⟩
  have n1 : ∀ z ∈ B.X r, exists_generators_with_coordinate_ratios (co M) t z ≠ 0 := fun z m => norm_pos_iff.1
    ((mul_pos (norm_pos_iff.2 (n0 z m).1) (norm_pos_iff.2 (n0 z m).2.1)).trans_le (norm_mul_le_norm_tensor _ _))
  obtain ⟨c, c0⟩ := Function.ne_iff.1 (n1 _ (X _ m₁))
  replace c0 := mul_ne_zero_iff.1 c0
  have w : e.σ '' prime_quotient_substitution_relations D μ₀ ⊆ B.X r := Set.image_subset_iff.2 X
  obtain ⟨N₀, is_compatible_lie_extension⟩ : ∃ N, N = 8 * b * δ * b * (q * (a₁ * j)) := ⟨_, rfl⟩
  obtain ⟨d₁, d1⟩ : ∃ N, N = 2 * (k * a₁ * j) + k₁ * (r * r * N₀) := ⟨_, rfl⟩
  obtain ⟨d₂, d2⟩ : ∃ N, N = a₂ * (q * (k * a₁)) := ⟨_, rfl⟩
  refine ⟨d₁ + d₂ + 1, fun z => ψ z ^ (a₁ * j) / 𝒥 z.2 ^ (q * (k * a₁)) *
    (eval (co M z.1) h ^ (r * r * N₀) * (co M z.1 c.1 ^ (d₂ + 1) * t z.2 c.2 ^ (d₁ + 1))), Nat.succ_pos _, ?_, fun ι _ Φ v u m => ?_,
    ⟨?_, C₀ ^ (q * (a₁ * j)) * C₁ ^ (r * r * N₀) * √((c₀ * C₂) ^ (k * a₁ * j) * C₃ ^ (q * (k * a₁))), ?_⟩, ?_, fun μ m o => ?_⟩
  · have evr_100 : ∀ {x i}, x ≤ b → PolynomialMatrix_4.Le i (δ + b) x := fun h => .measure_singleton_eq_zero (h.trans le_add_self)
    have blm_100 : ∀ {x i}, x ≤ δ → PolynomialMatrix_4.Le i (δ + b) x := fun h => .measure_singleton_eq_zero (h.trans le_self_add)
    have def_100 : ∀ {i}, PolynomialMatrix_4.Le (i + 1) (δ + b) q := ((evr_100 sr.2.1).add .exists_exponential_counting_parameters).hei_100 N.le.2
    rw [d1, d2, is_compatible_lie_extension]
    exact PolynomialMatrix_4.valuation_comparison_of_relations (definable_vector_combination.mono le_add_self) (.add (.add (.add (.mul .exists_exponential_counting_parameters (.mul (.mul (blm_100 kl) (evr_100 l1)) (evr_100 exi_119))) (.mul (evr_100 shifted_commutator_sandwich_eq_zero) (.mul
      (.mul (evr_100 sr.2.1) (evr_100 sr.2.1)) (.mul (.mul (.mul (.mul .exists_exponential_counting_parameters (evr_100 le_rfl)) (blm_100 le_rfl)) (evr_100 le_rfl)) (.mul def_100 (.mul (evr_100 l1) (evr_100 exi_119)))))))
        (.mul (evr_100 exists_square_decomposition_of_quartic) (.mul def_100 (.mul (blm_100 kl) (evr_100 l1))))) .exists_exponential_counting_parameters)
  · exact (((analytic_at_comp_of_eventually_mem fx h₀ (fun χ m => (hf χ m).2) p u m).pow _).div ((analytic_comp_snd y w blo_104 ι Φ v u m).pow _)
      (pow_ne_zero _ (n0 _ (w m.self_of_nhds)).2.2)).mul (((is_admissible_matrix.holds_for_admissible_forms.P.analytic_at_mv_polynomial_eval_of_coords (analyticAt_pi_iff.2 fun k => analytic_at_matrix_transform a w M k ι Φ v u m) h).pow _).mul
        (((analytic_at_matrix_transform a w M _ ι Φ v u m).pow _).mul ((analytic_comp_snd y w (ht _) ι Φ v u m).pow _)))
  · rintro _ ⟨μ, m, rfl⟩ _ ⟨μ', m', rfl⟩ s₀ o
    obtain ⟨γ, u, rfl⟩ := sp μ m μ' m' ⟨s₀, fun z => n1 _ (X _ m') (by rw [o, z, zero_smul]), o⟩
    obtain ⟨u0, β, u1, δ, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := lw γ u
    obtain ⟨v1, v2⟩ := N.law _ _ (f1 _ m') γ β δ (fs.law.2 β u1).1 (sc.law δ mem_subfield_of_algebraic_sequence).1 triple_sub_one_mul_eq_zero u4 μ m rfl
    obtain ⟨s₁, e1, e2⟩ := (fs.law.2 β u1).2 _ (X μ m).1
    obtain ⟨s₂, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := (sc.law δ mem_subfield_of_algebraic_sequence).2 _ (X μ m).2
    have complex_block_matrix := (n0 _ (X _ m')).2.2
    simp only [p _ _ (f1 _ m'), p _ _ ((lifted_field_basis_transform u0 m).2 (f1 _ m'))]
    rw [Finset.sum_congr rfl fun χ m => (hf χ m).2.inv γ u _ _ (f1 _ m'), ← v2]
    rw [v1] at o complex_block_matrix ⊢
    obtain rfl : s₀ = s₁ * s₂ := smul_left_injective ℂ (n1 _ (X μ m)) (o.symm.trans (funext fun i => by
      simp only [exists_generators_with_coordinate_ratios, aeval_preserves_congruence, e1, spe_100, Pi.smul_apply, smul_eq_mul]; ring))
    simp only [aeval_preserves_congruence, e1, spe_100, exists_polynomial_of_unit_derivative h1, Pi.smul_apply, smul_eq_mul] at complex_block_matrix ⊢
    rw [← mul_assoc (_ ^ (d₁ + d₂ + 1)), ← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ complex_block_matrix) (pow_ne_zero _ (n0 _ (X μ m)).2.2)]
    have : ∀ A S d J x x' H U V : ℂ, s₁ ^ (2 * a₁) = d ^ a₁ → s₂ ^ a₂ * x' = J ^ j * x →
        (A ^ q * (S * d * J ^ q) ^ k) ^ (a₁ * j) * ((s₁ ^ k₁ * H) ^ (r * r * N₀) * ((s₁ * U) ^ (d₂ + 1) * (s₂ * V) ^ (d₁ + 1))) * x ^ (q * (k * a₁)) =
        (s₁ * s₂) ^ (d₁ + d₂ + 1) * (A ^ q * S ^ k) ^ (a₁ * j) * (H ^ (r * r * N₀) * (U ^ (d₂ + 1) * V ^ (d₁ + 1))) * x' ^ (q * (k * a₁)) :=
      fun A S d J x x' H U V e2 finite_prime_condition_of_max_valuation_diff => calc
        _ = (A ^ q * S ^ k) ^ (a₁ * j) * ((s₁ ^ k₁ * H) ^ (r * r * N₀) * ((s₁ * U) ^ (d₂ + 1) * (s₂ * V) ^ (d₁ + 1))) *
          ((d ^ a₁) ^ (k * j) * (J ^ j * x) ^ (q * (k * a₁))) := by ring
        _ = _ := by rw [← e2, ← finite_prime_condition_of_max_valuation_diff, d1, d2]; ring
    exact this _ _ _ _ _ _ _ _ _ e2 finite_prime_condition_of_max_valuation_diff
  · rintro _ ⟨μ, m, rfl⟩
    have x := X μ m
    have evr_100 := exists_exponential_counting_parameters (x := k * a₁) (norm_nonneg _) (norm_nonneg _) (norm_ne_zero_iff.2 (n0 _ x).2.2) (lie_bracket_matrix_intertwine μ m) (tez_100 _ x.1) (twm_100 _ x.2)
    have blm_100 := pow_le_pow_left₀ (norm_nonneg _) (map_ring_bifiltration_exp_mul_exp μ m) (q * (a₁ * j))
    have def_100 := Finset.prod_le_prod₀ (s := .univ) (fun (p : Fin r × Fin r) _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) fun p _ => h3 _ x.1 p.1 p.2
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← cont_diff_at_smul_fderiv_apply, Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at def_100
    have par_102 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (co M (e.σ μ).1) c.1) (d₂ + 1))
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (t (e.σ μ).2) c.2) (d₁ + 1)) (by positivity) (by positivity)
    have auxiliary_height_bound := pow_le_pow_left₀ (by positivity) (norm_mul_le_norm_tensor (co M (e.σ μ).1) (t (e.σ μ).2)) (d₁ + d₂ + 1)
    have p0 : 0 ≤ C₀ := le_of_mul_le_mul_right ((zero_mul _).trans_le ((norm_nonneg _).trans (map_ring_bifiltration_exp_mul_exp μ m))) (pow_pos (Real.exp_pos _) _)
    have exists_preimage_of_mem_degree_zero := norm_pos_iff.2 (n0 _ x).1
    rw [mul_pow, ← pow_mul (Real.exp _), ← is_compatible_lie_extension] at blm_100
    simp only [p _ _ (f1 μ m), norm_mul, norm_div, norm_pow]
    generalize cont_diff_at_smul_fderiv_apply (e.σ μ).1 = S, eval (co M (e.σ μ).1) h = H, sum_mul_map_sub_sum σ (of (F₁ μ)) = V, ∑ χ ∈ s, f χ (F₁ μ) = φ at evr_100 blm_100 def_100 ⊢
    replace def_100 := pow_le_pow_left₀ (by positivity) def_100 N₀
    have p1 : 0 ≤ C₁ ^ (r * r * N₀) := le_of_mul_le_mul_right ((zero_mul _).trans_le (le_of_le_of_eq (le_trans (by positivity) def_100)
      (by rw [← pow_mul, mul_pow]))) (pow_pos (pow_pos exists_preimage_of_mem_degree_zero k₁) (r * r * N₀))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left auxiliary_height_bound (by positivity))
    refine le_of_eq_of_le ?_ ((mul_le_mul (mul_le_mul ((mul_le_mul_of_nonneg_right blm_100 (pow_nonneg (norm_nonneg H) (r * r * N₀))).trans
      (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left def_100 (pow_nonneg p0 (q * (a₁ * j)))))) evr_100 (by positivity) ?_) par_102 (by positivity) ?_).trans_eq ?_)
    · ring
    · ring
    · rw [← pow_mul, mul_pow]; positivity
    · rw [← pow_mul, mul_pow C₁]; positivity
    · rw [d1, d2]; ring
  · simp [p _ _ (f1 _ m₁), ← f2 _ _ (f1 _ m₁), fixed_subfield, N.ne _ _ (f1 _ m₁), (n0 _ (X _ m₁)).2.2, h2, c0.1, c0.2]
  · simp [p _ _ (f1 _ m), (f2 _ _ (f1 _ m)).1 o, N.le.1.ne', a1.ne', eventually_eq_of_equal_invariants.ne']
end ArithmeticAlgebra.DirectSumDecomposition
