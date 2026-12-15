import P.CountingScaleBounds_M41203
import P.GramFormEqDivergencePow_M65050
import P.IndexEqOfSingleSumNeZero_M77359
import P.ExistsBoundScaledGramForm_M68223
import P.ExistsCombinedThetaData_M84038
import P.ValuationReductionInTower_M27034

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1 ArithmeticAnalysis

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem finite_characteristic_phase_action (hM : M ≠ 0) : Finite (CharacteristicPhaseAction g M) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  refine Finite.of_injective (β := (FiniteRelationWitnesses (Fin g) M → FiniteRelationWitnesses (Fin g) M) ×
    (FiniteRelationWitnesses (Fin g) M → Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)))
    (fun s => (s.map, fun b => ⟨s.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.phase_pow_eq_one b)⟩)) fun s t e => ?_
  exact CharacteristicPhaseAction.ext (congrArg Prod.fst e) (funext fun b => congrArg Subtype.val (congrFun (congrArg Prod.snd e) b))

private theorem norm_phase_mul_coeff (hM : M ≠ 0) (s : CharacteristicPhaseAction g M) (b c : FiniteRelationWitnesses (Fin g) M) :
    ‖s.phase b‖ = 1 ∧ ‖complex_relation_coefficient c‖ = 1 :=
  ⟨norm_eq_one_of_pow_eq_one (s.phase_pow_eq_one b) (by positivity), norm_eq_one_of_pow_eq_one (relation_factor_pow_eq_one c) (by positivity)⟩

private theorem automorphic_norm_eq (hM : M ≠ 0) (s : CharacteristicPhaseAction g M) (h : Adj_101 Ω) (b : FiniteRelationWitnesses (Fin g) M) :
    ‖s.null Ω b‖ = ‖EvenAutomorphicFunctionConditions Ω (field_range_le_of_ratios_generate (s.map b))‖ := by
  rw [CharacteristicPhaseAction.null, theta_value_factorization h.1, norm_mul, norm_mul, (norm_phase_mul_coeff hM s b b).1,
    (norm_phase_mul_coeff hM s b _).2, one_mul, one_mul]

private theorem exists_finite_etale_lifts (hM : M ≠ 0) (s : CharacteristicPhaseAction g M) (h : Adj_101 Ω) (f : Frame g M) :
    ‖s.gram_form_eq_quadratic_of_sum Ω f‖ = ‖period_coordinate_expression Ω fun i => field_range_le_of_ratios_generate (s.map (f i))‖ ^ 4 := by
  rw [CharacteristicPhaseAction.gram_form_eq_quadratic_of_sum, siegel_divergence_bound h, norm_pow, norm_mul, norm_mul, norm_prod, norm_prod,
    Finset.prod_eq_one fun i _ => (norm_phase_mul_coeff hM s (f i) (f i)).1,
    Finset.prod_eq_one fun i _ => (norm_phase_mul_coeff hM s (f i) _).2, one_mul, one_mul]
  rfl

private theorem torsion_phase_scale_comparison {s t : CharacteristicPhaseAction g M} {W Z : Matrix (Fin g) (Fin g) ℂ} (hs : s.PrescribedLocalFactors Ω W)
    (ht : t.PrescribedLocalFactors Ω Z) (n : ℂ) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z ∧
      n • s.gram_form_eq_quadratic_of_sum W = c ^ (4 * matrix_size_bound_3 g) • n • t.gram_form_eq_quadratic_of_sum Z := by
  obtain ⟨c, hc, h₁, h₂⟩ := hs
  obtain ⟨d, hd, k₁, k₂⟩ := ht
  refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, ?_, ?_⟩
  · rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]
  · rw [smul_comm, mul_pow, mul_smul, ← k₂, h₂, inv_pow, inv_smul_smul₀ (pow_ne_zero _ hc)]

theorem character_scale_of_relation (g : ℕ) {r : ℝ} (hr : 0 < r) : ∃ N : ℕ, ∀ M, N ≤ M → Even M →
    ∃ (S : Type) (_ : Fintype S) (X : ReducedFormFamily (Sym2 (Fin g)) (FiniteRelationWitnesses (Fin g) M) (Frame g M) S (4 * matrix_size_bound_3 g)),
      (∀ χ, relation_map_condition χ → X.character_scale_condition χ (Real.pi / (32 * (g + 1).factorial))) ∧ X.CountingScaleBounds (fun f _ z => z f) r ∧
      ∃ (s : S) (n : ℕ), n ≠ 0 ∧ ∀ Ω, Adj_101 Ω → ∃ ξ ∈ X.domain, X.null s ξ = theta_value_at_level M Ω ∧
        X.form s ξ = fun f => n * derivation_divergence M Ω f ^ 4 := by
  obtain ⟨N, hN⟩ := period_matrix_norm_lower_bound g (r := r / 4) (by positivity)
  refine ⟨N + matrix_dimension_bound_1 g + 1, fun M hNM h₂ => ?_⟩
  have hM : M ≠ 0 := by omega
  have hL : matrix_dimension_bound_1 g ≤ M := by omega
  have := finite_characteristic_phase_action (g := g) hM
  obtain ⟨c, hc, low⟩ := hN M (by omega)
  obtain ⟨n, hn⟩ : ∃ n, n = M ^ (8 * Fintype.card (Option (upper_triangular_indices g))) := ⟨_, rfl⟩
  have n0 : n ≠ 0 := hn ▸ pow_ne_zero _ hM
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * (g + 1).factorial := ⟨_, rfl⟩
  have local_pair_relation : R ≠ 0 := by rw [hR]; positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Med_100 Ω → matrix_tolerance_condition (2 / R) Ω := hR ▸ (reduced_period_matrix_domain g).reciprocal_radius_condition
  let X : ReducedFormFamily (Sym2 (Fin g)) (FiniteRelationWitnesses (Fin g) M) (Frame g M) {s : CharacteristicPhaseAction g M // s.torsion_phase_transformation}
      (4 * matrix_size_bound_3 g) :=
    { domain := {ξ | Adj_101 (exists_pos_period_on M ξ)}
      reduced := {ξ | Med_100 (exists_pos_period_on M ξ)}
      null := fun s ξ => s.1.null (exists_pos_period_on M ξ)
      form := fun s ξ => (n : ℂ) • s.1.gram_form_eq_quadratic_of_sum (exists_pos_period_on M ξ)
      size := fun ξ => period_matrix_bound (exists_pos_period_on M ξ)
      isOpen := is_open_period_locus
      isPreconnected := preconnected_period_domain
      differential_identity := fun ξ hξ => Med_100.exi_130 hξ
      sub_add_mem_lattice_of_weierstrass_eq := fun ξ hξ t ht => orbit_approximation_add hξ ht
      null_phase_condition := fun s b => s.1.null_phase_condition hM b
      exists_bound_scaled_gram_form := fun s f => by
        simpa only [hn, Nat.cast_pow, Pi.smul_apply, smul_eq_mul] using s.1.exists_bound_scaled_gram_form hM f
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨coordinate_values, rfl⟩ := exists_period_of_symmetric hM k₁.1
        exact ⟨coordinate_values, k₁, torsion_phase_scale_comparison h₃ k₃ n⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := integral_scaling_avoid_primes h₁
        obtain ⟨t, k₃, k₄⟩ := exists_characteristic_phase_action hM h₂ h₁ k₂
        obtain ⟨coordinate_values, rfl⟩ := exists_period_of_symmetric hM k₁.symm
        exact ⟨⟨t, k₃⟩, coordinate_values, k₁, torsion_phase_scale_comparison h₃ k₄ n⟩
      upper := by
        refine ⟨M ^ 2 * (2 * g + 2) * R, max (12 ^ (R * g)) (n * ((Fintype.card (Option (upper_triangular_indices g))).factorial •
          (12 ^ (R * g)) ^ Fintype.card (Option (upper_triangular_indices g))) ^ 4), {ξ | matrix_tolerance_condition (1 / R) (exists_pos_period_on M ξ)},
          fun ξ hξ x => le_trans ?_ (im _ hξ x), fun ξ hξ => matrix_tolerance_condition.exists_combined_theta_data (by positivity) hξ,
          fun ξ hξ B hB t ht => (im _ hξ).shift local_pair_relation hB ht, fun s ξ hξ => ?_⟩
        · exact mul_le_mul_of_nonneg_right (by gcongr; norm_num) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        have k : Adj_101 (exists_pos_period_on M ξ) := matrix_tolerance_condition.exists_combined_theta_data (by positivity) hξ
        refine ⟨fun b => le_max_of_le_left ?_, fun f => le_max_of_le_right ?_⟩
        · rw [automorphic_norm_eq hM _ k, ← period_entry_none k.1]
          exact norm_period_matrix_entry_le local_pair_relation hξ _ _
        · rw [Pi.smul_apply, norm_smul, exists_finite_etale_lifts hM _ k, Complex.norm_natCast]
          gcongr
          exact det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => norm_period_matrix_entry_le local_pair_relation hξ _ _
      lower := fun s ξ hξ => by
        obtain ⟨b, hb⟩ := Med_100.exists_theta_norm_ge_half_1 hξ hL
        obtain ⟨a, rfl⟩ := s.1.surjective b
        exact ⟨a, hb.trans_eq (automorphic_norm_eq hM _ (Med_100.exi_130 hξ) a).symm⟩
      compact := fun t => ⟨_, compact_preimage_period_matrix hM (is_compact_bounded_period_matrices g t), fun ξ hξ => hξ.1.exi_130,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      abs_diff_bound := fun s ξ hξ u v hd => by
        refine eq_zero_of_period_zero hM (Med_100.period_variation_of_differentiability hξ hL (period_matrix_is_symm v) (c := u) fun b => ?_)
        obtain ⟨a, rfl⟩ := s.1.surjective b
        have p := norm_phase_mul_coeff hM s.1 a (s.1.map a)
        have p0 : s.1.phase a * complex_relation_coefficient (s.1.map a) ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_mul, p.1, p.2]
          norm_num
        have k := (hd a).const_mul (s.1.phase a * complex_relation_coefficient (s.1.map a))⁻¹
        simp only [CharacteristicPhaseAction.null, theta_value_factorization (period_matrix_is_symm _), ← mul_assoc (s.1.phase a),
          mul_left_comm u, inv_mul_cancel_left₀ p0] at k
        simpa only [period_map_affine] using k }
  obtain ⟨s, s₁, s₂⟩ := CharacteristicPhaseAction.gram_form_eq_divergence_pow (g := g) (M := M)
  refine ⟨_, Fintype.ofFinite _, X, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩,
    ⟨c ^ 4, by positivity, fun t ξ hξ => ?_⟩,
    ⟨s, s₁⟩, n, n0, fun Ω h_mem_2487 => ?_⟩
  · obtain ⟨a, ha⟩ := t.1.perturbed_intersection_bound χ hχ (torsion_card_le_degree_pow 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (automorphic_norm_eq hM _ (Med_100.exi_130 hξ) _).trans_le (Med_100.period_exponential_decay hξ ha)⟩
  · obtain ⟨f, hf⟩ := low _ hξ
    obtain ⟨f, rfl⟩ := t.1.surjective.comp_left f
    refine ⟨f, ?_⟩
    change _ ≤ ‖(n : ℂ) • t.1.gram_form_eq_quadratic_of_sum (exists_pos_period_on M ξ) f‖
    rw [norm_smul, exists_finite_etale_lifts hM _ (Med_100.exi_130 hξ), Complex.norm_natCast]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 n0.bot_lt))
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hf 4)
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  · obtain ⟨ξ, rfl⟩ := exists_period_of_symmetric hM h_mem_2487.1
    exact ⟨ξ, h_mem_2487, (s₂ _).1, congrArg ((n : ℂ) • ·) (s₂ _).2⟩

end NumberFieldEmbeddings_1
