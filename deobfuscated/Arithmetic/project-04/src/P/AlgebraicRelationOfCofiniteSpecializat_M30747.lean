import P.WeightedIrreducibilityBounds_M55354
import P.MemLevelThreeOfRelated_M08380
import P.ExistsUniformBoundOfInduction_M38482
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.ValuedSubmodules
open UniformBounds_1
section
open IntermediateField Submodule Set Filter Module MvPowerSeries UniformBounds_1.AlgebraicSubextensions
def is_degree_bound (n₀ c : ℕ) : Prop := lie_valuation_induction fun k K _ _ _ => extension_valuation_condition k K → GeometricReductionHypotheses k K → ∀ n ≤ n₀, Algebra.trdeg k K = (n : ℕ) → ∀ (U B : Submodule k K) b i, U.FG → B.FG → B ≠ ⊥ → ideal_set_condition k (B : Set K) →
  0 < b → 0 < i → b ^ n < finrank k U → ∃ F : IntermediateField k K, F ≠ ⊥ ∧ GeometricReductionHypotheses F K ∧ ∃ j > 0, ∃ N, Box k F (((U ^ i * B) ^ j :) : Set K) N ∧ b * i * j ≤ c * N
theorem uniform_arithmetic_bounds (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exists_unique_power_series_lift : UniformBounds_1.intermediate_field_ideal_condition_2) (exists_uniform_section_bound : UniformBounds_1.intermediate_ideal_condition_1) (even_theta_relation_estimate : UniformBounds_1.ExtendedRiemannHypothesis_1) (ord : UniformBounds_1.even_theta_compatibility) (field_tower_derivation_property_of_uniformity : UniformBounds_1.power_series_subspace_bound_transfer) (exists_algebraic_theta_stabilizer : UniformBounds_1.bounded_signed_level_realization) (cn : UniformBounds_1.intermediate_field_ideal_condition) (n₀ : ℕ) : is_degree_bound n₀ (2 ^ n₀ * (3 * n₀ * (2 * mem_level_three_of_related n₀))) := by
  intro k K _ _ _ _ f exists_iterate_stable_prime_subset n hn total_degree_aeval_le_sq U B b i fU spec_sup_to_inverse power_bounds_of_rank_le chart_repr_eventually_eq_comp exi_122 i0 hb
  obtain ⟨n', t, ht, e⟩ := definable_weighted_column_data f
  obtain rfl : n' = n := Nat.cast_injective (e.symm.trans total_degree_aeval_le_sq)
  obtain ⟨D, hD, -⟩ := (exists_homogeneous_of_bounded_polynomial k K f _ t ht).1
  obtain ⟨τ, ty⟩ := (exists_unique_power_series_lift.1 k K f _ t D hD).1
  obtain ⟨s, ms, s0, h_loc_1047⟩ := (ord k K exists_iterate_stable_prime_subset _ t D τ U ty fU).1 b hb
  obtain ⟨β, generator_lattice_pairs, h_ne_zero_720⟩ := B.exists_mem_ne_zero_of_ne_bot power_bounds_of_rank_le
  have number_field_pair_height : U ^ i ≠ ⊥ := pow_ne_zero i fun z : U = ⊥ => by
    rw [z, _root_.finrank_bot] at hb
    exact Nat.not_lt_zero _ hb
  have h_ne_212 : U ^ i * B ≠ ⊥ := mul_ne_zero number_field_pair_height power_bounds_of_rank_le
  have definable_iterate_growth_bounds := (fU.pow i).mul spec_sup_to_inverse
  obtain ⟨j, eventually_eq_of_equal_invariants, a, ha, cp, hs⟩ := (ord k K exists_iterate_stable_prime_subset _ t D τ _ ty definable_iterate_growth_bounds).2.2 (b * i) (Nat.mul_pos exi_122 i0) (2 ^ n') (by positivity) ⟨s ^ i * C β, mul_mem_filtered_rational_section (pow_succ_mem_filtered_section ms i) (constant_mem_filtered_section generator_lattice_pairs),
    mul_ne_zero (pow_ne_zero i s0) fun z => h_ne_zero_720 (by simpa using congrArg constantCoeff z), by
      refine le_trans ?_ (((le_order_pow i).trans le_self_add).trans le_order_mul)
      rw [Nat.cast_mul, mul_comm, ← nsmul_eq_mul]
      exact nsmul_le_nsmul_right h_loc_1047 i⟩
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos (Nat.mul_pos exi_122 i0) eventually_eq_of_equal_invariants).trans_le ha)
  obtain ⟨F, h_loc_20774, pol_113, hF⟩ := field_tower_derivation_property_of_uniformity k K exists_iterate_stable_prime_subset _ t D τ _ ty (definable_iterate_growth_bounds.pow j) a a0 hs
  have arithmetic_parameter_bound_3 : extension_valuation_condition k F := fg_top_iff.2 (essFiniteType_iff.2 (GT.AdjoinTower.fg_of_le le_top f))
  obtain ⟨q, t', ht', e'⟩ := definable_weighted_column_data arithmetic_parameter_bound_3
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := q) (by
    rintro rfl
    exact h_loc_20774 (bot_unique fun x m => exists_iterate_stable_prime_subset x ((ht'.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic (⟨x, m⟩ : F)).algebraMap))
  obtain ⟨D', hD', -⟩ := (exists_homogeneous_of_bounded_polynomial k F arithmetic_parameter_bound_3 _ t' ht').1
  obtain ⟨τ', ty'⟩ := (exists_unique_power_series_lift.1 k F arithmetic_parameter_bound_3 _ t' D' hD').1
  have ad : Algebra.trdeg k F + Algebra.trdeg F K ≤ n₀ := ((trdeg_add_eq k F).trans total_degree_aeval_le_sq).le.trans (Nat.cast_le.2 hn)
  obtain ⟨j', p', N, uniform_arithmetic_bounds, l⟩ := low exists_uniform_section_bound even_theta_relation_estimate exists_algebraic_theta_stabilizer cn f exists_iterate_stable_prime_subset ty' hn (Nat.cast_le.1 (e'.ge.trans (le_self_add.trans ad))) (le_add_self.trans ad) (definable_iterate_growth_bounds.pow j) (pow_ne_zero j h_ne_212)
    (ideal_set_condition_pow h_ne_212 (general_position_mul number_field_pair_height chart_repr_eventually_eq_comp) eventually_eq_of_equal_invariants) a0 (hF _ t' D' τ' ty').1 ((hF _ t' D' τ' ty').2 _ cp)
  refine ⟨F, h_loc_20774, pol_113, j * j', Nat.mul_pos eventually_eq_of_equal_invariants p', N, by rwa [pow_mul], ?_⟩
  calc b * i * (j * j') = b * i * j * j' := by ring
    _ ≤ 2 ^ n' * a * j' := Nat.mul_le_mul_right _ ha
    _ = 2 ^ n' * (a * j') := by ring
    _ ≤ 2 ^ n₀ * (3 * n₀ * (2 * mem_level_three_of_related n₀) * N) := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hn) l
    _ = _ := by ring
end
open IntermediateField GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J Submodule Set Filter Module UniformBounds_1.DifferentialFieldExtensions
open Fintype (card)
open DynamicalSetting_1 (base_field)
theorem scalar_tower_submodule_bound (scaled_ratio_mem_valuation_subring : UniformBounds_1.number_field_analytic_bound_criterion) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) {n c : ℕ} (hc : is_degree_bound n c) : ∀ (k F K σ : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K), OrthogonalTripotentDecomposition z D → GeneralType_1 k K → GeometricReductionHypotheses F K → ∀ d μ : ℕ, d ≤ n →
    Algebra.trdeg F K = d → PolarizedPeriodData F D μ → NondegenerateAdjointRepresentation F D d μ →
      ∃ E : IntermediateField F K, GeometricReductionHypotheses E K ∧ (∃ d' < d, Algebra.trdeg E K = (d' : ℕ)) ∧ PolarizedPeriodData E D (μ + (μ + 1) * c) := by
  rintro k F K σ _ _ _ _ _ _ _ _ _ _ z D f gt g d μ exi_145 e ⟨w, wei_121, N, is_compatible_lie_extension, h_loc_12717, B⟩ ⟨m, b, exi_122, combine_algebra_blocks, L⟩
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k F
  have R := uniform_algebra_bounds_of_dehomogenization k K f.fg σ z D f
  obtain ⟨i, i0, ne, ge⟩ := (R 0).2.2.2.2.2 gt
  have fg : ∀ m, (span F (ThetaAdditionLaw D m : Set K)).FG := fun m => by
    obtain ⟨S, h⟩ := (R m).1
    exact ⟨S, by rw [← h, span_span_of_tower]⟩
  obtain ⟨E, inverse_matrix_relations, period_growth_condition_1, j, eventually_eq_of_equal_invariants, M, B', l⟩ := hc F K (extension_valuation_condition.top F f.fg) g d exi_145 e _ _ b i (fg m) (fg i)
    (fun h => ne (eq_bot_iff.2 fun x hx => (span_eq_bot.1 h x hx :))) (ideal_set_condition_mono ge subset_span) exi_122 i0 L
  have M0 : 0 < M := Nat.pos_of_ne_zero (by
    rintro rfl
    have := Nat.mul_pos (Nat.mul_pos exi_122 i0) eventually_eq_of_equal_invariants
    omega)
  refine ⟨E, period_growth_condition_1, drop g E inverse_matrix_relations e, M * w + N * (j * (i * m + i)), by positivity, M * N, by positivity, ?_, ?_⟩
  · have a : m + 1 ≤ (μ + 1) * b := by nlinarith
    calc _ = M * w + N * (i * j * (m + 1)) := by ring
      _ ≤ M * (μ * N) + N * (i * j * ((μ + 1) * b)) := by gcongr
      _ = M * (μ * N) + N * ((μ + 1) * (b * i * j)) := by ring
      _ ≤ M * (μ * N) + N * ((μ + 1) * (c * M)) := by gcongr
      _ = _ := by ring
  · have p := ((scaled_ratio_mem_valuation_subring k F K (ThetaAdditionLaw D w) N).2 B).1 M (M * N) le_rfl
    have q := ((scaled_ratio_mem_valuation_subring F E K _ M).2 B').1 N (M * N) (mul_comm _ _).le
    have r := ((scaled_ratio_mem_valuation_subring k F K (ThetaAdditionLaw D (M * w)) (M * N)).2 (box_mono_2 p (theta_addition_pow_le _ _))).2.2 E (ThetaAdditionLaw D (N * (j * (i * m + i))))
      (box_mono_2 q (pow_le_span_theta_addition (pow_le_span_theta_addition ((mul_le_mul' (pow_le_span_theta_addition le_rfl i) le_rfl).trans (span_theta_mul_le _ _)) j) N))
    exact box_mono_2 r ((R _).2.1 _)
theorem parabolic_induction_step (sub : UniformBounds_1.parabolic_automorphism_condition) (scaled_ratio_mem_valuation_subring : UniformBounds_1.number_field_analytic_bound_criterion) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) (tow : UniformBounds_1.valuation_intermediate_condition) {n m c a : ℕ} (hc : is_degree_bound n c) (ha : a = 1 + 2 * c) (m0 : 0 < m) (h : ∀ d < n, H d m) (s : ℕ) :
    ∀ (k F K σ : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Algebra base_field k] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K), extension_valuation_condition base_field k → OrthogonalTripotentDecomposition z D → GeometricReductionHypotheses k K → GeneralType_1 k K →
    GeometricReductionHypotheses F K → ∀ d < s, d ≤ n → Algebra.trdeg F K = (d : ℕ) → ∀ μ > 0, PolarizedPeriodData F D μ → NondegenerateAdjointRepresentation F D d μ →
      ∃ l > 0, l ≤ (2 * a + 2 + ((2 * a + 2) * m * n + 1 + a)) ^ s * μ ∧ Ari_100 k K l := by
  induction s with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d p => absurd p d.not_lt_zero
  | succ s hC =>
    intro k F K σ _ _ _ _ _ _ _ _ _ _ _ z D q f bounded_analytic_chart_of_prime gt g d derivative_transformed_section exi_145 e μ mu_ne_zero B L
    obtain ⟨E, period_growth_condition_1, ⟨d', exists_continuous_polynomial_divided_difference, e'⟩, B'⟩ := scalar_tower_submodule_bound scaled_ratio_mem_valuation_subring uniform_algebra_bounds_of_dehomogenization hc k F K σ z D f gt g d μ exi_145 e B L
    haveI : IsScalarTower k E K := .of_algebraMap_eq fun _ => rfl
    replace B' : PolarizedPeriodData E D (a * μ) := B'.mono (by subst ha; nlinarith)
    have p : 2 * (a * μ) + 2 ≤ (2 * a + 2) * μ := by nlinarith
    rcases rat_func_derivation_identity sub scaled_ratio_mem_valuation_subring tow q f bounded_analytic_chart_of_prime gt period_growth_condition_1 m0 (h d' (by omega)) e' B' with r | r
    · exact ⟨_, by positivity, p.trans (Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans (Nat.le_self_pow s.succ_ne_zero _))), r⟩
    · obtain ⟨l, analytic_at_of_local_condition, t, r⟩ := hC k E K σ z D q f bounded_analytic_chart_of_prime gt period_growth_condition_1 d' (by omega) (by omega) e' (((2 * a + 2) * m * n + 1 + a) * μ) (by positivity)
        (B'.mono (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) (r.mono (by
          have : d' ≤ n := by omega
          have y : 1 ≤ μ + a * μ := lt_of_lt_of_le mu_ne_zero (Nat.le_add_right _ _)
          exact (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right m p) this) y).trans_eq (by ring)))
      exact ⟨l, analytic_at_of_local_condition, t.trans (by rw [← mul_assoc, Nat.pow_succ]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))), r⟩
theorem algebraic_relation_of_cofinite_specializations (cp : SmoothHypersurfaces_1.EffectiveForm_1.primrec_computable_arithmetic_closure) : ∃ a : ℕ → ℕ, Primrec a ∧ ∀ n, a n = 1 + 2 * (2 ^ n * (3 * n * (2 * AlgebraicSubextensions.mem_level_three_of_related n))) := by
  have ad := fun f g a b => ((cp f g).1 a b).1
  have mu := fun f g a b => ((cp f g).1 a b).2.1
  have exists_uniform_valuation_bound_of_is_algebraic := fun f g a b => ((cp f g).1 a b).2.2.1
  have k : Primrec AlgebraicSubextensions.mem_level_three_of_related := mu _ _ (mu _ _ ((cp id id).1 .id .id).2.2.2 (mu _ _ (.const 2) (exists_uniform_valuation_bound_of_is_algebraic _ _ (.const 3) .id)))
    (exists_uniform_valuation_bound_of_is_algebraic _ _ (ad _ _ (mu _ _ (mu _ _ (.const 2) (exists_uniform_valuation_bound_of_is_algebraic _ _ (.const 2) .id)) (.const 3)) (.const 1)) .id)
  exact ⟨_, ad _ _ (.const 1) (mu _ _ (.const 2) (mu _ _ (exists_uniform_valuation_bound_of_is_algebraic _ _ (.const 2) .id) (mu _ _ (mu _ _ (.const 3) .id) (mu _ _ (.const 2) k)))), fun _ => rfl⟩
theorem submodule_bound_of_orbit_estimates (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exists_unique_power_series_lift : UniformBounds_1.intermediate_field_ideal_condition_2) (exists_uniform_section_bound : UniformBounds_1.intermediate_ideal_condition_1) (even_theta_relation_estimate : UniformBounds_1.ExtendedRiemannHypothesis_1) (ord : UniformBounds_1.even_theta_compatibility) (field_tower_derivation_property_of_uniformity : UniformBounds_1.power_series_subspace_bound_transfer) (exists_algebraic_theta_stabilizer : UniformBounds_1.bounded_signed_level_realization) (cn : UniformBounds_1.intermediate_field_ideal_condition) (sub : UniformBounds_1.parabolic_automorphism_condition) (scaled_ratio_mem_valuation_subring : UniformBounds_1.number_field_analytic_bound_criterion) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition)
    (tow : UniformBounds_1.valuation_intermediate_condition) (cp : SmoothHypersurfaces_1.EffectiveForm_1.primrec_computable_arithmetic_closure) : UniformPoints_1.residue_valuation_condition := by
  obtain ⟨a, pa, ha⟩ := algebraic_relation_of_cofinite_specializations cp
  have q : Primrec fun p : ℕ × ℕ => a p.1 := pa.comp .fst
  have x : Primrec fun p : ℕ × ℕ => 2 * a p.1 + 2 := Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) q) (.const 2)
  refine ⟨fun n m => (2 * a n + 2 + ((2 * a n + 2) * m * n + 1 + a n)) ^ (n + 1), ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.nat_add.comp x (Primrec.nat_add.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp x .snd) .fst)) q)) (Primrec.succ.comp .fst)).to_comp, ?_⟩
  intro n m m0 h k K _ _ _ _ fg σ _ _ z D f _ quadratic_form_eq_neg_trace g gt cd μ mu_ne_zero w b exi_122 l r
  obtain ⟨i, i0, ne, -⟩ := (uniform_algebra_bounds_of_dehomogenization k K fg σ z D f 0).2.2.2.2.2 gt
  exact parabolic_induction_step sub scaled_ratio_mem_valuation_subring uniform_algebra_bounds_of_dehomogenization tow (uniform_arithmetic_bounds exists_homogeneous_of_bounded_polynomial exists_unique_power_series_lift exists_uniform_section_bound even_theta_relation_estimate ord field_tower_derivation_property_of_uniformity exists_algebraic_theta_stabilizer cn n) (ha n) m0 h (n + 1) k k K σ z D quadratic_form_eq_neg_trace f g gt g n n.lt_succ_self le_rfl
    (f.tb.cardinalMk_eq_trdeg.symm.trans ((Cardinal.mk_fintype σ).trans (congrArg _ cd))) μ mu_ne_zero ⟨i, i0, i, i0, Nat.le_mul_of_pos_left _ mu_ne_zero, (scaled_ratio_mem_valuation_subring k k K _ i).1 ne⟩
    ⟨w, b, exi_122, l, by rwa [exi_111, span_eq]⟩
end UniformPoints_1.ValuedSubmodules
