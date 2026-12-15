module

public import P.FiniteSetWithZeroAndFinset_M32238
public import P.DistLeOfApproxMinimizers_M35738

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace coprime_power_twist_height_bound
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (ν : A.LocalDivisorSpaces) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y z : A.M.F}

def move (g : configuration_permutation_subgroup prime_measure_index) : A.LocalDivisorSpaces :=
  ⟨ν.supp, fun ℓ => g • ν.n ℓ, fun ℓ => (A.density_smul ℓ g _).1.trans (ν.compact_chart_density_gluing ℓ)⟩
def weighted_sum_on_count_fibre (s : Finset (Fin B)) : A.LocalDivisorSpaces := ⟨ν.supp.filter fun ℓ => c ℓ ∈ s, ν.n, ν.compact_chart_density_gluing⟩
def size (i : Fin B) : ℝ := ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) ProjectiveKobayashiChain.o * Real.log ℓ

theorem log_prime_nonneg (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ := Real.log_natCast_nonneg _

theorem log_bound_add_nonneg (i : Fin B) : 0 ≤ size ν c i :=
  Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (log_prime_nonneg ℓ)

theorem size_invariant_under_permutation (g : configuration_permutation_subgroup prime_measure_index) (i : Fin B) : size (move ν g) c i = size ν c i :=
  Finset.sum_congr rfl fun ℓ _ => by
    rw [← dist_smul g (ν.n ℓ), (A.density_smul ℓ g (ν.n ℓ)).2]; rfl

theorem filtered_generator_evaluation : weighted_sum_on_count_fibre ν c .univ = ν := by simp [weighted_sum_on_count_fibre]

theorem local_divisor_weight_invariant (g : configuration_permutation_subgroup prime_measure_index) (hy : A.type_a_weight_parity_condition y) : d.local_divisor_weight (move ν g) (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) = d.local_divisor_weight ν y := by
  rw [SubspaceDegree.local_divisor_weight, SubspaceDegree.local_divisor_weight, d.degree_invariant_of_weight_parity g hy]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ _ => congrArg _ (A.action_equivariant_and_weight_invariant ℓ g y y _).2)

theorem local_divisor_invariant {g : configuration_permutation_subgroup prime_measure_index} (h : ∀ ℓ ∈ ν.supp, g • ν.n ℓ = ν.n ℓ) (hy : A.type_a_weight_parity_condition y) :
    d.local_divisor_weight ν (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) = d.local_divisor_weight ν y := by
  rw [← local_divisor_weight_invariant d ν g hy]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ hℓ => congrArg _ (congrArg _ (h ℓ hℓ).symm))

theorem scale_radius_preserved (g : configuration_permutation_subgroup prime_measure_index) {δ R : ℝ} (h : scale_radius_condition_1 y δ R) : scale_radius_condition_1 (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) δ R :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a),
    (congrArg ((A.act.hom g).app Unit) h.2.1).trans (map_top _),
    fun a ha => (congrArg ((A.act.hom g).app Unit) (h.2.2 a ha)).trans (map_bot _)⟩

theorem action_preserves_valuation_ideal (g : configuration_permutation_subgroup prime_measure_index) (y : A.M.F) : (A.toNormalizedMeasureAction.aeval_preserves_congruence g y).exists_maximal_ideal_of_valuation = A.toNormalizedMeasureAction.aeval_preserves_congruence g y.exists_maximal_ideal_of_valuation := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, A.toNormalizedMeasureAction.projection_coloring_invariant]; rfl

theorem norm_action_invariant (g : configuration_permutation_subgroup prime_measure_index) (y : A.M.F) : isi_100 (A.toNormalizedMeasureAction.aeval_preserves_congruence g y).exists_maximal_ideal_of_valuation = isi_100 y.exists_maximal_ideal_of_valuation := by
  rw [action_preserves_valuation_ideal, isi_100, isi_100, ← (A.toNormalizedMeasureAction.isometry_configuration_permutation g).dist_eq y.exists_maximal_ideal_of_valuation 0, A.toNormalizedMeasureAction.eventually_bounded_scaled_displacement]

theorem local_difference_le_dist_mul (ℓ : Nat.Primes) (y z : A.M.F) :
    (A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b z (ν.n ℓ) ≤ dist y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation * dist (ν.n ℓ) ProjectiveKobayashiChain.o := by
  have := ((A.pl ℓ).filtration_projection_properties y z).2.2.2.2 _ _ (ν.compact_chart_density_gluing ℓ) (A.pl ℓ).map_origin_eq_zero
  rw [(A.pl ℓ).base_value_eq_zero, (A.pl ℓ).base_value_eq_zero, sub_zero, sub_zero] at this
  exact (le_abs_self _).trans this

theorem neg_local_divisor_weight_le (ha : ∀ i, size ν c i ≤ a) (s : Finset (Fin B)) (hy : A.type_a_weight_parity_condition y) :
    -d.local_divisor_weight (weighted_sum_on_count_fibre ν c s) y ≤ B * a * isi_100 y.exists_maximal_ideal_of_valuation := by
  have total : ∑ ℓ ∈ ν.supp, dist (ν.n ℓ) ProjectiveKobayashiChain.o * Real.log ℓ ≤ B * a := by
    rw [← Finset.sum_fiberwise ν.supp c]
    exact (Finset.sum_le_card_nsmul .univ (size ν c) a fun i _ => ha i).trans_eq (by simp)
  have valuation_monomial_lt_comparison : ∑ ℓ ∈ ν.supp with c ℓ ∈ s, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) ≤
      (∑ ℓ ∈ ν.supp, dist (ν.n ℓ) ProjectiveKobayashiChain.o * Real.log ℓ) * isi_100 y.exists_maximal_ideal_of_valuation := by
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun ℓ _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun ℓ _ _ =>
        mul_nonneg (mul_nonneg dist_nonneg (log_prime_nonneg ℓ)) (matrix_norm_nonneg _))
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((A.pl ℓ).abs_coordinate_le_mul_dist y (ν.n ℓ))) (log_prime_nonneg ℓ)
    linarith
  have := mul_le_mul_of_nonneg_right total (matrix_norm_nonneg y.exists_maximal_ideal_of_valuation)
  rw [SubspaceDegree.local_divisor_weight]
  simp only [weighted_sum_on_count_fibre]
  linarith [d.degree_nonneg_of_rank_zero hy]

theorem fiber_weight_eq_filtered_prime_sum (Λ : ℝ) (i : Fin B) (y : A.M.F) :
    exists_bounded_degree_map d (weighted_sum_on_count_fibre ν c .univ) Λ y - exists_bounded_degree_map d (weighted_sum_on_count_fibre ν c (Finset.univ.erase i)) Λ y =
      ∑ ℓ ∈ ν.supp with c ℓ = i, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) := by
  have := Finset.sum_filter_add_sum_filter_not ν.supp (fun ℓ => c ℓ = i)
    fun ℓ => Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)
  simp only [exists_bounded_degree_map, SubspaceDegree.local_divisor_weight, weighted_sum_on_count_fibre, Finset.mem_univ, Finset.filter_true, Finset.mem_erase, and_true, ne_eq]
  linarith

theorem weighted_fibre_sum_difference (ha : ∀ i, size ν c i ≤ a) (Λ : ℝ) (i : Fin B) (y z : A.M.F) :
    (exists_bounded_degree_map d (weighted_sum_on_count_fibre ν c .univ) Λ y - exists_bounded_degree_map d (weighted_sum_on_count_fibre ν c (Finset.univ.erase i)) Λ y) -
      (exists_bounded_degree_map d (weighted_sum_on_count_fibre ν c .univ) Λ z - exists_bounded_degree_map d (weighted_sum_on_count_fibre ν c (Finset.univ.erase i)) Λ z) ≤ a * dist y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation := by
  rw [fiber_weight_eq_filtered_prime_sum, fiber_weight_eq_filtered_prime_sum, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha i) dist_nonneg)
  rw [size, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have := mul_le_mul_of_nonneg_left (local_difference_le_dist_mul ν ℓ y z) (log_prime_nonneg ℓ)
  linarith

theorem trace_span_antitone {I J : Finset prime_measure_index} (h : I ⊆ J) : trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound J) ≤ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound I) :=
  fun _ hg ω => funext fun n => congrFun (hg ω) ⟨n, h n.2⟩

theorem trace_span_bi_union_action {I : Fin B → Finset prime_measure_index} (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (Λ : ℝ) (s : Finset (Fin B)) {g : configuration_permutation_subgroup prime_measure_index} (hg : g ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (s.biUnion I))) (hy : A.type_a_weight_parity_condition y) :
    exists_bounded_degree_map d (weighted_sum_on_count_fibre ν c s) Λ (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) = exists_bounded_degree_map d (weighted_sum_on_count_fibre ν c s) Λ y := by
  rw [exists_bounded_degree_map, exists_bounded_degree_map, norm_action_invariant, local_divisor_invariant d _ (fun ℓ hℓ => ?_) hy]
  obtain ⟨mem, hs⟩ := Finset.mem_filter.1 hℓ
  exact fixed ℓ mem g (trace_span_antitone (Finset.subset_biUnion_of_mem I hs) hg)

theorem exists_lipschitz_remainder [NeZero B] {I : Fin B → Finset prime_measure_index} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (ha : ∀ i, size ν c i ≤ a)
    {C δ Λ ε : ℝ} (hC : d.measure_bound_condition C) (hδ : 0 < δ) (hΛ : 0 < Λ) (hε : 0 < ε) {r : ℕ} (hr : δ ≤ r * δ)
    (err : C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ ≤ ε)
    (hz : z ∈ FiniteSetWithZeroAndFinset A δ (r * δ)) :
    ∃ t, t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 ∧ -d.local_divisor_weight ν z ≤ Λ / 2 * isi_100 z.exists_maximal_ideal_of_valuation ^ 2 + ε + B * a * t := by
  have a0 : 0 ≤ a := (log_bound_add_nonneg ν c 0).trans (ha 0)
  have psi_le : ∀ s, ∀ y ∈ FiniteSetWithZeroAndFinset A δ (r * δ), exists_bounded_degree_map d (weighted_sum_on_count_fibre ν c s) Λ y ≤ B * a * isi_100 y.exists_maximal_ideal_of_valuation := fun s y hy =>
    (sub_le_self _ (by positivity)).trans (neg_local_divisor_weight_le d ν c ha s hy.1)
  have labelled_row_relation : ∀ s, ApproximateStrongConcavity (FiniteSetWithZeroAndFinset A δ (r * δ)) Mri_100.exists_maximal_ideal_of_valuation Λ ε (exists_bounded_degree_map d (weighted_sum_on_count_fibre ν c s) Λ) := fun s =>
    { bdd := ⟨B * a * (r * δ), Set.forall_mem_image.2 fun y hy => (psi_le s y hy).trans
        (mul_le_mul_of_nonneg_left (norm_le_of_filtration (pairing_singleton_eq_integral A) (hδ.le.trans hr) hy.2) (by positivity))⟩
      mid := fun y hy z hz => by
        obtain ⟨u, hu, le⟩ := exists_finite_ball_approximation d (weighted_sum_on_count_fibre ν c s) hC hδ hΛ.le hr hy hz
        exact ⟨u, hu, by linarith⟩ }
  obtain ⟨y, hy, max, q, hq, mab_100⟩ := configuration_smul_mem (X := A.M.F) ⟨0, A.toNormalizedMeasureAction.eventually_bounded_scaled_displacement⟩ hI
    ⟨z, hz⟩ (fun g y hy => ⟨hy.1.aeval_preserves_congruence g, scale_radius_preserved g hy.2⟩) action_preserves_valuation_ideal hΛ hε a0 labelled_row_relation
    (fun s g hg y hy => trace_span_bi_union_action d ν c fixed Λ s hg hy.1) fun i y _ z _ => weighted_fibre_sum_difference d ν c ha Λ i y z
  have small : isi_100 y.exists_maximal_ideal_of_valuation ≤ dist y.exists_maximal_ideal_of_valuation q := by
    have := Mri_100.dist_normalize_le_of_zero (pairing_singleton_eq_integral A) y.exists_maximal_ideal_of_valuation q
    rwa [Mri_100.valuation_projection_idem (pairing_singleton_eq_integral A), A.fixed_point_component_zero q hq] at this
  refine ⟨isi_100 y.exists_maximal_ideal_of_valuation, (pow_le_pow_left₀ (matrix_norm_nonneg _) small 2).trans (by simpa using mab_100), ?_⟩
  have := (max z hz).trans (add_le_add (psi_le _ y hy) le_rfl)
  rw [filtered_generator_evaluation, exists_bounded_degree_map] at this
  linarith

end coprime_power_twist_height_bound
end Ari_102
