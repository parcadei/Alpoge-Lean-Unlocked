module
public import P.ErrorBoundTransform_M77087
public import P.EventuallyAvoidSmallDivisors_M26039
public import P.BoundOfDisjointPrimeSupports_M10547
public import P.SumLogBlockBoundsLe_M52947
public import P.ImageTopEqPower_M50779
public import P.PolynomialCostLeIterate_M63701
public import P.RationalBoundOfScaledAdjointPair_M40518
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.EstimateAddLimitLeTranslate_M74262
public import P.ExistsNonnegativeRankDecomposition_M39231
public import P.IntegrableStepSubIndicator_M81303

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace IntegrableFunctions_5
open DenseRationalPlaceSystem weighted_atlas_transform

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k)

theorem height_nat_one {Q : ℕ} (hQ : 1 ≤ Q) : ht ((Q : ℤ), (1 : ℤ)) = Real.log Q := by
  simp [ht, Int.natAbs_natCast, Nat.max_eq_left hQ]

theorem witt_level_representation_bound {p : ℤ × ℤ} (hc : IsCoprime p.1 p.2) (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) {j : ℕ} (hj : j < 2 * E.arithmetic_compatibility_of_three_comparisons)
    (s : Finset Nat.Primes) :
    d.deg (E.map_111 (j + 1)) - d.deg (E.map_111 j) + Fin_101.eta_100 (E.map_111 j) * ht p -
        j * ht p * Fin_101.eta_100 ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) +
        ∑ ℓ ∈ s, Real.log ℓ * A.prime_subspace_weight ℓ (binary_monomial_row p (j + 1)) (E.map_111 (j + 1)) -
        2 * scaled_observable_preserves_invariant_tensors (2 * j + 1) - 3 * scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons + 1) ≤
      d.deg ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) := by
  have hw : ∀ e, A.GeneratedSublattice (E.map_111 e) := fun e => DenseRationalPlaceSystem.generated_sublattice_of_weight_parity E.toData_1 E.fin e
  have h1 := d.sum_log_prime_weight_le (ν := LocalDivisorSpaces.triv A) (binary_monomial_row p (j + 1)) (hw (j + 1)) s
    (by simp [LocalDivisorSpaces.triv])
  have h2 := PrimeMatrixConstructions.local_divisor_weight_of_coprime d (LocalDivisorSpaces.triv A) hc (hw j)
  have h3 := PrimeMatrixConstructions.filtration_step_estimate d E hc hp hj
  rw [PrimeMatrixConstructions.auxiliary_space_linear_form E hp j, PrimeMatrixConstructions.filtration_step_of_comparison E hp j] at h1
  simp only [SubspaceDegree.trivial_divisor_degree] at h1 h2
  linarith

theorem adjoint_generation_succ {p : ℤ × ℤ} (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) (j : ℕ) :
    Fin_101.eta_100 ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) = E.lie_representation_of_adjoint_generation (j + 1) := by
  rw [← PrimeMatrixConstructions.filtration_step_of_comparison E hp j]
  have h0 : eventually_bounded_family_relation_of_mem_adjoin p ≠ 0 := hp.1
  have := (E.toData_1.model_at_level (j + 1)).fiber_rank_eq h0
  rw [E.toData_1.fiber_eq_map_binary_monomial (j + 1) hp, E.toData_1.polynomial_rank_eq] at this
  simpa [DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, PrimeMatrixConstructions.cast_binary_monomial_row] using this

theorem degree_filtration_add_adjoint (j : ℕ) : Fin_101.eta_100 (E.map_111 (j + 1)) = Fin_101.eta_100 (E.map_111 j) + E.lie_representation_of_adjoint_generation (j + 1) := by
  simp [weighted_atlas_transform.Data_1.lie_representation_of_adjoint_generation]

theorem diagonal_degree_ratio_bound (e : ℕ) : e * E.lie_representation_of_adjoint_generation e - (E.toData_1.model_at_level e).coefficient_bound_of_algebraic_independence ≤ Fin_101.eta_100 (E.toData_1.map_product_le_add_degree_1 e e) := by
  have hm := (E.toData_1.model_at_level e).rank_difference_bound
  have ht := (E.toData_1.polynomial_measure_at_level_1 e).tendsto_of_controlled_product
  have := hm.ge_of_tendsto ht e
  rw [E.toData_1.polynomial_rank_eq] at this
  have hb : (E.toData_1.model_at_level e).b e = E.toData_1.map_product_le_add_degree_1 e e := rfl
  rw [hb] at this
  linarith

theorem filtration_step_of_adjoined_constants {p : ℤ × ℤ} (hc : IsCoprime p.1 p.2) (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) :
    d.D (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) = ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), -d.deg ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) := by
  have := PrimeMatrixEstimates.step_measure_of_coprime d E hc
  rwa [E.toData_1.fiber_value_eq_of_criterion hp] at this

theorem coefficient_bound_le_of_transcendental {p : ℚ × ℚ} (hp : p ≠ 0) :
    E.exi_107.coefficient_bound_of_algebraic_independence ≤ ∑ v, matrix_family_bilinear_form (E.z v) (E.exi_107.exi_113 (-(E.g v 0 1), E.g v 0 0)) - isi_100 (E.exi_107.exi_113 p) ^ 2 := by
  have h1 := E.toData_1.measure_constant_eq
  have h2 := E.exi_107.invariant_eq_square hp
  have h3 : ∀ v, E.exi_107.matrix_action_weight (E.g v) (E.z v) (E.R v) ≤ matrix_family_bilinear_form (E.z v) (E.exi_107.exi_113 (-(E.g v 0 1), E.g v 0 0)) :=
    fun v => (weighted_atlas_transform.matrix_action_weight_le (E.det v) E.exi_107 (E.z v) (E.R v) (E.int v)).2
  simp only [weighted_atlas_transform.Data_1.PolynomialGrowthFiltration] at h1
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h3 v
  linarith

theorem degree_filtration_lower_bound (hR : 1 ≤ E.arithmetic_compatibility_of_three_comparisons) :
    ∑ v, -d.D (E.z v) - 90 * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ d.deg (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) := by
  have := PrimeMatrixMethods.prime_weight_logarithmic_estimate E d hR (e := 2 * E.arithmetic_compatibility_of_three_comparisons) (by omega) ∅
  simpa using this

theorem degree_filtration_zero : d.deg (E.map_111 0) = 0 := by
  have : E.map_111 0 = ⊥ := Subtype.ext (Subsingleton.elim _ _)
  rw [this, ← SubspaceDegree.trivial_divisor_degree d, SubspaceDegree.local_divisor_weight_bot]

theorem translation_eval (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : ℤ); 0, 1]) (Q : ℕ) (v : Fin k) :
    E.u v ((Q : ℤ), (1 : ℤ)) = (Q : ℤ) + (v : ℕ) := by
  simp [DenseRationalPlaceSystem.IntegralUnimodularTuple.u, hg v]

theorem translation_rank_difference (d : SubspaceDegree A) (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he₁ : 1 ≤ e)
    (he : e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons) :
    ∃ s : Finset Nat.Primes, Real.log Q * (Fin_101.eta_100 (E.map_product_le_add_degree_1 e e) - Fin_101.eta_100 (E.map_111 e)) ≤
      ∑ ℓ ∈ s, Real.log ℓ * A.prime_subspace_weight ℓ (binary_monomial_row ((Q : ℤ), (1 : ℤ)) e) (E.map_111 e) := by
  have hc : IsCoprime ((Q : ℤ), (1 : ℤ)).1 ((Q : ℤ), (1 : ℤ)).2 := isCoprime_one_right
  have hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin ((Q : ℤ), (1 : ℤ))) := polynomial_point_condition.uniform_criterion_of_avoiding_integers E hg hQ
  obtain ⟨c, hc0, hcs, hτ⟩ := exists_nonnegative_rank_decomposition E hc hp he₁ he
  set s : Finset Nat.Primes := Finset.univ.biUnion fun v =>
    (PrimeMatrixConstructions.finite_common_prime_divisors (PrimeMatrixConstructions.coordinate_ne_zero_of_polynomial_criterion E hp v)).toFinset with hs
  refine ⟨s, ?_⟩
  have hw : A.GeneratedSublattice (E.map_111 e) := DenseRationalPlaceSystem.generated_sublattice_of_weight_parity E.toData_1 E.fin e
  have hfin : ∀ ℓ : Nat.Primes, A.local_matrix_error ℓ (binary_monomial_row ((Q : ℤ), (1 : ℤ)) e) (E.map_111 e) ≠ ⊤ :=
    fun ℓ => DenseRationalPlaceSystem.prime_bound_sum_ne_top ℓ (d.summable _ _ hw)
  have h1 : ∀ ℓ : Nat.Primes, ∑ v, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * c v ≤
      A.prime_subspace_weight ℓ (binary_monomial_row ((Q : ℤ), (1 : ℤ)) e) (E.map_111 e) := fun ℓ => by
    rw [DenseRationalPlaceSystem.matrix_weight_eq_to_real]
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin ℓ)).1 (hτ ℓ)
  have exh_100 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h2 : ∀ v, Real.log Q ≤ ∑ ℓ ∈ s, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * Real.log ℓ := by
    intro v
    rw [PrimeMatrixConstructions.sum_log_mul_factorization_eq_log (s := s) (u := E.u v ((Q : ℤ), (1 : ℤ))) (fun ℓ hℓ => by
      rw [hs, Finset.mem_biUnion]
      exact ⟨v, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hℓ⟩)]
    rw [translation_eval E hg Q v]
    apply Real.log_le_log (by exact_mod_cast hQ)
    push_cast
    rw [abs_of_nonneg (by positivity)]
    linarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ (v : ℕ))]
  calc Real.log Q * (Fin_101.eta_100 (E.map_product_le_add_degree_1 e e) - Fin_101.eta_100 (E.map_111 e)) = ∑ v, c v * Real.log Q := by
        rw [← hcs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => mul_comm _ _
    _ ≤ ∑ v, c v * ∑ ℓ ∈ s, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * Real.log ℓ :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h2 v) (hc0 v)
    _ = ∑ ℓ ∈ s, Real.log ℓ * ∑ v, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * c v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ ℓ ∈ s, Real.log ℓ * A.prime_subspace_weight ℓ (binary_monomial_row ((Q : ℤ), (1 : ℤ)) e) (E.map_111 e) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h1 ℓ) (exh_100 ℓ)

theorem integral_bound_mono_1 {m m' : ℕ} (hm : 1 ≤ m) (h : m ≤ m') : scaled_observable_preserves_invariant_tensors m ≤ scaled_observable_preserves_invariant_tensors m' := by
  unfold scaled_observable_preserves_invariant_tensors
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmm : (m : ℝ) ≤ m' := by exact_mod_cast h
  have hl : Real.log (2 * m) ≤ Real.log (2 * m') := Real.log_le_log (by positivity) (by linarith)
  have hlo_200 : 0 ≤ Real.log (2 * m) := Real.log_nonneg (by linarith)
  exact mul_le_mul hmm hl hlo_200 (by linarith)

theorem successor_coefficient_bound (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) {j : ℕ}
    (hj : j < 2 * E.arithmetic_compatibility_of_three_comparisons) :
    d.deg (E.map_111 (j + 1)) - d.deg (E.map_111 j) - Real.log Q * (E.toData_1.model_at_level (j + 1)).coefficient_bound_of_algebraic_independence -
        5 * scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons + 1) ≤ d.deg ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin ((Q : ℤ), (1 : ℤ)))).step (E.arithmetic_compatibility_of_three_comparisons - j)) := by
  have hc : IsCoprime ((Q : ℤ), (1 : ℤ)).1 ((Q : ℤ), (1 : ℤ)).2 := isCoprime_one_right
  have hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin ((Q : ℤ), (1 : ℤ))) := polynomial_point_condition.uniform_criterion_of_avoiding_integers E hg hQ
  obtain ⟨s, hs⟩ := translation_rank_difference E d hg hQ (e := j + 1) (by omega) (by omega)
  have h := witt_level_representation_bound d E hc hp hj s
  rw [adjoint_generation_succ E hp j, height_nat_one hQ] at h
  have h3 := diagonal_degree_ratio_bound E (j + 1)
  have h4 := degree_filtration_add_adjoint E j
  have hm : scaled_observable_preserves_invariant_tensors (2 * j + 1) ≤ scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons + 1) := integral_bound_mono_1 (by omega) (by omega)
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have h5 := mul_le_mul_of_nonneg_left h3 hL
  push_cast at h5 h
  nlinarith

theorem coordinate_index_eq_succ {j : ℕ} {a : ℝ} (ha : a ∈ Set.Ioc ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j - 1) (E.arithmetic_compatibility_of_three_comparisons - j)) :
    E.toData_1.exists_common_coordinate_indexing a = j + 1 := by
  have hc : ⌈a⌉ = (E.arithmetic_compatibility_of_three_comparisons : ℤ) - j := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [ha.1, ha.2]
  simp only [weighted_atlas_transform.Data_1.exists_common_coordinate_indexing, hc]
  omega

theorem sum_integrals_le_coefficient_bound : ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (E.toData_1.model_at_level (j + 1)).coefficient_bound_of_algebraic_independence ≤ E.exi_107.coefficient_bound_of_algebraic_independence := by
  set f : ℝ → ℝ := fun a => (E.exi_107.step a).coefficient_bound_of_algebraic_independence with hf
  have eq_zero_of_rat_mul_integral : ∀ a, 0 ≤ f a := fun a => weighted_atlas_transform.SaturatedSiegelFamilyData.algebraic_independence_coefficient_bound_nonneg _
  have hint : Integrable f := weighted_atlas_transform.PolynomialIntegrals_3.integrable_step_coefficient E.exi_107
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j - 1) (E.arithmetic_compatibility_of_three_comparisons - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    simp only [hs, Set.mem_Ioc] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have com_102 : ∀ j, ∫ a in s j, f a = (E.toData_1.model_at_level (j + 1)).coefficient_bound_of_algebraic_independence := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (E.toData_1.model_at_level (j + 1)).coefficient_bound_of_algebraic_independence)
      (fun a ha => by simp only [hf]; rw [show E.exi_107.step a = E.toData_1.model_at_level (E.toData_1.exists_common_coordinate_indexing a) from rfl,
        coordinate_index_eq_succ E ha])]
    simp [setIntegral_const, Real.volume_real_Ioc]
  calc ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (E.toData_1.model_at_level (j + 1)).coefficient_bound_of_algebraic_independence
      = ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), ∫ a in s j, f a := Finset.sum_congr rfl fun j _ => (com_102 j).symm
    _ = ∫ a in ⋃ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), s j, f a :=
        (integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn).symm
    _ ≤ ∫ a, f a := setIntegral_le_integral hint (Filter.Eventually.of_forall eq_zero_of_rat_mul_integral)
    _ = E.exi_107.coefficient_bound_of_algebraic_independence := rfl

end IntegrableFunctions_5

theorem uniform_translation_box_bound {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} (hA : d.UniformBoxBounds 2000) {k : ℕ} (E : DenseRationalPlaceSystem.IntegralUnimodularTuple A k)
    {R Q : ℕ} (hk : 1 ≤ k) (hR1 : 1 ≤ R) (hQ : 1 ≤ Q) (hR : ∀ v, E.R v = R) (hH : E.H = k)
    (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : ℤ); 0, 1]) :
    d.D (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (∑ v, matrix_family_bilinear_form (E.z v) (E.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (-((v : ℕ) : ℤ), 1))) -
        isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))) ^ 2) +
      2000 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Real.log (4 * (k : ℝ) ^ 2 * R) := by
  classical
  set p : ℤ × ℤ := ((Q : ℤ), (1 : ℤ)) with h_loc_5588
  have hc : IsCoprime p.1 p.2 := isCoprime_one_right
  have hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p) := polynomial_point_condition.uniform_criterion_of_avoiding_integers E hg hQ
  have h_loc_4634 : E.arithmetic_compatibility_of_three_comparisons = k * R := by
    simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h_le_1916 : 1 ≤ E.arithmetic_compatibility_of_three_comparisons := by rw [h_loc_4634]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have hD := IntegrableFunctions_5.filtration_step_of_adjoined_constants d E hc hp
  have hsum : ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), -d.deg ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) ≤
      ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (-(d.deg (E.map_111 (j + 1)) - d.deg (E.map_111 j)) +
        Real.log Q * (E.toData_1.model_at_level (j + 1)).coefficient_bound_of_algebraic_independence + 5 * scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons + 1)) :=
    Finset.sum_le_sum fun j hj => by
      have := IntegrableFunctions_5.successor_coefficient_bound d E hg hQ (Finset.mem_range.1 hj)
      linarith
  have h_mem_1115 : ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (d.deg (E.map_111 (j + 1)) - d.deg (E.map_111 j)) =
      d.deg (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) - d.deg (E.map_111 0) := Finset.sum_range_sub (fun j => d.deg (E.map_111 j)) _
  have hrhs : ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (-(d.deg (E.map_111 (j + 1)) - d.deg (E.map_111 j)) +
        Real.log Q * (E.toData_1.model_at_level (j + 1)).coefficient_bound_of_algebraic_independence + 5 * scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons + 1)) =
      -(d.deg (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) - d.deg (E.map_111 0)) +
        Real.log Q * ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (E.toData_1.model_at_level (j + 1)).coefficient_bound_of_algebraic_independence +
        ((2 * E.arithmetic_compatibility_of_three_comparisons : ℕ) : ℝ) * (5 * scaled_observable_preserves_invariant_tensors (4 * E.arithmetic_compatibility_of_three_comparisons + 1)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, h_mem_1115, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hrhs, ← hD] at hsum
  have hΓ := IntegrableFunctions_5.degree_filtration_lower_bound d E h_le_1916
  rw [Finset.sum_neg_distrib] at hΓ
  have h_le_6979 := IntegrableFunctions_5.degree_filtration_zero d E
  have con_105 := IntegrableFunctions_5.sum_integrals_le_coefficient_bound E
  have h_le_3798 := IntegrableFunctions_5.coefficient_bound_le_of_transcendental E (p := eventually_bounded_family_relation_of_mem_adjoin p) hp.1
  rw [E.toData_1.fiber_value_eq_of_criterion hp] at h_le_3798
  have ind_103 : ∀ v, (-(E.g v 0 1), E.g v 0 0) = eventually_bounded_family_relation_of_mem_adjoin (-((v : ℕ) : ℤ), 1) := fun v => by
    simp [E.cast v, hg v, cast_int_matrix, eventually_bounded_family_relation_of_mem_adjoin]
  simp only [ind_103] at h_le_3798
  have h_loc_15008 := PrimeMatrixConstructions.sum_log_bounds_le E.arithmetic_compatibility_of_three_comparisons
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_loc_20691 : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have h_loc_10317 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := by exact_mod_cast h_loc_4634
  have h_loc_2273 : (E.H : ℝ) = k := by exact_mod_cast hH
  have h_le_4077 : 0 ≤ Real.log (4 * (k : ℝ) ^ 2 * R) := Real.log_nonneg (by nlinarith)
  have h_le_7367 : Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [h_loc_2273, h_loc_10317]; exact Real.log_le_log (by positivity) (by nlinarith)
  have h_le_7457 : Real.log (2 * E.arithmetic_compatibility_of_three_comparisons) ≤ Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [h_loc_10317]; exact Real.log_le_log (by positivity) (by nlinarith)
  have hcast : ((2 * E.arithmetic_compatibility_of_three_comparisons : ℕ) : ℝ) = 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) := by push_cast; ring
  rw [hcast] at h_loc_15008 hsum
  have prime_measure_eq_4 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  have hsq : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by rw [h_loc_10317]; ring
  have hA : 90 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤
      90 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [← hsq]; exact mul_le_mul_of_nonneg_left h_le_7367 (by positivity)
  have hB : 200 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.arithmetic_compatibility_of_three_comparisons) ≤
      200 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [← hsq]; exact mul_le_mul_of_nonneg_left h_le_7457 (by positivity)
  have hC : 290 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (4 * (k : ℝ) ^ 2 * R) ≤
      2000 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Real.log (4 * (k : ℝ) ^ 2 * R) := by
    have : 290 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) ≤ 2000 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 := by
      have h_le_389 : 0 ≤ (R : ℝ) ^ 2 := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right this h_le_4077
  have h_loc_16965 := mul_le_mul_of_nonneg_left (con_105.trans h_le_3798) hL
  rw [h_le_6979] at hsum
  linarith

end com_125
