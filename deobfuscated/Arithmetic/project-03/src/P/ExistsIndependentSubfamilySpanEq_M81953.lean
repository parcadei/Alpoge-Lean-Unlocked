module
public import P.PrimeFamilyCompatibility_M64160
public import P.FiberEntropyFormula_M90936
public import P.ComponentSizeMono_M72173
public import P.ValuationExponentMul_M24412
public import P.ComponentSizeEqFilterRatio_M90108
public import P.HomCongruenceOfTraceNondegenerate_M95083
public import P.ReindexedWeightNonneg_M43052
public import P.FilteredProductExpectationLe_M95679
public import P.CardLeTwiceCardFilter_M44599
public import P.AdicApproximationLocalBound_M99423
public import P.ProductMeasureFst_M14702
public import P.JointInformationSwapLeft_M14653
public import P.LocalPrimeEstimate_M60159
public import P.JointInformationSwapLeft_M65215

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1
open Finset NumberField IsDedekindDomain power_series_derivative_condition HeightOneBalls
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private lemma adic_lifting_reindex {Ω γ : Type} (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (W : Ω → γ) : (μ.nonempty_limit_model_reindex W).adic_lifting_property := by
  refine ⟨DedekindNumberRing_2.reindexed_weight_nonneg μ hμ W, ?_⟩
  have h := FiniteRealSums.component_size_reindex μ W hμ fun _ => True
  simp only [AdicLiftingConditions.analytic_component_size, filter_true] at h
  rw [h]
  exact hμ.2

private lemma valuation_neighborhood_eq_of_sub_mem (q : HeightOneSpectrum (𝓞 K)) {k : ℤ} {x y : K}
    (h : x - y ∈ valuation_subgroup q k) : prime_valuation_neighborhood q k x = prime_valuation_neighborhood q k y := by
  ext z
  constructor
  · intro hz
    change z - y ∈ valuation_subgroup q k
    have := (valuation_subgroup q k).add_mem (show z - x ∈ valuation_subgroup q k from hz) h
    rwa [sub_add_sub_cancel] at this
  · intro hz
    change z - x ∈ valuation_subgroup q k
    have := (valuation_subgroup q k).sub_mem (show z - y ∈ valuation_subgroup q k from hz) h
    rwa [sub_sub_sub_cancel_right] at this

private lemma mem_prime_valuation_neighborhood_self (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x : K) : x ∈ prime_valuation_neighborhood q k x := by
  change x - x ∈ valuation_subgroup q k
  rw [sub_self]
  exact (valuation_subgroup q k).zero_mem

private def exists_independent_subfamily_span_eq {X : Type} [Zero X] (s : Set X) : X := if h : s.Nonempty then h.some else 0

private lemma span_witness_mem_valuation_gap {X : Type} [Zero X] {s : Set X} (h : s.Nonempty) : exists_independent_subfamily_span_eq s ∈ s := by
  simp only [exists_independent_subfamily_span_eq, h, ↓reduceDIte]
  exact h.some_mem

private def prime_level_slice (q : HeightOneSpectrum (𝓞 K)) (Δ : ℕ) (v : ℤ × Set K × Set K × Set K × Set K) : ℤ × Set K :=
  (v.1, prime_valuation_neighborhood q (lift Δ + v.1) ((exists_independent_subfamily_span_eq v.2.2.1 - exists_independent_subfamily_span_eq v.2.1) / (exists_independent_subfamily_span_eq v.2.2.2.1 - exists_independent_subfamily_span_eq v.2.2.2.2)))

private lemma valuation_product_support_bound {P : Finset (HeightOneSpectrum (𝓞 K))} {B C : Finset K} {σ : RationalShadowApproximation K}
    (h_loc_13934 : (0 : K) ∉ C) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ)
    {x : (K × K × K) × (K × K × K)}
    (hx : x ∈ ((σ.exists_computable_theta_level B C).nonempty_limit_model_reindex fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1)).supp)
    (hG : x.1.1 - x.2.1 ∉ valuation_subgroup q (σ.n q + 1)) :
    prime_level_slice q Δ (hom_congruence_of_trace_nondegenerate q m Δ x.1.2.2, prime_valuation_neighborhood q (σ.n q + lift Δ + hom_congruence_of_trace_nondegenerate q m Δ x.1.2.2) (x.1.1 * x.1.2.2),
        prime_valuation_neighborhood q (σ.n q + lift Δ + hom_congruence_of_trace_nondegenerate q m Δ x.1.2.2) (x.2.1 * x.1.2.2),
        prime_valuation_neighborhood q (σ.n q + lift Δ) x.1.2.1, prime_valuation_neighborhood q (σ.n q + lift Δ) x.2.2.1) =
      (hom_congruence_of_trace_nondegenerate q m Δ x.1.2.2, prime_valuation_neighborhood q (lift Δ + hom_congruence_of_trace_nondegenerate q m Δ x.1.2.2) x.1.2.2) := by
  obtain ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ := x
  simp only [AdicLiftingConditions.nonempty_limit_model_reindex, RationalShadowApproximation.exists_computable_theta_level, AdicLiftingConditions.exists_uniform_eventual_bound, mem_filter, mem_product, Prod.mk.injEq] at hx
  obtain ⟨⟨⟨-, -, hc⟩, -⟩, hsum, hres⟩ := hx
  simp only at hG ⊢
  have hc0 : c ≠ 0 := fun h => h_loc_13934 (h ▸ hc)
  have h_loc_5683 : a - a' ∈ valuation_subgroup q (σ.n q) := (residue_eq_iff_sub_mem_1 q σ.n a a' hq).1 (congrFun hres q)
  have ht : a' - a ≠ 0 := by
    intro h
    apply hG
    rw [sub_eq_zero.1 h, sub_self]
    exact (valuation_subgroup q _).zero_mem
  have hn : valuation_pow_degree_le_of_total_degree_le q (a' - a) = σ.n q := by
    rw [valuation_sub_comm]
    rcases h_loc_5683 with h | h
    · exact absurd (by rw [h]; exact (valuation_subgroup q _).zero_mem) hG
    · by_contra eva_108
      exact hG (Or.inr (by omega))
  have hlift : 1 ≤ lift Δ := by unfold lift analytic_coordinates_of_denominator_ne_zero; omega
  have he := trace_congruence_le_exponent q m hΔ c
  set e := hom_congruence_of_trace_nondegenerate q m Δ c
  set k := σ.n q + lift Δ
  have hY := span_witness_mem_valuation_gap ⟨b, mem_prime_valuation_neighborhood_self q k b⟩
  have hY' := span_witness_mem_valuation_gap ⟨b', mem_prime_valuation_neighborhood_self q k b'⟩
  have hX := span_witness_mem_valuation_gap ⟨a * c, mem_prime_valuation_neighborhood_self q (k + e) (a * c)⟩
  have hX' := span_witness_mem_valuation_gap ⟨a' * c, mem_prime_valuation_neighborhood_self q (k + e) (a' * c)⟩
  have ht₀ : (exists_independent_subfamily_span_eq (prime_valuation_neighborhood q k b) - exists_independent_subfamily_span_eq (prime_valuation_neighborhood q k b')) - (a' - a) ∈ valuation_subgroup q (σ.n q + lift Δ) := by
    have h1 : (exists_independent_subfamily_span_eq (prime_valuation_neighborhood q k b) - exists_independent_subfamily_span_eq (prime_valuation_neighborhood q k b')) - (a' - a) =
        (exists_independent_subfamily_span_eq (prime_valuation_neighborhood q k b) - b) - (exists_independent_subfamily_span_eq (prime_valuation_neighborhood q k b') - b') + ((a + b) - (a' + b')) := by ring
    rw [h1, hsum, sub_self, add_zero]
    exact (valuation_subgroup q k).sub_mem hY hY'
  have h_mem_1062 : (exists_independent_subfamily_span_eq (prime_valuation_neighborhood q (k + e) (a' * c)) - exists_independent_subfamily_span_eq (prime_valuation_neighborhood q (k + e) (a * c))) - (a' - a) * c ∈
      valuation_subgroup q (σ.n q + lift Δ + e) := by
    have h1 : (exists_independent_subfamily_span_eq (prime_valuation_neighborhood q (k + e) (a' * c)) - exists_independent_subfamily_span_eq (prime_valuation_neighborhood q (k + e) (a * c))) - (a' - a) * c =
        (exists_independent_subfamily_span_eq (prime_valuation_neighborhood q (k + e) (a' * c)) - a' * c) - (exists_independent_subfamily_span_eq (prime_valuation_neighborhood q (k + e) (a * c)) - a * c) := by ring
    rw [h1]
    exact (valuation_subgroup q (k + e)).sub_mem hX' hX
  have hmem := quotient_sub_mem_valuation_subgroup q ht hn hlift hc0 he ht₀ h_mem_1062
  simp only [prime_level_slice, Prod.mk.injEq, true_and]
  refine valuation_neighborhood_eq_of_sub_mem q ?_
  have := (valuation_subgroup q (lift Δ + e)).neg_mem hmem
  rwa [neg_sub] at this

private theorem adic_approximation_global_bound (hE : number_field_arithmetic_condition_2) (hC' : prediction_mass_lower_bound) {ε κ padic_subfield h_loc_12850 : ℝ} (hκ : 0 < κ) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : RationalShadowApproximation K} (hB : B.Nonempty)
    (hC : C.Nonempty) (h_loc_13934 : (0 : K) ∉ C) (hst : σ.approximation_threshold P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ)
    (h1 : κ < ((σ.exists_computable_theta_level B C).nonempty_limit_model_reindex fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1)).analytic_component_size
      fun p => p.1.1 - p.2.1 ∉ valuation_subgroup q (σ.n q + 1))
    (hy : (σ.exists_computable_theta_level B C).joint_information (fun ω => prime_valuation_neighborhood q (σ.n q + lift Δ) ω.2.1) (fun ω => exists_surjective_residue_map_1 P σ.n ω.2.1) ≤ padic_subfield)
    (hξ : (σ.exists_computable_theta_level B C).joint_information
      (fun ω => (hom_congruence_of_trace_nondegenerate q m Δ ω.2.2, prime_valuation_neighborhood q (σ.n q + lift Δ + hom_congruence_of_trace_nondegenerate q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ h_loc_12850) :
    (κ / 8 * Real.exp (-8 * (2 * padic_subfield + 2 * h_loc_12850) / κ)) ^ 2 ≤ σ.prime_weight_error B C q Δ R₀ := by
  have hμ := DedekindNumberRing_2.adic_lifting_of_nonempty hst.1.2.1 hB hC
  have hν := adic_lifting_reindex (σ.exists_computable_theta_level B C) hμ fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1)
  have submodule_criterion_eq := NumberFieldPrimeIdeal.shadow_prime_threshold hB hC hst q (σ.n q + 1) h1
  have h5 := NumberRingDedekind.adic_approximation_local_bound hE hB hC hst m hy hξ
  obtain ⟨τ, hτ⟩ := hC' _ _ _ (fun x => x.1.1 - x.2.1 ∉ valuation_subgroup q (σ.n q + 1) ∧ R₀ ≤ σ.reindex_sum_matrix C x.1.1 x.1.2.2) _ _ hν
    (by positivity : (0 : ℝ) < κ / 4) h5 submodule_criterion_eq
  have h_loc_11797 : κ / 4 / 2 * Real.exp (-2 * (2 * padic_subfield + 2 * h_loc_12850) / (κ / 4)) =
      κ / 8 * Real.exp (-8 * (2 * padic_subfield + 2 * h_loc_12850) / κ) := by
    congr 1
    · ring
    · congr 1; field_simp; ring
  rw [h_loc_11797] at hτ
  have abv_100 : κ / 8 * Real.exp (-8 * (2 * padic_subfield + 2 * h_loc_12850) / κ) ≤ (σ.exists_computable_theta_level B C).analytic_component_size fun ω =>
      (hom_congruence_of_trace_nondegenerate q m Δ ω.2.2, prime_valuation_neighborhood q (lift Δ + hom_congruence_of_trace_nondegenerate q m Δ ω.2.2) ω.2.2) =
        prime_level_slice q Δ (τ (Quotient.mk σ.F (ω.1, ω.2.2), exists_surjective_residue_map_1 P σ.n ω.2.1)) ∧ R₀ ≤ σ.reindex_sum_matrix C ω.1 ω.2.2 := by
    rw [← FiniteRealSums.component_size_reindex (σ.exists_computable_theta_level B C) (fun ω => (ω.1 + ω.2.1, exists_surjective_residue_map_1 P σ.n ω.1)) hμ]
    refine hτ.trans (DedekindNumberRing_2.component_size_mono _ hν.1 fun x hx hx' => ?_)
    obtain ⟨⟨differential_eq, hrx⟩, hT⟩ := hx'
    refine ⟨?_, hrx⟩
    rw [← hT]
    exact (valuation_product_support_bound h_loc_13934 hq hΔ m hx differential_eq).symm
  obtain ⟨b₀, -, hb⟩ := FinsetImage.filtered_product_expectation_le σ.A' B C hB fun a b c =>
    (hom_congruence_of_trace_nondegenerate q m Δ c, prime_valuation_neighborhood q (lift Δ + hom_congruence_of_trace_nondegenerate q m Δ c) c) =
      prime_level_slice q Δ (τ (Quotient.mk σ.F (a, c), exists_surjective_residue_map_1 P σ.n b)) ∧ R₀ ≤ σ.reindex_sum_matrix C a c
  exact DedekindNumberRing_2.normalized_gap_valuation_estimate hB hC h_loc_13934 hst.1 q hΔ m R₀
    (fun f => prime_level_slice q Δ (τ (f, exists_surjective_residue_map_1 P σ.n b₀))) (by positivity) (abv_100.trans hb)

end Corollaries_1.SumProduct_1

namespace Corollaries_1.SumProduct_1.ExplicitConstantsForm_1
open Finset NumberField IsDedekindDomain
open scoped Classical

theorem height_constant_bounds (t : ℕ) (ht : (1 : ℝ) ≤ t) :
    0 ≤ DedekindArithmetic_6.height_bound_constant t ∧ DedekindArithmetic_6.height_bound_constant t ≤ 7 * t := by
  unfold DedekindArithmetic_6.height_bound_constant
  have h1 : 0 ≤ Real.log (2 + 3 * (t : ℝ)) := Real.log_nonneg (by linarith)
  have h2 : Real.log (2 + 3 * (t : ℝ)) ≤ 2 + 3 * t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  constructor <;> linarith

theorem exponential_saving_lower_bound (t : ℕ) (ε : ℝ) (hgt_100 : 1 ≤ ε * t) :
    1 / (4 * t) * Real.exp (-(84 * (t : ℝ) ^ 3)) ≤ AdicSumProduct.height_error_constant ε (1 / t) t := by
  have exc_101 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have ht : (1 : ℝ) ≤ t := by
    have height_comparison_of_auxiliary_hypotheses : t ≠ 0 := by
      rintro rfl
      norm_num at hgt_100
    exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr height_comparison_of_auxiliary_hypotheses)
  have hinv : 1 / ε ≤ t := by rw [div_le_iff₀ hε]; linarith
  obtain ⟨h_lt_325, padic_lie_comparison_2⟩ := height_constant_bounds t ht
  have h_loc_2546 : AdicSumProduct.height_bound_constant t = DedekindArithmetic_6.height_bound_constant t := rfl
  have hbc : AdicSumProduct.epsilon_threshold ε t ≤ 21 * (t : ℝ) ^ 2 := by
    unfold AdicSumProduct.epsilon_threshold
    rw [h_loc_2546]
    have h1 : 2 * DedekindArithmetic_6.height_bound_constant t / ε ≤ 2 * DedekindArithmetic_6.height_bound_constant t * t := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by linarith)
    have h2 : DedekindArithmetic_6.height_bound_constant t * t ≤ 7 * t * t := mul_le_mul_of_nonneg_right padic_lie_comparison_2 exc_101
    nlinarith
  unfold AdicSumProduct.height_error_constant
  have e : -4 * AdicSumProduct.epsilon_threshold ε t / (1 / (t : ℝ)) = -(4 * t * AdicSumProduct.epsilon_threshold ε t) := by
    field_simp
  have e2 : 1 / (4 * (t : ℝ)) = 1 / t / 4 := by ring
  rw [e, e2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have h3 := mul_le_mul_of_nonneg_left hbc (by positivity : (0 : ℝ) ≤ 4 * t)
  nlinarith

theorem combined_height_constant_bound (t : ℕ) (ε κ : ℝ) (hgt_100 : 1 ≤ ε * t) (h_loc_10452 : 1 ≤ κ * t) :
    1 / (2 : ℝ) ^ 2 ^ (200 * t ^ 3) ≤
      (κ / 8 * Real.exp (-8 * (2 * (2 * Real.log 2 / (ε * AdicSumProduct.height_error_constant ε (1 / t) t)) + 2 *
          (DedekindArithmetic_6.height_bound_constant t +
        (DedekindArithmetic_6.height_bound_constant t + 2 * Real.log 2 / (ε * AdicSumProduct.height_error_constant ε
            (1 / t) t)) / ε)) / κ)) ^ 2 := by
  have exc_101 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hκ : 0 < κ := by
    rcases lt_or_ge 0 κ with h | h
    · exact h
    · nlinarith
  have height_comparison_of_auxiliary_hypotheses : t ≠ 0 := by
    rintro rfl
    norm_num at hgt_100
  have h_le_5820 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr height_comparison_of_auxiliary_hypotheses
  have ht : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr h_le_5820
  have h_le_525 : 1 / ε ≤ t := by rw [div_le_iff₀ hε]; linarith
  have h_le_4279 : 1 / κ ≤ t := by rw [div_le_iff₀ hκ]; linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (84 * (t : ℝ) ^ 3) := ⟨_, rfl⟩
  have number_field_polynomial_4 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by positivity)
  have hs := exponential_saving_lower_bound t ε hgt_100
  have h_loc_4104 : Real.exp (-(84 * (t : ℝ) ^ 3)) = 1 / E := by rw [hE, Real.exp_neg, one_div]
  rw [h_loc_4104] at hs
  set sF := AdicSumProduct.height_error_constant ε (1 / t) t with hsF
  set L := DedekindArithmetic_6.height_bound_constant t with hL
  obtain ⟨h_lt_325, padic_lie_comparison_2⟩ := height_constant_bounds t ht
  have hs0 : 0 < 1 / (4 * t) * (1 / E) := by positivity
  have h_ne_zero_619 : 0 < sF := lt_of_lt_of_le hs0 hs
  have exc_100 := Real.log_two_gt_d9
  have h_loc_11107 := Real.log_two_lt_d9
  set padic_subfield := 2 * Real.log 2 / (ε * sF) with h_le_8499
  have h_le_3559 : 0 ≤ padic_subfield := div_nonneg (by linarith) (by positivity)
  have h_le_795 : padic_subfield ≤ 8 * (t : ℝ) ^ 2 * E := by
    have hden : 1 / (4 * (t : ℝ) ^ 2 * E) ≤ ε * sF := by
      have h1 : 1 / (t : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
      calc 1 / (4 * (t : ℝ) ^ 2 * E) = 1 / t * (1 / (4 * t) * (1 / E)) := by field_simp
        _ ≤ ε * sF := mul_le_mul h1 hs hs0.le hε.le
    have bounded_field_representation_one : 1 ≤ 4 * (t : ℝ) ^ 2 * E * (ε * sF) := by
      rw [div_le_iff₀ (by positivity)] at hden
      linarith
    rw [h_le_8499, div_le_iff₀ (by positivity)]
    nlinarith
  have h_le_1716 : (L + padic_subfield) / ε ≤ (7 * t + 8 * (t : ℝ) ^ 2 * E) * t := by
    calc (L + padic_subfield) / ε = (L + padic_subfield) * (1 / ε) := by ring
      _ ≤ (L + padic_subfield) * t := mul_le_mul_of_nonneg_left    h_le_525 (by linarith)
      _ ≤ (7 * t + 8 * (t : ℝ) ^ 2 * E) * t := mul_le_mul_of_nonneg_right (by linarith) exc_101
  have h_le_1221 : 0 ≤ (L + padic_subfield) / ε := div_nonneg (by linarith) hε.le
  have height_pair_one : (t : ℝ) ≤ (t : ℝ) ^ 3 := le_self_pow₀ ht (by norm_num)
  have height_affine_pair_le : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 3 := pow_le_pow_right₀ ht (by norm_num)
  have analytic_estimate_of_local_bounds : (t : ℝ) ≤ (t : ℝ) ^ 4 := le_self_pow₀ ht (by norm_num)
  have complex_derivative_eq : (t : ℝ) ^ 3 ≤ (t : ℝ) ^ 3 * E := le_mul_of_one_le_right (by positivity) number_field_polynomial_4
  have hA2 : (t : ℝ) ^ 2 * E ≤ (t : ℝ) ^ 3 * E := mul_le_mul_of_nonneg_right height_affine_pair_le (by linarith)
  set X := 2 * padic_subfield + 2 * (L + (L + padic_subfield) / ε) with hX
  have h_loc_24386 : 0 ≤ X := by rw [hX]; linarith
  have h_le_8419 : X ≤ 60 * (t : ℝ) ^ 3 * E := by
    have h1 : (7 * t + 8 * (t : ℝ) ^ 2 * E) * t = 7 * (t : ℝ) ^ 2 + 8 * ((t : ℝ) ^ 3 * E) := by ring
    rw [hX]
    nlinarith
  have double_block_equiv_1 : E ≤ (2 : ℝ) ^ (122 * t ^ 3) := by
    have e : (2 : ℝ) ^ (122 * t ^ 3) = Real.exp (((122 * t ^ 3 : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hE, e, Real.exp_le_exp]
    push_cast
    have : (0 : ℝ) ≤ (t : ℝ) ^ 3 := by positivity
    nlinarith
  have log_height_nat_cast_le_finrank_mul : 2048 * t ^ 4 * 2 ^ (122 * t ^ 3) ≤ 2 ^ (200 * t ^ 3) := by
    have h4 : t ^ 4 ≤ 2 ^ (4 * t) := by
      rw [pow_mul', ]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4
    have h3 : t ≤ t ^ 3 := Nat.le_self_pow (by norm_num) t
    have h31 : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ h_le_5820
    calc 2048 * t ^ 4 * 2 ^ (122 * t ^ 3) ≤ 2 ^ 11 * 2 ^ (4 * t) * 2 ^ (122 * t ^ 3) := by
          gcongr
          norm_num
      _ = 2 ^ (11 + 4 * t + 122 * t ^ 3) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ (200 * t ^ 3) := Nat.pow_le_pow_right (by norm_num) (by linarith)
  have h_loc_17422 : (2048 : ℝ) * (t : ℝ) ^ 4 * 2 ^ (122 * t ^ 3) ≤ (2 : ℝ) ^ (200 * t ^ 3) := by exact_mod_cast log_height_nat_cast_le_finrank_mul
  have hP : (0 : ℝ) ≤ (2 : ℝ) ^ (200 * t ^ 3) := by positivity
  have key : 16 * (t : ℝ) + 16 * t * X ≤ (2 : ℝ) ^ (200 * t ^ 3) * Real.log 2 := by
    have hX' : 16 * (t : ℝ) * X ≤ 16 * t * (60 * (t : ℝ) ^ 3 * E) := mul_le_mul_of_nonneg_left h_le_8419 (by positivity)
    have hT : (t : ℝ) ≤ (t : ℝ) ^ 4 * E := analytic_estimate_of_local_bounds.trans (le_mul_of_one_le_right (by positivity) number_field_polynomial_4)
    have hB : (t : ℝ) ^ 4 * E ≤ (t : ℝ) ^ 4 * 2 ^ (122 * t ^ 3) := mul_le_mul_of_nonneg_left double_block_equiv_1 (by positivity)
    have e : 16 * (t : ℝ) * (60 * (t : ℝ) ^ 3 * E) = 960 * ((t : ℝ) ^ 4 * E) := by ring
    nlinarith
  have hy : Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ≤ κ / 8 * Real.exp (-8 * X / κ) := by
    have h1 : 1 / (8 * (t : ℝ)) ≤ κ / 8 := by
      have : 1 / (t : ℝ) ≤ κ := by rw [div_le_iff₀ (by linarith)]; linarith
      calc 1 / (8 * (t : ℝ)) = 1 / t / 8 := by ring
        _ ≤ κ / 8 := by gcongr
    have h2 : -(8 * t * X) ≤ -8 * X / κ := by
      have : 8 * X * (1 / κ) ≤ 8 * X * t := mul_le_mul_of_nonneg_left h_le_4279 (by linarith)
      have e : -8 * X / κ = -(8 * X * (1 / κ)) := by ring
      rw [e]
      linarith
    have h3 : Real.exp (-(8 * (t : ℝ))) ≤ 1 / (8 * t) := by
      rw [Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have := Real.add_one_le_exp (8 * (t : ℝ))
      linarith
    calc Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ≤ Real.exp (-(8 * (t : ℝ)) + -(8 * t * X)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-(8 * (t : ℝ))) * Real.exp (-(8 * t * X)) := Real.exp_add _ _
      _ ≤ κ / 8 * Real.exp (-8 * X / κ) :=
          mul_le_mul (h3.trans h1) (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity)
  have e1 : (1 : ℝ) / 2 ^ 2 ^ (200 * t ^ 3) = Real.exp (-(((2 ^ (200 * t ^ 3) : ℕ) : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
  have e2 : ((2 ^ (200 * t ^ 3) : ℕ) : ℝ) = (2 : ℝ) ^ (200 * t ^ 3) := by push_cast; ring
  have spe_100 : Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2)) =
      Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e1, e2, spe_100]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hy 2

theorem dedekind_bound_condition_holds : dedekind_bound_condition_8 := by
  intro t ε κ hgt_100 h_loc_10452 hA R₀ K _ _ P A B C σ hB hC h_loc_13934 hst q hq Δ m aev_102
  have hE : number_field_arithmetic_condition_2 := dedekind_field_condition_holds_3
  have hC' : prediction_mass_lower_bound := dedekind_estimate_2 dedekind_field_condition_holds_3
  have exc_101 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hκ : 0 < κ := by
    rcases lt_or_ge 0 κ with h | h
    · exact h
    · nlinarith
  have height_comparison_of_auxiliary_hypotheses : t ≠ 0 := by
    rintro rfl
    norm_num at hgt_100
  have hK₁ : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero height_comparison_of_auxiliary_hypotheses
  have hκ₁ : (0 : ℝ) < 1 / t := by positivity
  set padic_subfield := 2 * Real.log 2 / (ε * AdicSumProduct.height_error_constant ε (1 / t) t) with h_le_8499
  set h_loc_12850 := DedekindArithmetic_6.height_bound_constant t + (DedekindArithmetic_6.height_bound_constant t + padic_subfield) / ε with h_le_1716
  have h_loc_17231 : q ∈ P := (mem_filter.1 hq).1
  have h1 := uniform_positive_lower_bound.NumberFieldDedekindDomain_1.shadow_estimate_at_prime hA hB hC hst h_loc_17231
  obtain ⟨x₀, hx₀⟩ := AdicSumProduct.rational_shadow_bound hE hC' hε hκ₁ hK₁ hB hC h_loc_13934 hst h_loc_17231 aev_102
  have hpos : 0 < AdicSumProduct.height_error_constant ε (1 / t) t := by
    unfold AdicSumProduct.height_error_constant; positivity
  have hy := NumberFieldIdealFactorization.local_prime_estimate hE hε hpos hB hC hst h_loc_17231 aev_102.1 x₀ hx₀
  have hξ := DedekindArithmetic_6.dedekind_nonzero_set_estimate hE hε hK₁ hB hC h_loc_13934 hst h_loc_17231 aev_102 hy
  exact (combined_height_constant_bound t ε κ hgt_100 h_loc_10452).trans (adic_approximation_global_bound hE hC' hκ hB hC h_loc_13934 hst h_loc_17231 aev_102.1 m h1 hy hξ)


end Corollaries_1.SumProduct_1.ExplicitConstantsForm_1
