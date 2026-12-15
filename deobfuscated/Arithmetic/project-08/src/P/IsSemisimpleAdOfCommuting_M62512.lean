module

public import P.ValuationBoundOfLogGap_M16449
import P.ValuationCoePosOfNeZero_M39996
import P.ExistsAdmissibleScaleIndex_M87873
import P.ExistsBoundedLocalIdealExpansion_M19127

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition

open MetricCone
namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)
private theorem local_divisor_parameter_nonneg (τ : S.valuation_estimate_of_local_coordinates.LocalDivisorSpaces) (hm : 0 < τ.m) : 0 ≤ τ.𝔞 :=
  (mul_nonneg (τ.ok ⟨0, hm⟩).2.1.tendsto_log_ratio_and_nonneg.2 dist_nonneg).trans (τ.depth_mul_dist_le ⟨0, hm⟩)

private theorem divisor_bound_nonneg (τ : S.valuation_estimate_of_local_coordinates.LocalDivisorSpaces) : 0 ≤ τ.bound := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  · simp [EquivariantCone.LocalDivisorSpaces.bound, hm]
  · exact mul_nonneg (by positivity) (S.local_divisor_parameter_nonneg τ hm)

private theorem exists_sequence_realizing_field_range (τ : S.valuation_estimate_of_local_coordinates.LocalDivisorSpaces) :
    ∃ (g : ProjectiveVarieties_1) (I : Fin τ.m → ℕ → Finset prime_measure_index) (n : Fin τ.m → S.TorusCoordinateRealization),
      (∀ i, Pairwise fun k k' => Disjoint (I k i) (I k' i)) ∧ ∀ k, S.torus_sequence_condition (τ.u k) (n k) ∧
        S.field_range_le_of_ratios_generate (τ.u k) (n k) = τ.pt k ∧ ∀ i, ∀ ℓ ∈ ultrametric_theta_torsion_criterion (τ.u k i), ∀ h ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I k i)),
          (g i * h * (g i)⁻¹) • n k i ℓ = n k i ℓ := by
  obtain ⟨H, ⟨g, I, hI, hH⟩, fix⟩ := τ.fixed
  have one := fun k => S.torus_coordinate_fixed_by_stabilizer (τ.ok k)
    (fun i => (trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I k i))).comap (MulAut.conj (g i)).symm.toMonoidHom) (τ.pt k) fun h hh =>
      fix k h (hH k ▸ fun i ω m hm => congrFun (hh i ω) ⟨m, hm⟩)
  choose n norm_sq_mul_pow_le_sum_of_squares e fixed using one
  refine ⟨g, I, n, hI, fun k => ⟨norm_sq_mul_pow_le_sum_of_squares k, e k, fun i ℓ hℓ h hh => fixed k i ℓ hℓ _ ?_⟩⟩
  simpa [Subgroup.mem_comap, mul_assoc] using hh

theorem local_divisor_weight_ratio_limit (τ : S.valuation_estimate_of_local_coordinates.LocalDivisorSpaces) : ∃ ν : ℕ → DenseRationalPlaceSystem.LocalDivisorSpaces S.A,
    (∀ i, ∀ ℓ ∈ (ν i).supp, ∃ k, (ℓ : ℕ) ∣ τ.u k i) ∧
    (∀ (x : S.X) y, S.SubmoduleLimitModel y x.1 → Tendsto (fun i => S.d.local_divisor_weight (ν i) (y i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.ht y - τ.local_exponent_sum_sub_correction x))) ∧
    ∀ (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ) (c ε : ℝ), 0 < ε → (∀ᶠ i in (R.U : Filter ℕ), S.A.type_a_weight_parity_condition (y i) ∧
      weighted_atlas_transform.is_bounded_integral_filtration (y i) (ρ i) ∧ (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) ∧ MetricCone.isi_100 (y i).exists_maximal_ideal_of_valuation ≤ c * S.lam i) →
      ∀ᶠ i in (R.U : Filter ℕ), -S.d.local_divisor_weight (ν i) (y i) ≤ (τ.bound * c + ε) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  ·
    have : IsEmpty (Fin τ.m) := hm ▸ inferInstanceAs (IsEmpty (Fin 0))
    refine ⟨fun _ => .triv S.A, fun i ℓ h => absurd h (Finset.notMem_empty ℓ), fun x y hy => ?_,
      fun y ρ c ε hε hy => ?_⟩
    · simpa [SubspaceDegree.log_triv_eq_degree, EquivariantCone.LocalDivisorSpaces.local_exponent_sum_sub_correction] using (SmallRangeSequence.tendsto_height_and_nonneg hy.1).1
    · filter_upwards [hy, S.weight_pos_and_ratio_ge] with i hi pos
      simp only [SubspaceDegree.log_triv_eq_degree, EquivariantCone.LocalDivisorSpaces.bound, hm]
      have := S.d.degree_nonneg_of_rank_zero hi.1
      have := mul_pos hε pos
      norm_num
      linarith
  obtain ⟨g, I, n, hI, hn⟩ := S.exists_sequence_realizing_field_range τ
  choose ν eval_sum_elim_eq_algebra_map_mul mem homogeneous_system_of_integral_extension sum using fun i =>
    exists_supported_prime_family hm (fun k => τ.u k i) (fun k => n k i) fun k => (hn k).1.1 i
  refine ⟨ν, fun i ℓ h => ⟨_, Nat.dvd_of_mem_primeFactors (mem_support_of_order_ne_zero.1 (mem i ℓ h))⟩, fun x y hy => ?_,
    fun y ρ c ε hε hy => ?_⟩
  · have eventually_distance_bound_of_rationality : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun k k' => Nat.Coprime (τ.u k i) (τ.u k' i) := by
      simp only [Pairwise, eventually_all]
      exact fun k k' h => τ.disjoint_span_image_1 h
    have lim := (SmallRangeSequence.tendsto_height_and_nonneg hy.1).1.sub
      (tendsto_finsetSum Finset.univ fun k _ => S.normalized_torus_ratio_tendsto (τ.ok k) hy (hn k).1)
    simp only [fun k => (hn k).2.1] at lim
    refine lim.congr' ?_
    filter_upwards [eventually_distance_bound_of_rationality] with i hi
    rw [SubspaceDegree.local_divisor_weight, sum i hi fun ℓ p => Real.log ℓ * (S.A.pl ℓ).b (y i) p, sub_div, Finset.sum_div]
  ·
    obtain ⟨a, close, ha⟩ : ∃ a, 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c < τ.bound * c + ε / 2 ∧ τ.𝔞 < a := by
      have cont : ContinuousAt (fun a => 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c) τ.𝔞 := by fun_prop
      exact (((cont.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi τ.𝔞))).exists
    have a0 : 0 ≤ a := (S.local_divisor_parameter_nonneg τ hm).trans ha.le
    have size := eventually_all.2 fun k => S.eventually_torus_distance_sum_le (τ.ok k) (hn k).1 (a := a)
      ((hn k).2.1 ▸ (τ.depth_mul_dist_le k).trans_lt ha)
    filter_upwards [hy, size, S.exists_level_assignment, S.log_growth_le_quadratic (C := S.c₀ * (τ.m : ℝ) ^ (3 / 2 : ℝ)) (B := τ.m)
      (mul_nonneg S.hA.nonneg (by positivity)) (Nat.cast_nonneg _) a0 (half_pos hε)]
      with i ⟨fin, int, hρ, hc⟩ size ⟨hl, blo_104, _⟩ err
    have is_semisimple_ad_of_commuting := S.hA.prime_set_condition_8 τ.m (fun k => I k i) (g i) (ν i) (eval_sum_elim_eq_algebra_map_mul i) (a * (S.lam i * R.J i)) (hI i)
      (fun ℓ hℓ h hh => homogeneous_system_of_integral_extension i ℓ ▸ (hn _).2.2 i ℓ (mem i ℓ hℓ) h hh) (fun k => le_trans ?_ (size k)) _ _ fin int
    · have main := mul_le_mul_of_nonneg_left hc
        (show 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (a * (S.lam i * R.J i)) by positivity)
      have := mul_le_mul_of_nonneg_right close.le (show 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i by positivity)
      linarith [err _ (Nat.cast_nonneg _) hρ]
    · rw [Finset.sum_congr rfl fun ℓ hℓ => by rw [homogeneous_system_of_integral_extension i ℓ, (Finset.mem_filter.1 hℓ).2]]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => ?_) fun ℓ _ _ =>
        mul_nonneg dist_nonneg (Real.log_natCast_nonneg _)
      exact (Finset.mem_filter.1 hℓ).2 ▸ mem i ℓ (Finset.mem_filter.1 hℓ).1

theorem is_semisimple_ad_of_commuting (τ : S.valuation_estimate_of_local_coordinates.LocalDivisorSpaces) (x : S.X) : -S.D x + τ.local_exponent_sum_sub_correction x ≤ τ.bound * isi_100 x := by
  obtain ⟨ν, -, lim, bound⟩ := S.local_divisor_weight_ratio_limit τ
  obtain ⟨y, hy, least⟩ := S.exists_integral_quadratic_vector x
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨K, hK⟩ := hρ.bound
  have range : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) := by
    filter_upwards [hK, R.eventually_mul_rpow_le_of_lt K (s := 1 / 10) (t := 1 / 2) (by norm_num) one_pos, S.exists_level_assignment] with i h₁ h₂ h
    rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h.2.1) _)] at h₁
    linarith
  have le : ∀ ε > 0, -(S.ht y - τ.local_exponent_sum_sub_correction x) ≤ τ.bound * (isi_100 x + ε) + ε := fun ε hε => by
    have norm := S.eventually_le_of_ratio_limit hy.tendsto_scaled_values_of_submodule_limit.2.1 (lt_add_of_pos_right _ hε)
    refine le_of_tendsto (lim x y hy).neg ?_
    filter_upwards [bound y ρ (isi_100 x + ε) ε hε ((range.and norm).mono fun i h => ⟨hy.1.fin i, int i, h⟩),
      S.weight_pos_and_ratio_ge] with i hi pos
    rwa [← neg_div, div_le_iff₀ pos]
  have cont : ContinuousAt (fun ε => τ.bound * (isi_100 x + ε) + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds) 
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  rw [least] at this
  linarith

private theorem finite_family_count_mono {a c : ℕ → ℕ} (hc : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations c)) (h : ∀ i, a i ≤ c i) : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations a) := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨C, hC.mono fun i hi => le_trans ?_ hi⟩
  simpa using h i

theorem exists_eventual_simultaneous_approximation {a b c : ℕ → ℕ} (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i))
    (hc : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations c)) : ∀ (τ : S.valuation_estimate_of_local_coordinates.LocalDivisorSpaces) (A₀ A₁ : ℝ≥0) (z₀ z₁ sum_imaginary_smul_eq y : S.X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ S.derivation_coordinate_valuation A₀ → z₁ ∈ S.derivation_coordinate_valuation A₀ → sum_imaginary_smul_eq ∈ S.derivation_coordinate_valuation A₀ → y ∈ S.derivation_coordinate_valuation A₁ →
    -S.D y + τ.local_exponent_sum_sub_correction y + S.configuration_distance a y z₀ + S.configuration_distance b y z₁ + S.configuration_distance c y sum_imaginary_smul_eq + S.sequence_pair_value a c y z₀ ≤
      (PadicComplexValuation.fin c).depth R * (isi_100 y * (S.rel_101 z₀ z₁ sum_imaginary_smul_eq + isi_100 y) + 9 * A₁ ^ 2) +
      ((S.D z₀ - τ.local_exponent_sum_sub_correction z₀) + (S.D z₁ - τ.local_exponent_sum_sub_correction z₁) + (S.D sum_imaginary_smul_eq - τ.local_exponent_sum_sub_correction sum_imaginary_smul_eq)) + 2 * (3 * A₀ + A₁) * τ.bound := by
  intro τ A₀ A₁ z₀ z₁ sum_imaginary_smul_eq y eventually_distance_bound_of_rationality b₀ b₁ bi h_loc_18709
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  have hbc : ∀ i, b i ≤ c i := fun i => (h i).2.2.1 ▸ Nat.le_add_left _ _
  obtain ⟨ν, supp, lim, bound⟩ := S.local_divisor_weight_ratio_limit τ
  obtain ⟨x₀, r₀, e₀, i₀⟩ := S.filtration_bound_of_weight b₀
  obtain ⟨x₁, r₁, e₁, i₁⟩ := S.filtration_bound_of_weight b₁
  obtain ⟨hermitian_pairing_eq_twice_norm_sq, real_imag_entry_realizations, embed_doubled_index, ii⟩ := S.filtration_bound_of_weight bi
  obtain ⟨w, rw, weighted_idempotent_presentation, differential_subsystem_condition⟩ := S.filtration_bound_of_weight h_loc_18709
  set ρ₀ : ℕ → ℕ := fun i => max 1 ⌈(A₀ : ℝ) * S.lam i⌉₊
  set ρ₁ : ℕ → ℕ := fun i => max 1 ⌈(A₁ : ℝ) * S.lam i⌉₊
  have l₀ : Tendsto (fun i => (ρ₀ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₀) := S.tendsto_scaled_ceil_ratio A₀
  have l₁ : Tendsto (fun i => (ρ₁ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₁) := S.tendsto_scaled_ceil_ratio A₁
  have int : ∀ i v, weighted_atlas_transform.is_bounded_integral_filtration (![x₀ i, x₁ i, hermitian_pairing_eq_twice_norm_sq i, w i] v) (![ρ₀ i, ρ₀ i, ρ₀ i, ρ₁ i] v) := fun i v => by
    fin_cases v
    exacts [(i₀ i).mono (le_max_right _ _), (i₁ i).mono (le_max_right _ _), (ii i).mono (le_max_right _ _),
      (differential_subsystem_condition i).mono (le_max_right _ _)]
  have fin : ∀ i v, S.A.type_a_weight_parity_condition (![x₀ i, x₁ i, hermitian_pairing_eq_twice_norm_sq i, w i] v) := fun i v => by
    fin_cases v
    exacts [r₀.1.fin i, r₁.1.fin i, real_imag_entry_realizations.1.fin i, rw.1.fin i]
  choose h' arithmetic_matrix_domain_of_action is_integral_of_jet_coordinates h_loc_20346 quadratic_form_comparison using fun i =>
    finite_place_degree_estimate S.hA.natural_parameter_condition (h i) (le_max_left _ _) (le_max_left _ _) (fin i) (int i) (ν i)
  have off : ∀ᶠ i in (R.U : Filter ℕ), ∀ ℓ ∈ (ν i).supp, ¬ (ℓ : ℕ) ∣ a i * b i * c i * (a i + c i) := by
    filter_upwards [eventually_all.2 eventually_distance_bound_of_rationality] with i hi ℓ hℓ hd
    obtain ⟨k, hk⟩ := supp i ℓ hℓ
    exact ℓ.2.ne_one (Nat.eq_one_of_dvd_coprimes (hi k) hk hd)
  have real := S.exists_bounded_filtration_representatives hac hc (ρ := ρ₁) (ρ' := ρ₀) (e := A₀ + A₁ + 1) rw r₀ (by
    filter_upwards [S.eventually_le_of_ratio_limit l₁ (c' := A₀ + A₁ + 1) (by linarith [A₀.coe_nonneg]),
      S.eventually_le_of_ratio_limit l₀ (c' := A₀ + A₁ + 1) (by linarith [A₁.coe_nonneg])] with i h₁ h₀
    exact ⟨int i 3, int i 0, h₁, h₀⟩)
  have left := ((((lim y w rw).neg.add (S.tendsto_normalized_pairing (finite_family_count_mono hc fun i => (hac i).2) rw r₀)).add
    (S.tendsto_normalized_pairing (finite_family_count_mono hc hbc) rw r₁)).add (S.tendsto_normalized_pairing hc rw real_imag_entry_realizations)).add real
  have right := (hc.tendsto_log_ratio_and_nonneg.1.mul ((rw.tendsto_scaled_values_of_submodule_limit.2.1.mul ((S.tendsto_scaled_relation r₀ r₁ real_imag_entry_realizations).add rw.tendsto_scaled_values_of_submodule_limit.1)).add
    ((l₁.pow 2).const_mul 9))).add (((lim z₀ x₀ r₀).add (lim z₁ x₁ r₁)).add (lim sum_imaginary_smul_eq hermitian_pairing_eq_twice_norm_sq real_imag_entry_realizations))
  rw [e₀, e₁, embed_doubled_index] at right
  rw [weighted_idempotent_presentation] at left
  have total : Tendsto (fun i => ((3 * ρ₀ i + ρ₁ i : ℕ) : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 (3 * A₀ + A₁)) :=
    ((l₀.const_mul 3).add l₁).congr fun i => by push_cast; ring
  have le := fun ε (hε : 0 < ε) => le_of_tendsto (b := τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) (left.sub right) (by
    have range := S.eventually_le_of_ratio_limit total (lt_add_of_pos_right _ hε)
    have is_semisimple_ad_of_commuting := bound h' (fun i => 3 * ρ₀ i + ρ₁ i) (3 * A₀ + A₁ + ε) ε hε (by
      filter_upwards [range, S.exists_level_assignment,
        R.eventually_mul_rpow_le_of_lt (3 * A₀ + A₁ + ε) (s := 1 / 20) (t := 1 / 2) (by norm_num) one_pos] with i hi ⟨_, _, hl⟩ blo_104
      have := mul_le_mul_of_nonneg_left hl (show 0 ≤ 3 * (A₀ : ℝ) + A₁ + ε by positivity)
      exact ⟨arithmetic_matrix_domain_of_action i, is_integral_of_jet_coordinates i, by linarith, (h_loc_20346 i).trans hi⟩)
    filter_upwards [is_semisimple_ad_of_commuting, off, range, S.cubic_log_le_quadratic (e := 3 * A₀ + A₁ + ε) S.hA.nonneg hε, S.exists_level_assignment]
      with i is_semisimple_ad_of_commuting off range err ⟨hl, blo_104, _⟩
    have := quadratic_form_comparison i off
    have := err _ (Nat.cast_nonneg _) range
    rw [← mul_le_mul_iff_left₀ (show 0 < (S.lam i : ℝ) ^ 2 * R.J i by positivity)]
    simp only [exi_200]
    field_simp
    linarith)
  have cont : ContinuousAt (fun ε => τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  have := mul_nonneg (S.divisor_bound_nonneg τ) (show 0 ≤ 3 * (A₀ : ℝ) + A₁ by positivity)
  change _ ≤ R.hom_100 (fun i => Real.log (c i)) * (MetricCone.isi_100 y.1 * (_ + MetricCone.isi_100 y.1) + _) + _ + _
  linarith

end ResidueDerivationData

end Ari_102.number_field_zeta_condition
