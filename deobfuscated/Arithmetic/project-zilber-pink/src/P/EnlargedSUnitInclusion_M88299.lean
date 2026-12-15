import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.IdealPartNonzeroAndCoprime_M36764
import P.LieWordBoundOfInjectiveSumElim_M54338
import P.MemCongruenceSubgroupIff_M45720
import P.CardGaloisIndexType_M27301
import P.ExistsInverseModPrimePow_M93924
import P.RealEmbeddingNormPos_M28924
import P.ExistsMaximalOverOfRelNormLe_M47029
import P.CountRelativeNorm_M79964

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma mem_of_coprime_ideal_relation (q : Ideal (𝓞 K)) (hq : q.IsPrime) (a : Kˣ) (X Y : 𝓞 K)
    (hY : Y ≠ 0) (h_arg_14028 : (a : K) * (Y : K) = (X : K)) (A₁ B₁ : Ideal (𝓞 K))
    (hAB : Ideal.span {X} * A₁ = Ideal.span {Y} * B₁) (hA : ¬ A₁ ≤ q) (hB : ¬ B₁ ≤ q) :
    a ∈ prime_congruence_subgroup K q 0 := by
  obtain ⟨t, htA, even_theta_relations_of_arithmetic_data⟩ := Set.not_subset.mp hA
  have h_loc_4551 : X * t ∈ Ideal.span {Y} := by
    have : X * t ∈ Ideal.span {X} * A₁ := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self X) htA
    rw [hAB] at this
    exact Ideal.mul_le_left this
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp h_loc_4551
  have hlo_136 : Ideal.span {Y} * (Ideal.span {u} * A₁) = Ideal.span {Y} * (Ideal.span {t} * B₁) := by
    calc Ideal.span {Y} * (Ideal.span {u} * A₁) = Ideal.span {u * Y} * A₁ := by
          rw [← Ideal.span_singleton_mul_span_singleton, ← mul_assoc, mul_comm (Ideal.span {Y})]
      _ = Ideal.span {X * t} * A₁ := by rw [hu]
      _ = Ideal.span {t} * (Ideal.span {X} * A₁) := by
          rw [← Ideal.span_singleton_mul_span_singleton, mul_comm (Ideal.span {X}), mul_assoc]
      _ = Ideal.span {Y} * (Ideal.span {t} * B₁) := by rw [hAB, mul_left_comm]
  have hY' : Ideal.span {Y} ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact hY
  have hcan := mul_left_cancel₀ hY' hlo_136
  have h_mem_1813 : u ∉ q := by
    intro h_mem_1813
    have h1 : Ideal.span {t} * B₁ ≤ q := by
      rw [← hcan]
      exact Ideal.mul_le_left.trans ((Ideal.span_singleton_le_iff_mem q).mpr h_mem_1813)
    rcases (hq.mul_le).mp h1 with h | h
    · exact even_theta_relations_of_arithmetic_data ((Ideal.span_singleton_le_iff_mem q).mp h)
    · exact hB h
  rw [mem_congruence_subgroup_iff q 0 a]
  refine ⟨u, t, h_mem_1813, even_theta_relations_of_arithmetic_data, ?_, by simp⟩
  have h_le_5877 : (Y : K) ≠ 0 := by exact_mod_cast hY
  have hu' : (u : K) * (Y : K) = (X : K) * (t : K) := by
    exact_mod_cast congrArg (fun z : 𝓞 K => (z : K)) hu
  apply mul_right_cancel₀ h_le_5877
  rw [hu', ← h_arg_14028]
  ring

private lemma count_prod_eq_zero (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (s : Multiset (Ideal (𝓞 K))) (hs : ∀ P ∈ s, Prime P ∧ P ≠ v.asIdeal) :
    FractionalIdeal.count K v ((s.prod : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [FractionalIdeal.coeIdeal_top, FractionalIdeal.count_one]
  | cons P s ih =>
    have hP := hs P (Multiset.mem_cons_self P s)
    have ih' := ih (fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ))
    have hs0 : s.prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 => ?_
      exact (hs 0 (Multiset.mem_cons_of_mem h0)).1.ne_zero rfl
    rw [Multiset.prod_cons, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.count_mul K v (FractionalIdeal.coeIdeal_ne_zero.mpr hP.1.ne_zero)
        (FractionalIdeal.coeIdeal_ne_zero.mpr hs0), ih', add_zero]
    let w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
      ⟨P, Ideal.isPrime_of_prime hP.1, hP.1.ne_zero⟩
    have hw : w ≠ v := fun h => hP.2 (by rw [← h])
    exact FractionalIdeal.count_maximal_coprime K v hw

private lemma prod_filtered_normalized_factors (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    I = ideal_part_away_from_set S I *
      (Multiset.filter (fun J => ¬ J ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod := by
  classical
  unfold ideal_part_away_from_set
  rw [← Multiset.prod_add]
  conv_rhs => rw [Multiset.filter_add_not]
  exact (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI)).symm

private lemma mem_of_filtered_prod_le (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) (q : Ideal (𝓞 K))
    (hq : q.IsPrime)
    (h : (Multiset.filter (fun J => ¬ J ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod ≤ q) :
    q ∈ S := by
  classical
  obtain ⟨J, blo_104, h_le_8361⟩ := (hq.multiset_prod_le).mp h
  rw [Multiset.mem_filter] at blo_104
  have h_prime_5 : Prime J := UniqueFactorizationMonoid.prime_of_normalized_factor J blo_104.1
  have h_loc_8806 : J.IsMaximal := (Ideal.isPrime_of_prime h_prime_5).isMaximal h_prime_5.ne_zero
  rw [← h_loc_8806.eq_of_le hq.ne_top h_le_8361]
  exact not_not.mp blo_104.2

private lemma ideal_le_pow_count (m p : Ideal (𝓞 K)) (hm : m ≠ ⊥) : m ≤ p ^ encard_ge_of_short_vector K m p := by
  classical
  apply Ideal.le_of_dvd
  have h1 : Multiset.replicate (encard_ge_of_short_vector K m p) p ≤ UniqueFactorizationMonoid.normalizedFactors m := by
    rw [← Multiset.le_count_iff_replicate_le]
    unfold encard_ge_of_short_vector
    exact le_of_eq (by congr)
  have h2 := Multiset.prod_dvd_prod_of_le h1
  rw [Multiset.prod_replicate] at h2
  exact h2.trans (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hm)).dvd

omit [NumberField K] in
private lemma ideal_factor_arithmetic (variable_degree_and_coeff_le auxiliary_polynomial_substitution_1 Rx derivation_place_bound_1 sα sβ n1 m1 power_growth_estimate_of_le_pow dot_product_singleton_words is_double_indexing mul_pair_matrix_eq_mul_single h_arg_3140 h_arg_5745 : Ideal (𝓞 K))
    (hrel : sα * is_double_indexing * variable_degree_and_coeff_le = sβ * mul_pair_matrix_eq_mul_single * auxiliary_polynomial_substitution_1) (h1 : n1 * is_double_indexing = m1 * h_arg_3140) (h2 : power_growth_estimate_of_le_pow * mul_pair_matrix_eq_mul_single = dot_product_singleton_words * h_arg_5745) :
    variable_degree_and_coeff_le * Rx * sα * m1 * power_growth_estimate_of_le_pow * (derivation_place_bound_1 * h_arg_3140) * (is_double_indexing * mul_pair_matrix_eq_mul_single) =
      auxiliary_polynomial_substitution_1 * derivation_place_bound_1 * sβ * n1 * dot_product_singleton_words * (Rx * h_arg_5745) * (is_double_indexing * mul_pair_matrix_eq_mul_single) := by
  calc variable_degree_and_coeff_le * Rx * sα * m1 * power_growth_estimate_of_le_pow * (derivation_place_bound_1 * h_arg_3140) * (is_double_indexing * mul_pair_matrix_eq_mul_single)
        = (sα * is_double_indexing * variable_degree_and_coeff_le) * (power_growth_estimate_of_le_pow * mul_pair_matrix_eq_mul_single) * (Rx * derivation_place_bound_1 * m1 * h_arg_3140) := by ring
    _ = (sβ * mul_pair_matrix_eq_mul_single * auxiliary_polynomial_substitution_1) * (dot_product_singleton_words * h_arg_5745) * (Rx * derivation_place_bound_1 * m1 * h_arg_3140) := by rw [hrel, h2]
    _ = (m1 * h_arg_3140) * (sβ * mul_pair_matrix_eq_mul_single * auxiliary_polynomial_substitution_1 * dot_product_singleton_words * h_arg_5745 * Rx * derivation_place_bound_1) := by ring
    _ = (n1 * is_double_indexing) * (sβ * mul_pair_matrix_eq_mul_single * auxiliary_polynomial_substitution_1 * dot_product_singleton_words * h_arg_5745 * Rx * derivation_place_bound_1) := by rw [h1]
    _ = auxiliary_polynomial_substitution_1 * derivation_place_bound_1 * sβ * n1 * dot_product_singleton_words * (Rx * h_arg_5745) * (is_double_indexing * mul_pair_matrix_eq_mul_single) := by ring

theorem enlarged_s_unit_inclusion (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p) (hM : ideal_family_condition M fun Q => Q.under (𝓞 K) ∈ T) :
    (congruence_units K M (T ∪ ultrametric_theta_torsion_criterion K m) (encard_ge_of_short_vector K m) ⊔ s_unit_subgroup K (T ∪ ultrametric_theta_torsion_criterion K m)).index ≤
      ideal_index_2 K M m := by
  classical
  have hS : ultrametric_theta_torsion_criterion K m ⊆ T ∪ ultrametric_theta_torsion_criterion K m := Finset.subset_union_right
  obtain ⟨Φ, hΦ⟩ := galois_index_eq_coprime_class (M := M) m hm (T ∪ ultrametric_theta_torsion_criterion K m) hS
  have hpos := ideal_index_pos (M := M) m hm
  have hfin : Finite (valuation_matches_extension.galois_index_type K M m) := by
    apply Nat.finite_of_card_ne_zero
    rw [valuation_matches_extension.card_galois_index_type]
    exact hpos.ne'
  have exists_det_difference_representation : Φ.ker.index ≤ ideal_index_2 K M m := by
    rw [Subgroup.index_ker, ← valuation_matches_extension.card_galois_index_type]
    calc Nat.card Φ.range ≤ Nat.card (valuation_matches_extension.galois_index_type K M m)ˣ := Subgroup.card_le_card_group _
      _ ≤ Nat.card (valuation_matches_extension.galois_index_type K M m) :=
        Nat.card_le_card_of_injective _ Units.val_injective
  have h_lt_656 : 0 < Φ.ker.index := by
    rw [Subgroup.index_ker]
    exact Nat.card_pos
  suffices h_le_549 : Φ.ker ≤ congruence_units K M (T ∪ ultrametric_theta_torsion_criterion K m) (encard_ge_of_short_vector K m) ⊔ s_unit_subgroup K (T ∪ ultrametric_theta_torsion_criterion K m) from
    (Nat.le_of_dvd h_lt_656 (Subgroup.index_dvd_of_le h_le_549)).trans exists_det_difference_representation
  intro a ha
  rw [MonoidHom.mem_ker] at ha
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hlo_123 : (y : K) ≠ 0 := by exact_mod_cast hy0
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hxy
    exact a.ne_zero hxy.symm
  have hxK : (x : K) ≠ 0 := by exact_mod_cast hx0
  have haK : (a : K) = (x : K) / (y : K) := hxy.symm
  have h_loc_1224 : a = Units.mk0 (x : K) hxK * (Units.mk0 (y : K) hlo_123)⁻¹ := by
    ext
    simp [haK, div_eq_mul_inv]
  have h_loc_14670 : Φ (Units.mk0 (x : K) hxK) = Φ (Units.mk0 (y : K) hlo_123) := by
    rw [h_loc_1224, map_mul, map_inv, mul_inv_eq_one] at ha
    exact ha
  have h_mem_1036 := congrArg Units.val h_loc_14670
  rw [hΦ _ x hx0 rfl, hΦ _ y hy0 rfl, valuation_matches_extension.coprime_class_mul] at h_mem_1036
  obtain ⟨α, β, A, B, hα, hβ, hA, hB, -, -, hrel⟩ := h_mem_1036
  obtain ⟨unit_scale_pair_approx, a₁, b₁, ha₁, hb₁, hme_112, h_mem_1180, h_arg_9193⟩ := hM A hA
  obtain ⟨JB, a₂, b₂, ha₂, hb₂, hJB, h_loc_24475, h_arg_1363⟩ := hM B hB
  have analytic_extension_condition_14 : ∀ b : 𝓞 M, Algebra.norm K (b : M) = ((Algebra.intNorm (𝓞 K) (𝓞 M) b : 𝓞 K) : K) :=
    fun b => (Algebra.algebraMap_intNorm (L := M) b).symm
  have lie_103 : ∀ b : 𝓞 M, b ≠ 0 → Algebra.intNorm (𝓞 K) (𝓞 M) b ≠ 0 :=
    fun b hb => Algebra.intNorm_ne_zero.mpr hb
  have h_loc_12122 : ∀ (c d : 𝓞 M) (I J : Ideal (𝓞 M)), Ideal.span {c} * I = Ideal.span {d} * J →
      Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 M) c} * Ideal.relNorm (𝓞 K) I =
        Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 M) d} * Ideal.relNorm (𝓞 K) J := by
    intro c d I J h
    rw [← Ideal.relNorm_singleton, ← Ideal.relNorm_singleton, ← map_mul, ← map_mul, h]
  have hN1 := h_loc_12122 a₁ b₁ A unit_scale_pair_approx h_mem_1180
  have hN2 := h_loc_12122 a₂ b₂ B JB h_loc_24475
  have hx' : Ideal.span {x} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hy' : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hxs := prod_filtered_normalized_factors (T ∪ ultrametric_theta_torsion_criterion K m) _ hx'
  have uniform_points_of_torsion_orbit_sum := prod_filtered_normalized_factors (T ∪ ultrametric_theta_torsion_criterion K m) _ hy'
  obtain ⟨Rx, h_loc_15028⟩ : ∃ R, R = (Multiset.filter (fun J => ¬ J ∉ T ∪ ultrametric_theta_torsion_criterion K m)
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x}))).prod := ⟨_, rfl⟩
  obtain ⟨derivation_place_bound_1, h_le_1430⟩ : ∃ R, R = (Multiset.filter (fun J => ¬ J ∉ T ∪ ultrametric_theta_torsion_criterion K m)
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {y}))).prod := ⟨_, rfl⟩
  rw [← h_loc_15028] at hxs
  rw [← h_le_1430] at uniform_points_of_torsion_orbit_sum
  have h_loc_19078 : ∀ q : Ideal (𝓞 K), q.IsPrime → Rx ≤ q → q ∈ T ∪ ultrametric_theta_torsion_criterion K m :=
    fun q hq h => mem_of_filtered_prod_le _ _ q hq (h_loc_15028 ▸ h)
  have h_loc_818 : ∀ q : Ideal (𝓞 K), q.IsPrime → derivation_place_bound_1 ≤ q → q ∈ T ∪ ultrametric_theta_torsion_criterion K m :=
    fun q hq h => mem_of_filtered_prod_le _ _ q hq (h_le_1430 ▸ h)
  have h_ne_zero_676 : Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) B ≠ 0 :=
    mul_ne_zero ((Ideal.relNorm_eq_bot_iff).not.mpr hA) ((Ideal.relNorm_eq_bot_iff).not.mpr hB)
  have hXY : Ideal.span {x * α * Algebra.intNorm (𝓞 K) (𝓞 M) b₁ * Algebra.intNorm (𝓞 K) (𝓞 M) a₂} *
      (derivation_place_bound_1 * Ideal.relNorm (𝓞 K) unit_scale_pair_approx) =
      Ideal.span {y * β * Algebra.intNorm (𝓞 K) (𝓞 M) a₁ * Algebra.intNorm (𝓞 K) (𝓞 M) b₂} *
      (Rx * Ideal.relNorm (𝓞 K) JB) := by
    apply mul_right_cancel₀ h_ne_zero_676
    simp only [← Ideal.span_singleton_mul_span_singleton]
    rw [hxs, uniform_points_of_torsion_orbit_sum]
    exact ideal_factor_arithmetic _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrel hN1 hN2
  have h_loc_12658 : (α : K) ≠ 0 := by exact_mod_cast hα.1
  have h_le_3678 : (β : K) ≠ 0 := by exact_mod_cast hβ.1
  have h_loc_24394 : ∀ c : 𝓞 M, c ≠ 0 → (c : M) ≠ 0 := fun c hc => by exact_mod_cast hc
  let y₀ : Mˣ := Units.mk0 (((b₁ : M) * (a₂ : M)) / ((a₁ : M) * (b₂ : M)))
    (div_ne_zero (mul_ne_zero (h_loc_24394 _ hb₁) (h_loc_24394 _ ha₂)) (mul_ne_zero (h_loc_24394 _ ha₁) (h_loc_24394 _ hb₂)))
  let n : Kˣ := Units.map (Algebra.norm K : M →* K) y₀
  have hy₀ : ((y₀ : Mˣ) : M) * ((a₁ : M) * (b₂ : M)) = (b₁ : M) * (a₂ : M) := by
    simp only [y₀, Units.val_mk0]
    field_simp [h_loc_24394 _ ha₁, h_loc_24394 _ hb₂]
  have hn : (n : K) * (((Algebra.intNorm (𝓞 K) (𝓞 M) a₁ : 𝓞 K) : K) *
      ((Algebra.intNorm (𝓞 K) (𝓞 M) b₂ : 𝓞 K) : K)) =
      ((Algebra.intNorm (𝓞 K) (𝓞 M) b₁ : 𝓞 K) : K) * ((Algebra.intNorm (𝓞 K) (𝓞 M) a₂ : 𝓞 K) : K) := by
    rw [← analytic_extension_condition_14, ← analytic_extension_condition_14, ← analytic_extension_condition_14, ← analytic_extension_condition_14]
    calc (n : K) * (Algebra.norm K (a₁ : M) * Algebra.norm K (b₂ : M))
        = Algebra.norm K (((y₀ : Mˣ) : M) * ((a₁ : M) * (b₂ : M))) := by
          rw [map_mul, map_mul]; rfl
      _ = Algebra.norm K ((b₁ : M) * (a₂ : M)) := by rw [hy₀]
      _ = Algebra.norm K (b₁ : M) * Algebra.norm K (a₂ : M) := map_mul _ _ _
  have hn_mem : n ∈ unit_subgroup_2 K M := ⟨y₀, rfl⟩
  let w : Kˣ := Units.mk0 (β : K) h_le_3678 * (Units.mk0 (α : K) h_loc_12658)⁻¹ * n⁻¹
  have height_embedding_eq : a = w * (a * w⁻¹) := by rw [mul_comm a w⁻¹, mul_inv_cancel_left]
  rw [height_embedding_eq]
  refine Subgroup.mul_mem_sup ?_ ?_
  · rw [congruence_units, Subgroup.mem_inf]
    constructor
    · rw [mem_positive_units_iff]
      intro v wed_100
      have h1 := hα.2.2 v wed_100
      have h2 := hβ.2.2 v wed_100
      have h3 : 0 < embedding_of_isReal v.2 (n : K) := real_embedding_norm_pos_1 v wed_100 _ y₀.ne_zero
      simp only [w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_inv₀]
      exact mul_pos (mul_pos h2 (inv_pos.mpr h1)) (inv_pos.mpr h3)
    · rw [Subgroup.mem_iInf]
      intro p
      rw [Subgroup.mem_iInf]
      intro hpS
      refine Subgroup.mul_mem _ ?_ (le_sup_right (a := prime_congruence_subgroup K p (encard_ge_of_short_vector K m p))
        (Subgroup.inv_mem _ hn_mem))
      by_cases projection_intertwines_matrix : p ∈ ultrametric_theta_torsion_criterion K m
      · refine le_sup_left (b := unit_subgroup_2 K M) ?_
        have h_mem_472 : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp projection_intertwines_matrix
        have hpP : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p h_mem_472
        have hpI : p.IsPrime := Ideal.isPrime_of_prime hpP
        have hmp : m ≤ p := Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h_mem_472)
        have uniform_intermediate_valuation_condition_1 := ideal_le_pow_count m p hm
        have hnot : ∀ c : 𝓞 K, c - 1 ∈ m → c ∉ p := by
          intro c hc hcp
          apply hpI.ne_top
          rw [Ideal.eq_top_iff_one]
          have := p.sub_mem hcp (hmp hc)
          rwa [sub_sub_cancel] at this
        rw [mem_congruence_subgroup_iff p (encard_ge_of_short_vector K m p)]
        refine ⟨β, α, hnot β hβ.2.1, hnot α hα.2.1, ?_, ?_⟩
        · simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
          field_simp
        · apply uniform_intermediate_valuation_condition_1
          have := m.sub_mem hβ.2.1 hα.2.1
          rwa [sub_sub_sub_cancel_right] at this
      · have hpT : p ∈ T := by
          rcases Finset.mem_union.mp hpS with h | h
          · exact h
          · exact absurd h projection_intertwines_matrix
        have h_loc_2456 : encard_ge_of_short_vector K m p = 0 :=
          Multiset.count_eq_zero.mpr (fun h => projection_intertwines_matrix (Multiset.mem_toFinset.mpr h))
        rw [h_loc_2456]
        have h_loc_6878 := (hT p hpT).1
        let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
          ⟨p, h_loc_6878.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField h_loc_6878 (RingOfIntegers.not_isField K)⟩
        refine (fractional_ideal_span_identity (M := M) v _).mpr ?_
        have commuting_matrix_polynomial_relation : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
            ((Units.mk0 (β : K) h_le_3678 * (Units.mk0 (α : K) h_loc_12658)⁻¹ : Kˣ) : K) =
            FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) *
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α))⁻¹ := by
          rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.spanSingleton_mul_spanSingleton]
          simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        have hsα : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α) ≠ 0 :=
          FractionalIdeal.spanSingleton_ne_zero_iff.mpr h_loc_12658
        have h_loc_4270 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) ≠ 0 :=
          FractionalIdeal.spanSingleton_ne_zero_iff.mpr h_le_3678
        rw [commuting_matrix_polynomial_relation, FractionalIdeal.count_mul K v h_loc_4270 (inv_ne_zero hsα), FractionalIdeal.count_inv]
        have hf := congrArg (fun I : Ideal (𝓞 K) => (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) hrel
        simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] at hf
        have h_loc_24499 : ((Ideal.relNorm (𝓞 K) A : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr hA)
        have h_loc_13642 : ((Ideal.relNorm (𝓞 K) B : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr hB)
        have hcx : ((ideal_part_away_from_set (T ∪ ultrametric_theta_torsion_criterion K m) (Ideal.span {x}) : Ideal (𝓞 K)) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr (ideal_part_nonzero_and_coprime m hm _ hS _ hx').1
        have h_mem_2362 : ((ideal_part_away_from_set (T ∪ ultrametric_theta_torsion_criterion K m) (Ideal.span {y}) : Ideal (𝓞 K)) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr (ideal_part_nonzero_and_coprime m hm _ hS _ hy').1
        have hc := congrArg (FractionalIdeal.count K v) hf
        rw [FractionalIdeal.count_mul K v (mul_ne_zero hsα h_loc_24499) hcx,
          FractionalIdeal.count_mul K v hsα h_loc_24499,
          FractionalIdeal.count_mul K v (mul_ne_zero h_loc_4270 h_loc_13642) h_mem_2362,
          FractionalIdeal.count_mul K v h_loc_4270 h_loc_13642] at hc
        have house_zero_2 : ∀ I : Ideal (𝓞 K), FractionalIdeal.count K v
            ((ideal_part_away_from_set (T ∪ ultrametric_theta_torsion_criterion K m) I : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 := by
          intro I
          apply count_prod_eq_zero
          intro P hP
          rw [Multiset.mem_filter] at hP
          refine ⟨UniqueFactorizationMonoid.prime_of_normalized_factor P hP.1, ?_⟩
          rintro rfl
          exact hP.2 hpS
        rw [house_zero_2, house_zero_2] at hc
        have h_le_1245 := count_relative_norm (M := M) v A hA
        have h_loc_15222 := count_relative_norm (M := M) v B hB
        have heq : FractionalIdeal.count K v
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β)) +
            -FractionalIdeal.count K v
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α)) =
            FractionalIdeal.count K v
              ((Ideal.relNorm (𝓞 K) A : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) -
            FractionalIdeal.count K v
              ((Ideal.relNorm (𝓞 K) B : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
          linarith
        rw [heq]
        exact dvd_sub h_le_1245 h_loc_15222
  · rw [s_unit_subgroup, Subgroup.mem_iInf]
    intro q
    rw [Subgroup.mem_iInf]
    rintro ⟨h_loc_19374, h_mem_1460⟩
    refine mem_of_coprime_ideal_relation q h_loc_19374.isPrime _ _ _ ?_ ?_ _ _ hXY ?_ ?_
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hy0 hβ.1) (lie_103 _ ha₁)) (lie_103 _ hb₂)
    · have hwK : ((a * w⁻¹ : Kˣ) : K) = (x : K) * (α : K) * (n : K) / ((y : K) * (β : K)) := by
        simp only [w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, haK]
        field_simp
      rw [hwK, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hlo_123 h_le_3678)]
      push_cast
      linear_combination ((x : K) * (α : K) * (y : K) * (β : K)) * hn
    · intro h
      rcases (h_loc_19374.isPrime.mul_le).mp h with h | h
      · exact h_mem_1460 (h_loc_818 q h_loc_19374.isPrime h)
      · obtain ⟨Q, hQ, h_loc_10616, hQq⟩ := exists_maximal_over_of_rel_norm_le unit_scale_pair_approx hme_112 q h_loc_19374.isPrime h
        exact h_mem_1460 (Finset.mem_union_left _ (hQq ▸ h_arg_9193 Q hQ h_loc_10616))
    · intro h
      rcases (h_loc_19374.isPrime.mul_le).mp h with h | h
      · exact h_mem_1460 (h_loc_19078 q h_loc_19374.isPrime h)
      · obtain ⟨Q, hQ, h_loc_10616, hQq⟩ := exists_maximal_over_of_rel_norm_le JB hJB q h_loc_19374.isPrime h
        exact h_mem_1460 (Finset.mem_union_left _ (hQq ▸ h_arg_1363 Q hQ h_loc_10616))

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
