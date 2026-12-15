import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.MemCongruenceSubgroupIff_M45720
import P.UnitSubgroup_M63431

namespace Deduction_1.IdealSeries.differential_continuity_condition_2

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open scoped Pointwise
open IsDedekindDomain Polynomial

private lemma primitive_root_unit_estimate {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) [IsGalois K L]
    {w : Kˣ} (h : unit_extension_condition K n L {w}) (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ)
    (hk : 2 * two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (Ideal.span {(n : 𝓞 K)}) p < k)
    (hw : w ∈ unit_subgroup K n ⊔ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p k)
    (Q : Ideal (𝓞 L)) (hQ : Q.IsMaximal) (hQp : Q.under (𝓞 K) = p)
    (σ : Gal(L/K)) (hσ : σ • Q = Q) : σ = 1 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have := hp.isPrime
  have := hQ.isPrime
  obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp hw
  obtain ⟨x, rfl⟩ := hy
  obtain ⟨g₁, g₂, hg₁, hg₂, h_mem_2380, hgk⟩ := (two_operator_vanishing_principle.submodule_group_condition_8.mem_congruence_subgroup_iff p k z).mp hz
  obtain ⟨α, hα⟩ := h.1 w (Set.mem_singleton w)
  have h_mem_2302 : IsPrimitiveRoot (algebraMap K L ζ) (n' + 1) :=
    hζ.map_of_injective (algebraMap K L).injective
  have hw0 : (w : K) ≠ 0 := w.ne_zero
  have h_ne_zero_879 : α ^ (n' + 1) ≠ 0 := by
    rw [hα]; exact (_root_.map_ne_zero _).mpr hw0
  have hα0 : α ≠ 0 := fun h0 => h_ne_zero_879 (by rw [h0, zero_pow (Nat.succ_ne_zero n')])
  have h_loc_5199 : (σ α / α) ^ (n' + 1) = 1 := by
    rw [div_pow, ← map_pow, hα, AlgEquiv.commutes, ← hα, div_self h_ne_zero_879]
  obtain ⟨c, -, hc⟩ := h_mem_2302.eq_pow_of_pow_eq_one h_loc_5199
  have h_loc_24720 : σ α = algebraMap K L ζ ^ c * α := by rw [hc, div_mul_cancel₀ _ hα0]
  suffices hc1 : algebraMap K L ζ ^ c = 1 by
    apply h.2 σ
    rintro α' ⟨u, hu, hα'⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    have h' : (α' / α) ^ (n' + 1) = 1 := by rw [div_pow, hα', ← hα, div_self h_ne_zero_879]
    obtain ⟨j, -, hj⟩ := h_mem_2302.eq_pow_of_pow_eq_one h'
    have h_loc_15407 : α' = algebraMap K L ζ ^ j * α := by rw [hj, div_mul_cancel₀ _ hα0]
    rw [h_loc_15407, map_mul, map_pow, h_loc_24720, hc1, one_mul, AlgEquiv.commutes]
  have hx0 : (x : K) ≠ 0 := x.ne_zero
  have hwx : (w : K) = (x : K) ^ (n' + 1) * z := by
    rw [← hyz, Units.val_mul, powMonoidHom_apply, Units.val_pow_eq_pow_val]
  have h_loc_13390 : (algebraMap K L ((g₂ : K) / x) * α) ^ (n' + 1) =
      algebraMap K L (((g₂ ^ n' * g₁ : 𝓞 K)) : K) := by
    rw [mul_pow, hα, ← map_pow, ← map_mul, hwx]
    congr 1
    have e : ((g₂ ^ n' * g₁ : 𝓞 K) : K) = (g₂ : K) ^ n' * (g₁ : K) := by
      push_cast; ring
    rw [e, ← h_mem_2380, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hx0)]
    ring
  have hint : IsIntegral ℤ (algebraMap K L ((g₂ : K) / x) * α) := by
    refine IsIntegral.of_pow (Nat.succ_pos n') ?_
    rw [h_loc_13390]
    exact IsIntegral.algebraMap (RingOfIntegers.isIntegral_coe _)
  let B : 𝓞 L := ⟨_, hint⟩
  let Z : 𝓞 L := ⟨_, h_mem_2302.isIntegral (Nat.succ_pos n')⟩
  let G : 𝓞 L := algebraMap (𝓞 K) (𝓞 L) g₂
  have int_109 : IsPrimitiveRoot Z (n' + 1) :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 L) L) h_mem_2302 RingOfIntegers.coe_injective
  have h_le_952 : B ^ (n' + 1) = algebraMap (𝓞 K) (𝓞 L) (g₂ ^ n' * g₁) := by
    apply RingOfIntegers.ext
    exact (map_pow (algebraMap (𝓞 L) L) B (n' + 1)).trans (h_loc_13390.trans rfl)
  have hpne : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  have h_ne_zero_983 : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField L)
  let complex_coordinate_components : HeightOneSpectrum (𝓞 K) := ⟨p, hp.isPrime, hpne⟩
  let indexed_auxiliary_polynomial_1 : HeightOneSpectrum (𝓞 L) := ⟨Q, hQ.isPrime, h_ne_zero_983⟩
  have h_loc_24063 : indexed_auxiliary_polynomial_1.asIdeal.LiesOver complex_coordinate_components.asIdeal := ⟨hQp.symm⟩
  have hV1 : ∀ t : 𝓞 L, t ∉ Q → indexed_auxiliary_polynomial_1.intValuation t = 1 :=
    fun t ht => (indexed_auxiliary_polynomial_1.intValuation_eq_one_iff_mem_primeCompl t).mpr ht
  have h_loc_2455 : ∀ t : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) t ∈ Q → t ∈ p := by
    intro t ht; rw [← hQp]; exact ht
  have h_le_420 : indexed_auxiliary_polynomial_1.intValuation G = 1 := hV1 G (fun hG => hg₂ (h_loc_2455 _ hG))
  have h_le_6061 : indexed_auxiliary_polynomial_1.intValuation Z = 1 := by
    refine hV1 Z (fun h_le_659 => hQ.ne_top ?_)
    have := Q.pow_mem_of_mem h_le_659 (n' + 1) (Nat.succ_pos _)
    rw [int_109.pow_eq_one] at this
    exact (Ideal.eq_top_iff_one _).mpr this
  have h_loc_5647 : indexed_auxiliary_polynomial_1.intValuation B = 1 := by
    refine hV1 B (fun h_loc_22689 => ?_)
    have h1 := Q.pow_mem_of_mem h_loc_22689 (n' + 1) (Nat.succ_pos _)
    rw [h_le_952] at h1
    have h2 := h_loc_2455 _ h1
    rcases hp.isPrime.mem_or_mem h2 with h3 | h3
    · exact hg₂ (hp.isPrime.mem_of_pow_mem _ h3)
    · exact hg₁ h3
  obtain ⟨j₀, -, degree_budget⟩ := Finset.exists_min_image (Finset.range (n' + 1))
    (fun j => indexed_auxiliary_polynomial_1.intValuation (B - Z ^ j * G)) ⟨0, by simp⟩
  have stable_subspace_of_commuting_span : ∀ j : ℕ, indexed_auxiliary_polynomial_1.intValuation (B - Z ^ j₀ * G) ≤ indexed_auxiliary_polynomial_1.intValuation (B - Z ^ j * G) := by
    intro j
    have hj : Z ^ j = Z ^ (j % (n' + 1)) := by
      conv_lhs => rw [← Nat.mod_add_div j (n' + 1), pow_add, pow_mul, int_109.pow_eq_one, one_pow, mul_one]
    rw [hj]
    exact degree_budget _ (Finset.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _)))
  set γ := B - Z ^ j₀ * G with hγ
  have height_bound_prod : B ^ (n' + 1) - G ^ (n' + 1) =
      (∏ i ∈ Finset.range n', (B - Z ^ (i + 1) * (Z ^ j₀ * G))) * γ := by
    have e : (Z ^ j₀ * G) ^ (n' + 1) = G ^ (n' + 1) := by
      rw [mul_pow, ← pow_mul, mul_comm j₀, pow_mul, int_109.pow_eq_one, one_pow, one_mul]
    have := congrArg (Polynomial.eval B) (X_pow_sub_C_eq_prod int_109 (Nat.succ_pos n') e)
    simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod] at this
    rw [this, Finset.prod_range_succ', pow_zero, one_mul]
  have hfac : ∀ i, indexed_auxiliary_polynomial_1.intValuation (1 - Z ^ (i + 1)) ≤
      indexed_auxiliary_polynomial_1.intValuation (B - Z ^ (i + 1) * (Z ^ j₀ * G)) := by
    intro i
    have e : (1 - Z ^ (i + 1)) * (Z ^ j₀ * G) = (B - Z ^ (i + 1) * (Z ^ j₀ * G)) - γ := by
      rw [hγ]; ring
    have h1 : indexed_auxiliary_polynomial_1.intValuation ((1 - Z ^ (i + 1)) * (Z ^ j₀ * G)) = indexed_auxiliary_polynomial_1.intValuation (1 - Z ^ (i + 1)) := by
      rw [map_mul, map_mul, map_pow, h_le_6061, h_le_420, one_pow, mul_one, mul_one]
    rw [← h1, e]
    refine (Valuation.map_sub _ _ _).trans (max_le le_rfl ?_)
    have := stable_subspace_of_commuting_span (i + 1 + j₀)
    rwa [pow_add, mul_assoc] at this
  have h_loc_8461 : ((n' + 1 : ℕ) : 𝓞 L) = ∏ i ∈ Finset.range n', (1 - Z ^ (i + 1)) := by
    rw [int_109.prod_one_sub_pow_eq_order]; push_cast; ring
  have form_nonneg_of_mem : ((n' + 1 : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n')
  have h_loc_25044 : indexed_auxiliary_polynomial_1.intValuation ((n' + 1 : ℕ) : 𝓞 L) ≤
      ∏ i ∈ Finset.range n', indexed_auxiliary_polynomial_1.intValuation (B - Z ^ (i + 1) * (Z ^ j₀ * G)) := by
    rw [h_loc_8461, map_prod]; exact Finset.prod_le_prod (fun i _ => hfac i)
  have hlt : indexed_auxiliary_polynomial_1.intValuation (B ^ (n' + 1) - G ^ (n' + 1)) <
      indexed_auxiliary_polynomial_1.intValuation ((n' + 1 : ℕ) : 𝓞 L) ^ 2 := by
    have h_lt_646 : B ^ (n' + 1) - G ^ (n' + 1) = algebraMap (𝓞 K) (𝓞 L) (g₂ ^ n' * (g₁ - g₂)) := by
      rw [h_le_952, ← map_pow, ← map_sub]; congr 1; ring
    have hlo_169 : ((n' + 1 : ℕ) : 𝓞 L) = algebraMap (𝓞 K) (𝓞 L) ((n' + 1 : ℕ) : 𝓞 K) :=
      (map_natCast _ _).symm
    have he0 : complex_coordinate_components.asIdeal.ramificationIdx' indexed_auxiliary_polynomial_1.asIdeal ≠ 0 :=
      Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver indexed_auxiliary_polynomial_1.asIdeal hpne
    have hc : complex_coordinate_components.intValuation (g₂ ^ n' * (g₁ - g₂)) ≤ WithZero.exp (-(k : ℤ)) :=
      (complex_coordinate_components.intValuation_le_pow_iff_mem _ k).mpr (Ideal.mul_mem_left _ _ hgk)
    have h_loc_21909 : WithZero.exp (-((two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (Ideal.span {((n' + 1 : ℕ) : 𝓞 K)}) p : ℕ) : ℤ)) ≤
        complex_coordinate_components.intValuation ((n' + 1 : ℕ) : 𝓞 K) := by
      rw [complex_coordinate_components.exp_le_intValuation_iff_emultiplicity_le]
      have commuting_matrix_polynomial_relation : Ideal.span {((n' + 1 : ℕ) : 𝓞 K)} ≠ 0 := by
        rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n')
      rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors complex_coordinate_components.irreducible commuting_matrix_polynomial_relation,
        normalize_eq]
      exact le_rfl
    rw [h_lt_646, hlo_169, ← HeightOneSpectrum.intValuation_liesOver complex_coordinate_components indexed_auxiliary_polynomial_1,
      ← HeightOneSpectrum.intValuation_liesOver complex_coordinate_components indexed_auxiliary_polynomial_1]
    set e := complex_coordinate_components.asIdeal.ramificationIdx' indexed_auxiliary_polynomial_1.asIdeal with he
    set v := two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (Ideal.span {((n' + 1 : ℕ) : 𝓞 K)}) p with wed_100
    calc complex_coordinate_components.intValuation (g₂ ^ n' * (g₁ - g₂)) ^ e ≤ WithZero.exp (-(k : ℤ)) ^ e :=
          pow_le_pow_left' hc e
      _ < (WithZero.exp (-(v : ℤ)) ^ e) ^ 2 := by
        rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_lt_exp]
        have h1 : 2 * v * e < k * e := Nat.mul_lt_mul_of_pos_right hk (Nat.pos_of_ne_zero he0)
        have h2 : ((2 * v * e : ℕ) : ℤ) < ((k * e : ℕ) : ℤ) := by exact_mod_cast h1
        simp only [smul_neg, nsmul_eq_mul]
        push_cast at h2 ⊢
        nlinarith
      _ ≤ (complex_coordinate_components.intValuation ((n' + 1 : ℕ) : 𝓞 K) ^ e) ^ 2 :=
          pow_le_pow_left' (pow_le_pow_left' h_loc_21909 e) 2
  have h_loc_6285 : indexed_auxiliary_polynomial_1.intValuation γ < indexed_auxiliary_polynomial_1.intValuation ((n' + 1 : ℕ) : 𝓞 L) := by
    by_contra has_independent_restrictions
    rw [not_lt] at has_independent_restrictions
    have e2 : indexed_auxiliary_polynomial_1.intValuation (B ^ (n' + 1) - G ^ (n' + 1)) =
        indexed_auxiliary_polynomial_1.intValuation γ * ∏ i ∈ Finset.range n', indexed_auxiliary_polynomial_1.intValuation (B - Z ^ (i + 1) * (Z ^ j₀ * G)) := by
      rw [height_bound_prod, map_mul, map_prod, mul_comm]
    have h3 := mul_le_mul' has_independent_restrictions h_loc_25044
    rw [← e2, ← sq] at h3
    exact absurd hlt (not_lt.mpr h3)
  set m := multiplicity Q (Ideal.span {((n' + 1 : ℕ) : 𝓞 L)}) with hm
  have hVn : indexed_auxiliary_polynomial_1.intValuation ((n' + 1 : ℕ) : 𝓞 L) = WithZero.exp (-(m : ℤ)) :=
    indexed_auxiliary_polynomial_1.intValuation_eq_exp_neg_multiplicity form_nonneg_of_mem
  have h_loc_19956 : ∀ t : 𝓞 L, indexed_auxiliary_polynomial_1.intValuation t < indexed_auxiliary_polynomial_1.intValuation ((n' + 1 : ℕ) : 𝓞 L) →
      t ∈ Q ^ (m + 1) := by
    intro t ht
    rw [hVn] at ht
    have h1 : ¬ (WithZero.exp (-(m : ℤ)) ≤ indexed_auxiliary_polynomial_1.intValuation t) := not_le.mpr ht
    rw [indexed_auxiliary_polynomial_1.exp_le_intValuation_iff_emultiplicity_le] at h1
    have h2 : ((m + 1 : ℕ) : ℕ∞) ≤ emultiplicity indexed_auxiliary_polynomial_1.asIdeal (Ideal.span {t}) := by
      push_cast; exact Order.add_one_le_of_lt (not_le.mp h1)
    exact (indexed_auxiliary_polynomial_1.intValuation_le_pow_iff_mem t (m + 1)).mp
      ((indexed_auxiliary_polynomial_1.intValuation_le_exp_iff_le_emultiplicity).mpr h2)
  have h_loc_14834 : ∀ t : 𝓞 L, t ∈ Q ^ (m + 1) →
      indexed_auxiliary_polynomial_1.intValuation t < indexed_auxiliary_polynomial_1.intValuation ((n' + 1 : ℕ) : 𝓞 L) := by
    intro t ht
    have := (indexed_auxiliary_polynomial_1.intValuation_le_pow_iff_mem t (m + 1)).mpr ht
    rw [hVn]
    refine lt_of_le_of_lt this ?_
    rw [WithZero.exp_lt_exp]; push_cast; omega
  have h_loc_12610 : σ • γ ∈ Q ^ (m + 1) := by
    have := Ideal.smul_mem_pointwise_smul σ γ _ (h_loc_19956 γ h_loc_6285)
    rwa [smul_pow', hσ] at this
  have h_ne_zero_707 : σ • B = Z ^ c * B := by
    apply RingOfIntegers.ext
    change σ (algebraMap K L ((g₂ : K) / x) * α) = algebraMap (𝓞 L) L (Z ^ c * B)
    rw [map_mul (algebraMap (𝓞 L) L), map_pow (algebraMap (𝓞 L) L)]
    change σ (algebraMap K L ((g₂ : K) / x) * α) =
      (algebraMap K L ζ) ^ c * (algebraMap K L ((g₂ : K) / x) * α)
    rw [map_mul, AlgEquiv.commutes, h_loc_24720]; ring
  have h_le_1516 : σ • G = G := by
    apply RingOfIntegers.ext
    change σ (algebraMap K L (g₂ : K)) = algebraMap K L (g₂ : K)
    exact AlgEquiv.commutes _ _
  have h_loc_12784 : σ • Z = Z := by
    apply RingOfIntegers.ext
    change σ (algebraMap K L ζ) = algebraMap K L ζ
    exact AlgEquiv.commutes _ _
  have h_loc_18492 : σ • γ = Z ^ c * B - Z ^ j₀ * G := by
    rw [hγ, smul_sub, smul_mul', smul_pow', h_ne_zero_707, h_loc_12784, h_le_1516]
  have hdiff : (Z ^ c - 1) * B = σ • γ - γ := by rw [h_loc_18492, hγ]; ring
  have hVc : indexed_auxiliary_polynomial_1.intValuation (Z ^ c - 1) < indexed_auxiliary_polynomial_1.intValuation ((n' + 1 : ℕ) : 𝓞 L) := by
    have h1 : indexed_auxiliary_polynomial_1.intValuation ((Z ^ c - 1) * B) = indexed_auxiliary_polynomial_1.intValuation (Z ^ c - 1) := by
      rw [map_mul, h_loc_5647, mul_one]
    rw [← h1, hdiff]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (h_loc_14834 _ h_loc_12610) h_loc_6285)
  have hZc : Z ^ c = 1 := by
    by_contra eva_108
    have hr : Z ^ c = Z ^ (c % (n' + 1)) := by
      conv_lhs => rw [← Nat.mod_add_div c (n' + 1), pow_add, pow_mul, int_109.pow_eq_one, one_pow, mul_one]
    have hr0 : c % (n' + 1) ≠ 0 := fun h0 => eva_108 (by rw [hr, h0, pow_zero])
    obtain ⟨s, hs⟩ : ∃ s, c % (n' + 1) = s + 1 := ⟨c % (n' + 1) - 1, by omega⟩
    have hs' : s < n' := by have := Nat.mod_lt c (by omega : 0 < n' + 1); omega
    have hdvd : (1 - Z ^ (s + 1)) ∣ ((n' + 1 : ℕ) : 𝓞 L) := by
      rw [h_loc_8461]; exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hs')
    obtain ⟨y', hy'⟩ := hdvd
    have h1 : indexed_auxiliary_polynomial_1.intValuation ((n' + 1 : ℕ) : 𝓞 L) ≤ indexed_auxiliary_polynomial_1.intValuation (Z ^ c - 1) := by
      rw [hy', map_mul, hr, hs, ← Valuation.map_neg, neg_sub]
      exact mul_le_of_le_one_right' (indexed_auxiliary_polynomial_1.intValuation_le_one y')
    exact absurd hVc (not_lt.mpr h1)
  have := congrArg (algebraMap (𝓞 L) L) hZc
  rw [map_pow, map_one] at this
  exact this

theorem principal_ideal_short_vector_bound {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) [IsGalois K L]
    {w : Kˣ} (h : unit_extension_condition K n L {w}) (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ)
    (hk : 2 * two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (Ideal.span {(n : 𝓞 K)}) p < k)
    (hw : w ∈ unit_subgroup K n ⊔ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p k) :
    ¬ two_operator_vanishing_principle.ideal_galois_condition K L p ∧ two_operator_vanishing_principle.frobenius_scaling_of_pow_mem_subring K L p = 1 := by
  have key : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.under (𝓞 K) = p →
      ∀ σ : Gal(L/K), σ • Q = Q → σ = 1 :=
    fun Q hQ hQp σ hσ => primitive_root_unit_estimate hn hζ h p hp k hk hw Q hQ hQp σ hσ
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, hQ, hQp, eva_108⟩
    apply eva_108
    rw [eq_bot_iff]
    intro σ hσ
    rw [Subgroup.mem_bot]
    exact key Q hQ hQp σ (MulAction.mem_stabilizer_iff.mp (Ideal.inertia_le_stabilizer Q hσ))
  · unfold two_operator_vanishing_principle.frobenius_scaling_of_pow_mem_subring
    split_ifs with hex
    · obtain ⟨Q, hQ, hQp, hfr⟩ := hex.choose_spec
      have := hQ.isPrime
      exact key Q hQ hQp _ (MulAction.mem_stabilizer_iff.mp hfr.mem_stabilizer)
    · rfl

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
