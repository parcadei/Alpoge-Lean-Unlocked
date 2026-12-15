import P.ExistsGluedResidueData_M97681
import P.IntegralFamilySub_M57072
import P.IntegralPolynomialExtensionLemma_M29504
import P.InfinitePlaceApplyLeHouse_M63793
import P.IntegralFamilySub_M13919
import P.HouseLeOfForallLe_M49718
import P.AuxiliaryPolynomialBoundsPow_M90945
import P.DegreeBoundLowerEstimates_M39103
import P.TwoPowLeExp_M15500
import P.TwoPowLeExp_M36104
import P.TwoPowLeExp_M29457
import P.HeightLeOfSumBounds_M66383
import P.PolynomialGrowthBoundAdd_M22257
import P.MemIffCoeffEqZeroOfDegreeLt_M03798
import P.SquareCornerBounds_M02773
import P.TwoLeDegreeExponentialBound_M80423
import P.TwoPowLeExp_M70324
import P.InfinitePlaceApplyLeHouse_M46165
import P.PrimeFactorsAtChart_M49471
import P.FinitePolynomialSystemEstimate_M14987
import P.PolynomialBoundNonneg_M83887
import P.DegreeEqCard_M38549
import P.PowMulMemOfSpanMulLe_M70031
import P.ProdVarsPowEqMonomial_M27772
import P.TwoLeDegreeExponentialBound_M54816
import P.NumberFieldPolynomialConditionHolds_M10909
import P.OneLeChartFinrank_M09889
import P.HouseLeOfForallLe_M41342

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField MvPolynomial

private theorem ideal_generator_reduction {R : Type*} [CommRing R] [IsNoetherianRing R] {r : ℕ}
    {I M : Ideal R} [hI : I.IsPrime] (hM : M.IsMaximal) (hIM : I ≤ M) (eva_108 : I ≠ M)
    (g : Fin (r + 1) → R) (hg : Ideal.span (Set.range g) = M) (π t : R) (hπ : π ∈ M)
    (ht : t ∉ M) (hloc : ∀ x ∈ M, ∃ c, t * x - c * π ∈ I) :
    ∃ f : Fin r → R, (∀ i, f i ∈ I) ∧ ∃ t' ∉ M, ∀ P ∈ I, t' * P ∈ Ideal.span (Set.range f) := by
  classical
  have hlo_136 : ∀ x ∈ M, ∃ a : Fin (r + 1) → R, ∑ i, a i * g i = x := by
    intro x hx
    rw [← hg] at hx
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx
    exact ⟨a, by simpa [smul_eq_mul] using ha⟩
  have h_mem_796 : t ∉ I := fun h ↦ ht (hIM h)
  have h_loc_7964 : π ∉ I := by
    intro h
    refine eva_108 (le_antisymm hIM fun x hx ↦ ?_)
    obtain ⟨c, hc⟩ := hloc x hx
    have htx : t * x ∈ I := by simpa using I.add_mem hc (I.mul_mem_left c h)
    exact (hI.mem_or_mem htx).resolve_left h_mem_796
  have h_le_8841 : ∀ i, g i ∈ M := fun i ↦ hg ▸ Ideal.subset_span ⟨i, rfl⟩
  choose c hc using fun i ↦ hloc (g i) (h_le_8841 i)
  set h : Fin (r + 1) → R := fun i ↦ t * g i - c i * π with hh
  obtain ⟨b, hb⟩ := hlo_136 π hπ
  have key : (t - ∑ i, b i * c i) * π = ∑ i, b i * h i := by
    have h_loc_14342 : t * π = ∑ i, b i * (t * g i) := by
      rw [← hb, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [sub_mul, h_loc_14342, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [hh]; ring
  have h_le_7727 : (t - ∑ i, b i * c i) ∈ I := by
    have : (t - ∑ i, b i * c i) * π ∈ I := key ▸ I.sum_mem fun i _ ↦ I.mul_mem_left _ (hc i)
    exact (hI.mem_or_mem this).resolve_right h_loc_7964
  obtain ⟨j, hj⟩ : ∃ j, c j ∉ M := by
    by_contra! szp_100
    have hs : ∑ i, b i * c i ∈ M := M.sum_mem fun i _ ↦ M.mul_mem_left _ (szp_100 i)
    exact ht (by simpa using M.add_mem (hIM h_le_7727) hs)
  have h_ne_zero_181 : g j ∉ I := by
    intro h_loc_6318
    have : c j * π ∈ I := by
      have : c j * π = t * g j - h j := by simp only [hh]; ring
      rw [this]
      exact I.sub_mem (I.mul_mem_left _ h_loc_6318) (hc j)
    rcases hI.mem_or_mem this with h' | h'
    · exact hj (hIM h')
    · exact h_loc_7964 h'
  set e : Fin (r + 1) → R := fun i ↦ c j * h i - c i * h j with he
  set f : Fin r → R := fun k ↦ e (j.succAbove k) with hf
  set J := Ideal.span (Set.range f) with blo_104
  have h_loc_991 : ∀ i, e i ∈ J := by
    intro i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · have : e i = 0 := by simp only [he]; ring
      rw [this]
      exact J.zero_mem
    · exact Ideal.subset_span ⟨k, rfl⟩
  have hJI : J ≤ I := by
    rw [blo_104, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact I.sub_mem (I.mul_mem_left _ (hc _)) (I.mul_mem_left _ (hc j))
  have height_pair_one : c j * t ∉ M := fun h' ↦ (hM.isPrime.mem_or_mem h').elim hj ht
  have hsplit : ∀ P ∈ I, ∃ q ∈ J, ∃ w ∈ I, c j * t * P = q + w * g j := by
    intro P hP
    obtain ⟨a, ha⟩ := hlo_136 P (hIM hP)
    refine ⟨∑ i, a i * e i, J.sum_mem fun i _ ↦ J.mul_mem_left _ (h_loc_991 i),
      ∑ i, a i * c i * t, ?_, ?_⟩
    · have local_valuation_transfer_of_variable_family : (∑ i, a i * c i * t) * g j = c j * t * P - ∑ i, a i * e i := by
        rw [← ha, Finset.mul_sum, Finset.sum_mul, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [he, hh]; ring
      have : (∑ i, a i * c i * t) * g j ∈ I := by
        rw [local_valuation_transfer_of_variable_family]
        exact I.sub_mem (I.mul_mem_left _ hP) (hJI (J.sum_mem fun i _ ↦ J.mul_mem_left _ (h_loc_991 i)))
      exact (hI.mem_or_mem this).resolve_right h_ne_zero_181
    · rw [← ha, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [he, hh]; ring
  set N : Submodule R (R ⧸ J) := Submodule.map J.mkQ I with hN
  have h_loc_23636 : N.FG := (IsNoetherian.noetherian I).map _
  have hle : N ≤ M • N := by
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨q, hq, w, hw, h_arg_10693⟩ := hsplit P hP
    obtain ⟨y, z, hz, hyz⟩ := hM.exists_inv height_pair_one
    have h_loc_10914 : J.mkQ P = g j • J.mkQ (y * w) + z • J.mkQ P := by
      rw [← map_smul, ← map_smul, ← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq]
      have : P - (g j • (y * w) + z • P) = y * q := by
        simp only [smul_eq_mul]
        linear_combination y * h_arg_10693 - P * hyz
      rw [this]
      exact J.mul_mem_left _ hq
    rw [h_loc_10914]
    exact add_mem (Submodule.smul_mem_smul (h_le_8841 j) ⟨y * w, I.mul_mem_left _ hw, rfl⟩)
      (Submodule.smul_mem_smul hz ⟨P, hP, rfl⟩)
  obtain ⟨t', h_loc_20956, ht'⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul M N h_loc_23636 hle
  refine ⟨f, fun k ↦ hJI (Ideal.subset_span ⟨k, rfl⟩), t', fun h' ↦ hM.ne_top ?_, fun P hP ↦ ?_⟩
  · rw [Ideal.eq_top_iff_one]
    simpa using M.sub_mem h' h_loc_20956
  · have h0 := ht' _ ⟨P, hP, rfl⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    simpa [smul_eq_mul] using h0

private theorem exists_local_generator_of_prime {O : Type*} [CommRing O] [IsDedekindDomain O]
    {p : Ideal O} [hp : p.IsPrime] (hbot : p ≠ ⊥) :
    ∃ π ∈ p, ∃ a ∉ p, ∀ x ∈ p, ∃ c, a * x = c * π := by
  obtain ⟨π, hπ, h_loc_19987⟩ := SetLike.exists_of_lt (by simpa using Ideal.pow_succ_lt_pow hbot 1)
  have hdvd : p ∣ Ideal.span {π} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hπ)
  obtain ⟨q, hq⟩ := hdvd
  have hqp : ¬ q ≤ p := by
    intro hle
    apply h_loc_19987
    have : Ideal.span {π} ≤ p ^ 2 := by
      rw [hq, pow_two]
      exact Ideal.mul_mono_right hle
    exact this (Ideal.mem_span_singleton_self π)
  obtain ⟨a, haq, hap⟩ := SetLike.not_le_iff_exists.1 hqp
  refine ⟨π, hπ, a, hap, fun x hx ↦ ?_⟩
  have : a * x ∈ Ideal.span {π} := by
    rw [hq, mul_comm a x]
    exact Ideal.mul_mem_mul hx haq
  exact Ideal.mem_span_singleton'.1 this |>.imp fun c hc ↦ hc.symm

private theorem subset_sum_eq_aeval {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R)
    (c : Finset (Fin r) → ℤ) :
    value_1 s c = aeval s (∑ J, C (c J) * ∏ i ∈ J, X i : MvPolynomial (Fin r) ℤ) := by
  simp [value_1, phased_period_coordinate, map_sum, map_prod]

theorem dedekind_polynomial_property : arithmetic_polynomial_specialization := by
  intro hmax F _ _ r s M hsurj hM hle
  set φ : MvPolynomial (Fin r) ℤ →+* 𝓞 F := (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F).toRingHom
    with h_loc_3056
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨c, hc⟩ := hsurj y
    exact ⟨_, (subset_sum_eq_aeval s c).symm.trans hc⟩
  have hrel : witt_constraint_polynomials s = RingHom.ker φ := rfl
  rw [hrel] at hle ⊢
  have hcomap : (M.map φ).comap φ = M := by
    rw [Ideal.comap_map_of_surjective _ hφ, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.2 hle
  have h_loc_6878 : (M.map φ).IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective φ hφ hM).resolve_left fun htop ↦ ?_
    exact hM.ne_top (by rw [← hcomap, htop, Ideal.comap_top])
  have hbot : M.map φ ≠ ⊥ := by
    intro h
    rw [h] at h_loc_6878
    exact RingOfIntegers.not_isField F (Ring.isField_iff_maximal_bot.2 h_loc_6878)
  have eva_108 : RingHom.ker φ ≠ M := by
    intro h
    exact hbot (by rw [Ideal.map_eq_bot_iff_le_ker, h])
  have exists_det_difference_representation : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨q, hq, h_loc_19743⟩ : ∃ q : ℕ, q.Prime ∧ (q : MvPolynomial (Fin r) ℤ) ∈ M := by
    refine ⟨ringChar (𝓞 F ⧸ M.map φ), CharP.char_is_prime (𝓞 F ⧸ M.map φ) _, ?_⟩
    have h1 : ((ringChar (𝓞 F ⧸ M.map φ) : ℕ) : 𝓞 F) ∈ M.map φ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
      exact ringChar.Nat.cast_ringChar (R := 𝓞 F ⧸ M.map φ)
    exact hcomap.le (by rw [Ideal.mem_comap, map_natCast]; exact h1)
  obtain ⟨g, hg⟩ := hmax r M q hM hq h_loc_19743
  obtain ⟨π, hπ, a, ha, hloc⟩ := exists_local_generator_of_prime hbot
  obtain ⟨π', rfl⟩ := hφ π
  obtain ⟨a', rfl⟩ := hφ a
  have hπ' : π' ∈ M := by rw [← hcomap]; exact hπ
  have ha' : a' ∉ M := by rw [← hcomap]; exact ha
  refine ideal_generator_reduction hM hle eva_108 g hg π' a' hπ' ha' fun x hx ↦ ?_
  obtain ⟨c, hc⟩ := hloc (φ x) (Ideal.mem_map_of_mem φ hx)
  obtain ⟨c', rfl⟩ := hφ c
  exact ⟨c', by rw [RingHom.mem_ker, map_sub, map_mul, map_mul, hc, sub_self]⟩

end w_arith.AllDegreesForm_1

end

namespace w_arith.AllDegreesForm_1

open Finset

private lemma mem_degree_window_iff_1 {r m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ witt_root_ceiling_bounds r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [witt_root_ceiling_bounds, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨k, hk, hμ⟩
    have hd : μ.degree = k := (Finsupp.degree_eq_sum μ).trans hμ
    rw [hd]
    exact hk
  · intro h
    exact ⟨μ.degree, h, (Finsupp.degree_eq_sum μ).symm⟩

private lemma coeff_le_degree_of_nonneg {r : ℕ} (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact single_le_sum (fun j _ => Nat.zero_le (μ j)) (mem_univ i)

private lemma mul_add_lt_mul_add {x x' c c' B : ℕ} (hx : x < x') (hc : c < B) :
    x * B + c < x' * B + c' :=
  calc x * B + c < x * B + B := by omega
    _ = (x + 1) * B := by ring
    _ ≤ x' * B := Nat.mul_le_mul_right B hx
    _ ≤ x' * B + c' := Nat.le_add_right _ _

private def shifted_multiindex_weight {r : ℕ} (m : ℕ) (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ℕ :=
  ((m - (μ.degree - μ i₁)) * (m + 1) + (m - μ i₂)) * (m + 1) + μ i₁

private lemma index_weight_lt_of_transfer {r m : ℕ} {i₁ i₂ : Fin r} {μ ν : Fin r →₀ ℕ} (hμ : μ ∈ witt_root_ceiling_bounds r m)
    (hν : ν ∈ witt_root_ceiling_bounds r m) (h : ArithmeticProductHypotheses i₁ i₂ ν μ) : shifted_multiindex_weight m i₁ i₂ ν < shifted_multiindex_weight m i₁ i₂ μ := by
  have hμm := (mem_degree_window_iff_1.1 hμ).2
  have h_mem_876 := (mem_degree_window_iff_1.1 hν).2
  have hμ₁ := coeff_le_degree_of_nonneg μ i₁
  have hμ₂ := coeff_le_degree_of_nonneg μ i₂
  have hν₁ := coeff_le_degree_of_nonneg ν i₁
  have hν₂ := coeff_le_degree_of_nonneg ν i₂
  unfold shifted_multiindex_weight
  rcases h with (h | ⟨h₁, h₂⟩) | ⟨h₁, h₂, h₃⟩
  · exact mul_add_lt_mul_add (mul_add_lt_mul_add (by omega) (by omega)) (by omega)
  · rw [h₁]
    exact mul_add_lt_mul_add (by omega) (by omega)
  · rw [h₁, h₂]
    omega

private def transfer_multiindex {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivMapDomain (Equiv.swap i₁ i₂) μ

private lemma swap_exponents_apply {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) (j : Fin r) :
    transfer_multiindex i₁ i₂ μ j = μ (Equiv.swap i₁ i₂ j) := by
  simp [transfer_multiindex, Finsupp.equivMapDomain_apply]

private lemma degree_swap_exponents {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    (transfer_multiindex i₁ i₂ μ).degree = μ.degree := by
  simp only [Finsupp.degree_eq_sum, swap_exponents_apply]
  exact Equiv.sum_comp (Equiv.swap i₁ i₂) (fun j => μ j)

private lemma swap_exponents_involutive {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    transfer_multiindex i₁ i₂ (transfer_multiindex i₁ i₂ μ) = μ := by
  ext j
  simp [swap_exponents_apply]

private def bounded_exponent_vectors (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  (range (k + 1)).biUnion fun j => finsuppAntidiag univ j

private lemma mem_degree_finset_iff {r k : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ bounded_exponent_vectors r k ↔ μ.degree ≤ k := by
  simp only [bounded_exponent_vectors, mem_biUnion, mem_range, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨j, hj, hμ⟩
    have hd : μ.degree = j := (Finsupp.degree_eq_sum μ).trans hμ
    omega
  · intro h
    exact ⟨μ.degree, by omega, (Finsupp.degree_eq_sum μ).symm⟩

private lemma card_multiindices_le_2 (r k : ℕ) : (bounded_exponent_vectors r k).card ≤ (r + 1) ^ k := by
  induction k with
  | zero =>
    have hsub : bounded_exponent_vectors r 0 ⊆ {0} := by
      intro μ hμ
      rw [mem_degree_finset_iff, Finsupp.degree_eq_sum, Nat.le_zero, sum_eq_zero_iff] at hμ
      rw [mem_singleton]
      ext j
      simpa using hμ j (mem_univ j)
    simpa using card_le_card hsub
  | succ k ih =>
    have hsub : bounded_exponent_vectors r (k + 1) ⊆ ((univ : Finset (Option (Fin r))) ×ˢ bounded_exponent_vectors r k).image
        fun p => p.2 + p.1.elim 0 fun i => Finsupp.single i 1 := by
      intro μ hμ
      rw [mem_degree_finset_iff] at hμ
      rw [mem_image]
      by_cases hk : μ.degree ≤ k
      · exact ⟨(none, μ), mem_product.2 ⟨mem_univ _, mem_degree_finset_iff.2 hk⟩, by simp⟩
      · have eva_108 : ∃ i, μ i ≠ 0 := by
          by_contra szp_100
          simp only [not_exists, not_not] at szp_100
          rw [Finsupp.degree_eq_sum, sum_eq_zero fun i _ => szp_100 i] at hk
          omega
        obtain ⟨i, hi⟩ := eva_108
        have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
        have log_height_add_le_of_finrank_le : μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := tsub_add_cancel_of_le hle
        have exists_weighted_homogeneous_monic_relation : (μ - Finsupp.single i 1).degree + 1 = μ.degree := by
          conv_rhs => rw [← log_height_add_le_of_finrank_le]
          rw [map_add, Finsupp.degree_single]
        have hν : μ - Finsupp.single i 1 ∈ bounded_exponent_vectors r k := mem_degree_finset_iff.2 (by omega)
        refine ⟨(some i, μ - Finsupp.single i 1), mem_product.2 ⟨mem_univ _, hν⟩, ?_⟩
        simpa using log_height_add_le_of_finrank_le
    calc (bounded_exponent_vectors r (k + 1)).card ≤ _ := card_le_card hsub
      _ ≤ _ := card_image_le
      _ = (r + 1) * (bounded_exponent_vectors r k).card := by simp [card_product]
      _ ≤ (r + 1) * (r + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ = (r + 1) ^ (k + 1) := by ring

private lemma eq_single_of_degree_eq_apply {r : ℕ} {i₁ : Fin r} {μ : Fin r →₀ ℕ}
    (h : μ.degree = μ i₁) : μ = Finsupp.single i₁ (μ i₁) := by
  rw [Finsupp.degree_eq_sum, ← add_sum_erase _ _ (mem_univ i₁)] at h
  have hz := sum_eq_zero_iff.1 (show ∑ j ∈ univ.erase i₁, μ j = 0 by omega)
  ext j
  by_cases hj : j = i₁
  · subst hj
    simp
  · rw [Finsupp.single_eq_of_ne hj]
    exact hz j (mem_erase.2 ⟨hj, mem_univ j⟩)

theorem finite_support_criterion : arithmetic_mv_polynomial_condition := by
  intro r m i₁ i₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · classical
    let E := witt_root_ceiling_bounds r m
    let code : (Fin r →₀ ℕ) → ℕ := fun μ => if h : μ ∈ E then (E.equivFin ⟨μ, h⟩ : ℕ) else 0
    have h_loc_4981 : ∀ μ ∈ E, code μ < E.card := by
      intro μ hμ
      simp only [code, hμ, ↓reduceDIte]
      exact (E.equivFin ⟨μ, hμ⟩).isLt
    refine ⟨fun μ => shifted_multiindex_weight m i₁ i₂ μ * E.card + code μ, ?_, ?_⟩
    · intro μ hμ ν hν h
      have hlo_102 : shifted_multiindex_weight m i₁ i₂ μ = shifted_multiindex_weight m i₁ i₂ ν := by
        rcases lt_trichotomy (shifted_multiindex_weight m i₁ i₂ μ) (shifted_multiindex_weight m i₁ i₂ ν) with hlt | heq | hgt
        · exact absurd h (ne_of_lt (mul_add_lt_mul_add hlt (h_loc_4981 μ hμ)))
        · exact heq
        · exact absurd h (ne_of_gt (mul_add_lt_mul_add hgt (h_loc_4981 ν hν)))
      have hc : code μ = code ν := by
        simp only [hlo_102] at h
        omega
      simp only [code, show μ ∈ E from hμ, show ν ∈ E from hν, ↓reduceDIte] at hc
      have := E.equivFin.injective (Fin.ext hc)
      exact congrArg Subtype.val this
    · intro μ hμ ν hν h
      exact mul_add_lt_mul_add (index_weight_lt_of_transfer hμ hν h) (h_loc_4981 ν hν)
  · simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
    refine sum_nbij' (transfer_multiindex i₁ i₂) (transfer_multiindex i₁ i₂) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [mem_degree_window_iff_1, degree_swap_exponents]
      exact mem_degree_window_iff_1.1 hμ
    · intro μ hμ
      rw [mem_degree_window_iff_1, degree_swap_exponents]
      exact mem_degree_window_iff_1.1 hμ
    · intro μ _
      exact swap_exponents_involutive i₁ i₂ μ
    · intro μ _
      exact swap_exponents_involutive i₁ i₂ μ
    · intro μ _
      rw [degree_swap_exponents, swap_exponents_apply, Equiv.swap_apply_right]
  · calc (witt_root_ceiling_bounds r m).card ≤ (bounded_exponent_vectors r m).card := by
          refine card_le_card fun μ hμ => mem_degree_finset_iff.2 ?_
          exact (mem_degree_window_iff_1.1 hμ).2.le
      _ ≤ (r + 1) ^ m := card_multiindices_le_2 r m
  · have hsub : (witt_root_ceiling_bounds r m).filter (fun μ => μ.degree = μ i₁) ⊆
        (Ico 1 m).image fun k => Finsupp.single i₁ k := by
      intro μ hμ
      rw [mem_filter] at hμ
      obtain ⟨h_le_3748, exists_weighted_homogeneous_monic_relation⟩ := hμ
      rw [mem_image]
      refine ⟨μ i₁, ?_, (eq_single_of_degree_eq_apply exists_weighted_homogeneous_monic_relation).symm⟩
      rw [mem_Ico, ← exists_weighted_homogeneous_monic_relation]
      exact mem_degree_window_iff_1.1 h_le_3748
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (Ico 1 m).card := card_image_le
      _ ≤ m := by simp

theorem witt_index_rank_and_card_bounds : arithmetic_mv_polynomial_condition := finite_support_criterion

end w_arith.AllDegreesForm_1

namespace w_arith.AllDegreesForm_1

theorem finite_coding_hypotheses : FiniteCodingHypotheses where
  code := ideal_finset_bound
  auxiliary_bivariate_family := number_field_ideal_condition_holds_4 le_ncard_integers_of_house_le integral_finset_bound number_field_ideal_result
      integer_ring_finiteness_condition (number_field_ideal_condition_holds_2 number_field_exponential_condition)
  denominator := auxiliary_arithmetic_polynomial_condition
  finite := exists_bounded_residue_representations
  infinite := degree_estimate_number_field_polynomial_condition
  kernel := exists_nearby_integral_kernel_vector
  presentation_relation := number_field_matrix_condition_of_polynomial_data
  exists_uniform_affine_relation_bound := polynomial_height_condition_holds_7
  extend := integral_exponential_bound
  value := polynomial_specialization_condition_holds_3
  generators := number_field_degree_estimate_2
  abelian_height_galois_bound := integer_ring_polynomial_property number_field_ideal_criterion_3 number_field_coefficient_property
      polynomial_specialization_estimate_1
  conductor := number_field_bound_condition_holds_1
  maximal := arithmetic_specialization_condition_holds_1
  number_field_polynomial_condition_9 := dedekind_polynomial_property
  power := arithmetic_polynomial_hypothesis_holds_1
  symbol := absolute_value_polynomial_property
  arithmetic_polynomial_condition_23 := polynomial_compatibility_of_height_condition
  exists_glued_residue_data := arithmetic_polynomial_condition_holds_7
  number_field_polynomial_condition_62 := number_field_polynomial_condition_alt
  normal := bounded_integral_polynomial_data_exists
  inverse := exists_polynomial_inverse_for_pivot
  parameter := exists_polynomial_coordinates_mod_low
  small := polynomial_height_bound_of_uniformity_1
  monomial := coeff_aeval_prod_pow_eq_kronecker_delta
  shift := number_field_polynomial_criterion_alt
  order := witt_index_rank_and_card_bounds
  flag := bounded_polynomial_construction_of_local_data
  number_field_polynomial_condition_holds_17 := field_condition_of_valuation_germ
  presentation := arithmetic_polynomial_condition_holds_6
  data := number_field_polynomial_hypothesis_valid

theorem arithmetic_matrix_condition_holds_1 : arithmetic_matrix_condition_4 := number_field_property_of_finite_coding finite_coding_hypotheses

end w_arith.AllDegreesForm_1
