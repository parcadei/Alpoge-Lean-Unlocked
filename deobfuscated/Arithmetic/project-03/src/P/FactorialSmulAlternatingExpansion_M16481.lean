module

public import P.ProjectiveImageCriterion_M90199
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open UniqueFactorizationMonoid Matrix

namespace PolynomialFactorization_2

variable {A : Type*} [CommRing A] {δ : ℕ}

def factorial_smul_alternating_expansion (N : Submodule A (Fin δ → A)) : Set A :=
  {μ | ∃ B : Matrix (Fin δ) (Fin δ) A, (∀ k, (fun i => B i k) ∈ N) ∧ B.det = μ}

def projective_addition_condition (N : Submodule A (Fin δ → A)) : Prop :=
  ∀ x : Fin δ → A, (∀ π : A, Prime π → ∃ a, ¬π ∣ a ∧ a • x ∈ N) → x ∈ N

def submodule_exponent (q : A) (N : Submodule A (Fin δ → A)) : ℕ :=
  sInf {n | ∃ μ ∈ factorial_smul_alternating_expansion N, μ ≠ 0 ∧ ¬q ^ (n + 1) ∣ μ}

theorem alternating_expansion_mono {N N' : Submodule A (Fin δ → A)} (h : N ≤ N') : factorial_smul_alternating_expansion N ⊆ factorial_smul_alternating_expansion N' :=
  fun _ ⟨B, hB, dif_105⟩ => ⟨B, fun k => h (hB k), dif_105⟩

theorem mul_vec_mem_finite_place_subgroup {N : Submodule A (Fin δ → A)} {B : Matrix (Fin δ) (Fin δ) A}
    (hB : ∀ k, (fun i => B i k) ∈ N) (c : Fin δ → A) : B *ᵥ c ∈ N := by
  have : B *ᵥ c = ∑ k, c k • fun i => B i k := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [this]
  exact Submodule.sum_mem _ fun k _ => N.smul_mem _ (hB k)

theorem pow_mem_factorial_smul_expansion {N : Submodule A (Fin δ → A)} {D : A} (hD : ∀ c, D • c ∈ N) : D ^ δ ∈ factorial_smul_alternating_expansion N :=
  ⟨D • (1 : Matrix (Fin δ) (Fin δ) A), fun k => hD fun i => (1 : Matrix (Fin δ) (Fin δ) A) i k, by
    simp⟩

theorem pow_submodule_exponent_dvd {q μ : A} {N : Submodule A (Fin δ → A)} (hμ : μ ∈ factorial_smul_alternating_expansion N) : q ^ submodule_exponent q N ∣ μ := by
  by_contra h
  have h0 : μ ≠ 0 := by rintro rfl; exact h (dvd_zero _)
  have hpos : submodule_exponent q N ≠ 0 := by intro h'; rw [h', pow_zero] at h; exact h (one_dvd _)
  have : submodule_exponent q N ≤ submodule_exponent q N - 1 := Nat.sInf_le ⟨μ, hμ, h0, by rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hpos)]⟩
  omega

variable [IsDomain A] [UniqueFactorizationMonoid A] [NormalizationMonoid A] [DecidableEq A]

theorem index_le_of_pair_height {D q : A} (hD0 : D ≠ 0) (hq : q ∈ normalizedFactors D) {k : ℕ} (h : q ^ k ∣ D ^ δ) :
    k ≤ δ * (normalizedFactors D).count q := by
  have h_mem_1918 := irreducible_of_normalized_factor q hq
  have h' := (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero k h_mem_1918.ne_zero)
    (pow_ne_zero δ hD0)).1 h
  rw [h_mem_1918.normalizedFactors_pow, normalize_normalized_factor q hq, normalizedFactors_pow] at h'
  have := Multiset.le_iff_count.1 h' q
  rwa [Multiset.count_replicate_self, Multiset.count_nsmul] at this

theorem valuation_eq_count_not_dvd {D q : A} (hD0 : D ≠ 0) (hq : q ∈ normalizedFactors D) {N : Submodule A (Fin δ → A)}
    (hD : ∀ c, D • c ∈ N) : δ * (normalizedFactors D).count q ∈ {n | ∃ μ ∈ factorial_smul_alternating_expansion N, μ ≠ 0 ∧ ¬q ^ (n + 1) ∣ μ} :=
  ⟨D ^ δ, pow_mem_factorial_smul_expansion hD, pow_ne_zero δ hD0, fun h => by have := index_le_of_pair_height hD0 hq h; omega⟩

theorem submodule_exponent_le_factor_count_mul {D q : A} (hD0 : D ≠ 0) (hq : q ∈ normalizedFactors D) {N : Submodule A (Fin δ → A)}
    (hD : ∀ c, D • c ∈ N) : submodule_exponent q N ≤ δ * (normalizedFactors D).count q :=
  Nat.sInf_le (valuation_eq_count_not_dvd hD0 hq hD)

theorem submodule_exponent_antitone {D q : A} (hD0 : D ≠ 0) (hq : q ∈ normalizedFactors D) {N N' : Submodule A (Fin δ → A)}
    (hD : ∀ c, D • c ∈ N) (h : N ≤ N') : submodule_exponent q N' ≤ submodule_exponent q N := by
  obtain ⟨μ, hμ, h0, hdvd⟩ := Nat.sInf_mem ⟨_, valuation_eq_count_not_dvd hD0 hq hD⟩
  exact Nat.sInf_le ⟨μ, alternating_expansion_mono h hμ, h0, hdvd⟩

theorem exists_factor_strict_exponent_drop {D : A} (hD0 : D ≠ 0) {N N' : Submodule A (Fin δ → A)} (hD : ∀ c, D • c ∈ N)
    (h_exists_135 : projective_addition_condition N) (hle : N ≤ N') (eva_108 : ¬N' ≤ N) :
    ∃ q ∈ normalizedFactors D, submodule_exponent q N' < submodule_exponent q N := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, h_le_2412, h_loc_6434⟩ := SetLike.not_le_iff_exists.1 eva_108
  refine h_loc_6434 (h_exists_135 x fun π hπ => ?_)
  by_cases h_mem_1559 : π ∣ D
  swap
  · exact ⟨D, h_mem_1559, hD x⟩
  obtain ⟨q, hq, h_mem_657⟩ := exists_mem_normalizedFactors_of_dvd hD0 hπ.irreducible h_mem_1559
  have tan_101 : q ≠ 0 := (irreducible_of_normalized_factor q hq).ne_zero
  have wed_100 : submodule_exponent q N' = submodule_exponent q N := le_antisymm (submodule_exponent_antitone hD0 hq hD hle) (hcon q hq)
  obtain ⟨μ, ⟨B, hB, rfl⟩, -, hnd⟩ := Nat.sInf_mem ⟨_, valuation_eq_count_not_dvd hD0 hq hD (N := N)⟩
  have height_ratio_le : ∀ k, q ^ submodule_exponent q N ∣ cramer B x k := by
    intro k
    rw [cramer_apply, ← wed_100]
    refine pow_submodule_exponent_dvd ⟨B.updateCol k x, fun l => ?_, rfl⟩
    by_cases hl : l = k
    · subst hl
      convert h_le_2412 using 1
      funext i
      exact updateCol_self
    · convert hle (hB l) using 1
      funext i
      exact updateCol_ne hl
  choose d hd using height_ratio_le
  obtain ⟨μ₀, hμ₀⟩ : q ^ submodule_exponent q N ∣ B.det := by
    rw [← wed_100]
    exact pow_submodule_exponent_dvd (alternating_expansion_mono hle ⟨B, hB, rfl⟩)
  refine ⟨μ₀, fun h => hnd ?_, ?_⟩
  · rw [hμ₀, pow_succ]
    exact mul_dvd_mul_left _ (h_mem_657.symm.dvd.trans h)
  · have hc : cramer B x = q ^ submodule_exponent q N • d := by
      funext k
      simp [hd k]
    have key : q ^ submodule_exponent q N • (μ₀ • x) = q ^ submodule_exponent q N • (B *ᵥ d) := by
      rw [smul_smul, ← hμ₀, ← mulVec_cramer, hc, mulVec_smul]
    rw [smul_right_injective (Fin δ → A) (pow_ne_zero _ tan_101) key]
    exact mul_vec_mem_finite_place_subgroup hB d

theorem submodule_chain_stabilizes {D : A} (hD0 : D ≠ 0) (N : ℕ → Submodule A (Fin δ → A)) (hmono : Monotone N)
    (hD : ∀ j c, D • c ∈ N j) (h_exists_135 : ∀ j, projective_addition_condition (N j)) :
    ∃ j ≤ δ * Multiset.card (normalizedFactors D), N (j + 1) ≤ N j := by
  by_contra h
  push Not at h
  obtain ⟨T, hT⟩ : ∃ T, T = (normalizedFactors D).toFinset := ⟨_, rfl⟩
  set K := δ * Multiset.card (normalizedFactors D)
  have step : ∀ j ≤ K + 1, (∑ q ∈ T, submodule_exponent q (N j)) + j ≤ ∑ q ∈ T, submodule_exponent q (N 0) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hlt : (∑ q ∈ T, submodule_exponent q (N (j + 1))) < ∑ q ∈ T, submodule_exponent q (N j) :=
        Finset.sum_lt_sum (fun q hq => submodule_exponent_antitone hD0 (Multiset.mem_toFinset.1 (hT ▸ hq)) (hD j) (hmono j.le_succ))
          (by
            obtain ⟨q, hq, hlt⟩ := exists_factor_strict_exponent_drop hD0 (hD j) (h_exists_135 j) (hmono j.le_succ) (h j (by omega))
            exact ⟨q, hT ▸ Multiset.mem_toFinset.2 hq, hlt⟩)
      have := ih (by omega)
      omega
  have hbound : (∑ q ∈ T, submodule_exponent q (N 0)) ≤ K := by
    calc (∑ q ∈ T, submodule_exponent q (N 0)) ≤ ∑ q ∈ T, δ * (normalizedFactors D).count q :=
          Finset.sum_le_sum fun q hq => submodule_exponent_le_factor_count_mul hD0 (Multiset.mem_toFinset.1 (hT ▸ hq)) (hD 0)
      _ = K := by rw [hT, ← Finset.mul_sum, Multiset.toFinset_sum_count_eq]
  have := step (K + 1) le_rfl
  omega

end PolynomialFactorization_2

open MvPolynomial in
theorem card_normalized_factors_le_total_degree {τ K : Type*} [Field K] [NormalizationMonoid (MvPolynomial τ K)]
    {D : MvPolynomial τ K} (hD0 : D ≠ 0) : Multiset.card (normalizedFactors D) ≤ D.totalDegree := by
  have exists_weighted_homogeneous_monic_relation : ∀ q : MvPolynomial τ K, Irreducible q → 1 ≤ q.totalDegree := by
    intro q hq
    refine Nat.one_le_iff_ne_zero.2 fun h0 => hq.not_isUnit ?_
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    have hc : q.coeff 0 ≠ 0 := fun hc => hq.ne_zero (by rw [h0, hc, C_0])
    rw [h0]
    exact hc.isUnit.map C
  have key : ∀ s : Multiset (MvPolynomial τ K), (∀ q ∈ s, Irreducible q) →
      s.prod ≠ 0 ∧ Multiset.card s ≤ s.prod.totalDegree := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      have ha := hs a (Multiset.mem_cons_self a s)
      obtain ⟨h0, hle⟩ := ih fun q hq => hs q (Multiset.mem_cons_of_mem hq)
      rw [Multiset.prod_cons, Multiset.card_cons, totalDegree_mul_of_isDomain ha.ne_zero h0]
      exact ⟨mul_ne_zero ha.ne_zero h0, by have := exists_weighted_homogeneous_monic_relation a ha; omega⟩
  obtain ⟨h0, hle⟩ := key _ fun q hq => irreducible_of_normalized_factor q hq
  obtain ⟨u, hu⟩ := prod_normalizedFactors hD0
  have := totalDegree_mul_of_isDomain h0 u.ne_zero
  rw [hu] at this
  omega

theorem exists_bounded_submodule_chain_step : integral_field_extension_condition_1 := by
  intro τ L _ _ _ δ e D M hinj _ hD0 hmono he height_ratio_le h_loc_17611
  classical
  let _ : NormalizationMonoid (MvPolynomial τ ℚ) :=
    (UniqueFactorizationMonoid.strongNormalizationMonoid).toNormalizationMonoid
  let φ : (Fin δ → MvPolynomial τ ℚ) →ₗ[MvPolynomial τ ℚ] L :=
    { toFun := fun c => ∑ i, c i • e i
      map_add' := fun c c' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp [Finset.smul_sum, smul_smul] }
  have hφ : ∀ c, φ c = ∑ i, c i • e i := fun _ => rfl
  have hD' : algebraMap (MvPolynomial τ ℚ) L D ≠ 0 := fun h => hD0 (hinj (h.trans (map_zero _).symm))
  have h_loc_16477 : ∀ x y : L, D • x = D • y → x = y := by
    intro x y h
    rw [Algebra.smul_def, Algebra.smul_def] at h
    exact mul_left_cancel₀ hD' h
  have hF : ∀ j c, φ c ∈ M j := fun j c =>
    hmono (Nat.zero_le j) (by rw [hφ]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (he i))
  let N : ℕ → Submodule (MvPolynomial τ ℚ) (Fin δ → MvPolynomial τ ℚ) := fun j =>
    Submodule.comap φ (Submodule.map (D • LinearMap.id) (M j))
  have hN : ∀ j c, c ∈ N j ↔ ∃ x ∈ M j, D • x = φ c := by
    intro j c
    simp [N, Submodule.mem_comap, Submodule.mem_map]
  have h_mono_6 : Monotone N := fun i j hij c hc => by
    obtain ⟨x, hx, h⟩ := (hN i c).1 hc
    exact (hN j c).2 ⟨x, hmono hij hx, h⟩
  have h_loc_9999 : ∀ j c, D • c ∈ N j := fun j c => (hN j _).2 ⟨φ c, hF j c, (map_smul φ D c).symm⟩
  have h_loc_24933 : ∀ j, PolynomialFactorization_2.projective_addition_condition (N j) := by
    intro j c hc
    set x := (algebraMap (MvPolynomial τ ℚ) L D)⁻¹ * φ c
    have hx : D • x = φ c := by
      rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hD', one_mul]
    refine (hN j c).2 ⟨x, height_ratio_le j x fun π hπ => ?_, hx⟩
    obtain ⟨a, ha, hac⟩ := hc π hπ
    obtain ⟨y, hy, hya⟩ := (hN j _).1 hac
    refine ⟨a, ha, ?_⟩
    have : y = a • x := h_loc_16477 _ _ (by rw [hya, map_smul, ← hx, smul_comm])
    rw [← this]
    exact hy
  obtain ⟨j, hj, hle⟩ := PolynomialFactorization_2.submodule_chain_stabilizes hD0 N h_mono_6 h_loc_9999 h_loc_24933
  refine ⟨j, hj.trans (Nat.mul_le_mul_left δ (card_normalized_factors_le_total_degree hD0)), fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (h_loc_17611 (j + 1) x hx)
  obtain ⟨y, hy, hyc⟩ := (hN j c).1 (hle ((hN (j + 1) c).2 ⟨x, hx, by rw [hφ, hc]⟩))
  have hxy : y = x := h_loc_16477 _ _ (by rw [hyc, hφ, hc])
  rw [← hxy]
  exact hy

end w_arith.number_field_absolute_value_condition_33
