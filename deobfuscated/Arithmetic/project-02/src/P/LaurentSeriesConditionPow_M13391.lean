import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
open w_arith.PolynomialLinearAlgebra_1.Genus_1
open HahnSeries (single)

variable {K : Type} [Field K]

private theorem order_and_leading_coeff {y : K⸨X⸩} {n : ℤ} (hn : y.coeff n ≠ 0) (hlt : ∀ m < n, y.coeff m = 0) :
    y ≠ 0 ∧ y.order = n := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact hn rfl
  refine ⟨hy, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) ?_⟩
  by_contra h
  exact hy (HahnSeries.coeff_order_eq_zero.mp (hlt _ (not_le.mp h)))

private theorem laurent_condition_iff {k : ℕ} {y : K⸨X⸩} :
    laurent_series_condition k y ↔ y ≠ 0 ∧ y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  constructor
  · intro h
    obtain ⟨hy, ho⟩ := order_and_leading_coeff (by rw [h.1]; exact one_ne_zero) h.2
    exact ⟨hy, ho, by rw [HahnSeries.leadingCoeff_eq, ho, h.1]⟩
  · rintro ⟨hy, ho, hl⟩
    refine ⟨by rw [← ho, ← HahnSeries.leadingCoeff_eq, hl], fun n hn => ?_⟩
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; exact hn)

private theorem laurent_series_condition_mul {a b : ℕ} {y z : K⸨X⸩} (hy : laurent_series_condition a y) (hz : laurent_series_condition b z) :
    laurent_series_condition (a + b) (y * z) := by
  rw [laurent_condition_iff] at hy hz ⊢
  refine ⟨mul_ne_zero hy.1 hz.1, ?_, ?_⟩
  · rw [HahnSeries.order_mul hy.1 hz.1, hy.2.1, hz.2.1]
    push_cast
    ring
  · rw [HahnSeries.leadingCoeff_mul, hy.2.2, hz.2.2, one_mul]

private theorem laurent_series_condition_pow {a : ℕ} {y : K⸨X⸩} (hy : laurent_series_condition a y) (n : ℕ) : laurent_series_condition (n * a) (y ^ n) := by
  induction n with
  | zero =>
    simpa using (laurent_condition_iff (k := 0) (y := (1 : K⸨X⸩))).2
      ⟨one_ne_zero, HahnSeries.order_one, HahnSeries.leadingCoeff_one⟩
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact laurent_series_condition_mul ih hy

private theorem laurent_condition_single (k : ℕ) : laurent_series_condition k (single (-(k : ℤ)) (1 : K)) :=
  ⟨by simp, fun n hn => by simp [hn.ne]⟩

private theorem eq_zero_of_nonpositive_coeff_zero (hB : absolute_polynomial_bound) {g : ℕ} {C : FixedPairDecomposition K g} (hC : C.theta_value_entry_nonvanishing) {y : K⸨X⸩}
    (hy : y ∈ C.ring) (h : ∀ n : ℤ, n ≤ 0 → y.coeff n = 0) : y = 0 := by
  rw [((hB K g C hC).1 y).1 hy]
  have hl : ∀ l : ℕ, y.coeff (-(l : ℤ)) • C.f l = 0 := fun l => by rw [h _ (by omega), zero_smul]
  simp only [hl, finsum_zero]

private theorem simple_pole_not_mem_ring (hE : multivariate_abs_estimate) {g : ℕ} (hg : 0 < g) {C : FixedPairDecomposition K g} (hC : C.theta_value_entry_nonvanishing)
    {T : K⸨X⸩} (hT : laurent_series_condition 1 T) : T ∉ C.ring := by
  intro h_mem_380
  have hcard := ((hE K g C.ring).2 C hC rfl).2.1
  have hempty : {k : ℕ | ∀ f ∈ C.ring, f.order ≠ -(k : ℤ)} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    refine ⟨T ^ k, C.ring.pow_mem h_mem_380 k, ?_⟩
    rw [((laurent_condition_iff.1 (laurent_series_condition_pow hT k))).2.1]
    simp
  rw [hempty, Set.encard_empty] at hcard
  exact absurd hcard.symm (by exact_mod_cast hg.ne')

private theorem not_integrally_closed_of_coprime_sequence (hE : multivariate_abs_estimate) {g : ℕ} (hg : 0 < g) {C : FixedPairDecomposition K g} (hC : C.theta_value_entry_nonvanishing)
    (h_loc_9509 : C.CoprimeTripleSequence) : ¬ IsIntegrallyClosed C.ring := by
  obtain ⟨T, hT, ten_101⟩ := h_loc_9509
  intro hic
  let a : C.ring := ⟨T ^ (2 * g), ten_101 _ le_rfl⟩
  let b : C.ring := ⟨T ^ (2 * g + 1), ten_101 _ (Nat.le_succ _)⟩
  have hdvd : a ^ (2 * g) ∣ b ^ (2 * g) := by
    refine ⟨a, Subtype.ext ?_⟩
    simp only [a, b, SubmonoidClass.coe_pow, MulMemClass.coe_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  obtain ⟨c, hc⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by omega : 2 * g ≠ 0)).1 hdvd
  have hc' : T ^ (2 * g) * T = T ^ (2 * g) * c.1 := by
    have := congrArg Subtype.val hc
    simpa [a, b, pow_succ] using this
  have adj_101 : T ^ (2 * g) ≠ 0 := pow_ne_zero _ (laurent_condition_iff.1 hT).1
  have hme_102 : T = c.1 := mul_left_cancel₀ adj_101 hc'
  exact simple_pole_not_mem_ring hE hg hC hT (hme_102 ▸ c.2)

private theorem basis_formula_of_coeff_zero (hB : absolute_polynomial_bound) {g : ℕ} (hg : 0 < g) {C : FixedPairDecomposition K g} (hC : C.theta_value_entry_nonvanishing)
    (h2g : ((2 * g : ℕ) : K) ≠ 0) (hN : C.RelatedMatrixImages) (hdisc : ∀ p ∈ standard_monomials g, C.c p.1 p.2 = 0) {j : ℕ}
    (hj1 : 2 * g ≤ j) (hj2 : j ≤ 4 * g + 1) : C.f j = single (-(j : ℤ)) 1 := by
  set z := C.f j with hz
  set t : K⸨X⸩ := single (-(j : ℤ)) 1 with ht
  have h_le_1494 : laurent_series_condition j z := (hB K g C hC).2.1 j hj1
  set d := z - t with hd
  have hdc : ∀ n : ℤ, n ≤ (4 * g + 2 : ℤ) ^ 2 - j → d.coeff n = 0 := by
    intro n hn
    rw [hd, HahnSeries.coeff_sub]
    rcases lt_trichotomy n (-(j : ℤ)) with hlt | heq | hgt
    · rw [h_le_1494.2 n hlt, (laurent_condition_single (K := K) j).2 n hlt, sub_zero]
    · rw [heq, h_le_1494.1, (laurent_condition_single (K := K) j).1, sub_self]
    · have hw : (j, n + j) ∈ standard_monomials g := by
        simp only [standard_monomials, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨hj1, hj2⟩, by omega, by omega⟩
      have := hdisc _ hw
      simp only [FixedPairDecomposition.c, add_sub_cancel_right] at this
      rw [← hz] at this
      simp [this, ht, hgt.ne']
  by_contra eva_108
  have has_matrix_derivative_at_ratio : d ≠ 0 := sub_ne_zero.mpr eva_108
  set Q := ∑ k ∈ Finset.range (2 * g), z ^ k * t ^ (2 * g - 1 - k) with hQ
  have h_loc_5629 : ∀ k ∈ Finset.range (2 * g), laurent_series_condition ((2 * g - 1) * j) (z ^ k * t ^ (2 * g - 1 - k)) := by
    intro k hk
    have := laurent_series_condition_mul (laurent_series_condition_pow h_le_1494 k) (laurent_series_condition_pow (laurent_condition_single (K := K) j) (2 * g - 1 - k))
    have he : k * j + (2 * g - 1 - k) * j = (2 * g - 1) * j := by
      rw [← add_mul]
      congr 1
      have := Finset.mem_range.mp hk
      omega
    rwa [he] at this
  have h_loc_1754 : Q ≠ 0 ∧ Q.order = -(((2 * g - 1) * j : ℕ) : ℤ) := by
    apply order_and_leading_coeff
    · rw [hQ, HahnSeries.coeff_sum, Finset.sum_congr rfl (fun k hk => (h_loc_5629 k hk).1)]
      simpa using h2g
    · intro m hm
      rw [hQ, HahnSeries.coeff_sum]
      exact Finset.sum_eq_zero (fun k hk => (h_loc_5629 k hk).2 m hm)
  have h_loc_460 : C.f (2 * g) ^ j = t ^ (2 * g) := by
    rw [hN.1, ht, HahnSeries.single_pow, HahnSeries.single_pow, one_pow, one_pow]
    congr 2
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have hP : z ^ (2 * g) - C.f (2 * g) ^ j = Q * d := by
    rw [h_loc_460, hQ, hd]
    exact (geom_sum₂_mul z t (2 * g)).symm
  have hmem : z ^ (2 * g) - C.f (2 * g) ^ j ∈ C.ring := by
    have hfm : ∀ i, C.f i ∈ C.ring := fun i => Algebra.subset_adjoin (Set.mem_range_self i)
    exact C.ring.sub_mem (C.ring.pow_mem (hfm j) _) (C.ring.pow_mem (hfm _) _)
  have h_le_1971 : (4 * g + 2 : ℤ) ^ 2 - j < d.order := by
    by_contra h
    exact has_matrix_derivative_at_ratio (HahnSeries.coeff_order_eq_zero.mp (hdc _ (not_lt.mp h)))
  have h_loc_10913 : 0 < (Q * d).order := by
    rw [HahnSeries.order_mul h_loc_1754.1 has_matrix_derivative_at_ratio, h_loc_1754.2]
    have hj : ((2 * g - 1) * j : ℕ) + j = 2 * g * j := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    have hle : 2 * g * j ≤ 2 * g * (4 * g + 1) := Nat.mul_le_mul_left _ hj2
    have hcast : (((2 * g - 1) * j : ℕ) : ℤ) + j ≤ 2 * g * (4 * g + 1) := by exact_mod_cast hj ▸ hle
    nlinarith
  have h0 := eq_zero_of_nonpositive_coeff_zero hB hC hmem (fun n hn => by
    rw [hP]
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_le_of_lt hn h_loc_10913))
  rw [hP] at h0
  exact mul_ne_zero h_loc_1754.1 has_matrix_derivative_at_ratio h0

private theorem coprime_sequence_of_coeff_zero (hB : absolute_polynomial_bound) {g : ℕ} (hg : 0 < g) {C : FixedPairDecomposition K g} (hC : C.theta_value_entry_nonvanishing)
    (h_loc_18716 : (small g : K) ≠ 0) (hN : C.RelatedMatrixImages) (hdisc : ∀ p ∈ standard_monomials g, C.c p.1 p.2 = 0) : C.CoprimeTripleSequence := by
  have h2g : ((2 * g : ℕ) : K) ≠ 0 := by
    intro h
    apply h_loc_18716
    obtain ⟨m, hm⟩ : 2 * g ∣ small g := Nat.dvd_factorial (by omega)
      (le_trans (by omega : 2 * g ≤ 4 * g + 2) (Nat.le_self_pow (by norm_num) _))
    rw [hm, Nat.cast_mul, h, zero_mul]
  refine ⟨single (-1) 1, by simpa using laurent_condition_single (K := K) 1, fun j hj => ?_⟩
  rw [HahnSeries.single_pow, one_pow]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj2 : j ≤ 4 * g + 1
    · rw [show j • (-1 : ℤ) = -(j : ℤ) by simp, ← basis_formula_of_coeff_zero hB hg hC h2g hN hdisc hj hj2]
      exact Algebra.subset_adjoin (Set.mem_range_self j)
    · have h1 := ih (j - 2 * g) (by omega) (by omega)
      have h2 : single (-(2 * g : ℕ) : ℤ) (1 : K) ∈ C.ring := by
        rw [← hN.1]
        exact Algebra.subset_adjoin (Set.mem_range_self _)
      have := C.ring.mul_mem h1 h2
      rw [HahnSeries.single_mul_single, one_mul] at this
      convert this using 3
      rw [nsmul_eq_mul, nsmul_eq_mul]
      push_cast [show 2 * g ≤ j by omega]
      ring

private theorem coprime_sequence_of_ordered_iso {g : ℕ} {C C' : FixedPairDecomposition K g} {μ : Kˣ} {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hI : C.OrderedFamilyIso C' μ Φ)
    (h_loc_9509 : C.CoprimeTripleSequence) : C'.CoprimeTripleSequence := by
  obtain ⟨T, hT, ten_101⟩ := h_loc_9509
  obtain ⟨hΦ, h_loc_16034⟩ := hI
  have hc := hΦ (-((1 : ℕ) : ℤ)) T hT.2
  refine ⟨algebraMap K K⸨X⸩ (μ : K) * Φ T, ⟨?_, fun n hn => ?_⟩, fun j hj => ?_⟩
  · rw [algebra_map_eq_single_zero_3, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul, hc.2, hT.1, mul_one,
      smul_eq_mul]
    simp
  · rw [algebra_map_eq_single_zero_3, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul, hc.1 n hn, smul_zero]
  · rw [mul_pow, ← map_pow, ← map_pow, ← h_loc_16034]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ⟨T ^ j, ten_101 j hj, rfl⟩

private theorem laurent_series_map_pow {L : Type} [Field L] (ρ : K →+* L) (T : K⸨X⸩) (j : ℕ) :
    (T ^ j).map ρ = (T.map ρ) ^ j := by
  induction j with
  | zero =>
    ext n
    simp only [pow_zero, HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  | succ j ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact HahnSeries.map_mul (ρ : K →ₙ+* L)

private theorem coprime_triple_sequence_map (hB : absolute_polynomial_bound) {g : ℕ} {C : FixedPairDecomposition K g} (hC : C.theta_value_entry_nonvanishing) {L : Type} [Field L] (ρ : K →+* L)
    (h_loc_9509 : C.CoprimeTripleSequence) : (C.map ρ).CoprimeTripleSequence := by
  obtain ⟨T, hT, ten_101⟩ := h_loc_9509
  refine ⟨T.map ρ, ⟨by simpa using congrArg ρ hT.1, fun n hn => by simp [hT.2 n hn]⟩, fun j hj => ?_⟩
  rw [← laurent_series_map_pow]
  exact ((hB K g C hC).2.2.2.2.2.1 L ρ).2.2.2.1 _ (ten_101 j hj)

theorem finite_integrality_condition : uniform_lift_condition := by
  intro hS K _ g C hg hC
  exact ⟨not_integrally_closed_of_coprime_sequence hS.polynomial_linear_independence hg hC,
    fun h_loc_18716 hN hdisc => coprime_sequence_of_coeff_zero hS.core_identity_2 hg hC h_loc_18716 hN hdisc,
    fun _ _ _ hI h_loc_9509 => coprime_sequence_of_ordered_iso hI h_loc_9509,
    fun _ _ ρ h_loc_9509 => coprime_triple_sequence_map hS.core_identity_2 hC ρ h_loc_9509⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
