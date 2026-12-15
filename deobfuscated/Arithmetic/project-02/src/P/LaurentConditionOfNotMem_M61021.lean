import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.FinsuppSpan_2

open FixedPairDecomposition

variable {R : Type} [CommRing R] {g : ℕ} {C : FixedPairDecomposition R g}

theorem finite_support_negative_coeff_mul_2 (y : R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ))).Finite := by
  by_cases hy : y = 0
  · simp [hy]
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  by_contra h
  apply hl
  apply HahnSeries.coeff_eq_zero_of_lt_order
  simp only [Set.mem_Iic, not_le] at h
  omega

theorem not_gap_of_two_genus_le (hC : C.theta_value_entry_nonvanishing) {j : ℕ} (hj : 2 * g ≤ j) : j ∉ C.card_mul_error_le := fun h =>
  absurd (hC.range j h).2 (by omega)

theorem coeff_neg_eq_kronecker_delta (hC : C.theta_value_entry_nonvanishing) {l : ℕ} (hl : l ∉ C.card_mul_error_le) (m : ℕ) :
    (C.f m).coeff (-(l : ℤ)) = if l = m then 1 else 0 := by
  by_cases hm : m ∈ C.card_mul_error_le
  · rw [hC.zero m hm, HahnSeries.coeff_zero, ite_eq_right]
    rintro rfl
    exact hl hm
  · exact hC.exists_optimal_coeff_minor m hm l hl

theorem mul_mono_mem_span (hC : C.theta_value_entry_nonvanishing) {x y : R⸨X⸩} (hx : x ∈ Submodule.span R (Set.range C.f))
    (hy : y ∈ Submodule.span R (Set.range C.f)) : x * y ∈ Submodule.span R (Set.range C.f) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact hC.mul i j
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy =>
      rw [laurent_series_smul_eq_mul, mul_left_comm, ← laurent_series_smul_eq_mul]
      exact Submodule.smul_mem _ r hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx =>
    rw [laurent_series_smul_eq_mul, mul_assoc, ← laurent_series_smul_eq_mul]
    exact Submodule.smul_mem _ r hx

theorem mem_ring_iff_mem_span_gap_basis (hC : C.theta_value_entry_nonvanishing) (y : R⸨X⸩) :
    y ∈ C.ring ↔ y ∈ Submodule.span R (Set.range C.f) := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  swap
  · induction hy using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | zero => exact Subalgebra.zero_mem _
    | add x z _ _ hx hz => exact Subalgebra.add_mem _ hx hz
    | smul r x _ hx => exact smul_mem_subalgebra _ r hx
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    have h := Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_range_self (f := C.f) 0))
    rwa [hC.one, laurent_series_smul_eq_mul, mul_one] at h
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy => exact mul_mono_mem_span hC hx hy

theorem eq_finsum_coeff_smul_of_mem_span (hC : C.theta_value_entry_nonvanishing) {y : R⸨X⸩} (hy : y ∈ Submodule.span R (Set.range C.f)) :
    y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l := by
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hy
  have key : ∀ l : ℕ, (c.sum fun i a => a • C.f i).coeff (-(l : ℤ)) • C.f l = c l • C.f l := by
    intro l
    by_cases hl : l ∈ C.card_mul_error_le
    · simp [hC.zero l hl]
    congr 1
    simp only [Finsupp.sum, HahnSeries.coeff_sum, HahnSeries.coeff_smul, coeff_neg_eq_kronecker_delta hC hl, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact (Finsupp.notMem_support_iff.1 h).symm
  simp_rw [key]
  rw [finsum_eq_sum_of_support_subset _ (s := c.support) ?_]
  · rfl
  intro l hl
  simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finsupp.mem_support_iff] at hl ⊢
  intro h
  exact hl (by simp [h])

theorem mem_prime_valuation_subring_iff (hC : C.theta_value_entry_nonvanishing) (y : R⸨X⸩) :
    y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l := by
  rw [mem_ring_iff_mem_span_gap_basis hC]
  refine ⟨eq_finsum_coeff_smul_of_mem_span hC, fun h => ?_⟩
  rw [h]
  exact finsum_induction _ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    fun l => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

theorem laurent_condition_of_not_mem (hC : C.theta_value_entry_nonvanishing) {j : ℕ} (hj : j ≥ 2 * g) : laurent_series_condition j (C.f j) := by
  have h_le_8357 := not_gap_of_two_genus_le hC hj
  refine ⟨by rw [coeff_neg_eq_kronecker_delta hC h_le_8357, ite_eq_left rfl], fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [coeff_neg_eq_kronecker_delta hC (not_gap_of_two_genus_le hC (by omega)), ite_eq_right (by omega)]

theorem normalized_gap_basis_ext (hC : C.theta_value_entry_nonvanishing) {C' : FixedPairDecomposition R g} (hC' : C'.theta_value_entry_nonvanishing) (hg : C'.card_mul_error_le = C.card_mul_error_le)
    (hr : C'.ring = C.ring) : C' = C := by
  have hf : C'.f = C.f := by
    funext j
    by_cases hj : j ∈ C.card_mul_error_le
    · rw [hC.zero j hj, hC'.zero j (by rw [hg]; exact hj)]
    have hmem : C'.f j ∈ C.ring := hr ▸ Algebra.subset_adjoin ⟨j, rfl⟩
    rw [(mem_prime_valuation_subring_iff hC _).1 hmem]
    have key : ∀ l : ℕ, (C'.f j).coeff (-(l : ℤ)) • C.f l = if l = j then C.f j else 0 := by
      intro l
      by_cases hl : l ∈ C.card_mul_error_le
      · rw [hC.zero l hl, smul_zero, ite_eq_right (by rintro rfl; exact hj hl)]
      · rw [coeff_neg_eq_kronecker_delta hC' (hg ▸ hl)]
        split_ifs with h <;> simp [h]
    simp_rw [key]
    rw [finsum_eq_sum_of_support_subset _ (s := {j}) ?_]
    · simp
    intro l hl
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hl
    simp [hl.1]
  cases C
  cases C'
  simp_all

theorem laurent_series_condition_mul {a b : ℕ} {x y : R⸨X⸩} (hx : laurent_series_condition a x) (hy : laurent_series_condition b y) : laurent_series_condition (a + b) (x * y) := by
  constructor
  · rw [HahnSeries.coeff_mul, Finset.sum_eq_single (-(a : ℤ), -(b : ℤ))]
    · rw [hx.1, hy.1, mul_one]
    · intro weighted_polynomial_degree hij eva_108
      rw [Finset.mem_antidiagonal] at hij
      rcases lt_trichotomy weighted_polynomial_degree.1 (-(a : ℤ)) with h | h | h
      · rw [hx.2 _ h, zero_mul]
      · exact absurd (Prod.ext h (by push_cast at hij; omega)) eva_108
      · rw [hy.2 _ (by push_cast at hij; omega), mul_zero]
    · intro h
      by_contra eva_108
      exact h (Finset.mem_antidiagonal.2 ⟨(HahnSeries.mem_support _ _).2 (left_ne_zero_of_mul eva_108),
        (HahnSeries.mem_support _ _).2 (right_ne_zero_of_mul eva_108), by push_cast; ring⟩)
  · intro n hn
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun weighted_polynomial_degree hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    by_cases h : weighted_polynomial_degree.1 < -(a : ℤ)
    · rw [hx.2 _ h, zero_mul]
    · rw [hy.2 _ (by push_cast at hn; omega), mul_zero]

theorem ring_eq_adjoin_initial_gap_basis (hC : C.theta_value_entry_nonvanishing) : C.ring = Algebra.adjoin R (C.f '' Set.Iic (4 * g + 1)) := by
  set A := Algebra.adjoin R (C.f '' Set.Iic (4 * g + 1))
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono (Set.image_subset_range _ _))
  rintro _ ⟨j, rfl⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j ≤ 4 * g + 1
  · exact Algebra.subset_adjoin ⟨j, hj, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = (2 * g + 1) + b := ⟨j - (2 * g + 1), by omega⟩
  set P := C.f (2 * g + 1) * C.f b
  have h_loc_6093 : P ∈ A := A.mul_mem (ih _ (by omega)) (ih _ (by omega))
  have h_monic_17 : laurent_series_condition (2 * g + 1 + b) P := laurent_series_condition_mul (laurent_condition_of_not_mem hC (by omega)) (laurent_condition_of_not_mem hC (by omega))
  have h_le_7967 : P ∈ C.ring := C.ring.mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have hsum := (mem_prime_valuation_subring_iff hC P).1 h_le_7967
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (2 * g + 1 + b + 1)) ?_, Finset.sum_range_succ,
    h_monic_17.1, one_smul] at hsum
  · have : C.f (2 * g + 1 + b) = P - ∑ l ∈ Finset.range (2 * g + 1 + b), P.coeff (-(l : ℤ)) • C.f l := by
      rw [eq_sub_iff_add_eq, add_comm]; exact hsum.symm
    rw [this]
    refine A.sub_mem h_loc_6093 (A.sum_mem fun l hl => ?_)
    rw [Finset.mem_range] at hl
    exact smul_mem_subalgebra A _ (ih l hl)
  · intro l hl
    simp only [Function.mem_support, ne_eq, Finset.coe_range, Set.mem_Iio] at hl ⊢
    by_contra h
    exact hl (by rw [h_monic_17.2 _ (by omega), zero_smul])

end w_arith.PolynomialLinearAlgebra_1.Genus_1.FinsuppSpan_2
