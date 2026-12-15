import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.DifferentialIntegration.absolute_polynomial_bound.weighted_norm_specialization_condition
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

theorem finite_nonpositive_support (y : R⸨X⸩) : {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic ((-y.order).toNat)).subset fun l hl => ?_
  by_contra h
  simp only [Set.mem_Iic, not_le] at h
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

theorem finite_support_negative_coeff_smul (y : R⸨X⸩) (f : ℕ → R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) • f l).Finite :=
  (finite_nonpositive_support y).subset fun l hl h => hl (by simp [h])

theorem finsum_smul_mem_span (a : ℕ → R) (f : ℕ → R⸨X⸩) :
    ∑ᶠ l, a l • f l ∈ Submodule.span R (Set.range f) := by
  by_cases h : (Function.support fun l => a l • f l).Finite
  · rw [finsum_eq_sum _ h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · rw [finsum_of_infinite_support h]
    exact Submodule.zero_mem _

theorem laurent_series_condition_mul {a b : ℕ} {x y : R⸨X⸩} (hx : laurent_series_condition a x) (hy : laurent_series_condition b y) : laurent_series_condition (a + b) (x * y) := by
  have h_loc_5629 : ∀ i k : ℤ, i + k ≤ -((a + b : ℕ) : ℤ) → (i, k) ≠ (-(a : ℤ), -(b : ℤ)) → x.coeff i * y.coeff k = 0 := by
    intro i k hik eva_108
    by_cases hi : i < -(a : ℤ)
    · rw [hx.2 i hi, zero_mul]
    by_cases hk : k < -(b : ℤ)
    · rw [hy.2 k hk, mul_zero]
    exact absurd (Prod.ext (by push_cast at hik; omega) (by push_cast at hik; omega)) eva_108
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_mul, Finset.sum_eq_single (-(a : ℤ), -(b : ℤ))]
    · rw [hx.1, hy.1, one_mul]
    · rintro ⟨i, k⟩ hik eva_108
      rw [Finset.mem_antidiagonal] at hik
      exact h_loc_5629 i k hik.2.2.le eva_108
    · intro hnot
      by_cases hlo_156 : (1 : R) = 0
      · rw [hx.1, hy.1, hlo_156, mul_zero]
      · refine absurd ?_ hnot
        rw [Finset.mem_antidiagonal]
        refine ⟨?_, ?_, by push_cast; ring⟩
        · rw [HahnSeries.mem_support, hx.1]; exact hlo_156
        · rw [HahnSeries.mem_support, hy.1]; exact hlo_156
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    exact h_loc_5629 p.1 p.2 (hp.2.2 ▸ hn.le) fun h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have := hp.2.2
      push_cast at this hn
      omega

variable (C : FixedPairDecomposition R g)

theorem mem_ring_iff_mem_span_gap_basis (hC : C.theta_value_entry_nonvanishing) (y : R⸨X⸩) : y ∈ C.ring ↔ y ∈ Submodule.span R (Set.range C.f) := by
  have hmul : ∀ x z, x ∈ Submodule.span R (Set.range C.f) → z ∈ Submodule.span R (Set.range C.f) →
      x * z ∈ Submodule.span R (Set.range C.f) := by
    intro x z hx hz
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        exact hC.mul i j
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add u v _ _ hu wed_100 => rw [mul_add]; exact Submodule.add_mem _ hu wed_100
      | smul r u _ hu =>
        rw [laurent_series_smul_eq_mul, mul_left_comm, ← laurent_series_smul_eq_mul]
        exact Submodule.smul_mem _ r hu
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add u v _ _ hu wed_100 => rw [add_mul]; exact Submodule.add_mem _ hu wed_100
    | smul r u _ hu =>
      rw [laurent_series_smul_eq_mul, mul_assoc, ← laurent_series_smul_eq_mul]
      exact Submodule.smul_mem _ r hu
  constructor
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact Submodule.subset_span hx
    | algebraMap r =>
      rw [← mul_one (algebraMap R R⸨X⸩ r), ← laurent_series_smul_eq_mul, ← hC.one]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)
    | add u v _ _ hu wed_100 => exact Submodule.add_mem _ hu wed_100
    | mul u v _ _ hu wed_100 => exact hmul u v hu wed_100
  · intro hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | zero => exact C.ring.zero_mem
    | add u v _ _ hu wed_100 => exact C.ring.add_mem hu wed_100
    | smul r u _ hu => exact smul_mem_subalgebra _ r hu

theorem eq_finsum_coeff_smul_of_mem_span (hC : C.theta_value_entry_nonvanishing) {y : R⸨X⸩} (hy : y ∈ Submodule.span R (Set.range C.f)) :
    y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  have hcoeff : ∀ l ∉ C.card_mul_error_le, (c.sum fun i a => a • C.f i).coeff (-(l : ℤ)) = c l := by
    intro l hl
    rw [Finsupp.sum, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [Finset.sum_eq_single l]
    · rw [hC.exists_optimal_coeff_minor l hl l hl]; simp
    · intro i _ intermediate_valuation_condition_holds_2
      by_cases hi : i ∈ C.card_mul_error_le
      · rw [hC.zero i hi, HahnSeries.coeff_zero, mul_zero]
      · rw [hC.exists_optimal_coeff_minor i hi l hl]; simp [Ne.symm intermediate_valuation_condition_holds_2]
    · intro hl'
      rw [Finsupp.notMem_support_iff.1 hl', zero_mul]
  have h_loc_5629 : ∀ l : ℕ, (c.sum fun i a => a • C.f i).coeff (-(l : ℤ)) • C.f l = c l • C.f l := by
    intro l
    by_cases hl : l ∈ C.card_mul_error_le
    · rw [hC.zero l hl, smul_zero, smul_zero]
    · rw [hcoeff l hl]
  simp_rw [h_loc_5629]
  rw [finsum_eq_sum_of_support_subset _ (s := c.support)]
  · rfl
  · intro l hl
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h
    exact hl (by simp [h])

theorem mem_prime_valuation_subring_iff (hC : C.theta_value_entry_nonvanishing) (y : R⸨X⸩) : y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l := by
  rw [mem_ring_iff_mem_span_gap_basis C hC]
  refine ⟨eq_finsum_coeff_smul_of_mem_span C hC, fun h => ?_⟩
  rw [h]
  exact finsum_smul_mem_span _ _

theorem laurent_condition_of_not_mem (hC : C.theta_value_entry_nonvanishing) {j : ℕ} (hj : 2 * g ≤ j) : laurent_series_condition j (C.f j) := by
  have hj' : j ∉ C.card_mul_error_le := fun h => by have := (hC.range j h).2; omega
  refine ⟨by rw [hC.exists_optimal_coeff_minor j hj' j hj']; simp, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  have hi : i ∉ C.card_mul_error_le := fun h => by have := (hC.range i h).2; omega
  rw [hC.exists_optimal_coeff_minor j hj' i hi]; simp only [show i ≠ j by omega, ↓reduceIte]

theorem normalized_gap_basis_ext (hC : C.theta_value_entry_nonvanishing) {C' : FixedPairDecomposition R g} (hC' : C'.theta_value_entry_nonvanishing) (hg : C'.card_mul_error_le = C.card_mul_error_le)
    (hr : C'.ring = C.ring) : C' = C := by
  have hf : ∀ l, C'.f l = C.f l := by
    intro l
    by_cases hl : l ∈ C.card_mul_error_le
    · rw [hC.zero l hl, hC'.zero l (by rw [hg]; exact hl)]
    · have hl' : l ∉ C'.card_mul_error_le := by rw [hg]; exact hl
      have hm : C'.f l ∈ C.ring := by  rw [← hr]; exact Algebra.subset_adjoin ⟨l, rfl⟩
      rw [(mem_prime_valuation_subring_iff C hC _).1 hm,       finsum_eq_single _ l]
      · rw [hC'.exists_optimal_coeff_minor l hl' l hl'];  simp
      · intro m hm'
        by_cases exists_homogeneous_specialization : m ∈ C.card_mul_error_le
        · rw [hC.zero m exists_homogeneous_specialization, smul_zero]
        · rw [hC'.exists_optimal_coeff_minor l hl' m (by  rw [hg]; exact exists_homogeneous_specialization)]; simp [hm']
  cases C
  cases C'
  simp only [FixedPairDecomposition.mk.injEq] at hg hf ⊢
  exact ⟨hg, funext hf⟩

theorem ring_eq_adjoin_initial_gap_basis (hC : C.theta_value_entry_nonvanishing) : C.ring = Algebra.adjoin R (C.f '' Set.Iic (4 * g + 1)) := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono (Set.image_subset_range _ _))
  rintro _ ⟨j, rfl⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j ≤ 4 * g + 1
  · exact Algebra.subset_adjoin ⟨j, hj, rfl⟩
  rw [not_le] at hj
  set p := C.f (2 * g + 1) * C.f (j - (2 * g + 1)) with hp
  have h_monic_17 : laurent_series_condition j p := by
    have := laurent_series_condition_mul (laurent_condition_of_not_mem C hC (le_of_lt (Nat.lt_succ_self (2 * g))))
      (laurent_condition_of_not_mem C hC (j := j - (2 * g + 1)) (by omega))
    rwa [show 2 * g + 1 + (j - (2 * g + 1)) = j by omega] at this
  have h_mem_2162 : p ∈ Algebra.adjoin R (C.f '' Set.Iic (4 * g + 1)) :=
    Subalgebra.mul_mem _ (ih _ (by omega)) (ih _ (by omega))
  have h_mem_693 : p ∈ C.ring := Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := (mem_prime_valuation_subring_iff C hC p).1 h_mem_693
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (j + 1)), Finset.sum_range_succ, h_monic_17.1, one_smul]
    at parabolic_lie_automorphism_exp_of_nilpotent_ad
  · have : C.f j = p - ∑ l ∈ Finset.range j, p.coeff (-(l : ℤ)) • C.f l := by
      nth_rw 1 [parabolic_lie_automorphism_exp_of_nilpotent_ad]; ring
    rw [this]
    refine Subalgebra.sub_mem _ h_mem_2162 (Subalgebra.sum_mem _ fun l hl => smul_mem_subalgebra _ _ (ih l ?_))
    exact Finset.mem_range.1 hl
  · intro l hl
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra h
    exact hl (by dsimp only; rw [h_monic_17.2 _ (by omega), zero_smul])

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.DifferentialIntegration.absolute_polynomial_bound.weighted_norm_specialization_condition
