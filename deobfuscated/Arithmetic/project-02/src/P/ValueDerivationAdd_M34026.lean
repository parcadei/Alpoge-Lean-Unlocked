import P.ModelLiftingPrinciples_M30599
import P.LaurentConditionOfNotMem_M70609

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
open Genus_1 Genus_1.OppositeUnipotentFactorization.DifferentialIntegration.absolute_polynomial_bound.weighted_norm_specialization_condition

variable {R : Type} [CommRing R] {g : ℕ}

private theorem eventually_negative_coeff_zero (y : R⸨X⸩) : ∃ N : ℕ, ∀ l, N ≤ l → y.coeff (-(l : ℤ)) = 0 := by
  obtain ⟨N, hN⟩ := (finite_nonpositive_support y).bddAbove
  refine ⟨N + 1, fun l hl => ?_⟩
  by_contra h
  have := hN h
  omega

private theorem generating_point_derivation (p : ℕ → R) {y : R⸨X⸩} {N : ℕ} (h : ∀ l, N ≤ l → y.coeff (-(l : ℤ)) = 0) :
    value_1 p y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) * p l := by
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h'
  exact hl (by simp [h l (not_lt.mp h')])

private def laurent_coefficient_pairing (p : ℕ → R) : R⸨X⸩ →ₗ[R] R where
  toFun := value_1 p
  map_add' y z := by
    obtain ⟨M, hM⟩ := eventually_negative_coeff_zero y
    obtain ⟨N, hN⟩ := eventually_negative_coeff_zero z
    rw [generating_point_derivation p (N := M + N) fun l hl => by
        rw [HahnSeries.coeff_add, hM l (by omega), hN l (by omega), add_zero],
      generating_point_derivation p (N := M + N) fun l hl => hM l (by omega),
      generating_point_derivation p (N := M + N) fun l hl => hN l (by omega), ← Finset.sum_add_distrib]
    simp [add_mul]
  map_smul' r y := by
    obtain ⟨N, hN⟩ := eventually_negative_coeff_zero y
    rw [generating_point_derivation p (N := N) fun l hl => by rw [HahnSeries.coeff_smul, hN l hl, smul_zero],
      generating_point_derivation p hN, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    simp [mul_assoc]

private theorem value_derivation_add (p : ℕ → R) (y z : R⸨X⸩) : value_1 p (y + z) = value_1 p y + value_1 p z :=
  (laurent_coefficient_pairing p).map_add y z

private theorem value_sum_smul (p : ℕ → R) (s : Finset ℕ) (c : ℕ → R) (y : ℕ → R⸨X⸩) :
    value_1 p (∑ l ∈ s, c l • y l) = ∑ l ∈ s, c l * value_1 p (y l) := by
  show laurent_coefficient_pairing p _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => (laurent_coefficient_pairing p).map_smul (c l) (y l)

private theorem value_eq_coeff_sum (p : ℕ → R) {j : ℕ} {y : R⸨X⸩} (hy : laurent_series_condition j y) :
    value_1 p y = ∑ l ∈ Finset.range j, y.coeff (-(l : ℤ)) * p l + p j := by
  rw [generating_point_derivation p (N := j + 1) fun l hl => hy.2 _ (by omega), Finset.sum_range_succ, hy.1, one_mul]

private theorem value_basis_eq {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {p : ℕ → R} (hp : ∀ j ∈ C.card_mul_error_le, p j = 0) (a : ℕ) :
    value_1 p (C.f a) = p a := by
  by_cases ha : a ∈ C.card_mul_error_le
  · rw [hC.zero a ha, hp a ha]
    simp [value_1]
  · refine (finsum_eq_single _ a fun l hl => ?_).trans ?_
    · by_cases hlg : l ∈ C.card_mul_error_le
      · rw [hp l hlg, mul_zero]
      · rw [hC.exists_optimal_coeff_minor a ha l hlg]
        simp [hl]
    · rw [hC.exists_optimal_coeff_minor a ha a ha]
      simp

private theorem exists_finite_coefficient_expansion {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {y : R⸨X⸩} (hy : y ∈ C.ring) {N : ℕ}
    (h : ∀ l, N ≤ l → y.coeff (-(l : ℤ)) = 0) : y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • C.f l := by
  refine ((mem_prime_valuation_subring_iff C hC y).mp hy).trans (finsum_eq_sum_of_support_subset _ fun l hl => ?_)
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h'
  exact hl (by simp [h l (not_lt.mp h')])

private theorem family_mem_ring (C : FixedPairDecomposition R g) (a : ℕ) : C.f a ∈ C.ring := Algebra.subset_adjoin ⟨a, rfl⟩

private theorem value_mul_basis_double_genus {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {p : ℕ → R}
    (hs : ∀ k, value_1 p (C.f (2 * g) * C.f k) = p (2 * g) * value_1 p (C.f k)) {y : R⸨X⸩} (hy : y ∈ C.ring) :
    value_1 p (C.f (2 * g) * y) = p (2 * g) * value_1 p y := by
  obtain ⟨N, hN⟩ := eventually_negative_coeff_zero y
  have hy' := exists_finite_coefficient_expansion hC hy hN
  calc value_1 p (C.f (2 * g) * y)
      = value_1 p (∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • (C.f (2 * g) * C.f l)) := by
        conv_lhs => rw [hy']
        simp only [Finset.mul_sum, ← HahnSeries.C_mul_eq_smul]
        exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)
    _ = p (2 * g) * value_1 p y := by
        conv_rhs => rw [hy']
        rw [value_sum_smul, value_sum_smul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [hs]; ring

private theorem laurent_condition_basis_product {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {j : ℕ} (hj : 4 * g ≤ j) :
    laurent_series_condition j (C.f (2 * g) * C.f (j - 2 * g)) := by
  have := laurent_series_condition_mul (laurent_condition_of_not_mem C hC le_rfl) (laurent_condition_of_not_mem C hC (j := j - 2 * g) (by omega))
  rwa [show 2 * g + (j - 2 * g) = j by omega] at this

private theorem value_recurrence_of_large_index (hg : 0 < g) {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (p : ℕ → R) :
    DifferentialGenericPoint C p ↔ p 0 = 1 ∧ (∀ j ∈ C.card_mul_error_le, p j = 0) ∧ (∀ j > 4 * g + 1, p j = p (2 * g) * p (j - 2 * g) -
      ∑ l ∈ Finset.range j, (C.f (2 * g) * C.f (j - 2 * g)).coeff (-(l : ℤ)) * p l) ∧
    ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1, p a * p b = value_1 p (C.f a * C.f b) := by
  constructor
  · rintro ⟨h0, weight_difference_bound, hmul⟩
    refine ⟨h0, weight_difference_bound, fun j hj => ?_, fun a _ b _ => hmul a b⟩
    rw [hmul, value_eq_coeff_sum p (laurent_condition_basis_product hC (by omega))]
    ring
  · rintro ⟨h0, weight_difference_bound, hrec, hmul⟩
    refine ⟨h0, weight_difference_bound, ?_⟩
    have hs : ∀ k, value_1 p (C.f (2 * g) * C.f k) = p (2 * g) * value_1 p (C.f k) := fun k => by
      rw [value_basis_eq hC weight_difference_bound k]
      by_cases hk : k ≤ 4 * g + 1
      · exact (hmul _ (by omega) _ hk).symm
      · have hm := laurent_condition_basis_product hC (j := 2 * g + k) (by omega)
        have hr := hrec (2 * g + k) (by omega)
        rw [show 2 * g + k - 2 * g = k by omega] at hm hr
        rw [value_eq_coeff_sum p hm, hr]
        ring
    have key : ∀ n a b, a + b < n → value_1 p (C.f a * C.f b) = p a * p b := by
      intro n
      induction n with
      | zero => intro a b h; omega
      | succ n ih =>
        have exi_138 : ∀ a b, a + b < n + 1 → 4 * g + 1 < a → value_1 p (C.f a * C.f b) = p a * p b := by
          intro a b hab ha
          obtain ⟨r, hr⟩ : ∃ r, r = C.f a - C.f (2 * g) * C.f (a - 2 * g) := ⟨_, rfl⟩
          have h_le_8298 := laurent_condition_of_not_mem C hC (j := a) (by omega)
          have h_le_1496 := laurent_condition_basis_product hC (j := a) (by omega)
          have hrN : ∀ l, a ≤ l → r.coeff (-(l : ℤ)) = 0 := by
            intro l hl
            rcases hl.lt_or_eq with hl | rfl
            · rw [hr, HahnSeries.coeff_sub, h_le_8298.2 _ (by omega), h_le_1496.2 _ (by omega), sub_zero]
            · rw [hr, HahnSeries.coeff_sub, h_le_8298.1, h_le_1496.1, sub_self]
          have hrmem : r ∈ C.ring := hr ▸ sub_mem (family_mem_ring C a) (mul_mem (family_mem_ring C _) (family_mem_ring C _))
          have period_pairing_add_left_1 : C.f a = C.f (2 * g) * C.f (a - 2 * g) +
              ∑ l ∈ Finset.range a, r.coeff (-(l : ℤ)) • C.f l := by
            rw [← exists_finite_coefficient_expansion hC hrmem hrN, hr]
            ring
          have hpa : p a = p (2 * g) * p (a - 2 * g) + ∑ l ∈ Finset.range a, r.coeff (-(l : ℤ)) * p l := by
            rw [← value_basis_eq hC weight_difference_bound a, period_pairing_add_left_1, value_derivation_add, hs, value_sum_smul, value_basis_eq hC weight_difference_bound]
            exact congrArg _ (Finset.sum_congr rfl fun l _ => by rw [value_basis_eq hC weight_difference_bound])
          have height_bound_prod : C.f a * C.f b = C.f (2 * g) * (C.f (a - 2 * g) * C.f b) +
              ∑ l ∈ Finset.range a, r.coeff (-(l : ℤ)) • (C.f l * C.f b) := by
            rw [period_pairing_add_left_1, add_mul, Finset.sum_mul, mul_assoc]
            simp only [← HahnSeries.C_mul_eq_smul, mul_assoc]
          rw [height_bound_prod, value_derivation_add, value_mul_basis_double_genus hC hs (mul_mem (family_mem_ring C _) (family_mem_ring C _)),
            ih _ _ (by omega), value_sum_smul, hpa, add_mul, Finset.sum_mul]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun l hl => by
              rw [ih _ _ (by simp at hl; omega)]
              ring
        intro a b hab
        by_cases ha : 4 * g + 1 < a
        · exact exi_138 a b hab ha
        by_cases hb : 4 * g + 1 < b
        · rw [mul_comm, exi_138 b a (by omega) hb, mul_comm]
        · exact (hmul a (by omega) b (by omega)).symm
    exact fun a b => (key (a + b + 1) a b (by omega)).symm

private theorem laurent_alg_equiv_smul (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (r : R) (x : R⸨X⸩) : Φ (r • x) = r • Φ x := by
  have hC : (HahnSeries.C r : R⸨X⸩) = algebraMap R R⸨X⸩ r := by simp [HahnSeries.algebraMap_apply']
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul, hC, AlgEquiv.commutes]

private theorem gap_basis_polynomial_identity {C C₀ : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (hC₀ : C₀.theta_value_entry_nonvanishing) {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C₀.OrderedFamilyIso C μ Φ) {p p' : ℕ → R} (weight_difference_bound : ∀ j ∈ C.card_mul_error_le, p j = 0 ∧ p' j = 0)
    (com_102 : ∀ l ≤ 4 * g + 1, value_1 p (Φ (C₀.f l)) = value_1 p' (Φ (C₀.f l))) {j : ℕ} (hj : j ≤ 4 * g + 1) :
    p j = p' j := by
  by_cases h_le_8357 : j ∈ C.card_mul_error_le
  · rw [(weight_difference_bound j h_le_8357).1, (weight_difference_bound j h_le_8357).2]
  have h_loc_7991 : C.f j ∈ C₀.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) := hiso.2 ▸ family_mem_ring C j
  obtain ⟨y, hy, h_loc_23498⟩ := Subalgebra.mem_map.mp h_loc_7991
  replace h_loc_23498 : Φ y = C.f j := h_loc_23498
  have hbound : ∀ l, 4 * g + 1 < l → (C.f j).coeff (-(l : ℤ)) = 0 := fun l hl => by
    have hl' : l ∉ C.card_mul_error_le := fun h => by have := (hC.range l h).2; omega
    rw [hC.exists_optimal_coeff_minor j h_le_8357 l hl']
    simp only [show l ≠ j by omega, ↓reduceIte]
  have h_le_2894 : ∀ l, 4 * g + 2 ≤ l → y.coeff (-(l : ℤ)) = 0 := by
    intro l hl
    by_contra eva_108
    have hy0 : y ≠ 0 := fun h => eva_108 (by rw [h, HahnSeries.coeff_zero])
    have h_loc_11950 : y.order ≤ -(l : ℤ) := HahnSeries.order_le_of_coeff_ne_zero eva_108
    have hch := hiso.1 y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
    have hne' : (C.f j).coeff y.order ≠ 0 := by
      rw [← h_loc_23498, hch.2]
      exact (Units.mul_right_eq_zero _).not.mpr (HahnSeries.coeff_order_eq_zero.not.mpr hy0)
    have hm : (((-y.order).toNat : ℕ) : ℤ) = -y.order := Int.toNat_of_nonneg (by omega)
    apply hne'
    have := hbound (-y.order).toNat (by omega)
    rwa [hm, neg_neg] at this
  have h_loc_10972 : C.f j = ∑ l ∈ Finset.range (4 * g + 2), y.coeff (-(l : ℤ)) • Φ (C₀.f l) := by
    calc C.f j = Φ y := h_loc_23498.symm
      _ = Φ (∑ l ∈ Finset.range (4 * g + 2), y.coeff (-(l : ℤ)) • C₀.f l) :=
          congrArg Φ (exists_finite_coefficient_expansion hC₀ hy h_le_2894)
      _ = _ := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun l _ => laurent_alg_equiv_smul Φ _ _
  rw [← value_basis_eq hC (fun i hi => (weight_difference_bound i hi).1) j, ← value_basis_eq hC (fun i hi => (weight_difference_bound i hi).2) j, h_loc_10972,
    value_sum_smul, value_sum_smul]
  exact Finset.sum_congr rfl fun l hl => by rw [com_102 l (by simp at hl; omega)]

theorem polynomial_jet_compatibility_of_pos : abstract_hypothesis := fun _ _ _ _ _ _ hg hC =>
  ⟨value_recurrence_of_large_index hg hC _, fun _ _ _ _ hC₀ hiso weight_difference_bound com_102 _ hj => gap_basis_polynomial_identity hC hC₀ hiso weight_difference_bound com_102 hj⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
