import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization

open HahnSeries (single)

variable {R : Type} [CommRing R]

private theorem laurent_coeff_condition_mono {S : Set R} {k M M' : ℕ} {y : R⸨X⸩} (h : laurent_coeff_condition S k M y) (hM : M' ≤ M) :
    laurent_coeff_condition S k M' y :=
  fun w hw => h w (hw.trans hM)

private theorem laurent_coeff_of_bounded_filtration {S : Set R} {k M : ℕ} {y : R⸨X⸩} (h : BoundedFiltration S y) : laurent_coeff_condition S k M y :=
  fun _ _ => h _

private theorem bounded_filtration_single_one (S : Subring R) (n : ℤ) : BoundedFiltration (S : Set R) (single n (1 : R)) := by
  intro m
  rw [HahnSeries.coeff_single]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

private theorem is_unit_of_le_small_bound {S : Subring R} {g n : ℕ} (hS : IsUnit (small g : S)) (hn : 0 < n)
    (hn' : n ≤ (4 * g + 2) ^ 4) : IsUnit (n : S) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial hn hn')) hS

private theorem le_fourth_power_of_cubic (g : ℕ) : 4 * g + 1 ≤ (4 * g + 2) ^ 4 :=
  (Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _)

private theorem laurent_series_coprime_estimate (hrel : polynomial_absolute_value_bound) (h_loc_7251 : Pair) [IsDomain R] {S : Subring R} {g : ℕ}
    {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {a b : ℕ} {y z : R⸨X⸩} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hu : IsUnit (a : S)) (hy : laurent_series_condition a y) (hz : laurent_series_condition b z) (h_loc_14410 : y ∈ C.ring) (hzC : z ∈ C.ring)
    (hyS : BoundedFiltration (S : Set R) y) (h_mem_158 : laurent_coeff_condition (S : Set R) b (a * b) z) : BoundedFiltration (S : Set R) z := by
  obtain ⟨F, hF⟩ := (hrel R a b y z ha hb hab hy hz).2.2.2 g C inferInstance hC h_loc_14410 hzC
  have h_loc_16179 := (hrel R a b y z ha hb hab hy hz).2.1 F S hF (laurent_coeff_of_bounded_filtration hyS) h_mem_158
  exact h_loc_7251 R S a b y z F ha hu hy hz hF h_loc_16179 hyS

private theorem coprime_succ (n : ℕ) : n.Coprime (n + 1) :=
  Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)

private theorem filtered_submodule_condition.exists_computable_growth_exponent (hrel : polynomial_absolute_value_bound) (h_loc_7251 : Pair) [IsDomain R] {S : Subring R} {g : ℕ}
    {C : FixedPairDecomposition R g} (hg : 0 < g) (hS : IsUnit (small g : S)) (hC : C.theta_value_entry_nonvanishing) {y : ℕ → R⸨X⸩}
    (hy : filtered_submodule_condition g C.ring y)
    (hyS : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), laurent_coeff_condition (S : Set R) j ((4 * g + 2) ^ 2) (y j)) :
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), BoundedFiltration (S : Set R) (y j) := by
  have key : ∀ k, k ≤ 2 * g + 1 → BoundedFiltration (S : Set R) (y (2 * g + k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.add_zero, hy.1]
      exact bounded_filtration_single_one S _
    | succ k ih =>
      intro hk
      have hA := hy.2 (2 * g + k) ⟨by omega, by omega⟩
      have hB := hy.2 (2 * g + (k + 1)) ⟨by omega, by omega⟩
      have hunit : IsUnit ((2 * g + k : ℕ) : S) :=
        is_unit_of_le_small_bound hS (by omega) ((show 2 * g + k ≤ 4 * g + 1 by omega).trans (le_fourth_power_of_cubic g))
      refine laurent_series_coprime_estimate hrel h_loc_7251 hC (by omega) (by omega) ?_ hunit hA.2 hB.2 hA.1 hB.1 (ih (by omega)) ?_
      · rw [show 2 * g + (k + 1) = 2 * g + k + 1 by omega]
        exact coprime_succ _
      · refine laurent_coeff_condition_mono (hyS (2 * g + (k + 1)) ⟨by omega, by omega⟩) ?_
        have h1 : 2 * g + k ≤ 4 * g + 2 := by omega
        have h2 : 2 * g + (k + 1) ≤ 4 * g + 2 := by omega
        calc (2 * g + k) * (2 * g + (k + 1)) ≤ (4 * g + 2) * (4 * g + 2) := Nat.mul_le_mul h1 h2
          _ = (4 * g + 2) ^ 2 := (sq _).symm
  intro j hj
  obtain ⟨hj1, hj2⟩ := hj
  obtain ⟨k, rfl⟩ : ∃ k, j = 2 * g + k := ⟨j - 2 * g, by omega⟩
  exact key k (by omega)

private theorem filtered_submodule_condition.filtered_submodule_coordinate_bound (hrel : polynomial_absolute_value_bound) (h_loc_7251 : Pair) [IsDomain R] {S : Subring R} {g : ℕ}
    {C : FixedPairDecomposition R g} (hg : 0 < g) (hS : IsUnit (small g : S)) (hC : C.theta_value_entry_nonvanishing) {y : ℕ → R⸨X⸩}
    (hy : filtered_submodule_condition g C.ring y) (h_loc_1835 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), BoundedFiltration (S : Set R) (y j))
    {h : R⸨X⸩} (hh : h ∈ C.ring) (h0 : ∀ n < -(2 * g : ℤ), h.coeff n = 0)
    (hW : laurent_coeff_condition (S : Set R) (2 * g) (2 * g * (2 * g + 1)) h) : BoundedFiltration (S : Set R) h := by
  have hA := hy.2 (2 * g) ⟨le_rfl, by omega⟩
  have hB := hy.2 (2 * g + 1) ⟨by omega, by omega⟩
  have h_mem_824 := h_loc_1835 (2 * g + 1) ⟨by omega, by omega⟩
  have hz : laurent_series_condition (2 * g + 1) (y (2 * g + 1) + h) := by
    refine ⟨?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_add, hB.2.1, h0 _ (by push_cast; omega), add_zero]
    · rw [HahnSeries.coeff_add, hB.2.2 n hn, h0 n (by push_cast at hn; omega), add_zero]
  have h_mem_158 : laurent_coeff_condition (S : Set R) (2 * g + 1) (2 * g * (2 * g + 1)) (y (2 * g + 1) + h) := by
    intro w hw
    rw [HahnSeries.coeff_add]
    refine S.add_mem (h_mem_824 _) ?_
    rcases w with _ | w
    · rw [h0 _ (by push_cast; omega)]
      exact S.zero_mem
    · have hw' := hW w (by omega)
      have e : ((w + 1 : ℕ) : ℤ) - ((2 * g + 1 : ℕ) : ℤ) = (w : ℤ) - ((2 * g : ℕ) : ℤ) := by
        push_cast
        ring
      rw [e]
      exact hw'
  have hunit : IsUnit ((2 * g : ℕ) : S) :=
    is_unit_of_le_small_bound hS (by omega) ((show 2 * g ≤ 4 * g + 1 by omega).trans (le_fourth_power_of_cubic g))
  have h_mem_2367 := laurent_series_coprime_estimate hrel h_loc_7251 hC (by omega) (by omega) (coprime_succ _) hunit hA.2 hz hA.1
    (C.ring.add_mem hB.1 hh) (h_loc_1835 _ ⟨le_rfl, by omega⟩) h_mem_158
  intro n
  have e : h.coeff n = (y (2 * g + 1) + h).coeff n - (y (2 * g + 1)).coeff n := by
    rw [HahnSeries.coeff_add]
    ring
  rw [e]
  exact S.sub_mem (h_mem_2367 n) (h_mem_824 n)

private theorem coeff_eq_zero_below_gap_bound {g : ℕ} {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) {l : ℕ} (hl : l < 2 * g) {n : ℤ}
    (hn : n < -(2 * g : ℤ)) : (C.f l).coeff n = 0 := by
  by_cases hlg : l ∈ C.card_mul_error_le
  · rw [hC.zero l hlg, HahnSeries.coeff_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    have hk : k ∉ C.card_mul_error_le := fun hk => by have := (hC.range k hk).2; omega
    rw [hC.exists_optimal_coeff_minor l hlg k hk]
    split_ifs with h
    · omega
    · rfl

private theorem bounded_filtration_of_initial_terms (hbl : absolute_polynomial_bound) {S : Subring R} {g : ℕ} {C : FixedPairDecomposition R g} (hg : 0 < g)
    (hC : C.theta_value_entry_nonvanishing)
    (hN : C.RelatedMatrixImages) (hei_109 : ∀ j ≤ 4 * g + 1, BoundedFiltration (S : Set R) (C.f j)) : ∀ j, BoundedFiltration (S : Set R) (C.f j) := by
  obtain ⟨hsum, h_monic_17, -⟩ := hbl R g C hC
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j ≤ 4 * g + 1
  · exact hei_109 j hj
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 * g := ⟨j - 2 * g, by omega⟩
  have h_le_8357 : m + 2 * g ∉ C.card_mul_error_le := fun h => by have := (hC.range _ h).2; omega
  have h_le_1814 : BoundedFiltration (S : Set R) (C.f m) := ih m (by omega)
  have height_bound_prod : ∀ n, (single (-(2 * g : ℕ) : ℤ) (1 : R) * C.f m).coeff n = (C.f m).coeff (n + 2 * g) := by
    intro n
    rw [HahnSeries.coeff_single_mul, one_mul]
    congr 1
    push_cast
    ring
  have h_mem_1522 : BoundedFiltration (S : Set R) (single (-(2 * g : ℕ) : ℤ) (1 : R) * C.f m) := fun n => by
    rw [height_bound_prod]
    exact h_le_1814 _
  set d := C.f (m + 2 * g) - single (-(2 * g : ℕ) : ℤ) 1 * C.f m with hd
  have h_loc_9808 : d ∈ C.ring := by
    rw [hd, ← hN.1]
    exact C.ring.sub_mem (Algebra.subset_adjoin ⟨_, rfl⟩)
      (C.ring.mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩))
  have h_loc_5629 : ∀ l : ℕ, BoundedFiltration (S : Set R) (d.coeff (-(l : ℤ)) • C.f l) := by
    intro l n
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    by_cases hlg : l ∈ C.card_mul_error_le
    · rw [hC.zero l hlg, HahnSeries.coeff_zero, mul_zero]
      exact S.zero_mem
    rcases lt_or_ge l (m + 2 * g) with hl | hl
    · refine S.mul_mem ?_ (ih l hl n)
      rw [hd, HahnSeries.coeff_sub, hC.exists_optimal_coeff_minor _ h_le_8357 l hlg]
      refine S.sub_mem ?_ (h_mem_1522 _)
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · have hm : laurent_series_condition m (C.f m) := h_monic_17 m (by omega)
      have hj' : laurent_series_condition (m + 2 * g) (C.f (m + 2 * g)) := h_monic_17 _ (by omega)
      have house_zero_2 : d.coeff (-(l : ℤ)) = 0 := by
        rw [hd, HahnSeries.coeff_sub, height_bound_prod]
        rcases hl.lt_or_eq with hl | rfl
        · rw [hj'.2 _ (by push_cast; omega), hm.2 _ (by omega), sub_zero]
        · rw [hj'.1, show -(((m + 2 * g : ℕ)) : ℤ) + 2 * g = -(m : ℤ) by push_cast; ring, hm.1, sub_self]
      rw [house_zero_2, zero_mul]
      exact S.zero_mem
  have h_loc_4118 : BoundedFiltration (S : Set R) d := by
    rw [(hsum d).mp h_loc_9808]
    refine finsum_induction (fun x => BoundedFiltration (S : Set R) x) (fun n => ?_) (fun x y hx hy n => ?_) h_loc_5629
    · rw [HahnSeries.coeff_zero]
      exact S.zero_mem
    · rw [HahnSeries.coeff_add]
      exact S.add_mem (hx n) (hy n)
  intro n
  rw [← sub_add_cancel (C.f (m + 2 * g)) (single (-(2 * g : ℕ) : ℤ) 1 * C.f m), ← hd, HahnSeries.coeff_add]
  exact S.add_mem (h_loc_4118 n) (h_mem_1522 n)

theorem generation_property : auxiliary_relation_condition := by
  intro hbl hrel h_loc_7251 R _ _ S g C hg hS hC
  refine ⟨fun y hy hyS => ⟨filtered_submodule_condition.exists_computable_growth_exponent hrel h_loc_7251 hg hS hC hy hyS, fun h hh h0 hW =>
    filtered_submodule_condition.filtered_submodule_coordinate_bound hrel h_loc_7251 hg hS hC hy (filtered_submodule_condition.exists_computable_growth_exponent hrel h_loc_7251 hg hS hC hy hyS) hh h0 hW⟩,
    fun hN height_bound_scaled_monomial => ?_⟩
  have h_monic_17 := (hbl R g C hC).2.1
  have hy : filtered_submodule_condition g C.ring C.f := ⟨hN.1, fun j hj => ⟨Algebra.subset_adjoin ⟨j, rfl⟩, h_monic_17 j hj.1⟩⟩
  have hyS : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), laurent_coeff_condition (S : Set R) j ((4 * g + 2) ^ 2) (C.f j) := by
    intro j hj w hw
    obtain ⟨hj1, hj2⟩ := hj
    have hp : ((j, (w : ℤ)) : ℕ × ℤ) ∈ bounded_standard_monomials g := by
      simp only [bounded_standard_monomials, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      exact ⟨by omega, by omega, by exact_mod_cast hw⟩
    exact height_bound_scaled_monomial _ hp
  have hmid := filtered_submodule_condition.exists_computable_growth_exponent hrel h_loc_7251 hg hS hC hy hyS
  have hei_109 : ∀ j ≤ 4 * g + 1, BoundedFiltration (S : Set R) (C.f j) := by
    intro j hj
    by_cases h2 : 2 * g ≤ j
    · exact hmid j ⟨h2, hj⟩
    refine filtered_submodule_condition.filtered_submodule_coordinate_bound hrel h_loc_7251 hg hS hC hy hmid (Algebra.subset_adjoin ⟨j, rfl⟩)
      (fun n hn => coeff_eq_zero_below_gap_bound hC (by omega) hn) ?_
    intro w hw
    have hw' : (w : ℤ) ≤ 2 * g * (2 * g + 1) := by exact_mod_cast hw
    have hp : ((j, (w : ℤ) - 2 * g + j) : ℕ × ℤ) ∈ bounded_standard_monomials g := by
      simp only [bounded_standard_monomials, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      refine ⟨by omega, by omega, ?_⟩
      have : (j : ℤ) < 2 * g := by exact_mod_cast (not_le.mp h2)
      nlinarith
    have hc := height_bound_scaled_monomial _ hp
    dsimp only [FixedPairDecomposition.c] at hc
    rwa [show (w : ℤ) - 2 * g + j - j = (w : ℤ) - ((2 * g : ℕ) : ℤ) by push_cast; ring] at hc
  intro j w
  exact bounded_filtration_of_initial_terms hbl hg hC hN hei_109 j (w - j)

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
