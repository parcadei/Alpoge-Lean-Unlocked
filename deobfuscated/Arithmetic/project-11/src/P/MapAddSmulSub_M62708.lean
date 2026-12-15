import P.ModelLiftingPrinciples_M62208
import P.MapAddSmulRename_M79326

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1 MvPolynomial
open w_arith.V.AlgebraicSpecialization_1 (map_of_equiv_add_smul weighted_integer_polynomial_condition)
open Fintype (card)

namespace nonarchimedean_bound_2

theorem map_add_smul_sub {σ R : Type} [Fintype σ] [CommRing R] (e v v' : σ → R)
    (f : MvPolynomial σ ℤ) :
    map_of_equiv_add_smul e (v - v') f = map_of_equiv_add_smul e v f - map_of_equiv_add_smul e v' f := by
  simp [map_of_equiv_add_smul, sub_mul, Finset.sum_sub_distrib]

theorem derivation_zero_of_generators_1 {σ : Type} [Fintype σ] {M : ℕ} {e v : σ → ℚ} {f : MvPolynomial σ ℤ}
    (h : weighted_integer_polynomial_condition M e v f) (h0 : aeval e f = 0) : map_of_equiv_add_smul e v f = 0 := by
  have := Fact.mk Nat.prime_two
  have h2 := h 2 Nat.prime_two
  rw [h0, padicNorm.zero, zero_mul] at h2
  exact padicNorm.zero_of_padicNorm_eq_zero (le_antisymm h2 (padicNorm.nonneg _))

theorem valuation_bound_outside_pushed_ideal {c ρ : ℕ} {η L h_loc_19327 A exists_preimage_of_mem_degree_zero : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hη : 4 * c * ρ * η ≤ 1)
    (h1 : 4 * c * |h_loc_19327| ≤ |exists_preimage_of_mem_degree_zero|) (h2 : |L - h_loc_19327| ≤ 2 * ρ * |A - exists_preimage_of_mem_degree_zero|) (h3 : |A - exists_preimage_of_mem_degree_zero| ≤ η * |A|) :
    c * |L| ≤ |A| := by
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h_le_5827 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h_le_4880 : (1 : ℝ) ≤ c * ρ := one_le_mul_of_one_le_of_one_le hc1 h_le_5827
  have h_lt_84 := abs_nonneg A
  have h_loc_23530 : η ≤ 1 / 4 := by
    by_contra h0
    have h : 1 / 4 < η := lt_of_not_ge h0
    have : (4 : ℝ) * η ≤ 4 * (c * ρ) * η := by nlinarith
    nlinarith
  have h_loc_9023 : η * |A| ≤ |A| / 4 := by nlinarith
  have h_le_3222 : |exists_preimage_of_mem_degree_zero| ≤ |A| + |A - exists_preimage_of_mem_degree_zero| :=
    abs_le.2 ⟨by linarith [neg_abs_le A, le_abs_self (A - exists_preimage_of_mem_degree_zero)], by
        linarith [le_abs_self A, neg_abs_le (A - exists_preimage_of_mem_degree_zero)]⟩
  have h_le_2234 : |L| ≤ |h_loc_19327| + |L - h_loc_19327| :=
    abs_le.2 ⟨by linarith [neg_abs_le h_loc_19327, neg_abs_le (L - h_loc_19327)], by
        linarith [le_abs_self h_loc_19327, le_abs_self (L - h_loc_19327)]⟩
  have h_loc_15793 : 4 * (c * |h_loc_19327|) ≤ |A| + |A| / 4 := by linarith
  have h_loc_13279 : c * |L - h_loc_19327| ≤ |A| / 2 := by
    calc (c : ℝ) * |L - h_loc_19327| ≤ c * (2 * ρ * (η * |A|)) := by gcongr; exact h2.trans (by gcongr)
      _ = (4 * c * ρ * η) * |A| / 2 := by ring
      _ ≤ 1 * |A| / 2 := by gcongr
      _ = |A| / 2 := by ring
  have extension_size_le := mul_le_mul_of_nonneg_left h_le_2234 (by positivity : (0 : ℝ) ≤ c)
  nlinarith

end nonarchimedean_bound_2

theorem nonarchimedean_bound_for_lifted_family : nonarchimedean_bound_2 := by
  intro c M k ρ σ Φ _ _ ξ η e hc hρ hη h_loc_7943 h_loc_19040
  classical
  set y : Option (Fin k) × σ → ℚ := fun l => e l.1 l.2 with hy
  set K : ℕ := 4 * c * ρ with hK
  have analytic_extension_condition_14 : 2 * K < 8 * c * ρ + 1 := by rw [hK]; ring_nf; omega
  let idx : ℚ → Fin (8 * c * ρ + 1) := fun t =>
    ⟨min (Int.toNat (⌊(4 * c : ℚ) * t⌋ + K)) (2 * K), lt_of_le_of_lt (min_le_right _ _) analytic_extension_condition_14⟩
  let ratio : (Option (Fin k) × σ → ℚ) → Φ → ℚ := fun w i =>
    map_of_equiv_add_smul y w (rename (Prod.mk (none : Option (Fin k))) (ξ i)) / aeval y
        (rename (Prod.mk (none : Option (Fin k))) (ξ i))
  let eqv : (Φ → Fin (8 * c * ρ + 1)) ≃ Fin ((8 * c * ρ + 1) ^ card Φ) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun w => eqv fun i => idx (ratio w i), ?_⟩
  rintro ⟨v, v', eva_108, hcol, hsym⟩
  set d := v - v' with hd
  have hA : ∀ (j : Option (Fin k)) (f : MvPolynomial σ ℤ), aeval y (rename (Prod.mk j) f) =
      aeval (e j) f := by
    intro j f; rw [aeval_rename]; rfl
  have h_loc_13903 : ∀ (j : Option (Fin k)) (f : MvPolynomial σ ℤ),
      map_of_equiv_add_smul y d (rename (Prod.mk j) f) = map_of_equiv_add_smul (e j) (fun l => d (j, l)) f := by
    intro j f; rw [CountingFieldsBounds_1.PolynomialSums.map_add_smul_rename (Prod.mk_right_injective j)]; rfl
  have house_zero_2 : ∀ p, aeval y (lift_polynomial_family_1 k ξ p) = 0 → map_of_equiv_add_smul y d (lift_polynomial_family_1 k ξ p) = 0 :=
    fun p h0 => nonarchimedean_bound_2.derivation_zero_of_generators_1 (hsym p).1 h0
  have hdiff : ∀ p, |map_of_equiv_add_smul y d (lift_polynomial_family_1 k ξ p)| ≤
      2 * ρ * |aeval y (lift_polynomial_family_1 k ξ p)| := by
    intro p
    by_cases h0 : aeval y (lift_polynomial_family_1 k ξ p) = 0
    · rw [house_zero_2 p h0, h0]; simp
    · obtain ⟨evr_100, blm_100⟩ := (hsym p).2 h0
      rw [hd, nonarchimedean_bound_2.map_add_smul_sub]
      calc |map_of_equiv_add_smul y v (lift_polynomial_family_1 k ξ p) - map_of_equiv_add_smul y v' (lift_polynomial_family_1 k ξ p)|
          ≤ |map_of_equiv_add_smul y v (lift_polynomial_family_1 k ξ p)| + |map_of_equiv_add_smul y v' (lift_polynomial_family_1 k ξ p)| := abs_sub _ _
        _ ≤ 2 * ρ * |aeval y (lift_polynomial_family_1 k ξ p)| := by linarith
  have h_loc_20637 : ∀ i, 4 * c * |map_of_equiv_add_smul y d (rename (Prod.mk (none : Option (Fin k))) (ξ i))| ≤
      |aeval y (rename (Prod.mk (none : Option (Fin k))) (ξ i))| := by
    intro i
    have hs : lift_polynomial_family_1 k ξ (Sum.inl (none, i)) =
        rename (Prod.mk (none : Option (Fin k))) (ξ i) := rfl
    by_cases h0 : aeval y (rename (Prod.mk (none : Option (Fin k))) (ξ i)) = 0
    · rw [← hs] at h0 ⊢; rw [house_zero_2 _ h0, h0]; simp
    · obtain ⟨evr_100, blm_100⟩ := (hsym (Sum.inl (none, i))).2 (hs ▸ h0)
      rw [hs] at evr_100 blm_100
      set f := rename (Prod.mk (none : Option (Fin k))) (ξ i) with hf
      have hpos : 0 < |aeval y f| := abs_pos.2 h0
      have hr : ∀ w, |map_of_equiv_add_smul y w f| ≤ ρ * |aeval y f| → |ratio w i| ≤ ρ := by
        intro w hw
        show |map_of_equiv_add_smul y w f / aeval y f| ≤ ρ
        rw [abs_div, div_le_iff₀ hpos]; exact hw
      have hidx : idx (ratio v i) = idx (ratio v' i) := congrFun (eqv.injective hcol) i
      have h_loc_8553 := CountingFieldsBounds_1.PolynomialSums.dist_lt_of_clipped_floor_eq (c := 4 * c) (B := ρ)
          (K := K)
        (by positivity) (le_of_eq (by rw [hK]; push_cast; ring)) (hr v evr_100) (hr v' blm_100)
            (congrArg Fin.val hidx)
      have hLr : map_of_equiv_add_smul y d f = aeval y f * (ratio v i - ratio v' i) := by
        rw [hd, nonarchimedean_bound_2.map_add_smul_sub, mul_sub]
        show _ = aeval y f * (map_of_equiv_add_smul y v f / aeval y f) - aeval y f * (map_of_equiv_add_smul y v' f / aeval y f)
        rw [mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0]
      rw [hLr, abs_mul]
      have h4 : (0 : ℚ) < 4 * c := by positivity
      calc (4 * c : ℚ) * (|aeval y f| * |ratio v i - ratio v' i|) ≤
            4 * c * (|aeval y f| * (1 / (4 * c))) := by
            gcongr
        _ = |aeval y f| := by field_simp
  have hsize : ∀ (j : Option (Fin k)) (i : Φ), (c : ℚ) * |map_of_equiv_add_smul (e j) (fun l => d (j, l)) (ξ i)| ≤
      |aeval (e j) (ξ i)| := by
    rintro (_ | j) i
    · have h := h_loc_20637 i
      rw [h_loc_13903, hA] at h
      have : (c : ℚ) * |map_of_equiv_add_smul (e none) (fun l => d (none, l)) (ξ i)| ≤
          4 * c * |map_of_equiv_add_smul (e none) (fun l => d (none, l)) (ξ i)| := by
        have := abs_nonneg (map_of_equiv_add_smul (e none) (fun l => d (none, l)) (ξ i))
        nlinarith
      linarith
    · have h1 := h_loc_20637 i
      have h2 := hdiff (Sum.inr (j, i))
      have hs : lift_polynomial_family_1 k ξ (Sum.inr (j, i)) =
          rename (Prod.mk (some j)) (ξ i) - rename (Prod.mk (none : Option (Fin k))) (ξ i) := rfl
      rw [hs, CountingFieldsBounds_1.PolynomialSums.map_equiv_add_smul_sub, map_sub, h_loc_13903, h_loc_13903, hA, hA] at h2
      rw [h_loc_13903, hA] at h1
      have h3 := h_loc_19040 j i
      generalize map_of_equiv_add_smul (e (some j)) (fun l => d (some j, l)) (ξ i) = L at h2 ⊢
      generalize map_of_equiv_add_smul (e none) (fun l => d (none, l)) (ξ i) = h_loc_19327 at h1 h2
      generalize aeval (e (some j)) (ξ i) = A at h2 h3 ⊢
      generalize aeval (e none) (ξ i) = exists_preimage_of_mem_degree_zero at h1 h2 h3
      have h_loc_21736 : 4 * (c : ℝ) * |(h_loc_19327 : ℝ)| ≤ |(exists_preimage_of_mem_degree_zero : ℝ)| := by exact_mod_cast h1
      have h2' : |(L : ℝ) - h_loc_19327| ≤ 2 * ρ * |(A : ℝ) - exists_preimage_of_mem_degree_zero| := by exact_mod_cast h2
      have h_loc_24669 : |(A : ℝ) - exists_preimage_of_mem_degree_zero| ≤ η * |(A : ℝ)| := by exact_mod_cast h3
      have := nonarchimedean_bound_2.valuation_bound_outside_pushed_ideal hc hρ hη h_loc_21736 h2' h_loc_24669
      exact_mod_cast this
  have h_loc_3813 : ∀ j, (fun l => d (j, l)) = 0 := by
    intro j
    apply h_loc_7943 j
    intro i
    refine ⟨hsize j i, fun q hq => ?_⟩
    have h := (hsym (Sum.inl (j, i))).1 q hq
    have hs : lift_polynomial_family_1 k ξ (Sum.inl (j, i)) = rename (Prod.mk j) (ξ i) := rfl
    rw [hs, h_loc_13903, hA] at h
    exact h
  exact eva_108 (sub_eq_zero.1 (funext fun l => congrFun (h_loc_3813 l.1) l.2))

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
