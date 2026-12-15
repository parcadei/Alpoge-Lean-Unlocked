import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

private theorem twice_genus_is_unit (hg : 0 < g) (hs : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  have hle : 2 * g ≤ (4 * g + 2) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) hle)) hs

private theorem laurent_condition_single (k : ℕ) : laurent_series_condition k (single (-(k : ℤ)) (1 : R)) := by
  refine ⟨by simp, fun n hn => ?_⟩
  rw [HahnSeries.coeff_single_of_ne hn.ne]

private theorem family_mem_ring (C : FixedPairDecomposition R g) (j : ℕ) : C.f j ∈ C.ring :=
  Algebra.subset_adjoin ⟨j, rfl⟩

private theorem finite_family_element_mem_ring (C : FixedPairDecomposition R g) {a : ℕ} (b : Fin a → R) : C.fif_100 b ∈ C.ring :=
  add_mem (family_mem_ring C a) (sum_mem fun h _ => smul_mem_subalgebra _ _ (family_mem_ring C h))

private theorem laurent_map_comparison_of_common_image (hL : mv_polynomial_absolute_value_condition_2) (hR : LocalPeriodChart) (hg : 0 < g)
    (hu : IsUnit ((2 * g : ℕ) : R)) {x : R⸨X⸩} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : has_unit_multiplier 1 Φ) (hΨ : has_unit_multiplier 1 Ψ)
    (h_diff_47 : Φ x = single (-(2 * g : ℕ) : ℤ) 1) (h_mem_1374 : Ψ x = single (-(2 * g : ℕ) : ℤ) 1) : Φ = Ψ := by
  have hsymm : has_unit_multiplier 1⁻¹ Φ.symm := (((hL R).2 1).2 Φ hΦ).1
  have hΘ : has_unit_multiplier (1⁻¹ * 1) (Φ.symm.trans Ψ) := (((hL R).2 1⁻¹).2 Φ.symm hsymm).2.1 1 Ψ hΨ
  rw [inv_one, one_mul] at hΘ
  have hx : Φ.symm (single (-(2 * g : ℕ) : ℤ) 1) = x := by rw [AlgEquiv.symm_apply_eq, h_diff_47]
  have h_loc_10688 : (Φ.symm.trans Ψ) (single (-(2 * g : ℕ) : ℤ) 1) = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [AlgEquiv.trans_apply, hx, h_mem_1374]
  have h1 := (hR R (2 * g) (single (-(2 * g : ℕ) : ℤ) 1) (by omega) hu (laurent_condition_single _)).unique
    ⟨hΘ, h_loc_10688⟩ ⟨(hL R).1, rfl⟩
  refine AlgEquiv.ext fun z => ?_
  have h2 := congrArg (fun e : R⸨X⸩ ≃ₐ[R] R⸨X⸩ => e (Φ z)) h1
  simpa using h2.symm

private theorem binary_polynomial_value_map (C : FixedPairDecomposition R g) {a : ℕ} (b : Fin a → R) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (C.map ρ).fif_100 (ρ ∘ b) = (C.fif_100 b).map ρ := by
  ext n
  simp [FixedPairDecomposition.fif_100, FixedPairDecomposition.map, HahnSeries.coeff_sum]

theorem finite_cardinality_condition_7 : core_relation_condition := by
  intro hS R _ g C hg hs wed_100
  have hu := twice_genus_is_unit hg hs
  refine ⟨fun S b C' hst => ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨-, hC', -, Φ, hiso, hΦ⟩ := hst
    have hmem : single (-(2 * g : ℕ) : ℤ) (1 : R) ∈ C'.ring := by
      rw [← hiso.2]
      exact Subalgebra.mem_map.2 ⟨C.fif_100 b, finite_family_element_mem_ring C b, hΦ⟩
    rw [(hS.core_identity_2 R g C' hC').1 _ |>.1 hmem]
    rw [finsum_eq_single _ (2 * g) fun l hl => by
      rw [HahnSeries.coeff_single_of_ne (fun h => hl (by omega)), zero_smul]]
    simp
  · intro C'' h_loc_154
    obtain ⟨-, hC', hS', Φ, hiso, hΦ⟩ := hst
    obtain ⟨-, hC'', hS'', Ψ, h_arg_1686, hΨ⟩ := h_loc_154
    have h_loc_1375 := laurent_map_comparison_of_common_image hS.submodule_eq_2 hS.root hg hu hiso.1 h_arg_1686.1 hΦ hΨ
    refine (hS.core_identity_2 R g C' hC').2.2.1 C'' hC'' (hS''.trans hS'.symm) ?_
    rw [← h_arg_1686.2, ← hiso.2, h_loc_1375]
  · intro R' _ ρ
    obtain ⟨hb, hC', hS', Φ, hiso, hΦ⟩ := hst
    obtain ⟨Φ', h_analytic_55, hcomm⟩ := (((hS.submodule_eq_2 R).2 1).2 Φ hiso.1).2.2.1 R' ρ
    have h_loc_19058 := ((hS.core_identity_2 R g C wed_100).2.2.2.2.2.1 R' ρ).2.2.2.2 C' 1 Φ Φ' hC' hiso h_analytic_55 hcomm
    rw [map_one] at h_loc_19058
    refine ⟨fun h hh => by simp [hb h hh], ((hS.core_identity_2 R g C' hC').2.2.2.2.2.1 R' ρ).1, hS', Φ', h_loc_19058, ?_⟩
    rw [binary_polynomial_value_map, hcomm, hΦ]
    ext n
    simp [HahnSeries.coeff_single]
  · intro C' Φ hC' hiso hf
    have hmem : C'.f (2 * g) ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) := by
      rw [hiso.2]
      exact family_mem_ring C' _
    obtain ⟨x, hx, h_diff_47⟩ := Subalgebra.mem_map.1 hmem
    rw [hf] at h_diff_47
    replace h_diff_47 : Φ x = single (-(2 * g : ℕ) : ℤ) 1 := h_diff_47
    have hxs : x = Φ.symm (single (-(2 * g : ℕ) : ℤ) 1) := by rw [AlgEquiv.eq_symm_apply]; exact h_diff_47
    have hsymm : has_unit_multiplier 1⁻¹ Φ.symm := (((hS.submodule_eq_2 R).2 1).2 Φ hiso.1).1
    obtain ⟨hei_109, htop⟩ := hsymm (-(2 * g : ℕ) : ℤ) (single (-(2 * g : ℕ) : ℤ) 1) fun m hm => by
      rw [HahnSeries.coeff_single_of_ne hm.ne]
    rw [← hxs] at hei_109 htop
    simp only [inv_one, one_zpow, Units.val_one, HahnSeries.coeff_single_same, mul_one] at htop
    let b : Fin (2 * g) → R := fun h => if h.1 ∈ C.card_mul_error_le then 0 else x.coeff (-(h.1 : ℤ))
    have pairing_neg_left : C.fif_100 b = x := by
      have hsum := (hS.core_identity_2 R g C wed_100).1 x |>.1 hx
      rw [finsum_eq_sum_of_support_subset (s := Finset.range (2 * g + 1)) _ (fun l hl => by
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hl'
        exact hl (by
          show x.coeff _ • C.f l = 0
          rw [hei_109 _ (by omega), zero_smul]))] at hsum
      rw [Finset.sum_range_succ, htop, one_smul, add_comm, ← Fin.sum_univ_eq_sum_range] at hsum
      rw [hsum, FixedPairDecomposition.fif_100]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hh : h.1 ∈ C.card_mul_error_le
      · simp [b, hh, wed_100.zero _ hh]
      · simp [b, hh]
    refine ⟨b, ⟨fun h hh => by simp [b, hh], hC', rfl, Φ, hiso, ?_⟩, ?_⟩ <;> rw [pairing_neg_left, h_diff_47]

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
