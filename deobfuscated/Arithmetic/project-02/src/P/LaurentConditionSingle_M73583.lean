import P.CoreHypotheses_M83913
import P.LaurentMulLeadingCoeff_M84750
import P.LaurentConditionOfNotMem_M11242
import P.SmulDifferentialMemTop_M32743
import P.IsUnitNatOfSmall_M40028

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization

open UnipotentFactorization NatFinsetProduct

variable {R : Type} [CommRing R] {g : ℕ}

private theorem is_unit_of_factorial_is_unit (h_loc_18716 : IsUnit (small g : R)) {k : ℕ} (matrix_comparison_of_local_data : 0 < k)
    (hk : k ≤ (4 * g + 2) ^ 4) : IsUnit (k : R) := by
  obtain ⟨c, hc⟩ := Nat.dvd_factorial matrix_comparison_of_local_data hk
  have h2 : (small g : R) = k * c := by
    unfold small
    rw [hc]
    push_cast
    ring
  exact isUnit_of_mul_isUnit_left (h2 ▸ h_loc_18716)

private theorem gap_basis_top_lt_twice_genus {C : FixedPairDecomposition R g} (hg : 0 < g) (hC : C.theta_value_entry_nonvanishing) : C.top < 2 * g := by
  unfold FixedPairDecomposition.top
  rw [Finset.sup_lt_iff (by simp; omega)]
  intro i hi
  exact (hC.range i hi).2

private theorem ordered_family_iso_trans_2 (hS : BoundedPolynomialPresentation) {C D E : FixedPairDecomposition R g} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h1 : C.OrderedFamilyIso D 1 Φ)
    (h2 : D.OrderedFamilyIso E 1 Ψ) : C.OrderedFamilyIso E 1 (Φ.trans Ψ) := by
  refine ⟨?_, ?_⟩
  · simpa using (((hS.submodule_eq_2 R).2 1).2 Φ h1.1).2.1 1 Ψ h2.1
  · rw [← h2.2, ← h1.2, Subalgebra.map_map]
    rfl

private theorem laurent_condition_single (k : ℕ) : laurent_series_condition k (single (-(k : ℤ)) (1 : R)) := by
  refine ⟨by simp, fun n hn => ?_⟩
  rw [HahnSeries.coeff_single_of_ne hn.ne]

private theorem exists_block_normal_form (hS : BoundedPolynomialPresentation) (hL : number_field_size_condition) {C : FixedPairDecomposition R g} (hg : 0 < g)
    (h_loc_18716 : IsUnit (small g : R)) (hC : C.theta_value_entry_nonvanishing) (hE : C.BlockNormalForm) (n : ℕ) (hn : 1 ≤ n) :
    ∃ b C', C.pair_decomposition_compatibility_1 C.card_mul_error_le b C' ∧ C'.BlockNormalForm ∧
      ∀ h : Fin (2 * g), h.1 ∉ C.card_mul_error_le → 2 * g - h.1 < n → C'.alg_hom_eq_of_separable_pow h.1 = 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨C', hC'⟩ := exists_normalized_block_extension hS hg h_loc_18716 hC hE 0 (fun _ _ => rfl)
    obtain ⟨Φ, hΦ, -⟩ := hC'.2.2.2
    exact ⟨0, C', hC', block_normal_form_of_family_iso hS hC hE hC'.2.1 hC'.2.2.1 hΦ, fun h _ hh => by omega⟩
  | succ n hn ih =>
    obtain ⟨b, D, hSt, hDE, hz⟩ := ih
    by_cases hn2 : 2 * g < n
    · exact ⟨b, D, hSt, hDE, fun h hh hlt => hz h hh (by omega)⟩
    have h_loc_17076 := hSt.2.1
    have h_loc_2606 := hSt.2.2.1
    obtain ⟨Φ, hΦ, -⟩ := hSt.2.2.2
    have analytic_norm_bound_eq : D.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 := ((hL R g C hg h_loc_18716 hC).1 _ _ _ hSt).1
    have h_loc_309 : D.top = C.top := by unfold FixedPairDecomposition.top; rw [h_loc_2606]
    have htop := gap_basis_top_lt_twice_genus hg hC
    have blo_104 : IsUnit ((D.top + n : ℕ) : R) := by
      refine is_unit_of_factorial_is_unit h_loc_18716 (by omega) ?_
      have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    have h2g : IsUnit ((2 * g : ℕ) : R) := by
      refine is_unit_of_factorial_is_unit h_loc_18716 (by omega) ?_
      have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    let β : Fin (2 * g) → R := fun h =>
      if 2 * g - h.1 = n ∧ h.1 ∉ C.card_mul_error_le then ↑blo_104.unit⁻¹ * ((2 * g : ℕ) * D.alg_hom_eq_of_separable_pow h.1) else 0
    have h_loc_23168 : ∀ h : Fin (2 * g), h.1 ∈ D.card_mul_error_le → β h = 0 := fun h hh => by
      simp only [β, h_loc_2606 ▸ hh, not_true_eq_false, and_false, ite_false]
    obtain ⟨D', h_loc_15263⟩ := exists_normalized_block_extension hS hg h_loc_18716 h_loc_17076 hDE β h_loc_23168
    obtain ⟨Ψ, hΨ, -⟩ := h_loc_15263.2.2.2
    have h_loc_7359 : C.OrderedFamilyIso D' 1 (Φ.trans Ψ) := ordered_family_iso_trans_2 hS hΦ hΨ
    have h_le_8671 : D'.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 :=
      ((hL R g D hg h_loc_18716 h_loc_17076).1 _ _ _ h_loc_15263).1
    have h_loc_17666 : D'.card_mul_error_le = C.card_mul_error_le := h_loc_15263.2.2.1.trans h_loc_2606
    obtain ⟨b', hb', -⟩ := (hL R g C hg h_loc_18716 hC).2 D' (Φ.trans Ψ) h_loc_15263.2.1 h_loc_7359 h_le_8671
    refine ⟨b', D', h_loc_17666 ▸ hb', block_normal_form_of_family_iso hS hC hE h_loc_15263.2.1 h_loc_17666 h_loc_7359, fun h hh hlt => ?_⟩
    have h_diff_29 : h.1 ∉ D.card_mul_error_le := h_loc_2606 ▸ hh
    have key := fixed_pair_coefficient_comparison hS hg h_loc_18716 h_loc_17076 hDE analytic_norm_bound_eq n hn β (fun h' hlt' => by
      simp only [β]; rw [ite_eq_right_iff]; intro hc; omega) h_loc_15263 h h_diff_29
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
    · rw [key.1 hlt]; exact hz h hh hlt
    · have mul_106 := key.2 heq
      simp only [β, heq, hh, not_false_eq_true, and_self, ite_true] at mul_106
      rw [← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul, sub_self] at mul_106
      exact (h2g.mul_right_eq_zero).mp mul_106

theorem bounded_integral_polynomial_data : mv_polynomial_condition_2 := by
  intro hS hL R _ g C hg h_loc_18716 hC hE
  refine ⟨ElementaryMatrixProduct.is_unit_section_derivative_matrix hg h_loc_18716 hC hE, ?_, ?_⟩
  · obtain ⟨b, C', hSt, hle_121, hz⟩ := exists_block_normal_form hS hL hg h_loc_18716 hC hE (2 * g + 1) (by omega)
    have hg' := hSt.2.2.1
    refine ⟨b, C', ⟨hSt, ⟨((hL R g C hg h_loc_18716 hC).1 _ _ _ hSt).1, fun h hh hng => ?_⟩,
      ElementaryMatrixProduct.is_unit_section_derivative_matrix hg h_loc_18716 hSt.2.1 hle_121⟩, hle_121⟩
    exact hz ⟨h, hh⟩ (hg' ▸ hng) (by simp only; omega)
  · intro C' Φ hN hC' hN' h_loc_11985 h_loc_16911
    obtain ⟨b, hSt, hlo_115⟩ := (hL R g C hg h_loc_18716 hC).2 C' Φ hC' h_loc_16911 hN'.1
    rw [h_loc_11985] at hSt
    have h_ne_70 : C'.top = C.top := by unfold FixedPairDecomposition.top; rw [h_loc_11985]
    have htop := gap_basis_top_lt_twice_genus hg hC
    have analytic_polynomial_condition_of_special_linear : ∀ n : ℕ, ∀ h : Fin (2 * g), 2 * g - h.1 < n → b h = 0 := by
      intro n
      induction n with
      | zero => intro h hlt; omega
      | succ n ih =>
        intro h hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
        · exact ih h hlt
        by_cases weight_difference_bound : h.1 ∈ C.card_mul_error_le
        · exact hSt.1 h weight_difference_bound
        have hn : 1 ≤ n := by omega
        have mul_106 := (fixed_pair_coefficient_comparison hS hg h_loc_18716 hC hE hN.1 n hn b ih hSt h weight_difference_bound).2 heq
        have e1 : C.alg_hom_eq_of_separable_pow h.1 = 0 := hN.2 h.1 h.2 weight_difference_bound
        have e2 : C'.alg_hom_eq_of_separable_pow h.1 = 0 := hN'.2 h.1 h.2 (h_loc_11985 ▸ weight_difference_bound)
        rw [e1, e2, mul_zero, zero_sub, eq_comm, neg_eq_zero] at mul_106
        have blo_104 : IsUnit ((C.top + n : ℕ) : R) := by
          refine is_unit_of_factorial_is_unit h_loc_18716 (by omega) ?_
          have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
          omega
        exact (blo_104.mul_right_eq_zero).mp mul_106
    have hb : b = 0 := funext fun h => analytic_polynomial_condition_of_special_linear (2 * g + 1) h (by omega)
    have pairing_neg_left : C.fif_100 b = single (-(2 * g : ℕ) : ℤ) 1 := by
      simp [FixedPairDecomposition.fif_100, hb, hN.1]
    have h2g : IsUnit ((2 * g : ℕ) : R) := by
      refine is_unit_of_factorial_is_unit h_loc_18716 (by omega) ?_
      have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    have hΦ : Φ = AlgEquiv.refl := (hS.root R (2 * g) _ (by omega) h2g (laurent_condition_single _)).unique
      ⟨h_loc_16911.1, pairing_neg_left ▸ hlo_115⟩ ⟨(hS.submodule_eq_2 R).1, rfl⟩
    have h_loc_16034 : C'.ring = C.ring := by
      rw [← h_loc_16911.2, hΦ]
      exact Subalgebra.map_id C.ring
    exact ⟨(hS.core_identity_2 R g C hC).2.2.1 C' hC' h_loc_11985 h_loc_16034, hΦ⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
