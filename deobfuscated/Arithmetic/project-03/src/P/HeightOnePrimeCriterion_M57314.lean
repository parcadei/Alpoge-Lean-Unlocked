module
public import P.ProjectorFinitePrimeCondition_M36024
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.dedekind_domain_arithmetic_condition
open NumberField IsDedekindDomain IsLocalRing

public theorem height_one_prime_criterion_4 : finite_prime_number_field_condition := by
  intro L' K' _ _ _ _ n u w' O h_loc_5469 hrank P hP
  classical
  set A := (w'.valuation L').valuationSubring
  obtain ⟨d, hd, hmax⟩ := P.support.exists_max_image (fun d => w'.valuation L' (P.coeff d))
    (MvPolynomial.support_nonempty.2 hP)
  have hc0 : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.1 hd
  refine ⟨d, hc0, ?_⟩
  have h_loc_2442 : ∀ d', w'.valuation L' (P.coeff d') ≤ w'.valuation L' (P.coeff d) := by
    intro d'
    by_cases h : d' ∈ P.support
    · exact hmax d' h
    · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]
      exact zero_le'
  have hne_110 : w'.valuation L' (P.coeff d) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  set Q := MvPolynomial.C (P.coeff d)⁻¹ * P with hQ
  have one_sub_commutes_ad : ∀ d', Q.coeff d' = (P.coeff d)⁻¹ * P.coeff d' := fun d' => MvPolynomial.coeff_C_mul _ _ _
  have h_le_1333 : ∀ d', w'.valuation L' (Q.coeff d') ≤ 1 := by
    intro d'
    rw [one_sub_commutes_ad, map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 hne_110), mul_one]
    exact h_loc_2442 d'
  have h_loc_7783 : Q.coeff d = 1 := by rw [one_sub_commutes_ad, inv_mul_cancel₀ hc0]
  have hPQ : MvPolynomial.aeval u P = algebraMap L' K' (P.coeff d) * MvPolynomial.aeval u Q := by
    rw [hQ, map_mul, MvPolynomial.aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  have hlift : ∃ Q₀ : MvPolynomial (Fin n) A, MvPolynomial.map (algebraMap A L') Q₀ = Q := by
    rw [← Set.mem_range, MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨d', -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    exact ⟨⟨_, h_le_1333 d'⟩, rfl⟩
  obtain ⟨Q₀, h_monic_37⟩ := hlift
  have h_loc_10644 : ∀ k : ℕ, MvPolynomial.map (residue A) (Q₀ ^ k) ≠ 0 := by
    intro k
    rw [map_pow]
    refine pow_ne_zero _ fun h => ?_
    have h1 : (MvPolynomial.map (residue A) Q₀).coeff d = 0 := by simp [h]
    rw [MvPolynomial.coeff_map] at h1
    have h2 : Q₀.coeff d = 1 := by
      apply Subtype.val_injective
      have : (MvPolynomial.map (algebraMap A L') Q₀).coeff d = Q.coeff d := by rw [h_monic_37]
      rw [MvPolynomial.coeff_map, h_loc_7783] at this
      exact this
    rw [h2, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨q, hq⟩ := w'.valuation_exists_uniformizer L'
  have tangent_size_one_of_height_axioms : w'.valuation L' q < 1 := by
    rw [hq, ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.2 (by norm_num)
  have tan_101 : q ≠ 0 := by
    rintro rfl
    rw [map_zero] at hq
    exact absurd hq.symm (by simp)
  have h_loc_5765 : ∀ k : ℕ, MvPolynomial.aeval u (MvPolynomial.C q⁻¹ * Q ^ k) ∈ O → False := by
    intro k hk
    apply h_loc_10644 k
    refine MvPolynomial.ext _ _ fun d' => ?_
    rw [MvPolynomial.coeff_map]
    show residue A ((Q₀ ^ k).coeff d') = 0
    rw [residue_eq_zero_iff, mem_maximalIdeal,
      mem_nonunits_iff]
    rintro ⟨b, hb⟩
    have h1 := (h_loc_5469 _).1 hk d'
    rw [MvPolynomial.coeff_C_mul, ← h_monic_37, ← map_pow, MvPolynomial.coeff_map, map_mul, map_inv₀,
      inv_mul_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 tan_101)), mul_one] at h1
    have h2 : w'.valuation L' ((b : A) : L') * w'.valuation L' (((b⁻¹ : Aˣ) : A) : L') = 1 := by
      rw [← map_mul, ← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      simp
    have h3 : w'.valuation L' (((b⁻¹ : Aˣ) : A) : L') ≤ 1 := ((b⁻¹ : Aˣ) : A).2
    rw [hb] at h2
    have h4 : (1 : _) ≤ w'.valuation L' ((Q₀ ^ k).coeff d' : L') := by
      by_contra hlt
      push_neg at hlt
      have := mul_lt_one_of_lt_of_le hlt h3
      rw [h2] at this
      exact lt_irrefl _ this
    exact absurd (h4.trans h1) (not_le.2 tangent_size_one_of_height_axioms)
  set x := MvPolynomial.aeval u Q with hx
  have h_loc_13692 : x ∈ O := (h_loc_5469 Q).2 h_le_1333
  have hx1 : O.valuation x = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 h_loc_13692) ?_
    by_contra hlt
    push_neg at hlt
    rcases eq_or_ne x 0 with h0 | h0
    · apply h_loc_5765 1
      rw [map_mul, pow_one, ← hx, h0, mul_zero]
      exact O.zero_mem
    · have h_mem_2192 : x⁻¹ ∉ O := by
        rw [← O.valuation_le_one_iff, map_inv₀, not_le]
        exact one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 h0, hlt⟩
      obtain ⟨k, hk⟩ := hrank q tan_101 tangent_size_one_of_height_axioms x h_loc_13692 h_mem_2192
      apply h_loc_5765 k
      rw [map_mul, map_pow, ← hx, MvPolynomial.aeval_C, map_inv₀, mul_comm]
      exact hk
  rw [hPQ, map_mul, hx1, mul_one]

end w_arith.AbelianHeights_1.Neron_1.dedekind_domain_arithmetic_condition
