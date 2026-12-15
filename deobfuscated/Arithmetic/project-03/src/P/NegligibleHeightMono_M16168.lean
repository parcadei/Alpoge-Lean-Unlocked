module
public import P.PolynomialDegreeBound_M39842

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2

namespace uniform_wronskian_product_bounds

private theorem size_mono {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' := by
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem log_nat_cast_nonneg {X : ℕ} (hX : 2 ≤ X) : 0 ≤ Real.log X :=
  Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))

private theorem nat_cast_mul_le_of_nonneg {n N : ℕ} {t : ℝ} (h : n ≤ N) (ht : 0 ≤ t) :
    (n : ℝ) * t ≤ (N : ℝ) * t :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) ht

private theorem negligible_height_mono {ι : Type} {k k' Q : ℕ} {J : ℝ} {H : MvPolynomial ι ℤ} (hk : k ≤ k')
    (h : w_arith.has_negligible_height k Q J H) : w_arith.has_negligible_height k' Q J H :=
  ⟨h.1.trans hk, h.2⟩

end uniform_wronskian_product_bounds

open uniform_wronskian_product_bounds in
theorem proof_of_polynomial_degree_bound : uniform_wronskian_product_bounds := by
  intro F _ 𝒢 a X L L' J hD
  obtain ⟨_, _, _, hX, m, hm, hH⟩ := hD
  have exh_100 := log_nat_cast_nonneg hX
  refine ⟨?_, fun a₁ L₁ L₁' hs ha hL hL' ↦ ⟨hs, ha, hL, hX, m, ?_, ?_⟩⟩
  · exact (nat_cast_mul_le_of_nonneg (Nat.pow_le_pow_left (by omega) _) exh_100).trans hm
  · exact (nat_cast_mul_le_of_nonneg (Nat.pow_le_pow_right (by omega) (size_mono hL')) exh_100).trans hm
  · exact fun H eva_108 h_loc_11949 ↦ hH H eva_108 (negligible_height_mono (size_mono hL') h_loc_11949)

end w_arith.V.number_field_polynomial_2
