module
public import P.PolynomialValuationCondition_M36517

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.integral_presentation_of_lifted_basis

variable {F : Type} [Field F] [Algebra base_field F] {g : ℕ}

theorem linear_independent_differentials (hB : intermediate_valuation_restriction) {T : Fin g → F} (h : AlgebraicIndependent base_field T) :
    LinearIndependent F fun i => KaehlerDifferential.D base_field F (T i) := by
  by_contra hn
  apply ((hB base_field F g T).2.1.1 h)
  simp only [gram_form_eq_quadratic_of_sum, one_smul]
  exact (exteriorPower.ιMulti F g).map_linearDependent _ hn

public theorem field_valuation_condition_12 : polynomial_valuation_hypothesis_1 := by
  intro F _ _ s v g T hB wed_100 hT
  obtain ⟨-, -, D, hD⟩ := (hB base_field F g T).2.2 hT.basis
  have hli := linear_independent_differentials hB hT.basis.1
  have coeff : ∀ (f : F) (a : Fin g → F),
      KaehlerDifferential.D base_field F f = ∑ j, a j • KaehlerDifferential.D base_field F (T j) → ∀ j, D j f = a j := by
    intro f a ha j
    have := Fintype.linearIndependent_iff.1 hli (fun j => D j f - a j) (by
      simp only [sub_smul, Finset.sum_sub_distrib, ← hD, ← ha, sub_self])
    exact sub_eq_zero.1 (this j)
  have hint : ∀ j f, v f ≤ 1 → v (D j f) ≤ 1 := by
    intro j f hf
    obtain ⟨a, ha, hda⟩ := hT.span f hf
    rw [coeff f a hda j]
    exact ha j
  refine ⟨D, fun i j =>
    coeff (T i) (fun j => if i = j then 1 else 0) (by simp [ite_smul, Finset.sum_ite_eq]) j, hint, fun j f hf => ?_⟩
  by_cases eq_zero_of_rat_mul_integral : f = 0
  · simp [eq_zero_of_rat_mul_integral]
  obtain ⟨K, π, hSK, -, uniformizer_ne_zero_1, h_loc_6046, com_102⟩ := wed_100.level {f}
  obtain ⟨n, hn⟩ := com_102 f (hSK (by simp)) eq_zero_of_rat_mul_integral
  have tan_101 : 0 < s.v π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 uniformizer_ne_zero_1)
  have hn1 : 0 < n := (zpow_lt_one_iff_right_of_lt_one₀ tan_101 h_loc_6046).1 (hn ▸ hf)
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn1.le
  rw [zpow_natCast] at hn
  have hm : m ≠ 0 := by omega
  have hc : π ^ m ≠ 0 := pow_ne_zero _ uniformizer_ne_zero_1
  have hvc : v (algebraMap base_field F (π ^ m)) = s.v π ^ m := by rw [wed_100.const, map_pow]
  obtain ⟨u, hu⟩ : ∃ u, u = (algebraMap base_field F (π ^ m))⁻¹ * f := ⟨_, rfl⟩
  have hfu : f = π ^ m • u := by
    rw [Algebra.smul_def, hu, ← mul_assoc, mul_inv_cancel₀ ((map_ne_zero _).2 hc), one_mul]
  have hu1 : v u ≤ 1 := by
    rw [hu, map_mul, map_inv₀, hvc, hn, inv_mul_cancel₀ (pow_ne_zero _ tan_101.ne')]
  rw [hfu, (D j).map_smul, Algebra.smul_def, map_mul, hvc]
  calc s.v π ^ m * v (D j u) ≤ s.v π ^ m * 1 := mul_le_mul_of_nonneg_left (hint j u hu1) zero_le
    _ < 1 := by rw [mul_one]; exact pow_lt_one₀ tan_101.le h_loc_6046 hm

end w_arith.AbelianHeights_1.Dual.integral_presentation_of_lifted_basis
