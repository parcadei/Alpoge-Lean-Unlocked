module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M77800

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.power_series_derivative_condition
open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K))

theorem valuation_eq_exp_neg_order : valuation_pow_degree_le_of_total_degree_le q (0 : K) = 0 := by
  simp [valuation_pow_degree_le_of_total_degree_le]

theorem valuation_neg (x : K) : valuation_pow_degree_le_of_total_degree_le q (-x) = valuation_pow_degree_le_of_total_degree_le q x := by
  simp [valuation_pow_degree_le_of_total_degree_le, Valuation.map_neg]

theorem valuation_sub_comm (x y : K) : valuation_pow_degree_le_of_total_degree_le q (x - y) = valuation_pow_degree_le_of_total_degree_le q (y - x) := by
  rw [← neg_sub, valuation_neg]

theorem valuation_exponent_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : valuation_pow_degree_le_of_total_degree_le q (x * y) = valuation_pow_degree_le_of_total_degree_le q x + valuation_pow_degree_le_of_total_degree_le q y := by
  have hx' : q.valuation K x ≠ 0 := by simpa using hx
  have hy' : q.valuation K y ≠ 0 := by simpa using hy
  simp only [valuation_pow_degree_le_of_total_degree_le, map_mul, WithZero.log_mul hx' hy']
  ring

theorem valuation_exponent_inv_3 (x : K) : valuation_pow_degree_le_of_total_degree_le q x⁻¹ = -valuation_pow_degree_le_of_total_degree_le q x := by
  simp [valuation_pow_degree_le_of_total_degree_le, map_inv₀, WithZero.log_inv]

theorem ord_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : valuation_pow_degree_le_of_total_degree_le q (x / y) = valuation_pow_degree_le_of_total_degree_le q x - valuation_pow_degree_le_of_total_degree_le q y := by
  rw [div_eq_mul_inv, valuation_exponent_mul q hx (inv_ne_zero hy), valuation_exponent_inv_3]
  ring

theorem min_order_le_order_add_2 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (valuation_pow_degree_le_of_total_degree_le q x) (valuation_pow_degree_le_of_total_degree_le q y) ≤ valuation_pow_degree_le_of_total_degree_le q (x + y) := by
  have hx' : q.valuation K x ≠ 0 := by simpa using hx
  have hy' : q.valuation K y ≠ 0 := by simpa using hy
  have hxy' : q.valuation K (x + y) ≠ 0 := by simpa using hxy
  have h := Valuation.map_add (q.valuation K) x y
  simp only [valuation_pow_degree_le_of_total_degree_le]
  rcases le_total (q.valuation K x) (q.valuation K y) with hle | hle
  · rw [max_eq_right hle] at h
    have := (WithZero.log_le_log hxy' hy').2 h
    exact (min_le_right _ _).trans (by omega)
  · rw [max_eq_left hle] at h
    have := (WithZero.log_le_log hxy' hx').2 h
    exact (min_le_left _ _).trans (by omega)

def valuation_subgroup (n : ℤ) : AddSubgroup K where
  carrier := {x | x = 0 ∨ n ≤ valuation_pow_degree_le_of_total_degree_le q x}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    by_cases hxy : x + y = 0
    · exact Or.inl hxy
    right
    rcases hx with hx | hx
    · subst hx
      rcases hy with hy | hy
      · simp [hy] at hxy
      · simpa using hy
    rcases hy with hy | hy
    · subst hy
      simpa using hx
    by_cases hx0 : x = 0
    · subst hx0
      simpa using hy
    by_cases hy0 : y = 0
    · subst hy0
      simpa using hx
    exact (le_min hx hy).trans (min_order_le_order_add_2 q hx0 hy0 hxy)
  neg_mem' := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (by simp [hx])
    · exact Or.inr (by rw [valuation_neg]; exact hx)

theorem mem_valuation_subgroup_iff {n : ℤ} {x : K} : x ∈ valuation_subgroup q n ↔ x = 0 ∨ n ≤ valuation_pow_degree_le_of_total_degree_le q x := Iff.rfl

theorem valuation_subgroup_antitone {n n' : ℤ} (h : n ≤ n') : valuation_subgroup q n' ≤ valuation_subgroup q n := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (h.trans hx)

theorem mul_mem_valuation_subgroup {n : ℤ} {x c : K} (hx : x ∈ valuation_subgroup q n) (hc : c ≠ 0) :
    x * c ∈ valuation_subgroup q (n + valuation_pow_degree_le_of_total_degree_le q c) := by
  rcases hx with hx | hx
  · exact Or.inl (by simp [hx])
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  · exact Or.inr (by rw [valuation_exponent_mul q hx0 hc]; omega)

theorem residue_set_eq_coset {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x : K)
    (hq : q ∈ P) : exists_surjective_residue_map_1 P n x q = {y | y - x ∈ valuation_subgroup q (n q)} := by
  ext y
  simp [exists_surjective_residue_map_1, hq, mem_valuation_subgroup_iff, sub_eq_zero]

theorem residue_eq_iff_sub_mem_1 {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x y : K)
    (hq : q ∈ P) : exists_surjective_residue_map_1 P n x q = exists_surjective_residue_map_1 P n y q ↔ x - y ∈ valuation_subgroup q (n q) := by
  rw [residue_set_eq_coset q n x hq, residue_set_eq_coset q n y hq]
  constructor
  · intro h
    have hx : x ∈ {z : K | z - x ∈ valuation_subgroup q (n q)} := by simp
    rw [h] at hx
    exact hx
  · intro h
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hz
      have := (valuation_subgroup q (n q)).add_mem hz h
      simpa [sub_add_sub_cancel] using this
    · intro hz
      have := (valuation_subgroup q (n q)).sub_mem hz h
      simpa [sub_sub_sub_cancel_left] using this

theorem valuation_div_sub_one_ge {c₀ c₁ : K} {k : ℤ} (h₀ : c₀ ≠ 0) (h₁₀ : c₁ ≠ c₀)
    (hk : k ≤ valuation_pow_degree_le_of_total_degree_le q (c₁ - c₀)) : k - valuation_pow_degree_le_of_total_degree_le q c₀ ≤ valuation_pow_degree_le_of_total_degree_le q (c₁ / c₀ - 1) := by
  have hsub : c₁ - c₀ ≠ 0 := sub_ne_zero.2 h₁₀
  have : c₁ / c₀ - 1 = (c₁ - c₀) / c₀ := by field_simp
  rw [this, ord_div q hsub h₀]
  omega

end Corollaries_1.SumProduct_1.power_series_derivative_condition
