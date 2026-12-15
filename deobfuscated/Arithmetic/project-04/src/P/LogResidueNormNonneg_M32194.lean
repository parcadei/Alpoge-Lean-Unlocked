module
public import P.Place_M72878

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.AbsoluteValueExtensionLaws
open NumberField Module w_arith.MonotoneChainCompleteness

variable {F : Type} [Field F] [NumberField F]
private lemma finite_place_nat_cast_le_one_4 (v : FinitePlace F) (n : ℕ) : v (n : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  simpa using FinitePlace.norm_le_one F v.maximalIdeal (n : 𝓞 F)

private lemma finite_place_nat_cast_pos (v : FinitePlace F) (N : ℕ+) : 0 < v ((N : ℕ) : F) :=
  FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr N.ne_zero)

private lemma infinite_place_bound (v : InfinitePlace F) (N : ℕ+) :
    Place_1.bound (Sum.inl v : Place_1 F) N = ((N : ℕ) : ℝ) ^ v.mult := by
  have h1 : (1 : ℝ) ≤ ((N : ℕ) : ℝ) ^ v.mult := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr N.ne_zero)
  simp only [Place_1.bound, Place_1.norm, InfinitePlace.map_natCast]
  exact max_eq_left ((inv_le_one_of_one_le₀ h1).trans h1)

private lemma finite_place_bound_eq_inv (v : FinitePlace F) (N : ℕ+) :
    Place_1.bound (Sum.inr v : Place_1 F) N = (v ((N : ℕ) : F))⁻¹ := by
  have h0 := finite_place_nat_cast_pos v N
  have h1 := finite_place_nat_cast_le_one_4 v (N : ℕ)
  simp only [Place_1.bound, Place_1.norm]
  exact max_eq_right (h1.trans (one_le_inv₀ h0 |>.mpr h1))

theorem one_le_coeff_bound (w : Place_1 F) (N : ℕ+) : 1 ≤ w.bound N := by
  rcases w with v | v
  · rw [infinite_place_bound]
    exact one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr N.ne_zero)
  · rw [finite_place_bound_eq_inv]
    exact (one_le_inv₀ (finite_place_nat_cast_pos v N)).mpr (finite_place_nat_cast_le_one_4 v _)

theorem valuation_mul_le_pow_add_1 (w : Place_1 F) (N N' : ℕ+) : w.bound (N * N') = w.bound N * w.bound N' := by
  rcases w with v | v
  · simp only [infinite_place_bound, PNat.mul_coe, Nat.cast_mul, mul_pow]
  · simp only [finite_place_bound_eq_inv, PNat.mul_coe, Nat.cast_mul, map_mul, mul_inv]

theorem log_residue_norm_nonneg (w : Place_1 F) : 0 ≤ w.log_residue_norm := by
  rcases w with v | v
  · exact le_rfl
  · exact Real.log_natCast_nonneg _

theorem log_residue_norm_le_log_bound (w : Place_1 F) (N : ℕ+) (h : w.bound N ≠ 1) : w.log_residue_norm ≤ Real.log (w.bound N) := by
  rcases w with v | v
  · exact Real.log_nonneg (one_le_coeff_bound _ N)
  · rw [finite_place_bound_eq_inv] at h ⊢
    have hN : ((N : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
    have key := FinitePlace.apply_mul_absNorm_pow_eq_one v hN
    simp only [map_natCast] at key
    set m := multiplicity v.maximalIdeal.asIdeal (Ideal.span {((N : ℕ) : 𝓞 F)})
    have hm : m ≠ 0 := by
      rintro hm
      rw [hm, pow_zero, mul_one] at key
      exact h (by rw [key, inv_one])
    have hinv : (v ((N : ℕ) : F))⁻¹ = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ m :=
      inv_eq_of_mul_eq_one_right key
    have hA : (1 : ℝ) ≤ Ideal.absNorm v.maximalIdeal.asIdeal := by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    rw [hinv]
    exact Real.log_le_log (by linarith) (le_self_pow₀ hA hm)
end w_arith.MonotoneChainCompleteness.AbsoluteValueExtensionLaws
