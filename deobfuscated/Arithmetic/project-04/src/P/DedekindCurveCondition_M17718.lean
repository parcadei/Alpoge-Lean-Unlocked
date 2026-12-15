module
public import P.IsScalarMatrix_M39924
import P.FrameBoundOfLocalConditions_M07236
import P.OrderSixMulPrimeMulEqZero_M25150
import P.FinitePlaceValuationNatCastLeOne_M90777
import P.LogAbsNormNonneg_M37465

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem dedekind_curve_condition_2 : weierstrass_local_condition_13 := by
  intro hFE hIM hLP h_le_5627 h_le_4780 B hB F _ _ W p d hW hp hd hlo_139 h_arg_11196 h_loc_19980
  have : Fact p.Prime := ⟨hp⟩
  have h_le_8525 : 1000 ≤ p := le_trans (by norm_num) hlo_139
  obtain ⟨L, _, _, ⟨f⟩⟩ := hFE F W p h_le_8525 hW
  have : Finite (F →+* L) := finite_residue_embeddings F
  let : Fintype (F →+* L) := Fintype.ofFinite _
  have hex := fun (a b : F →+* L) (hab : a ≠ b) =>
    frame_bound_of_local_conditions hLP h_le_5627 hB f hW hd h_le_8525 h_arg_11196 h_loc_19980 hab
  choose h_loc_7115 M₀ h_loc_3537 h_arg_13145 h_arg_5062 using hex
  set Ψ : (F →+* L) → (F →+* L) → Finset (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    fun a b => if h : a ≠ b then h_loc_7115 a b h else ∅ with h_arg_14209
  set M : (F →+* L) → (F →+* L) → ℕ := fun a b => if h : a ≠ b then M₀ a b h else 1 with h_arg_5284
  have hΨ : ∀ a b, a ≠ b → (Ψ a b).card ≤ 6 * d ^ 2 + 2 ∧
      (∀ ψ ∈ Ψ a b, ψ.det ≠ 0 ∧ residue_matrix_period_condition ψ (f.τ a) (f.τ b)) ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), finite_place_order w (6 * p * M a b : L) = 0 →
        0 ≤ finite_place_order w (a (jInv_1 W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ∃ ψ ∈ Ψ a b, ((f.S s a).adjugate * ψ).trace = 0 := by
    intro a b hab
    simp only [h_arg_14209, h_arg_5284]
    split_ifs
    exact h_arg_5062 a b hab
  have h_lt_1269 : ∀ a b, 0 < M a b := by
    intro a b
    simp only [h_arg_5284]
    split_ifs with h
    · exact h_loc_3537 a b h
    · exact one_pos
  have h_le_5587 : ∀ a b, a ≠ b → M a b ≤ p ^ 2 := by
    intro a b hab
    simp only [h_arg_5284]
    split_ifs
    exact h_arg_13145 a b hab
  set encard_bounded_polynomial_pairs_le : Finset ((F →+* L) × (F →+* L)) := Finset.univ.filter (fun x => x.1 ≠ x.2)
  set h_loc_8332 : ℕ := ∏ x ∈ encard_bounded_polynomial_pairs_le, M x.1 x.2 with h_lt_1
  have h_ne_zero_184 : h_loc_8332 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => (h_lt_1269 x.1 x.2).ne'
  set P := (discr F).natAbs.primeFactors with h_loc_20177
  have h_loc_5735 : ∀ l ∈ P, l.Prime ∧ (l : ℤ) ∣ discr F := by
    intro l hl
    rw [h_loc_20177, Nat.mem_primeFactors] at hl
    exact ⟨hl.1, Int.natCast_dvd.mpr hl.2.1⟩
  set pole : ℕ → Prop := fun l =>
    ∃ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal ∧ 1 < v.valuation F (jInv_1 W)
  set Q := P.filter (fun l => ¬ l ∣ 6 * p) with hQ
  set R := Q.filter (fun l => ¬ pole l) with hR
  have hsplit : ∑ l ∈ P, log (l : ℝ) = ∑ l ∈ P.filter (fun l => l ∣ 6 * p), log (l : ℝ) +
      (∑ l ∈ Q.filter pole, log (l : ℝ) + (∑ l ∈ R.filter (fun l => l ∣ h_loc_8332), log (l : ℝ) +
        ∑ l ∈ R.filter (fun l => ¬ l ∣ h_loc_8332), log (l : ℝ))) := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not,
      Finset.sum_filter_add_sum_filter_not]
  have h₁ : ∑ l ∈ P.filter (fun l => l ∣ 6 * p), log (l : ℝ) ≤ log (6 * p) := by
    have := sum_log_prime_divisors_le_3 (m := 6 * p) (by positivity) (P.filter (fun l => l ∣ 6 * p))
      (fun l hl => ⟨(h_loc_5735 l (Finset.mem_filter.mp hl).1).1, (Finset.mem_filter.mp hl).2⟩)
    simpa using this
  have h₂ : ∑ l ∈ Q.filter pole, log (l : ℝ) ≤ d * arithmetic_height (jInv_1 W) := by
    have := sum_log_primes_le_degree_mul_height (jInv_1 W) (Q.filter pole) (fun l hl => by
      rw [Finset.mem_filter, hQ, Finset.mem_filter] at hl
      exact ⟨(h_loc_5735 l hl.1.1).1, hl.2⟩)
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (arithmetic_height_nonneg _))
    exact_mod_cast hd
  have h_le_7154 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hcard : (encard_bounded_polynomial_pairs_le.card : ℝ) ≤ (d : ℝ) ^ 2 := by
    have h1 : encard_bounded_polynomial_pairs_le.card ≤ Fintype.card (F →+* L) ^ 2 := by
      calc encard_bounded_polynomial_pairs_le.card ≤ (Finset.univ : Finset ((F →+* L) × (F →+* L))).card :=
            Finset.card_filter_le _ _
        _ = Fintype.card (F →+* L) ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, sq]
    have h2 : Fintype.card (F →+* L) ≤ d := by
      rw [← Nat.card_eq_fintype_card]; exact (card_embeddings_le_finrank F).trans hd
    exact_mod_cast h1.trans (Nat.pow_le_pow_left h2 2)
  have h₃ : ∑ l ∈ R.filter (fun l => l ∣ h_loc_8332), log (l : ℝ) ≤ 2 * d ^ 2 * log p := by
    have := sum_log_prime_divisors_le_3 h_ne_zero_184 (R.filter (fun l => l ∣ h_loc_8332)) (fun l hl => by
      rw [Finset.mem_filter, hR, Finset.mem_filter, hQ, Finset.mem_filter] at hl
      exact ⟨(h_loc_5735 l hl.1.1.1).1, hl.2⟩)
    refine this.trans ?_
    rw [h_lt_1, Nat.cast_prod, Real.log_prod (fun x _ => by
      exact_mod_cast (h_lt_1269 x.1 x.2).ne')]
    calc ∑ x ∈ encard_bounded_polynomial_pairs_le, log (M x.1 x.2 : ℝ) ≤ ∑ _x ∈ encard_bounded_polynomial_pairs_le, 2 * log (p : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx' : x.1 ≠ x.2 := (Finset.mem_filter.mp hx).2
          rw [show (2 : ℝ) * log (p : ℝ) = log ((p : ℝ) ^ 2) by rw [Real.log_pow]; norm_num]
          refine Real.log_le_log (by exact_mod_cast h_lt_1269 x.1 x.2) ?_
          exact_mod_cast h_le_5587 x.1 x.2 hx'
      _ = encard_bounded_polynomial_pairs_le.card * (2 * log (p : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) ^ 2 * (2 * log (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * d ^ 2 * log p := by ring
  have h₄ := elliptic_frame_height_estimate hIM h_le_4780 f hW hd hlo_139 Ψ M hΨ (R.filter (fun l => ¬ l ∣ h_loc_8332))
    (fun l hl => by
      rw [Finset.mem_filter, hR, Finset.mem_filter, hQ, Finset.mem_filter] at hl
      refine ⟨(h_loc_5735 l hl.1.1.1).1, (h_loc_5735 l hl.1.1.1).2, hl.1.1.2, fun a b hab hdvd => hl.2 ?_, ?_⟩
      · exact hdvd.trans (Finset.dvd_prod_of_mem (fun x : (F →+* L) × (F →+* L) => M x.1 x.2)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩))
      · intro v wed_100
        by_contra hlt
        exact hl.1.2 ⟨v, wed_100, lt_of_not_ge hlt⟩)
  have dimension_eq : 1 ≤ finrank ℚ F := Module.finrank_pos
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast dimension_eq.trans hd
  have h_diff_80 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 0 ≤ ht (jInv_1 W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hq : 0 < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hT : 0 ≤ ht (jInv_1 W) + log p ^ 3 := by positivity
  have h_le_5040 : (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) *
      (16 * 10 ^ 30 * d ^ 2 * (2 * ht (jInv_1 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)) ≤
      10 ^ 33 * d ^ 6 * (ht (jInv_1 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hq]
    have dimension_eq_1 : (finrank ℚ F : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h_diff_80 2
    have h_le_5537 : (6 * (d : ℝ) ^ 2 + 2) ≤ 8 * d ^ 2 := by nlinarith
    have h_loc_20011 : 2 * ht (jInv_1 W) + log p ^ 3 ≤ 2 * (ht (jInv_1 W) + log p ^ 3) := by
      have : 0 ≤ log (p : ℝ) ^ 3 := by positivity
      linarith
    have hA : 0 ≤ 2 * ht (jInv_1 W) + log (p : ℝ) ^ 3 := by positivity
    calc (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) * (16 * 10 ^ 30 * d ^ 2 * (2 * ht (jInv_1 W) + log p ^ 3))
        ≤ (d : ℝ) ^ 2 * (8 * d ^ 2) * (16 * 10 ^ 30 * d ^ 2 * (2 * (ht (jInv_1 W) + log p ^ 3))) := by
          gcongr
      _ = 256 * 10 ^ 30 * d ^ 6 * (ht (jInv_1 W) + log p ^ 3) := by ring
      _ ≤ 10 ^ 33 * d ^ 6 * (ht (jInv_1 W) + log p ^ 3) := by
          gcongr
          norm_num
  rw [log_radical_eq_sum_log_primes, ← h_loc_20177, hsplit]
  linarith

end Corollaries_1.SubspaceDegree
