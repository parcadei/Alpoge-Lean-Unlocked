import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm

namespace masked_coefficient_condition

theorem val_int_mul {A : MaskedCoefficientBounds} {n : ℕ} (K : BlockMatrixModel A n) (k : ℤ) (f : K.C → ℤ) :
    K.val (fun I => k * f I) = (k : A.Pol_101) * K.val f := by
  simp only [BlockMatrixModel.val, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem exp_le_pow_mul_exp {A : MaskedCoefficientBounds} {n : ℕ} {K : BlockMatrixModel A n} (hK : K.ScaleSeparationBounds_1) {Q' : ℕ} (hQ : K.Q ^ 13 ≤ Q')
    {q x : ℝ} (hq : 0 < q) (e : ℕ) (h : (Q' : ℝ) * (x - e * Real.log q) ≤ K.J) :
    Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have h_loc_24509 : (0 : ℝ) < (Q' : ℝ) := (hK.prime_pow_pos 13).trans_le hQR
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hK.scale_j_pos (hK.prime_pow_pos 13)).le
  have h1 : x - e * Real.log q ≤ K.J / (K.Q : ℝ) ^ 13 :=
    ((le_div_iff₀' h_loc_24509).2 h).trans (div_le_div_of_nonneg_left hK.scale_j_pos.le (hK.prime_pow_pos 13) hQR)
  have h2 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hK.scaled_div_pow_le hK.scale_j_pos.le (by norm_num)
  calc Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ Real.exp (e * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
        Real.exp_le_exp.2 (by linarith)
    _ = q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq]

end masked_coefficient_condition

theorem core_comparison_for_masked_coefficients : index_block_core_comparison_condition := by
  classical
  intro A T K a Q' M select_player_value y e hK hQ hlo_127 hι hV
  have hN := hK.num
  have tan_101 : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have exh_100 : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  obtain ⟨m, c', hm0, hm, hc'⟩ :=
    hK.finite_exponent_condition_1 (Fin select_player_value.length × T.ι) (fun p => y (select_player_value.get p.1) p.2) (by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul hlo_127 hι)
  let d : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ select_player_value then c' ((List.mem_iff_get.1 h).choose, l) else 0
  have hd : ∀ v ∈ select_player_value, ∀ l, m * y v l = K.val (d v l) ∧ (y v l = 0 → d v l = 0) ∧
      ∀ I, |(d v l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 13 + lie_hom_of_commutator (y v l)) := by
    intro v wed_100 l
    have hs := (List.mem_iff_get.1 wed_100).choose_spec
    have := hc' ((List.mem_iff_get.1 wed_100).choose, l)
    simp only [hs] at this
    simp only [d, wed_100, ↓reduceDIte]
    exact this
  have hb : ∀ v l I,
      |(d v l I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l I
    have hx := masked_coefficient_condition.exp_le_pow_mul_exp hN hQ tan_101 (e v l) (hV.adm v l).2
    by_cases wed_100 : v ∈ select_player_value
    · exact ((hd v wed_100 l).2.2 I).trans hx
    · simp only [d, wed_100, ↓reduceDIte, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
  have he : ∀ v l, e v l ≤ a.InvolutionPreservingRepresentation l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.homogeneous_relation_matrix l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.scale_j_pos.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.InvolutionPreservingRepresentation l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 exh_100
  refine ⟨m, fun v l I => ((a.q : ℕ) : ℤ) ^ (a.InvolutionPreservingRepresentation l - e v l) * d v l I,
    ⟨⟨hm0, hm⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v wed_100 => ?_, fun v wed_100 l => ?_⟩⟩
  ·
    show |(((((a.q : ℕ) : ℤ) ^ (a.InvolutionPreservingRepresentation l - e v l) * d v l I : ℤ)) : ℝ)| ≤
      ((1 : ℕ) : ℝ) * (((a.q : ℕ) : ℝ) ^ a.InvolutionPreservingRepresentation l * Real.exp (K.J / (K.Q : ℝ) ^ 12))
    push_cast
    rw [one_mul, abs_mul, abs_of_nonneg (pow_nonneg tan_101.le _)]
    calc ((a.q : ℕ) : ℝ) ^ (a.InvolutionPreservingRepresentation l - e v l) * |(d v l I : ℝ)|
        ≤ ((a.q : ℕ) : ℝ) ^ (a.InvolutionPreservingRepresentation l - e v l) *
            (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) :=
          mul_le_mul_of_nonneg_left (hb v l I) (pow_nonneg tan_101.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.InvolutionPreservingRepresentation l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [← mul_assoc, pow_sub_mul_pow _ (he v l)]
  ·
    have h0 : d v l = 0 := by
      by_cases wed_100 : v ∈ select_player_value
      · exact (hd v wed_100 l).2.1 hy
      · funext I
        simp only [d, wed_100, ↓reduceDIte, Pi.zero_apply]
    funext I
    simp [h0]
  ·
    have hs : e v = 0 := hV.small v wed_100
    refine ⟨d v, fun l I => ?_, ?_⟩
    · simpa [hs] using hb v l I
    · funext l I
      simp [hs, mul_comm]
  ·
    have h1 := (hd v wed_100 l).1
    rw [masked_coefficient_condition.val_int_mul, ← h1]
    push_cast
    ring

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
