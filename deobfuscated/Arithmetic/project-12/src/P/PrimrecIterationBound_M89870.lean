module
public import P.HeightLeOfAevalEqZero_M85497
public import P.PrimrecQuotientBound_M51808
public import P.FiniteValuationLtOne_M38485
import P.NumberFieldStructureAssertion_M73820

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement_1

def iteration_bound (e H : ℕ) : ℕ := adic_height_bound e (field_height_bound_1 e H + 1) * (e + 2) + 1

theorem iteration_bound_mono {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    iteration_bound e H ≤ iteration_bound e' H' := by
  unfold iteration_bound
  gcongr
  exact adic_height_bound_mono he (Nat.add_le_add_right (height_bound_mono he hH) 1)

theorem primrec_iteration_bound : Primrec₂ iteration_bound := by
  have hq : Primrec fun p : ℕ × ℕ => field_height_bound_1 p.1 p.2 := primrec_quotient_bound
  have hr : Primrec fun p : ℕ × ℕ => adic_height_bound p.1 (field_height_bound_1 p.1 p.2 + 1) :=
    primrec_adic_height_bound.comp Primrec.fst (Primrec.nat_add.comp hq (Primrec.const 1))
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp hr (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))) (Primrec.const 1)

private lemma projective_height_nonneg_1 {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) :
    0 ≤ projective_height_1 f x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private lemma abc_height_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma projective_height_mul_le {F : Type} [Field F] [NumberField F] (g q : ℚ[X]) (x : F)
    (hgx : aeval x g ≠ 0) (h_loc_6467 : aeval x q ≠ 0) :
    projective_height_1 (g * q) x ≤ projective_height_1 g x + tuple_height_weight (aeval x q) := by
  unfold projective_height_1 tuple_height_weight
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine finsum_log_norm_le
    (P := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x (g * q)) < 1)
    (Q := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x g) < 1)
    (R := fun v => v.valuation F (aeval x q) < 1)
    (((fin_109 x).union (fin_111 hgx)).subset fun _ wed_100 => wed_100)
    (fin_111 h_loc_6467) ?_
  rintro v (wed_100 | wed_100)
  · exact Or.inl (Or.inl wed_100)
  · by_cases hg : v.valuation F (aeval x g) < 1
    · exact Or.inl (Or.inr hg)
    · refine Or.inr (not_le.1 fun hq => ?_)
      rw [map_mul, map_mul] at wed_100
      exact (not_lt.2 (one_le_mul (not_lt.1 hg) hq)) wed_100

private lemma nat_degree_le_of_rational_bounds {P : ℚ[X]} {e H : ℕ} (h : rational_polynomial_bounds P e H) : P.natDegree ≤ e := by
  obtain ⟨m, hm0, -, hd, -⟩ := h
  rwa [natDegree_C_mul (by exact_mod_cast hm0.ne')] at hd

private lemma rational_polynomial_bounds_one {e K : ℕ} (hK : 1 ≤ K) : rational_polynomial_bounds 1 e K := by
  refine ⟨1, one_pos, hK, by simp, fun i => ?_⟩
  by_cases hi : i = 0
  · exact ⟨1, by simpa using hK, by simp [hi]⟩
  · exact ⟨0, by simp, by simp [coeff_one, hi]⟩

theorem polynomial_estimate_of_lower_bound {f g : ℚ[X]} {e H : ℕ} (eq_zero_of_rat_mul_integral : f ≠ 0) (hgf : g ∣ f) (hf : rational_polynomial_bounds f e H)
    (hg : rational_polynomial_bounds g e H) {ε : ℝ} (hε0 : 0 ≤ ε) (congruent_one_pow : ε ≤ 1) (F : Type) [Field F] [NumberField F] (B : ℝ)
    (hB : -log 2 ≤ B) (h : rat_polynomial_number_field_condition F f ε B) : rat_polynomial_number_field_condition F g ε (B + iteration_bound e H) := by
  obtain ⟨q, rfl⟩ := hgf
  have hg0 : g ≠ 0 := left_ne_zero_of_mul eq_zero_of_rat_mul_integral
  have tan_101 : q ≠ 0 := right_ne_zero_of_mul eq_zero_of_rat_mul_integral
  have hq : rational_polynomial_bounds q e (field_height_bound_1 e H + 1) :=
    (quotient_bounds_of_mul_eq eq_zero_of_rat_mul_integral hg hf rfl).mono le_rfl (Nat.le_succ _)
  set R := adic_height_bound e (field_height_bound_1 e H + 1) with hR
  have hC : (iteration_bound e H : ℝ) = R * (e + 2) + 1 := by
    simp [iteration_bound, hR]
  have hlo_118 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have exists_weighted_homogeneous_monic_relation : (g.natDegree : ℝ) ≤ e := by exact_mod_cast nat_degree_le_of_rational_bounds hg
  have exh_100 : log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  intro x hgx
  have hT := projective_height_nonneg_1 g x
  have h0 := abc_height_nonneg x
  rw [hC]
  by_cases h_loc_6467 : aeval x q = 0
  · have hx : ht x ≤ R := height_le_of_aeval_eq_zero tan_101 hq F x h_loc_6467
    have h1 : ((g.natDegree : ℝ) - 1 - ε) * ht x ≤ (e + 2) * R := by
      calc ((g.natDegree : ℝ) - 1 - ε) * ht x ≤ |(g.natDegree : ℝ) - 1 - ε| * ht x :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ ≤ (e + 2) * R := by
          refine mul_le_mul ?_ hx h0 (by positivity)
          rw [abs_le]
          constructor <;> nlinarith [(Nat.cast_nonneg g.natDegree : (0 : ℝ) ≤ _)]
    nlinarith
  · have hfx : aeval x (g * q) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hgx h_loc_6467
    have h1 := h x hfx
    have h2 := projective_height_mul_le g q x hgx          h_loc_6467
    have h3 := number_field_structure_assertion F (aeval           x q) h_loc_6467
    have h4 := height_rational_map_error_le (isCoprime_one_right (x := q)) hq (rational_polynomial_bounds_one (Nat.le_add_left _ _)) F x
    simp only [map_one, div_one, natDegree_one, Nat.zero_le, max_eq_left] at h4
    have h5 := (abs_le.1 h4).2
    rw [natDegree_mul hg0 tan_101, Nat.cast_add] at h1
    nlinarith

end Corollaries_1
