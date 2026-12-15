module
public import P.IsDedekindBound_M41487
public import P.FinitePlaceConditionHolds_M24841

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1

variable {F : Type} [Field F] [NumberField F]

private theorem polynomial_index_zero (g : ℕ) : polynomial_growth_in_rational_combinations g (0 : F[X]) :=
  ⟨by simp, fun _ => by simp⟩

private theorem polynomial_index_one (g : ℕ) : polynomial_growth_in_rational_combinations g (1 : F[X]) :=
  ⟨by simp, fun k => by rw [coeff_one]; split_ifs <;> simp⟩

private theorem exists_bounded_bezout {K : Type} [Field K] {A B : K[X]} {g : ℕ}
    (hA : A.natDegree ≤ g) (hB : B.natDegree ≤ g) (h : IsCoprime A B) :
    ∃ u v : K[X], u.natDegree ≤ g ∧ v.natDegree ≤ g ∧ u * A + v * B = 1 := by
  have hmax := max_le hA hB
  rcases Nat.eq_zero_or_pos (max A.natDegree B.natDegree) with h0 | hn
  · have h_ne_zero_861 : A.natDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_max_left _ _)
    have hB0 : B.natDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_max_right _ _)
    obtain ⟨u₀, v₀, huv⟩ := h
    rw [eq_C_of_natDegree_eq_zero h_ne_zero_861, eq_C_of_natDegree_eq_zero hB0] at huv ⊢
    refine ⟨C (u₀.coeff 0), C (v₀.coeff 0), by simp, by simp, ?_⟩
    have h₀ := congr_arg (coeff · 0) huv
    simp only [coeff_add, coeff_mul_C, coeff_one_zero] at h₀
    rw [← C_mul, ← C_mul, ← C_add, h₀, C_1]
  · obtain ⟨u, v, huv, hu, wed_100⟩ := Corollaries_1.IntegralPolynomialModules.finite_place_condition_holds_1 K A B _ h hn rfl
    exact ⟨u, v, hu.trans (by omega), wed_100.trans (by omega), huv⟩

theorem number_field_polynomial_condition_113 : dedekind_uniformity_condition_4 := by
  intro G G' hL hC
  have hG (g : ℕ) : G g ≤ G' g := hL.le (i := 1) le_rfl (by norm_num)
  refine ⟨fun g F _ _ A B hA hB hAB => ?_, fun g F _ _ A q h_ne_zero_861 hA h_le_5948 => ?_⟩
  · obtain ⟨u₀, v₀, h_mem_1062, hv₀, h₀⟩ := exists_bounded_bezout hA.1 hB.1 hAB
    obtain ⟨u, v, -, -, hu, wed_100, h⟩ :=
      hC g g F A B 1 le_rfl hA hB (polynomial_index_one g) ⟨u₀, v₀, h_mem_1062, hv₀, h₀⟩
    exact ⟨u, v, hu.mono (hG g), wed_100.mono (hG g), h⟩
  · have hq : q.natDegree ≤ g := by
      rcases eq_or_ne q 0 with rfl | tan_101
      · simp
      · have := h_le_5948.1
        rw [natDegree_mul h_ne_zero_861 tan_101] at this
        omega
    obtain ⟨u, v, -, -, hu, -, h⟩ := hC g q.natDegree F A 0 (A * q) hq hA (polynomial_index_zero g) h_le_5948
      ⟨q, 0, le_rfl, by simp, by ring⟩
    rw [mul_zero, add_zero, mul_comm] at h
    obtain rfl := mul_left_cancel₀ h_ne_zero_861 h
    exact hu.mono (hG g)

end Corollaries_1.NumberFieldPolynomials_4
