import P.Count_M51156
import P.EffectiveFormBoundMono_M83746

noncomputable section
namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 NumberField MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.number_field_polynomial_2 w_arith.NumberFieldProjectiveHeights w_arith.polynomial_submodule_integrality_condition
open w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition (alg_111)

private theorem ht_nonneg_of_number_field {E : Type} [Field E] [NumberField E] (x : E) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem integral_subfield_condition_mono {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) (hG : Pol_100.integral_subfield_condition_1 G) : Pol_100.integral_subfield_condition_1 G' := by
  intro E g x y hx hy
  obtain ⟨h1, h2, h3, h4, h5, abv_100⟩ := hG E g x y hx hy
  exact ⟨alg_111 (h g) h1, alg_111 (h g) h2, alg_111 (h g) h3, alg_111 (h g) h4,
    fun i => alg_111 (h g) (h5 i), fun m hm => alg_111 (h g) (abv_100 m hm)⟩

private theorem quotient_complexity_bound_mono {a : ℕ} {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) {K : Type} [Field K] [CharZero K] {n : ℕ}
    {z : Fin n → K} (hG : QuotientComplexityBound a G z) : QuotientComplexityBound a G' z where
  quot := by
    intro g ι _ w x h1 h2 h3
    exact alg_111 (h g) (hG.quot g ι w x h1 h2 h3)
  base := by
    intro g ι _ y x h1 h2 h3 h4
    exact alg_111 (h g) (hG.base g ι y x h1 h2 h3 h4)
  det := by
    intro g M hM
    exact alg_111 (h g) (hG.det g M hM)
  deriv := by
    intro g D x h1 h2
    exact alg_111 (h g) (hG.deriv g D x h1 h2)

private theorem arithmetic_polynomial_bound_mono_1 {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) (hG : Lang_1.specialized_root_height_bound G) :
    Lang_1.specialized_root_height_bound G' := by
  intro g F τ _ _ _ w x R hR hk hx
  refine (hG g F τ w x R hR hk hx).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h g) ?_)
  exact add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => ht_nonneg_of_number_field (w l))

private theorem effective_coset_bound_mono {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) (hG : quot_of_size_height_bound G) : quot_of_size_height_bound G' := by
  intro g F ι _ _ _ w x hx
  refine (hG g F ι w x hx).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h g) ?_)
  exact add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => ht_nonneg_of_number_field (w l))

private theorem monotone_span_bound (a : ℕ) : Monotone (finrank_span_aeval_le a) := fun b b' h => by
  unfold finrank_span_aeval_le
  exact Nat.pow_le_pow_left (by omega) _

private theorem pow_le_span_bound (a b : ℕ) {k : ℕ} (hk : k ≤ 2 ^ (10 ^ 5 * (a + 1))) : (b + 2) ^ k ≤ finrank_span_aeval_le a b := by
  unfold finrank_span_aeval_le
  exact Nat.pow_le_pow_right (by omega) hk

private theorem two_pow_succ_le_of_scale_separation (a : ℕ) {m : ℕ} (hm : m ≤ 100 * (a + 1)) : 2 ^ m ≤ 2 ^ (10 ^ 5 * (a + 1)) :=
  Nat.pow_le_pow_right (by norm_num) (hm.trans (Nat.mul_le_mul_right _ (by norm_num)))

private theorem le_span_bound (a b : ℕ) : b ≤ finrank_span_aeval_le a b :=
  (Nat.le_add_right b 2).trans (by simpa using pow_le_span_bound a b (k := 1) Nat.one_le_two_pow)

private theorem span_bound_le_iterate (a : ℕ) {i : ℕ} (hi : 0 < i) (b : ℕ) : finrank_span_aeval_le a b ≤ (finrank_span_aeval_le a)^[i] b := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le (fun x => le_span_bound a x) j (finrank_span_aeval_le a b)

private theorem fourth_pow_le_span_bound (a b : ℕ) : (a + b + 2) ^ 4 ≤ finrank_span_aeval_le a b := by
  have e0 : a + b + 2 ≤ (a + 1) * (b + 2) := by nlinarith
  have e1 : (a + 1) * (b + 2) ≤ 2 ^ a * (b + 2) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
  have e2 : 2 ^ a * (b + 2) ≤ (b + 2) ^ (a + 1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) a)
  have spe_100 : (a + 1) * 4 ≤ 2 ^ (10 ^ 5 * (a + 1)) := by
    have f1 : (a + 1) * 4 ≤ 2 ^ (a + 1) * 4 := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    have f2 : 2 ^ (a + 1) * 4 = 2 ^ (a + 3) := by ring
    exact f1.trans (f2.le.trans (two_pow_succ_le_of_scale_separation a (by omega)))
  calc (a + b + 2) ^ 4 ≤ ((b + 2) ^ (a + 1)) ^ 4 := Nat.pow_le_pow_left (e0.trans (e1.trans e2)) 4
    _ = (b + 2) ^ ((a + 1) * 4) := by rw [← pow_mul]
    _ ≤ finrank_span_aeval_le a b := pow_le_span_bound a b spe_100

private theorem large_pow_le_span_bound (a b : ℕ) : (b + 2) ^ 200 ≤ finrank_span_aeval_le a b :=
  pow_le_span_bound a b ((by norm_num : 200 ≤ 2 ^ 8).trans (two_pow_succ_le_of_scale_separation a (by omega)))

private theorem iterate_power_growth_le_finrank_bound (hF : CoprimeSumHypotheses.siegel_generator_iteration_bounds) (a b : ℕ) : (CoprimeSumHypotheses.power_growth_bound 0)^[9] b ≤ finrank_span_aeval_le a b := by
  have h := (hF 0).2.1 9 b
  rw [Nat.zero_add, Nat.zero_add] at h
  refine h.trans (pow_le_span_bound a b ?_)
  calc 11 ^ (2 * 9) ≤ (2 ^ 4) ^ (2 * 9) := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (4 * (2 * 9)) := by rw [← pow_mul]
    _ ≤ 2 ^ (10 ^ 5 * (a + 1)) := two_pow_succ_le_of_scale_separation a (by omega)

theorem height_polynomial_condition : LogarithmicHeights_1.polynomial_degree_condition_101 := by
  intro hF h_mem_1466 h_loc_23519 hR hQ a i hi
  have hle := span_bound_le_iterate a hi
  refine ⟨(monotone_span_bound a).iterate i, fun b => (fourth_pow_le_span_bound a b).trans (hle b),
    integral_subfield_condition_mono (fun g => (large_pow_le_span_bound a g).trans (hle g)) h_mem_1466, ?_,
    arithmetic_polynomial_bound_mono_1 (fun g => (iterate_power_growth_le_finrank_bound hF a g).trans (hle g)) hR,
    effective_coset_bound_mono (fun g => (iterate_power_growth_le_finrank_bound hF a g).trans (hle g)) hQ⟩
  intro K _ _ n z hz hn
  exact quotient_complexity_bound_mono hle (h_loc_23519 a K n z hz hn)

end w_arith.LogarithmicHeights_1
