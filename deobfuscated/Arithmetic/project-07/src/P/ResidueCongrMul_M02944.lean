module

public import P.HomogeneousVanishingBound_M88718

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
open MvPolynomial

namespace MvPolynomialRestriction

lemma residue_congr_mul (p q : BinaryPolynomial_1) (z : ℤ × ℤ) : val (p * q) z = val p z * val q z := by
  simp [val, ev]

lemma has_value_at_prod {ι : Type*} (s : Finset ι) (p : ι → BinaryPolynomial_1) (z : ℤ × ℤ) :
    val (∏ i ∈ s, p i) z = ∏ i ∈ s, val (p i) z := by
  unfold val ev
  exact map_prod (MvPolynomial.eval _) _ _

lemma val_first_variable (z : ℤ × ℤ) : val (X 0) z = z.1 := by simp [val, ev]

lemma val_second_variable (z : ℤ × ℤ) : val (X 1) z = z.2 := by simp [val, ev]

def binary_degree_condition_1 (i : Fin 2) (k : ℕ) (p : BinaryPolynomial_1) : Prop := ∀ s ∈ p.support, s i < k

lemma degree_condition_pderiv (i j : Fin 2) (k : ℕ) (p : BinaryPolynomial_1) (hp : binary_degree_condition_1 j k p) :
    binary_degree_condition_1 j k (pderiv i p) := by
  intro s hs
  rw [mem_support_iff, coeff_pderiv] at hs
  have h1 : s + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff]
    intro h
    exact hs (by rw [h, zero_mul])
  calc s j ≤ (s + Finsupp.single i 1 : Fin 2 →₀ ℕ) j := by simp
    _ < k := hp _ h1

lemma degree_condition_pderiv_pred (i : Fin 2) (k : ℕ) (p : BinaryPolynomial_1) (hp : binary_degree_condition_1 i (k + 1) p) :
    binary_degree_condition_1 i k (pderiv i p) := by
  intro s hs
  rw [mem_support_iff, coeff_pderiv] at hs
  have h1 : s + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff]
    intro h
    exact hs (by rw [h, zero_mul])
  have := hp _ h1
  simp at this
  omega

lemma degree_condition_iterate_pderiv (i j : Fin 2) (k m : ℕ) (p : BinaryPolynomial_1) (hp : binary_degree_condition_1 j k p) :
    binary_degree_condition_1 j k ((pderiv i)^[m] p) := by
  induction m generalizing p with
  | zero => exact hp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (degree_condition_pderiv i j k p hp)

lemma iterate_pderiv_eq_zero (i : Fin 2) (k : ℕ) (p : BinaryPolynomial_1) (hp : binary_degree_condition_1 i k p) :
    (pderiv i)^[k] p = 0 := by
  induction k generalizing p with
  | zero =>
    exact support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun m hm =>
      Nat.not_lt_zero _ (hp m hm))
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (degree_condition_pderiv_pred i k p hp)

lemma iterated_partial_eq_zero (i : Fin 2) (k m : ℕ) (p : BinaryPolynomial_1) (hp : binary_degree_condition_1 i k p)
    (hm : k ≤ m) :
    (pderiv i)^[m] p = 0 :=
  iterate_pderiv_eq_zero i m p (fun s hs => (hp s hs).trans_le hm)

lemma partial_bound_of_degree_lt (i : Fin 2) (k : ℕ) (p : BinaryPolynomial_1) (hk : degreeOf i p < k) : binary_degree_condition_1 i k p :=
  fun _ hs => (monomial_le_degreeOf i hs).trans_lt hk

lemma valuation_comparison_of_relations (blo_104 : elimination_value) (ε : ℝ) (hε : 0 < ε) (g : BinaryPolynomial_1) : ∃ (H : BinaryPolynomial_1) (C : ℝ), H ≠ 0 ∧
    ∀ z, val H z ≠ 0 →
      |(val (pderiv 0 g) z : ℝ)| ≤ C * hom_100 z ^ ε * (|(z.2 : ℝ)| * |(val g z : ℝ)|) := by
  obtain ⟨H, C, hH, hb⟩ := blo_104 g (X 1) ε hε
  refine ⟨H, C, hH, fun z hz => ?_⟩
  have h := hb z hz
  rw [pderiv_X_self, pderiv_X_of_ne (by decide), mul_one, mul_zero, sub_zero, residue_congr_mul,
    val_second_variable] at h
  calc _ ≤ _ := h
    _ = _ := by push_cast; rw [abs_mul]; ring

lemma rational_function_derivation_identity (blo_104 : elimination_value) (ε : ℝ) (hε : 0 < ε) (g : BinaryPolynomial_1) : ∃ (H : BinaryPolynomial_1) (C : ℝ), H ≠ 0 ∧
    ∀ z, val H z ≠ 0 →
      |(val (pderiv 1 g) z : ℝ)| ≤ C * hom_100 z ^ ε * (|(z.1 : ℝ)| * |(val g z : ℝ)|) := by
  obtain ⟨H, C, hH, hb⟩ := blo_104 (X 0) g ε hε
  refine ⟨H, C, hH, fun z hz => ?_⟩
  have h := hb z hz
  rw [pderiv_X_self, pderiv_X_of_ne (by decide), one_mul, zero_mul, sub_zero, residue_congr_mul,
    val_first_variable] at h
  calc _ ≤ _ := h
    _ = _ := by push_cast; rw [abs_mul]

lemma one_le_homogeneous_vanishing_bound (z : ℤ × ℤ) : 1 ≤ hom_100 z := by
  unfold hom_100
  have := abs_nonneg (z.1 : ℝ)
  have := abs_nonneg (z.2 : ℝ)
  linarith

end MvPolynomialRestriction

open MvPolynomialRestriction in
theorem galois_tower_of_constant_period : kobayashi_chain_of_valuation_growth := by
  intro blo_104 f ε hε
  choose H0 C0 h_ne_zero_173 analytic_polynomial_condition_of_special_linear using valuation_comparison_of_relations blo_104 ε hε
  choose H1 C1 hle_101 hb1 using rational_function_derivation_identity blo_104 ε hε
  set n := degreeOf 0 f + degreeOf 1 f + 1 with hn
  set G : ℕ → ℕ → BinaryPolynomial_1 := fun a b => (pderiv 0)^[a] ((pderiv 1)^[b] f) with hG
  set F : ℕ → BinaryPolynomial_1 := fun b => (pderiv 1)^[b] f with hF
  have hF0 : ∀ b, n ≤ b → F b = 0 := fun b hb =>
    iterated_partial_eq_zero 1 n b f (partial_bound_of_degree_lt 1 n f (by omega)) hb
  have hne_106 : ∀ a b, n ≤ a → G a b = 0 := fun a b ha =>
    iterated_partial_eq_zero 0 n a _ (degree_condition_iterate_pderiv 1 0 n b f (partial_bound_of_degree_lt 0 n f (by omega))) ha
  set C : ℝ := 1 + ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, |C0 (G a b)| +
    ∑ b ∈ Finset.range n, |C1 (F b)| with hC
  have hS0 : 0 ≤ ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, |C0 (G a b)| := by positivity
  have hS1 : 0 ≤ ∑ b ∈ Finset.range n, |C1 (F b)| := by positivity
  have analytic_geometry : ∀ a b, a < n → b < n → C0 (G a b) ≤ C := by
    intro a b ha hb
    have h1 : |C0 (G a b)| ≤ ∑ b ∈ Finset.range n, |C0 (G a b)| :=
      Finset.single_le_sum (f := fun b => |C0 (G a b)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hb)
    have h2 : ∑ b ∈ Finset.range n, |C0 (G a b)| ≤
        ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, |C0 (G a b)| :=
      Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.range n, |C0 (G a b)|)
        (fun _ _ => by positivity) (Finset.mem_range.2 ha)
    have := le_abs_self (C0 (G a b))
    linarith
  have integral_finset : ∀ b, b < n → C1 (F b) ≤ C := by
    intro b hb
    have h1 : |C1 (F b)| ≤ ∑ b ∈ Finset.range n, |C1 (F b)| :=
      Finset.single_le_sum (f := fun b => |C1 (F b)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hb)
    have := le_abs_self (C1 (F b))
    linarith
  refine ⟨(∏ a ∈ Finset.range n, ∏ b ∈ Finset.range n, H0 (G a b)) *
    ∏ b ∈ Finset.range n, H1 (F b), C, ?_, by linarith, ?_⟩
  · refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2
      fun b _ => h_ne_zero_173 _) (Finset.prod_ne_zero_iff.2 fun b _ => hle_101 _)
  intro z hz i j
  rw [residue_congr_mul, has_value_at_prod, has_value_at_prod] at hz
  simp_rw [has_value_at_prod] at hz
  obtain ⟨h_loc_8439, coordinate_height_bound_one⟩ := mul_ne_zero_iff.1 hz
  have height_cons_one_le_sum : ∀ a b, a < n → b < n → val (H0 (G a b)) z ≠ 0 := fun a b ha hb =>
    Finset.prod_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 h_loc_8439 a (Finset.mem_range.2 ha)) b
      (Finset.mem_range.2 hb)
  have hv1 : ∀ b, b < n → val (H1 (F b)) z ≠ 0 := fun b hb =>
    Finset.prod_ne_zero_iff.1 coordinate_height_bound_one b (Finset.mem_range.2 hb)
  set s := hom_100 z ^ ε with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg (by linarith [one_le_homogeneous_vanishing_bound z]) _
  have hK : 0 ≤ C * s := mul_nonneg (by linarith) hs0
  have hu : 0 ≤ 1 + |(z.1 : ℝ)| := by positivity
  have wed_100 : 0 ≤ 1 + |(z.2 : ℝ)| := by positivity
  have c1 : ∀ b, |(val (F b) z : ℝ)| ≤
      (C * s) ^ b * (1 + |(z.1 : ℝ)|) ^ b * |(val f z : ℝ)| := by
    intro b
    induction b with
    | zero => simp [hF]
    | succ b ih =>
      by_cases hb : b < n
      · have hFs : F (b + 1) = pderiv 1 (F b) := Function.iterate_succ_apply' _ _ _
        rw [hFs]
        calc _ ≤ C1 (F b) * s * (|(z.1 : ℝ)| * |(val (F b) z : ℝ)|) := hb1 _ z (hv1 b hb)
          _ ≤ C * s * ((1 + |(z.1 : ℝ)|) * |(val (F b) z : ℝ)|) := by
            gcongr
            · exact integral_finset b hb
            · linarith
          _ ≤ C * s * ((1 + |(z.1 : ℝ)|) *
              ((C * s) ^ b * (1 + |(z.1 : ℝ)|) ^ b * |(val f z : ℝ)|)) := by gcongr
          _ = _ := by ring
      · rw [hF0 (b + 1) (by omega)]
        simp only [val, ev, map_zero, Rat.cast_zero, abs_zero]
        positivity
  have c0 : ∀ a b, |(val (G a b) z : ℝ)| ≤
      (C * s) ^ a * (1 + |(z.2 : ℝ)|) ^ a * |(val (F b) z : ℝ)| := by
    intro a b
    induction a with
    | zero => simp [hG, hF]
    | succ a ih =>
      by_cases hab : a < n ∧ b < n
      · have h_le_3485 : G (a + 1) b = pderiv 0 (G a b) := Function.iterate_succ_apply' _ _ _
        rw [h_le_3485]
        calc _ ≤ C0 (G a b) * s * (|(z.2 : ℝ)| * |(val (G a b) z : ℝ)|) :=
              analytic_polynomial_condition_of_special_linear _ z (height_cons_one_le_sum a b hab.1 hab.2)
          _ ≤ C * s * ((1 + |(z.2 : ℝ)|) * |(val (G a b) z : ℝ)|) := by
            gcongr
            · exact analytic_geometry a b hab.1 hab.2
            · linarith
          _ ≤ C * s * ((1 + |(z.2 : ℝ)|) *
              ((C * s) ^ a * (1 + |(z.2 : ℝ)|) ^ a * |(val (F b) z : ℝ)|)) := by gcongr
          _ = _ := by ring
      · have hz : G (a + 1) b = 0 := by
          rcases not_and_or.1 hab with ha | hb
          · exact hne_106 _ _ (by omega)
          · have : F b = 0 := hF0 b (by omega)
            simp only [hG]
            rw [show (pderiv 1)^[b] f = F b from rfl, this]
            exact Function.iterate_fixed (map_zero _) _
        rw [hz]
        simp only [val, ev, map_zero, Rat.cast_zero, abs_zero]
        positivity
  calc _ ≤ (C * s) ^ i * (1 + |(z.2 : ℝ)|) ^ i * |(val (F j) z : ℝ)| := c0 i j
    _ ≤ (C * s) ^ i * (1 + |(z.2 : ℝ)|) ^ i *
        ((C * s) ^ j * (1 + |(z.1 : ℝ)|) ^ j * |(val f z : ℝ)|) := by gcongr; exact c1 j
    _ = _ := by ring

end w_arith.Deduction_1.BinaryValues_1
