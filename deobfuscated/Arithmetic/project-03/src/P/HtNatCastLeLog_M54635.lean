module
public import P.ReducedPeriodEntry_M52602
import P.SubmoduleLimitModelMono_M91228
import P.SizedHeightNonneg_M89372

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField AbcStatement_1 Finset
open NumberFieldTower_7

section Main
variable {F : Type} [Field F] [NumberField F]

private theorem log_bound_le_pow {g : ℕ} (hg : 1 ≤ g) {H : ℝ} (hH : 0 ≤ H) :
    gen_105 g H ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := by
  unfold gen_105
  have exc_100 := log_two_le_log_product
  rcases Nat.lt_or_ge g 3 with h | h
  · interval_cases g
    · have h4 : Real.log (2 * ((1 : ℕ) : ℝ) + 2) = 2 * Real.log 2 := by
        rw [show (2 * ((1 : ℕ) : ℝ) + 2) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [h4]
      norm_num
      nlinarith
    · have abv_100 : Real.log (2 * ((2 : ℕ) : ℝ) + 2) ≤ 3 * Real.log 2 := by
        rw [← Real.log_rpow (by norm_num)]
        exact Real.log_le_log (by norm_num) (by norm_num)
      norm_num at abv_100 ⊢
      nlinarith
  · have hg3 : (3 : ℝ) ≤ g := by exact_mod_cast h
    have hL : Real.log (2 * (g : ℝ) + 2) ≤ 2 * g + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * g + 2 by linarith)
      linarith
    have h_lt_325 : 0 ≤ Real.log (2 * (g : ℝ) + 2) := Real.log_nonneg (by linarith)
    have ten_101 : ((g : ℝ) + 2) ^ 5 ≤ ((g : ℝ) + 2) ^ (g + 2) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hA : (2 * (g : ℝ) ^ 3 + 2 * g ^ 2 + 2 * g + 1) ≤ ((g : ℝ) + 2) ^ 5 := by
      nlinarith [pow_pos (show (0 : ℝ) < g by linarith) 5, pow_pos (show (0 : ℝ) < g by linarith) 4,
        pow_pos (show (0 : ℝ) < g by linarith) 3]
    have hB : (2 * (g : ℝ) ^ 3 + g ^ 2 + 2 * g + 3) * (2 * g + 1) ≤ ((g : ℝ) + 2) ^ 5 := by
      nlinarith [pow_pos (show (0 : ℝ) < g by linarith) 5, pow_pos (show (0 : ℝ) < g by linarith) 4,
        pow_pos (show (0 : ℝ) < g by linarith) 3]
    have hC : (2 * (g : ℝ) ^ 3 + g ^ 2 + 2 * g + 3) * Real.log (2 * g + 2) ≤
        (2 * (g : ℝ) ^ 3 + g ^ 2 + 2 * g + 3) * (2 * g + 1) := by gcongr
    have hpos : (0 : ℝ) ≤ ((g : ℝ) + 2) ^ 5 := by positivity
    nlinarith

private theorem constant_coeff_height_bound (c : F) (j : ℕ) : ht ((C c : F[X]).coeff j) ≤ ht c := by
  rw [coeff_C]
  split_ifs
  · exact le_rfl
  · simp [ht_nonneg_of_number_field]

private theorem height_coeff_const_mul_pow (c : F) (k j : ℕ) :
    ht ((C c * X ^ k : F[X]).coeff j) ≤ ht c := by
  rw [coeff_C_mul_X_pow]
  split_ifs
  · exact le_rfl
  · simp [ht_nonneg_of_number_field]

private theorem height_coeff_pow (k j : ℕ) : ht ((X ^ k : F[X]).coeff j) ≤ 0 := by
  rw [coeff_X_pow]
  split_ifs <;> simp

private theorem height_coeff_linear_factor (v : F) (j : ℕ) : ht ((X - C v : F[X]).coeff j) ≤ ht v := by
  rw [coeff_sub, coeff_X, coeff_C]
  rcases j with _ | _ | j <;> simp [ht_nonneg_of_number_field]

private theorem height_coeff_const_sub_x_le (v : F) (j : ℕ) : ht ((C v - X : F[X]).coeff j) ≤ ht v := by
  rw [coeff_sub, coeff_X, coeff_C]
  rcases j with _ | _ | j <;> simp [ht_nonneg_of_number_field]

private theorem ht_nat_cast_le_log {e g : ℕ} (he : e ≤ g) : ht (e : F) ≤ Real.log (g + 1) := by
  have h := height_int_cast_1 (F := F) (e : ℤ)
  push_cast at h
  rw [h]
  apply Real.log_le_log (by positivity)
  rw [abs_of_nonneg (by positivity)]
  have : (e : ℝ) ≤ g := by exact_mod_cast he
  apply max_le <;> linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]

end Main

section Cases
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem prime_power_window_height_estimate {G : ℕ → ℕ} (hG : w_arith.V.EffectiveForm_1.Num_100 G) {ι : Type} [Fintype ι]
    {t y : K} (trace_bound_of_entry_bounds : Transcendental F t) {g : ℕ} (hg2 : 2 ≤ g) (hc : Fintype.card ι ≤ g)
    {H Hc : ℝ} (hH : 0 ≤ H) (h_le_4751 : 0 ≤ Hc)
    (h_le_1729 : Hc ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1))
    (f : ι → K) (hf : ∀ l, SubmoduleLimitModel F t y g H (f l)) (P : ι → F[X]) (hP : ∀ l, (P l).natDegree ≤ g)
    (h_loc_15897 : ∀ l j, ht ((P l).coeff j) ≤ Hc) (E : F[X]) (h_loc_1940 : E ≠ 0) (hE : E.natDegree ≤ 1)
    (h_loc_13119 : ∀ j, ht (E.coeff j) ≤ Hc) :
    SubmoduleLimitModel F t y (G g) (G g * (1 + H)) ((∑ l, aeval t (P l) * f l) / aeval t E) := by
  classical
  have h_le_422 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h_loc_24451 : ((g : ℝ) + 2) ^ (g + 2) ≤ G g := by exact_mod_cast h_le_422
  refine submodule_limit_model_mono_1 (limit_model_polynomial_combination trace_bound_of_entry_bounds (by omega) hH h_le_4751 f hf P hP h_loc_15897 E h_loc_1940 hE h_loc_13119) ?_ ?_
  · calc (Fintype.card ι + 2) * g + 1 ≤ (g + 2) * g + 1 := by gcongr
      _ ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := h_le_422
  · calc _ ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := height_growth_inequality hg2 hc hH h_le_4751 h_le_1729
      _ ≤ G g * (1 + H) := by gcongr

variable {G : ℕ → ℕ} {𝓑 : Med_100 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
  {q : 𝓑.sta_100 → poi_100 F K}

private theorem height_le_genus_bound (hg : 1 ≤ g) (hH : 0 ≤ H) :
    H ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1) := by
  have : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have h_lt_325 : 0 ≤ Real.log ((g : ℝ) + 1) := Real.log_nonneg (by linarith)
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) this 3]

private theorem limit_model_standard_monomial (hG : w_arith.V.EffectiveForm_1.Num_100 G) (hS : Sized_1 𝓑 P₀ y g H) (hg2 : 2 ≤ g)
    (a : 𝓑.sta_100) :
    SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H)) (𝓑.s a) := by
  have hH : 0 ≤ H := siz_100 hS
  have hk : (a.2 : ℕ) ≤ g := by
    have := a.2.isLt
    have := hS.degree_le_card_standard_monomials a.1
    omega
  have key := prime_power_window_height_estimate hG (ι := Unit) 𝓑.transcendental hg2 (by simp; omega) hH le_rfl
    (le_trans hH (height_le_genus_bound (by omega) hH)) (fun _ => 𝓑.dual a.1)
    (fun _ => (hS.basis a.1).2)
    (fun _ => X ^ (a.2 : ℕ)) (fun _ => (natDegree_X_pow_le _).trans hk)
    (fun _ j => height_coeff_pow _ j) 1 one_ne_zero (by simp)
    (fun j => by rw [coeff_one]; split_ifs <;> simp)
  simpa [Med_100.s] using key

private theorem limit_model_linear_entry (hG : w_arith.V.EffectiveForm_1.Num_100 G) (hS : Sized_1 𝓑 P₀ y 1 H) {e : ℕ}
    (he : e ≤ Fintype.card 𝓑.sta_100) (a b : Fin (𝓑.m + 1)) :
    SubmoduleLimitModel F 𝓑.t y (G 1) (G 1 * (1 + H)) (reduced_period_entry 𝓑 e a b) := by
  have hH : 0 ≤ H := siz_100 hS
  have hm0 : 𝓑.m = 0 := by have := per_101 hS; omega
  have form_nonneg_of_mem : Fintype.card 𝓑.sta_100 = 0 := sta_102 hS
  have he0 : e = 0 := by omega
  subst he0
  have h_loc_1940 : (C ((0 : ℕ) : F) - X : F[X]) ≠ 0 := by
    rw [Nat.cast_zero, map_zero, zero_sub, neg_ne_zero]
    exact X_ne_zero
  have number_field_polynomial_4 : (C ((0 : ℕ) : F) - X : F[X]).natDegree ≤ 1 := by
    rw [Nat.cast_zero, map_zero, zero_sub, natDegree_neg, natDegree_X]
  have key := limit_model_linear_polynomial 𝓑.transcendental hH le_rfl (hS.basis 0).2
    ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) (C ((0 : ℕ) : F) - X) h_loc_1940 number_field_polynomial_4
    (fun j => (height_coeff_const_sub_x_le _ j).trans (by simp))
  have hsum : (∑ l, 𝓑.dual l * algebraMap F K ((𝓑.table l b a).eval ((0 : ℕ) : F))) =
      𝓑.dual 0 * algebraMap F K ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) :=
    Finset.sum_eq_single 0
      (fun l _ hl => absurd (Fin.ext (by rw [Fin.val_zero]; have := l.isLt; omega)) hl)
      (by simp)
  have heq : reduced_period_entry 𝓑 0 a b =
      algebraMap F K ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) * 𝓑.dual 0 /
        aeval 𝓑.t (C ((0 : ℕ) : F) - X) := by
    simp only [reduced_period_entry]
    rw [hsum, mul_comm]
    simp
  rw [heq]
  have continuous_matrix_eq : (1 + 2) ^ (1 + 2) ≤ G 1 := hG.2 1
  refine submodule_limit_model_mono_1 key (by omega) ?_
  have h_loc_12444 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have h_loc_11017 : ht ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) ≤ 3 * H + 2 := by
    have := hei_113 hS 0 b a 0
    simp only [Nat.cast_zero, Real.log_zero, mul_zero, add_zero, Nat.cast_one] at this ⊢
    norm_num at this
    linarith
  have exc_100 := log_two_le_log_product
  have h_loc_20832 : (27 : ℝ) ≤ G 1 := by exact_mod_cast continuous_matrix_eq
  nlinarith

private theorem limit_model_matrix_entry (hG : w_arith.V.EffectiveForm_1.Num_100 G) (hS : Sized_1 𝓑 P₀ y g H) (hg2 : 2 ≤ g) {e : ℕ}
    (he : e ≤ Fintype.card 𝓑.sta_100) (a b : Fin (𝓑.m + 1)) :
    SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H)) (reduced_period_entry 𝓑 e a b) := by
  have hH : 0 ≤ H := siz_100 hS
  have hm : 𝓑.m + 1 ≤ g := per_101 hS
  have hn : Fintype.card 𝓑.sta_100 ≤ g := hS.card_le
  set L := Real.log ((g : ℝ) + 1) with hL
  have h_lt_325 : 0 ≤ L := Real.log_nonneg (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have h_le_727 : Real.log e ≤ L := by
    rcases Nat.eq_zero_or_pos e with he0 | he0
    · rw [he0, Nat.cast_zero, Real.log_zero]
      exact h_lt_325
    · exact Real.log_le_log (by exact_mod_cast he0)
        (by have : (e : ℝ) ≤ g := by exact_mod_cast he.trans hn
            linarith)
  have h_loc_5194 : Real.log (2 * g + 1) ≤ 2 * L := by
    have hp : Real.log (((g : ℝ) + 1) ^ 2) = 2 * Real.log ((g : ℝ) + 1) := by
      rw [Real.log_pow]; norm_num
    rw [hL, ← hp]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h_le_4483 : L ≤ Real.log (2 * g + 1) :=
    Real.log_le_log (by positivity) (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have h_le_8846 : 0 ≤ Real.log e := Real.log_natCast_nonneg e
  set Hc : ℝ := (2 * g + 1) * H + g * (2 * g + 1) * Real.log e + Real.log (2 * g + 1) with h_loc_1738
  have t1 : 0 ≤ (2 * (g : ℝ) + 1) * H := mul_nonneg (by positivity) hH
  have t2 : 0 ≤ (g : ℝ) * (2 * g + 1) * Real.log e := mul_nonneg (by positivity) h_le_8846
  have h_le_4751 : 0 ≤ Hc := by rw [h_loc_1738]; linarith
  have h_le_1729 : Hc ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * L := by
    have h_loc_21758 : (2 : ℝ) ≤ g := by exact_mod_cast hg2
    have h1 : (2 * (g : ℝ) + 1) * H ≤ 2 * g ^ 3 * H := by
      apply mul_le_mul_of_nonneg_right _ hH
      have h4 : (0 : ℝ) ≤ (g : ℝ) ^ 2 - 4 := by nlinarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ g) h4]
    have h2 : (g : ℝ) * (2 * g + 1) * Real.log e ≤ g * (2 * g + 1) * L := by
      gcongr
    nlinarith
  have h_loc_13119 : ∀ j, ht ((C (e : F) - X : F[X]).coeff j) ≤ Hc := fun j =>
    (height_coeff_const_sub_x_le _ j).trans ((ht_nat_cast_le_log (he.trans hn)).trans (by rw [h_loc_1738]; linarith))
  have h_loc_1940 : (C (e : F) - X : F[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p : F[X] => p.coeff 1) h
    simp at this
  have number_field_polynomial_4 : (C (e : F) - X : F[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
  have key := prime_power_window_height_estimate hG (ι := Fin (𝓑.m + 1)) 𝓑.transcendental hg2 (by simp; omega)
    hH h_le_4751 h_le_1729 (fun l => 𝓑.dual l) (fun l => (hS.basis l).2)
    (fun l => C ((𝓑.table l b a).eval (e : F))) (fun l => (natDegree_C _).le.trans (by omega))
    (fun l j => (constant_coeff_height_bound _ j).trans (hei_113 hS l b a e)) (C (e : F) - X) h_loc_1940 number_field_polynomial_4 h_loc_13119
  have heq : reduced_period_entry 𝓑 e a b =
      (∑ l, aeval 𝓑.t (C ((𝓑.table l b a).eval (e : F))) * 𝓑.dual l) /
        aeval 𝓑.t (C (e : F) - X) := by
    simp [reduced_period_entry, aeval_C, mul_comm]
  rw [heq]
  exact key

private theorem limit_model_point_coordinate (hG : w_arith.V.EffectiveForm_1.Num_100 G) (hS : Sized_1 𝓑 P₀ y g H)
    (hq : ∀ j, Int_103 𝓑 y H (q j))
    (hg2 : 2 ≤ g) (j : 𝓑.sta_100) : SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H)) (standard_monomial_point_value 𝓑 q j) := by
  have hH : 0 ≤ H := siz_100 hS
  have hn : Fintype.card 𝓑.sta_100 ≤ g := hS.card_le
  have h_lt_325 : 0 ≤ Real.log ((g : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_le_4751 : 0 ≤ 2 * ((g : ℝ) ^ 3 * H + g * Real.log (g + 1)) := by positivity
  have hX : 2 * ((g : ℝ) ^ 3 * H + g * Real.log (g + 1)) ≤
      2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1) := by
    have : (2 * (g : ℝ)) * Real.log (g + 1) ≤ (2 * g ^ 2 + g + 2) * Real.log (g + 1) := by
      apply mul_le_mul_of_nonneg_right _ h_lt_325
      nlinarith
    nlinarith
  have key := prime_power_window_height_estimate hG (ι := 𝓑.sta_100) 𝓑.transcendental hg2 hn hH h_le_4751 hX
    (fun a => 𝓑.dual a.1) (fun a => (hS.basis a.1).2)
    (fun a => C (monomial_evaluation_matrix 𝓑 q a j) * X ^ (a.2 : ℕ))
    (fun a => (natDegree_C_mul_X_pow_le _ _).trans (by
      have := a.2.isLt
      have := hS.degree_le_card_standard_monomials a.1
      omega))
    (fun a i => (height_coeff_const_mul_pow _ _ _).trans (mat_112 hS hq a j))
    1 one_ne_zero (by simp)
    (fun i => by rw [coeff_one]; split_ifs <;> simpa using h_le_4751)
  have heq : standard_monomial_point_value 𝓑 q j = (∑ a, aeval 𝓑.t (C (monomial_evaluation_matrix 𝓑 q a j) *
      X ^ (a.2 : ℕ)) * 𝓑.dual a.1) / aeval 𝓑.t (1 : F[X]) := by
    simp [standard_monomial_point_value, Med_100.s, aeval_C, mul_assoc]
  rw [heq]
  exact key

private theorem limit_model_aux_coordinate (hG : w_arith.V.EffectiveForm_1.Num_100 G) (hS : Sized_1 𝓑 P₀ y g H)
    (hq : ∀ j, Int_103 𝓑 y H (q j))
    (hg2 : 2 ≤ g) (j : 𝓑.sta_100) : SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H)) (basis_point_coordinate 𝓑 q j) := by
  have hH : 0 ≤ H := siz_100 hS
  have hm : 𝓑.m + 1 ≤ g := per_101 hS
  have wed_100 : ∀ f, (f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual) →
      ht (value_1 (q j) f) ≤ H := fun f hf => ((hq j).2.2 f hf).2
  have key := prime_power_window_height_estimate hG (ι := Fin (𝓑.m + 1)) 𝓑.transcendental hg2 (by simp; omega) hH
    hH (height_le_genus_bound (by omega) hH) (fun l => 𝓑.ω l) (fun l => (hS.basis l).1)
    (fun l => C (value_1 (q j) (𝓑.dual l))) (fun l => (natDegree_C _).le.trans (by omega))
    (fun l i => (constant_coeff_height_bound _ i).trans (wed_100 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))))
    (X - C (value_1 (q j) 𝓑.t)) (X_sub_C_ne_zero _) (natDegree_X_sub_C _).le
    (fun i => (height_coeff_linear_factor _ i).trans (wed_100 _ (Or.inl rfl)))
  have heq : basis_point_coordinate 𝓑 q j = (∑ l, aeval 𝓑.t (C (value_1 (q j) (𝓑.dual l))) * 𝓑.ω l) /
      aeval 𝓑.t (X - C (value_1 (q j) 𝓑.t)) := by
    simp [basis_point_coordinate, aeval_C]
  rw [heq]
  exact key

private theorem degree_count_le_pow {n M g : ℕ} (hn : n ≤ g) (hM : M ≤ g) (hg : 1 ≤ g) :
    (1 + 2 * M + n + (n + 1) * (M * M)) + n * (1 + 2 * M + n + (n + 1) * (M * M)) + 2 * n +
      n * n + (n + 1) * n + 2 * (n + 1) ≤ (g + 2) ^ (g + 2) :=
  calc _ ≤ (1 + 2 * g + g + (g + 1) * (g * g)) + g * (1 + 2 * g + g + (g + 1) * (g * g)) + 2 * g +
        g * g + (g + 1) * g + 2 * (g + 1) := by gcongr
    _ = g ^ 4 + 2 * g ^ 3 + 6 * g ^ 2 + 9 * g + 3 := by ring
    _ ≤ (g + 2) ^ (g + 2) := weighted_ncard_le hg

end Cases

theorem finite_height_criterion : exists_bounded_period_point_family := by
  classical
  intro G hG F K _ _ _ _ 𝓑 P₀ y g H q hS hq hN
  have hm : 𝓑.m + 1 ≤ g := per_101 hS
  have hH : 0 ≤ H := siz_100 hS
  have hg1 : 1 ≤ g := by omega
  have hn : Fintype.card 𝓑.sta_100 ≤ g := hS.card_le
  have h_le_422 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h_loc_24451 : ((g : ℝ) + 2) ^ (g + 2) ≤ G g := by exact_mod_cast h_le_422
  have h_le_7478 : g + 1 ≤ G g := by
    calc g + 1 ≤ (g + 2) ^ 1 := by rw [pow_one]; omega
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := h_le_422
  have h_loc_9798 : (0 : ℝ) ≤ 1 + H := by linarith
  set n := Fintype.card 𝓑.sta_100 with h_arg_13580
  set L := Real.log ((g : ℝ) + 1) with hL
  have h_lt_325 : 0 ≤ L := Real.log_nonneg (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  let h_loc_6889 : Finset K := {𝓑.t}
  let h_loc_944 : Finset K := univ.image 𝓑.ω
  let h_loc_20577 : Finset K := univ.image 𝓑.dual
  let h_loc_5298 : Finset K := univ.image 𝓑.s
  let h_loc_23775 : Finset K := ((range (n + 1)) ×ˢ (univ : Finset (Fin (𝓑.m + 1) × Fin (𝓑.m + 1)))).image
      (fun p => reduced_period_entry 𝓑 p.1 p.2.1 p.2.2)
  let fs : Finset K := h_loc_6889 ∪ h_loc_944 ∪ h_loc_20577 ∪ h_loc_5298 ∪ h_loc_23775
  let derivation_bound_of_polynomial_system : Finset F := ((univ : Finset 𝓑.sta_100) ×ˢ fs).image (fun p => value_1 (q p.1) p.2)
  let exists_local_intertwiner : Finset F :=
    (univ : Finset (𝓑.sta_100 × 𝓑.sta_100)).image (fun p => monomial_evaluation_matrix 𝓑 q p.1 p.2)
  let diffs : Finset F := (range (n + 1) ×ˢ (univ : Finset 𝓑.sta_100)).image
    (fun p : ℕ × 𝓑.sta_100 => ((p.1 : F) - value_1 (q p.2) 𝓑.t)⁻¹)
  let prods : Finset F := (range (n + 1)).image (fun e : ℕ => ∏ j, ((e : F) - value_1 (q j) 𝓑.t))
  let h_loc_24880 : Finset F :=
    (range (n + 1)).image (fun e : ℕ => (∏ j, ((e : F) - value_1 (q j) 𝓑.t))⁻¹)
  let cs : Finset F := derivation_bound_of_polynomial_system ∪ exists_local_intertwiner ∪ diffs ∪ prods ∪ h_loc_24880
  let h_loc_16601 : Finset K := univ.image (standard_monomial_point_value 𝓑 q)
  let h_loc_4 : Finset K := univ.image (basis_point_coordinate 𝓑 q)
  let Γ : Finset K := fs ∪ h_loc_16601 ∪ h_loc_4 ∪ cs.image (algebraMap F K)
  have h_mem_871 : ∀ f ∈ fs, f = 𝓑.t ∨ (∃ l, f = 𝓑.ω l ∨ f = 𝓑.dual l) ∨ (∃ a, f = 𝓑.s a) ∨
      ∃ e ≤ n, ∃ a b, f = reduced_period_entry 𝓑 e a b := by
    intro f hf
    rcases mem_union.1 hf with hf | hF
    · rcases mem_union.1 hf with hf | hS'
      · rcases mem_union.1 hf with hf | hD
        · rcases mem_union.1 hf with hT | hW
          · exact Or.inl (mem_singleton.1 hT)
          · obtain ⟨l, -, rfl⟩ := mem_image.1 hW
            exact Or.inr (Or.inl ⟨l, Or.inl rfl⟩)
        · obtain ⟨l, -, rfl⟩ := mem_image.1 hD
          exact Or.inr (Or.inl ⟨l, Or.inr rfl⟩)
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hS'
        exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
    · obtain ⟨⟨e, a, b⟩, hp, rfl⟩ := mem_image.1 hF
      have he := mem_range.1 (mem_product.1 hp).1
      exact Or.inr (Or.inr (Or.inr ⟨e, by omega, a, b, rfl⟩))
  have hcs : ∀ c ∈ cs, per_100 𝓑 q c := by
    intro c hc
    rcases mem_union.1 hc with hc | hc
    · rcases mem_union.1 hc with hc | hc
      · rcases mem_union.1 hc with hc | hc
        · rcases mem_union.1 hc with hc | hc
          · obtain ⟨⟨j, f⟩, hp, rfl⟩ := mem_image.1 hc
            exact Or.inl ⟨j, f, h_mem_871 f (mem_product.1 hp).2, rfl⟩
          · obtain ⟨⟨a, j⟩, -, rfl⟩ := mem_image.1 hc
            exact Or.inr (Or.inl ⟨a, j, rfl⟩)
        · obtain ⟨⟨e, j⟩, hp, rfl⟩ := mem_image.1 hc
          have he := mem_range.1 (mem_product.1 hp).1
          exact Or.inr (Or.inr ⟨e, by omega, Or.inl ⟨j, rfl⟩⟩)
      · obtain ⟨e, he, rfl⟩ := mem_image.1 hc
        have he := mem_range.1 he
        exact Or.inr (Or.inr ⟨e, by omega, Or.inr (Or.inl rfl)⟩)
    · obtain ⟨e, he, rfl⟩ := mem_image.1 hc
      have he := mem_range.1 he
      exact Or.inr (Or.inr ⟨e, by omega, Or.inr (Or.inr rfl)⟩)
  have hconst : ∀ c ∈ cs, SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H)) (algebraMap F K c) := by
    intro c hc
    refine submodule_limit_model_mono_1 (limit_model_algebra_map 𝓑.t y c) (Nat.zero_le _) ?_
    calc ht c ≤ gen_105 g H := hei_111 hS hq hN (hcs c hc)
      _ ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := log_bound_le_pow hg1 hH
      _ ≤ G g * (1 + H) := by gcongr
  have hbasis : ∀ f, SubmoduleLimitModel F 𝓑.t y g H f → SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H)) f := by
    intro f hf
    refine submodule_limit_model_mono_1 hf (by omega) ?_
    have : (g : ℝ) + 1 ≤ G g := by exact_mod_cast h_le_7478
    nlinarith
  have hempty : g = 1 → IsEmpty 𝓑.sta_100 := by
    intro h1
    subst h1
    exact Fintype.card_eq_zero_iff.1 (sta_102 hS)
  have h_loc_10303 : ∀ f, (f = 𝓑.t ∨ (∃ l, f = 𝓑.ω l ∨ f = 𝓑.dual l) ∨ (∃ a, f = 𝓑.s a) ∨
      ∃ e ≤ n, ∃ a b, f = reduced_period_entry 𝓑 e a b) → f ∈ fs := by
    rintro f (rfl | ⟨l, rfl | rfl⟩ | ⟨a, rfl⟩ | ⟨e, he, a, b, rfl⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_singleton_self _))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_univ l)))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_univ l))))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ a)))
    · exact mem_union_right _ (mem_image.2 ⟨(e, a, b), mem_product.2 ⟨mem_range.2 (by omega),
        mem_univ _⟩, rfl⟩)
  have hcs' : ∀ c, per_100 𝓑 q c → c ∈ cs := by
    rintro c (⟨j, f, hf, rfl⟩ | ⟨a, j, rfl⟩ | ⟨e, he, ⟨j, rfl⟩ | rfl | rfl⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_image.2 ⟨(j, f), mem_product.2 ⟨mem_univ _, h_loc_10303 f hf⟩, rfl⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.2 ⟨(a, j), mem_univ _, rfl⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.2 ⟨(e, j), mem_product.2 ⟨mem_range.2 (by omega), mem_univ _⟩, rfl⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨e, mem_range.2 (by omega), rfl⟩))
    · exact mem_union_right _ (mem_image.2 ⟨e, mem_range.2 (by omega), rfl⟩)
  refine ⟨Γ, ?_, ?_, ?_, by omega⟩
  ·
    have c1 : Γ.card ≤ (fs ∪ h_loc_16601 ∪ h_loc_4).card + (cs.image (algebraMap F K)).card := card_union_le _ _
    have c2 : (fs ∪ h_loc_16601 ∪ h_loc_4).card ≤ (fs ∪ h_loc_16601).card + h_loc_4.card := card_union_le _ _
    have curve_point_vanishing_of_fiber_hypotheses : (fs ∪ h_loc_16601).card ≤ fs.card + h_loc_16601.card := card_union_le _ _
    have integer_ring_criterion_of_saturation : fs.card ≤ (h_loc_6889 ∪ h_loc_944 ∪ h_loc_20577 ∪ h_loc_5298).card + h_loc_23775.card := card_union_le _ _
    have curve_point_bound_of_auxiliary_bounds : (h_loc_6889 ∪ h_loc_944 ∪ h_loc_20577 ∪ h_loc_5298).card ≤ (h_loc_6889 ∪ h_loc_944 ∪ h_loc_20577).card + h_loc_5298.card := card_union_le _ _
    have valuation_extension_of_approximation : (h_loc_6889 ∪ h_loc_944 ∪ h_loc_20577).card ≤ (h_loc_6889 ∪ h_loc_944).card + h_loc_20577.card := card_union_le _ _
    have polynomial_reduction_of_finite_count : (h_loc_6889 ∪ h_loc_944).card ≤ h_loc_6889.card + h_loc_944.card := card_union_le _ _
    have polynomial_criterion_of_valuation_bounds : h_loc_6889.card = 1 := card_singleton _
    have polynomial_elimination_of_local_criteria : h_loc_944.card ≤ 𝓑.m + 1 := card_image_le.trans (by simp)
    have rational_representation_exists : h_loc_20577.card ≤ 𝓑.m + 1 := card_image_le.trans (by simp)
    have polynomial_degree_hypothesis_holds : h_loc_5298.card ≤ n := card_image_le.trans (by simp [h_arg_13580])
    have hle_128 : h_loc_23775.card ≤ (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1)) :=
      card_image_le.trans (by simp [card_product])
    have h_loc_5799 : h_loc_16601.card ≤ n := card_image_le.trans (by simp [h_arg_13580])
    have h_loc_23932 : h_loc_4.card ≤ n := card_image_le.trans (by simp [h_arg_13580])
    have h_loc_16221 : (cs.image (algebraMap F K)).card ≤ cs.card := card_image_le
    have h_loc_8892 : cs.card ≤ (derivation_bound_of_polynomial_system ∪ exists_local_intertwiner ∪ diffs ∪ prods).card + h_loc_24880.card := card_union_le _ _
    have h_loc_8604 : (derivation_bound_of_polynomial_system ∪ exists_local_intertwiner ∪ diffs ∪ prods).card ≤ (derivation_bound_of_polynomial_system ∪ exists_local_intertwiner ∪ diffs).card + prods.card :=
      card_union_le _ _
    have h_loc_717 : (derivation_bound_of_polynomial_system ∪ exists_local_intertwiner ∪ diffs).card ≤ (derivation_bound_of_polynomial_system ∪ exists_local_intertwiner).card + diffs.card := card_union_le _ _
    have h_loc_9214 : (derivation_bound_of_polynomial_system ∪ exists_local_intertwiner).card ≤ derivation_bound_of_polynomial_system.card + exists_local_intertwiner.card := card_union_le _ _
    have h_loc_21176 : derivation_bound_of_polynomial_system.card ≤ n * fs.card := card_image_le.trans (by simp [card_product, h_arg_13580])
    have h_loc_17239 : exists_local_intertwiner.card ≤ n * n := card_image_le.trans (by simp [h_arg_13580])
    have h_le_8657 : diffs.card ≤ (n + 1) * n := card_image_le.trans (by simp [card_product, h_arg_13580])
    have h_le_4294 : prods.card ≤ n + 1 := card_image_le.trans (by simp)
    have h_loc_3634 : h_loc_24880.card ≤ n + 1 := card_image_le.trans (by simp)
    have h_loc_14917 : derivation_bound_of_polynomial_system.card ≤ n * (1 + 2 * (𝓑.m + 1) + n + (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1))) :=
      h_loc_21176.trans (Nat.mul_le_mul_left _ (by omega))
    calc Γ.card ≤ (1 + 2 * (𝓑.m + 1) + n + (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1))) +
          n * (1 + 2 * (𝓑.m + 1) + n + (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1))) + 2 * n + n * n +
          (n + 1) * n + 2 * (n + 1) := by omega
      _ ≤ (g + 2) ^ (g + 2) := degree_count_le_pow hn hm hg1
      _ ≤ G g := h_le_422
  ·
    intro f hf
    have h_le_6187 : G g ≤ G (G g) := hG.1 (by omega)
    suffices h : SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H)) f from
      submodule_limit_model_mono_1 h h_le_6187 (by gcongr)
    have hGH : (0 : ℝ) ≤ G g * (1 + H) := mul_nonneg (Nat.cast_nonneg _) h_loc_9798
    rcases mem_union.1 hf with hf | hc
    · rcases mem_union.1 hf with hf | hk
      · rcases mem_union.1 hf with hf | hp
        · rcases mem_union.1 hf with hf | hF
          · rcases mem_union.1 hf with hf | hS'
            · rcases mem_union.1 hf with hf | hD
              · rcases mem_union.1 hf with hT | hW
                · rw [mem_singleton.1 hT]
                  exact submodule_limit_model_mono_1 (exists_submodule_limit_model_3 𝓑.t y) (by omega) hGH
                · obtain ⟨l, -, rfl⟩ := mem_image.1 hW
                  exact hbasis _ (hS.basis l).1
              · obtain ⟨l, -, rfl⟩ := mem_image.1 hD
                exact hbasis _ (hS.basis l).2
            · obtain ⟨a, -, rfl⟩ := mem_image.1 hS'
              rcases Nat.lt_or_ge g 2 with hg2 | hg2
              · exact ((hempty (by omega)).false a).elim
              · exact limit_model_standard_monomial hG hS hg2 a
          · obtain ⟨⟨e, a, b⟩, hp, rfl⟩ := mem_image.1 hF
            have he : e ≤ n := Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 hp).1)
            rcases Nat.lt_or_ge g 2 with hg2 | hg2
            · have h_loc_6483 : g = 1 := by omega
              subst h_loc_6483
              exact limit_model_linear_entry hG hS         he a b
            · exact limit_model_matrix_entry hG hS hg2 he a b
        · obtain ⟨j, -, rfl⟩ := mem_image.1 hp
          rcases Nat.lt_or_ge g 2 with hg2 | hg2
          · exact ((hempty (by omega)).false j).elim
          · exact limit_model_point_coordinate hG hS hq hg2 j
      · obtain ⟨j, -, rfl⟩ := mem_image.1 hk
        rcases Nat.lt_or_ge g 2 with hg2 | hg2
        · exact ((hempty (by omega)).false j).elim
        · exact limit_model_aux_coordinate hG hS hq hg2 j
    · obtain ⟨c, hc', rfl⟩ := mem_image.1 hc
      exact hconst c hc'
  ·
    have h_mem_2502 : ∀ f ∈ fs, f ∈ Γ := fun f h =>
      mem_union_left _ (mem_union_left _ (mem_union_left _ h))
    refine ⟨h_mem_2502 _ (h_loc_10303 _ (Or.inl rfl)),
      fun l => ⟨h_mem_2502 _ (h_loc_10303 _ (Or.inr (Or.inl ⟨l, Or.inl rfl⟩))),
      h_mem_2502 _ (h_loc_10303 _ (Or.inr (Or.inl ⟨l, Or.inr rfl⟩)))⟩,
      fun a => h_mem_2502 _ (h_loc_10303 _ (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))), fun j => ⟨?_, ?_⟩,
      fun e he a b => h_mem_2502 _ (h_loc_10303 _ (Or.inr (Or.inr (Or.inr ⟨e, he, a, b, rfl⟩)))),
      fun c hc => mem_union_right _ (mem_image_of_mem _ (hcs' c hc))⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_univ j))))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))

end Corollaries_1.Curves_1
