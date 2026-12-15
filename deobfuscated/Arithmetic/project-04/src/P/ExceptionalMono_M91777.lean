module
public import P.PoleBoundData_M68380
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.ArithmeticPolynomials_1
open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1

theorem exceptional_mono_1 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  exact ⟨H, h0, effective_form_bound_mono h hb, hz⟩

theorem quot_of_size_mono {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : Quo_100 g w x) : Quo_100 g' w x := by
  obtain ⟨a, b, ha, hb, eva_108, heq⟩ := hx
  exact ⟨a, b, effective_form_bound_mono h ha, effective_form_bound_mono h hb, eva_108, heq⟩

theorem pair_bound_mono {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : height_index_condition g P T) : height_index_condition g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => exceptional_mono_1 h (hP.2.2.1 b),
    fun j => effective_form_bound_mono h (hP.2.2.2 j)⟩

theorem height_pair_condition_mono {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {m k N : ℕ} {f : Fin N → P.K} (hf : height_pair_condition_1 g P T m k f) : height_pair_condition_1 g' P T m k f :=
  ⟨pair_bound_mono h hf.1, hf.2.1.trans h, fun i => quot_of_size_mono h (hf.2.2 i)⟩

theorem matrix_norm_convexity_mono {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    (hf : MatrixNormConvexity g P m k f) : MatrixNormConvexity g' P m k f := by
  obtain ⟨t, ht, u, hu, hfr⟩ := hf
  exact ⟨t, ht.trans h, u, fun l => quot_of_size_mono h (hu l), hfr⟩

theorem quot_of_size_div_of_common_denom {g : ℕ} {τ K : Type} [Field K] {w : τ → K} {J : K} (blo_104 : J ≠ 0) {m N : ℕ}
    {f : Fin N → K} (hf : ∀ i, Quo_100 g w (f i / J ^ m)) (i j : Fin N) :
    Quo_100 (2 * g) w (f i / f j) := by
  by_cases h0 : f j = 0
  · refine ⟨0, 1, bounded_zero_1 _, ?_, by simp, by simp [h0]⟩
    have h1 : (1 : ℤ).natAbs ≤ 2 ^ (2 * g) := by simpa using Nat.one_le_two_pow
    simpa using bounded_int_const (σ := τ) h1
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := hf i
  obtain ⟨a', b', ha', hb', h_loc_513, hab'⟩ := hf j
  have h_mem_2078 : J ^ m ≠ 0 := pow_ne_zero _ blo_104
  have h_loc_12293 : aeval w a' ≠ 0 := by rw [← hab']; exact mul_ne_zero h_loc_513 (div_ne_zero h0 h_mem_2078)
  refine ⟨a * b', b * a', ?_, ?_, by simp [analytic_polynomial_condition_of_special_linear, h_loc_12293], ?_⟩
  · rw [two_mul]; exact mv_polynomial_mul_bounded_add ha hb'
  · rw [two_mul]; exact mv_polynomial_mul_bounded_add hb ha'
  simp only [map_mul, ← hab, ← hab']
  field_simp

theorem prime_power_window_sq {G : ℕ → ℕ} (hG : Num_100 G) (x : ℕ) : 4 * x ^ 2 + 4 ≤ G x := by
  have h1 : x < (x + 2) ^ x := Nat.lt_pow_self (by omega)
  have h2 : (x + 2) ^ (x + 2) = (x + 2) ^ x * (x + 2) ^ 2 := pow_add _ _ _
  have h3 : 4 * x ^ 2 + 4 ≤ (x + 2) ^ (x + 2) := by rw [h2]; nlinarith
  exact h3.trans (hG.2 x)

theorem three_mul_le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (x : ℕ) : 3 * x ≤ G x := by
  have := prime_power_window_sq hG x
  nlinarith

theorem large_degree_power_bounds {G G' : ℕ → ℕ} (hL : Lift G G') {g d m g' : ℕ} (hm : m ≤ g)
    (hg' : g' + 1 = 2 * G (2 * g)) :
    G (2 * g) ≤ G' g ∧ G g' ≤ G' g ∧ G (2 * g) ≤ G' (g + d) ∧ G (g' + d) ≤ G' (g + d) ∧
      2 * G (2 * g) * m ≤ G' g ∧ 2 * G (2 * g) * (1 + G (g' + d)) ≤ G' (g + d) := by
  have hG := hL.1
  have mono := hG.1
  have matrix_submodule_bound_combined := three_mul_le_prime_power_window hG
  have up : ∀ k j b, G^[k] b ≤ G^[k + j] b := fun k j b => by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [← add_assoc, Function.iterate_succ_apply']
      exact ih.trans ((matrix_submodule_bound_combined _).trans' (by omega))
  have lift : ∀ k ≤ 99, ∀ b, G^[k] b ≤ G' b := fun k hk b =>
    ((up k (99 - k) b).trans_eq (by rw [Nat.add_sub_cancel' hk])).trans (hL.2 b)
  set c := g + d
  set A := G (2 * g)
  have hA2 : 2 * g ≤ A := (matrix_submodule_bound_combined _).trans' (by omega)
  have hgA : 2 * g ≤ G g := (matrix_submodule_bound_combined g).trans' (by omega)
  have combine_polynomial_atlases : 2 * c ≤ G c := (matrix_submodule_bound_combined c).trans' (by omega)
  have h_le_7766 : A ≤ G (G g) := mono hgA
  have h_le_5356 : A ≤ G (G c) := mono (by omega)
  have h_mem_2327 : g' ≤ 2 * A := by omega
  have e1 : A ≤ G' g := h_le_7766.trans (lift 2 (by norm_num) g)
  have e2 : G g' ≤ G' g := by
    have : g' ≤ G (G (G g)) := by have := matrix_submodule_bound_combined A; have := mono h_le_7766; omega
    exact (mono this).trans (lift 4 (by norm_num) g)
  have spe_100 : A ≤ G' c := h_le_5356.trans (lift 2 (by norm_num) c)
  have h_le_4617 : c ≤ G (G c) := by have := matrix_submodule_bound_combined (G c); omega
  have hB : g' + d ≤ G (G (G c)) := by have := matrix_submodule_bound_combined (G (G c)); omega
  have finite_prime_condition_of_max_valuation_diff : G (g' + d) ≤ G' c := (mono hB).trans (lift 4 (by norm_num) c)
  have integral_polynomial_hypothesis_of_aux_conditions : 2 * A * m ≤ G' g := by
    have h_le_8298 : m ≤ A := by omega
    have h1 : 2 * A * m ≤ G A := by have := prime_power_window_sq hG A; nlinarith
    have h2 : G A ≤ G (G (G g)) := mono h_le_7766
    exact h1.trans (h2.trans (lift 3 (by norm_num) g))
  have eval_zero_combination_eq_sq : 2 * A * (1 + G (g' + d)) ≤ G' c := by
    set x := G (G (G (G c)))
    have h_loc_11024 : G (g' + d) ≤ x := mono hB
    have hAx : A ≤ x := by have := matrix_submodule_bound_combined (G (G (G c))); have := matrix_submodule_bound_combined (G (G c)); omega
    have h1 : 2 * A * (1 + G (g' + d)) ≤ G x := by have := prime_power_window_sq hG x; nlinarith
    exact h1.trans (lift 5 (by norm_num) c)
  exact ⟨e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq⟩

end w_arith.NumberFieldProjectiveHeights.ArithmeticPolynomials_1
