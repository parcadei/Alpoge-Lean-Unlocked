module
public import P.EffectiveFormBoundMono_M16063
public import P.Jump_M35996

public section

namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open Ari_102 NumberField Module AbcStatement_1 w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.FiniteIndexData w_arith.V.is_adapted_family MvPolynomial
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (GrowthDualityHypotheses)
open polynomial_index_data arithmetic_polynomial_family_1
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open Fintype (card)

private lemma height_div_le_2 {F : Type} [Field F] [NumberField F] (x y : F) :
    AbcStatement_1.ht (x / y) ≤ AbcStatement_1.ht x + AbcStatement_1.ht y := by
  have h := Height.logHeight₁_mul_le x y⁻¹
  rw [Height.logHeight₁_inv, ← div_eq_mul_inv] at h
  unfold AbcStatement_1.ht
  rw [← add_div]
  gcongr

private lemma log_ceil_exp_le {x : ℝ} (hx : 1 ≤ x) : Real.log ⌈Real.exp x⌉₊ ≤ 2 * x := by
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := (Real.exp_pos x).trans_le (Nat.le_ceil _)
  rw [Real.log_le_iff_le_exp hpos]
  have h2 : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hsq : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [two_mul, Real.exp_add]
  have hlt := Nat.ceil_lt_add_one (Real.exp_pos x).le
  nlinarith

private lemma iterated_growth_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) {g a b c : ℕ} (h : c + b + a ≤ g) :
    13 * a + 4 * a * b + c + 5 ≤ G (5 * g + 2) + 2 ∧ 2 * g + 2 * a + 6 ≤ G (5 * g + 2) + 2 ∧
      G (G (5 * g + 2) + 2) ≤ G^[99] g ∧
      2 * g * ((g + 1) * G (5 * g + 2) + 4 * g * g) ≤ G^[99] g := by
  have ten_101 := hG.2 (5 * g + 2)
  have hsq : (5 * g + 2 + 2) ^ 2 ≤ (5 * g + 2 + 2) ^ (5 * g + 2 + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hab : a * b ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨-, -, -, hmono, h_arg_3746, h_loc_102, -⟩ := polynomial_presentation_property G hG
  have up : ∀ {i j x}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij =>
    hx.trans (hmono _ _ g g hij le_rfl)
  have hg : ∀ i, g ≤ G^[i] g := fun i => up (i := 0) le_rfl (Nat.zero_le i)
  have hc : ∀ {m}, m ≤ 10 ^ 9 → ∀ i, 3 ≤ i → m ≤ G^[i] g := fun hm i hi => up (hm.trans (h_loc_102 g)) hi
  have h_le_4346 : 5 * g ≤ G^[4] g := (h_arg_3746 3 g 5 g (hc (by norm_num) 3 le_rfl) (hg 3)).2.1
  have hgm : 5 * g + 2 ≤ G^[5] g := (h_arg_3746 4 g _ 2 h_le_4346 (hc (by norm_num) 4 (by norm_num))).1
  have hX : G (5 * g + 2) ≤ G^[6] g := (h_arg_3746 5 g _ _ hgm hgm).2.2.2.2.2
  have hg₁ : G (5 * g + 2) + 2 ≤ G^[7] g := (h_arg_3746 6 g _ 2 hX (hc (by norm_num) 6 (by norm_num))).1
  have h_le_5576 : G (G (5 * g + 2) + 2) ≤ G^[8] g := (h_arg_3746 7 g _ _ hg₁ hg₁).2.2.2.2.2
  have hg1 : g + 1 ≤ G^[7] g := (h_arg_3746 6 g g 1 (hg 6) (hc (by norm_num) 6 (by norm_num))).1
  have h1 : (g + 1) * G (5 * g + 2) ≤ G^[8] g := (h_arg_3746 7 g _ _ hg1 (up hX (by norm_num))).2.1
  have h4 : 4 * g ≤ G^[7] g := (h_arg_3746 6 g 4 g (hc (by norm_num) 6 (by norm_num)) (hg 6)).2.1
  have h_le_1744 : 4 * g * g ≤ G^[8] g := (h_arg_3746 7 g _ _ h4 (hg 7)).2.1
  have hs : (g + 1) * G (5 * g + 2) + 4 * g * g ≤ G^[9] g := (h_arg_3746 8 g _ _ h1 h_le_1744).1
  have h2 : 2 * g ≤ G^[9] g :=
    up ((h_arg_3746 6 g 2 g (hc (by norm_num) 6 (by norm_num)) (hg 6)).2.1) (by norm_num)
  exact ⟨by nlinarith, by nlinarith, up h_le_5576 (by norm_num),
    up (h_arg_3746 9 g _ _ h2 hs).2.1 (by norm_num)⟩

private lemma number_field_coordinate_estimate {G : ℕ → ℕ} (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (merge : place_selection_height_inequality G) {ζ φ : Type}
    [Fintype ζ] [Fintype φ] {g : ℕ} (hcard : card ζ + card φ ≤ g) {F : Type} [Field F]
    [NumberField F] (hd : finrank ℚ F ≤ g) {J r : ℝ} {z : φ → ζ → F} {β : φ → F}
    {a : InfinitePlace F → φ} {b : FinitePlace F → φ} (hr : number_field_log_bound F ≤ r) (h_mem_1104 : r ≤ J)
    (hz : ∀ f i, AbcStatement_1.ht (z f i) ≤ g * J) (hβ : ∀ f, β f ≠ 0 ∧ AbcStatement_1.ht (β f) ≤ g * J)
    (hfin : ∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1)
    (hinf : ∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ Real.exp r) :
    ∃ N ≤ G (5 * g + 2), ∃ (n : φ × Bool → Bool → 𝓞 F) (w : φ × Bool → Bool → ζ → 𝓞 F)
      (y c : φ × Bool → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ lie_hom_of_commutator (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f.1 i ∧ lie_hom_of_commutator (w f s i) ≤ ν + 2 * r) ∧
      (∀ f, lie_hom_of_commutator (y f) ≤ ν' ∧ lie_hom_of_commutator (c f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ lie_hom_of_commutator U ≤ N * J ∧
      M ≠ 0 ∧ lie_hom_of_commutator M ≤ N * number_field_log_bound F ∧ lie_hom_of_commutator μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ (2 * g) / β f.1 ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ (2 * g) / β f.1 =
        U * (∑ f, (c f : F) * n f false ^ (2 * g) / β f.1 +
          μ * ∑ f, (y f : F) * n f true ^ (2 * g) / β f.1) ∧
      finrank ℚ F * (ν' + 2 * g * ν) + place_selection_height β a b ≤ derivation_finset_prod (Algebra.norm ℤ U) + N * number_field_log_bound F := by
  obtain ⟨hD1, hlh⟩ := exists_bihomogeneous_coordinates F
  have hr1 : 1 ≤ r := hD1.trans hr
  set q : ℕ := ⌈Real.exp r⌉₊
  have hq : Real.exp r ≤ q := Nat.le_ceil _
  have tan_101 : (0 : ℝ) < q := (Real.exp_pos _).trans_le hq
  have h_loc_7635 : lie_hom_of_commutator (q : 𝓞 F) ≤ 2 * r := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hint⟩ := hlh 0 0
    have h := hint q
    rw [Int.cast_natCast] at h
    rw [h, w_arith.derivation_finset_prod, Int.cast_natCast, abs_of_nonneg tan_101.le, max_eq_right (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))]
    exact log_ceil_exp_le hr1
  have h_loc_8284 : AbcStatement_1.ht (q : F) ≤ 2 * r := by
    obtain ⟨-, -, -, -, -, h_loc_19600, -⟩ := hlh (q : 𝓞 F) 0
    simpa using h_loc_19600.trans h_loc_7635
  let z' : φ × Bool → ζ → F := fun f i => if f.2 then z f.1 i / q else z f.1 i
  have hz' : ∀ f i, AbcStatement_1.ht (z' f i) ≤ ((g : ℝ) + 2) * J := by
    rintro ⟨f, _ | _⟩ i
    · simp only [z', Bool.false_eq_true, ↓reduceIte]
      nlinarith [hz f i]
    · simp only [z', ↓reduceIte]
      nlinarith [height_div_le_2 (z f i) q, hz f i]
  have ha' : ∀ (v : InfinitePlace F) i, v (z' (a v, true) i) ≤ 1 := by
    intro v i
    simp only [z', ↓reduceIte, map_div₀, InfinitePlace.map_natCast]
    exact (div_le_one tan_101).mpr ((hinf v i).trans hq)
  have hb' : ∀ (w : FinitePlace F) i, w (z' (b w, false) i) ≤ 1 := by
    simpa [z'] using hfin
  have h_le_5845 : card ζ + card (φ × Bool) + finrank ℚ F + 2 * g ≤ 5 * g + 2 := by
    rw [Fintype.card_prod, Fintype.card_bool]
    omega
  have h_loc_15807 : (g : ℝ) + 2 ≤ ((5 * g + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  obtain ⟨N, h_le_6503, hN⟩ := merge ζ (φ × Bool) _ (2 * g) _ _ h_le_5845 h_loc_15807
  obtain ⟨n, w, y, c, U, M, μ, ν, ν', hn, hyc, hν, hν', -, h_le_8002, hM, h_le_912, h_loc_14564, hΘ, hrel, h_loc_11950⟩ :=
    hN F rfl J z' (fun f => β f.1) (fun v => (a v, true)) (fun w => (b w, false))
      (hr.trans h_mem_1104) hz' (fun f => ⟨(hβ f.1).1, (hβ f.1).2.trans (by nlinarith)⟩) hb' ha'
  let w' : φ × Bool → Bool → ζ → 𝓞 F := fun f s i => if f.2 then (q : 𝓞 F) * w f s i else w f s i
  have hw' : ∀ f s i, (w' f s i : F) = n f s * z f.1 i ∧ lie_hom_of_commutator (w' f s i) ≤ ν + 2 * r := by
    rintro ⟨f, _ | _⟩ s i
    · refine ⟨by simpa [w', z'] using ((hn (f, false) s).2.2 i).1, ?_⟩
      simp only [w', Bool.false_eq_true, ↓reduceIte]
      linarith [((hn (f, false) s).2.2 i).2]
    · have h : (w (f, true) s i : F) = n (f, true) s * (z f i / q) := ((hn (f, true) s).2.2 i).1
      have hq' : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast tan_101.ne')
      refine ⟨?_, ?_⟩
      · calc ((w' (f, true) s i : 𝓞 F) : F) = (q : F) * (w (f, true) s i : F) := by
              simp only [w', ↓reduceIte]
              push_cast
              ring
          _ = _ := by rw [h]; field_simp
      · simp only [w', ↓reduceIte]
        linarith [(hlh (q : 𝓞 F) (w (f, true) s i)).1, ((hn (f, true) s).2.2 i).2]
  refine ⟨N, h_le_6503, n, w', y, c, U, M, μ, ν, ν', fun f s => ⟨(hn f s).1, (hn f s).2.1,
    fun i => hw' f s i⟩, hyc, hν, hν', h_le_8002, hM, h_le_912, h_loc_14564, hΘ, hrel, ?_⟩
  have horder : w_arith.V.place_selection_height (fun f => β f.1) (fun v => (a v, true)) (fun w => (b w, false)) =
      place_selection_height β a b := rfl
  rw [horder] at h_loc_11950
  push_cast at h_loc_11950
  exact h_loc_11950

private lemma mul_lt_of_auxiliary_parameter_bounds {g d N X E J r L O P γ ν ν' g₁ : ℝ} (hg : 0 ≤ g) (hd : d ≤ g)
    (lie_103 : 0 ≤ N) (hNX : N ≤ X) (coefficient_norm_4 : 1 ≤ L) (hLr : L ≤ r) (h_loc_23715 : E * r = J)
    (hT : 2 * g * ((g + 1) * X + 4 * g * g) ≤ E) (hg₁ : 2 * g ≤ g₁) (h_loc_16021 : 0 < J)
    (h_arg_12870 : γ * J = N * L + ν' + 2 * g * (ν + 2 * r)) (hP : P < d * γ * J + J / g₁)
    (h_loc_11950 : d * (ν' + 2 * g * ν) + O ≤ P + N * L) : g * O < J := by
  have h_ne_94 : d * γ * J = d * (N * L + ν' + 2 * g * (ν + 2 * r)) := by rw [mul_assoc, h_arg_12870]
  have hO : O < (d + 1) * N * L + 4 * d * g * r + J / g₁ := by linarith
  rcases hg.eq_or_lt with hg0 | h_lt_593
  · rw [← hg0, zero_mul]
    exact h_loc_16021
  have h_lt_664 : 0 < g₁ := by linarith
  have h1 : (d + 1) * N * L ≤ (g + 1) * X * r :=
    mul_le_mul (mul_le_mul (by linarith) hNX lie_103 (by linarith)) hLr (by linarith) (by nlinarith)
  have h2 : 4 * d * g * r ≤ 4 * g * g * r := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have h3 : g * (J / g₁) ≤ J / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ h_lt_664 two_pos]
    nlinarith
  have h4 := mul_le_mul_of_nonneg_right hT (by linarith : (0 : ℝ) ≤ r)
  rw [h_loc_23715] at h4
  have h5 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) h_lt_593.le
  calc g * O < g * ((d + 1) * N * L + 4 * d * g * r + J / g₁) := mul_lt_mul_of_pos_left hO h_lt_593
    _ ≤ J := by linarith

theorem number_field_polynomial_condition_208 : arithmetic_polynomial_growth_1 := by
  intro exists_bihomogeneous_coordinates growth_duality_hypotheses_of_size_bounds G G' hL merge filtration_pairing ι ζ φ _ _ _ S z β g hcard hS h_loc_17562 F _ _ hd J t a b blo_104
    house_zero_2 hz hβ hfin hinf
  obtain ⟨hsize, hnum, h_le_5576, h_le_3117⟩ := iterated_growth_bounds_1 hL.1 (a := card φ) (b := card ζ)
    (c := card ι) (by omega)
  obtain ⟨hD1, hlh⟩ := exists_bihomogeneous_coordinates F
  have number_field_polynomial_4 : (1 : ℝ) ≤ G' g := by
    obtain ⟨hlt, -, -, hmono, -⟩ := polynomial_presentation_property G hL.1
    have h1 : G^[1] g ≤ G^[99] g := hmono 1 99 g g (by norm_num) le_rfl
    have h2 := hlt g
    simp only [Function.iterate_one] at h1
    exact_mod_cast (show 1 ≤ G' g by have := hL.2 g; omega)
  have h_loc_1940 : (0 : ℝ) < G' g := by linarith
  have h_loc_16021 : 0 < J := by nlinarith
  obtain ⟨r, h_arg_1849⟩ : ∃ r : ℝ, r = J / G' g := ⟨_, rfl⟩
  have h_loc_23715 : (G' g : ℝ) * r = J := by rw [h_arg_1849, mul_div_cancel₀ _ h_loc_1940.ne']
  have hr : number_field_log_bound F ≤ r := by rw [h_arg_1849, le_div_iff₀ h_loc_1940]; linarith
  have h_mem_1104 : r ≤ J := by nlinarith
  have h_loc_22637 : ∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp r := by
    intro v i
    by_cases h0 : v (t (z (a v) i)) = 0
    · rw [h0]
      exact (Real.exp_pos r).le
    · have exh_100 : Real.log (v (t (z (a v) i))) ≤ r := by
        rw [h_arg_1849, le_div_iff₀ h_loc_1940]
        linarith [hinf v i]
      calc _ ≤ |v (t (z (a v) i))| := le_abs_self _
        _ = Real.exp (Real.log _) := (Real.exp_log_eq_abs h0).symm
        _ ≤ Real.exp r := Real.exp_le_exp.2 exh_100
  obtain ⟨N, h_le_6503, n, w, y, c, U, M, μ, ν, ν', hn, hyc, hν, hν', h_le_8002, hM, h_le_912, h_loc_14564, hΘ, hrel,
    h_loc_11950⟩ := number_field_coordinate_estimate exists_bihomogeneous_coordinates merge (by omega) hd hr h_mem_1104 hz hβ hfin h_loc_22637
  let x : polynomial_index_data ζ φ → 𝓞 F := Sum.elim (fun q => n q.1 q.2) <|
    Sum.elim (fun q => w q.1 q.2.1 q.2.2) <| Sum.elim y <| Sum.elim c ![U, M, μ]
  have hzero' := integral_coordinate_polynomial_relation (S := S) (z := z) (A := 2 * g) house_zero_2 (fun f => (hβ f).1)
    (fun f s => (hn f s).1) (fun f s i => ((hn f s).2.2 i).1) hM rfl hΘ hrel
  have hNX : (N : ℝ) ≤ G (5 * g + 2) := by exact_mod_cast h_le_6503
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hxs : ∀ l, lie_hom_of_commutator (x l) ≤ ((G (5 * g + 2) + 2 : ℕ) : ℝ) * J := by
    have h_loc_8441 : (N : ℝ) * number_field_log_bound F ≤ N * J := mul_le_mul_of_nonneg_left (hr.trans h_mem_1104) lie_103
    have h_loc_15676 : (N : ℝ) * J + 2 * J ≤ ((G (5 * g + 2) + 2 : ℕ) : ℝ) * J := by
      push_cast
      nlinarith
    rintro (⟨f, s⟩ | ⟨f, s, i⟩ | f | f | j)
    · exact ((hn f s).2.1.trans hν).trans (by linarith)
    · exact ((hn f s).2.2 i).2.trans (by linarith)
    · exact ((hyc f).1.trans hν').trans (by linarith)
    · exact (hyc f).2.trans (by linarith)
    · fin_cases j
      · exact h_le_8002.trans (by linarith)
      · exact h_le_912.trans (by linarith)
      · exact h_loc_14564.trans (by linarith)
  let τ : polynomial_index_data ζ φ → ℝ := fun l => lie_hom_of_commutator (x l) / J
  set γ : ℝ := (N * number_field_log_bound F + ν' + 2 * g * (ν + 2 * r)) / J with hγ
  have h_loc_2456 := weighted_polynomial_growth_bound (S := S) (z := z) (β := β) (k' := G (5 * g + 2) + 2)
    (τ := τ) (s := (ν + 2 * r) / J) (γ := γ) growth_duality_hypotheses_of_size_bounds h_loc_17562 (by omega) (fun f => ⟨?_, fun i => ?_⟩)
    (fun f => ?_)
  rotate_left
  · exact div_le_div_of_nonneg_right ((hn f true).2.1.trans (by linarith)) h_loc_16021.le
  · exact div_le_div_of_nonneg_right ((hn f true).2.2 i).2 h_loc_16021.le
  · have key : lie_hom_of_commutator M + lie_hom_of_commutator (y f) + 2 * g * (ν + 2 * r) ≤ N * number_field_log_bound F + ν' + 2 * g * (ν + 2 * r) := by
      linarith [(hyc f).1]
    calc lie_hom_of_commutator M / J + lie_hom_of_commutator (y f) / J + 2 * (g : ℕ) * ((ν + 2 * r) / J)
        = (lie_hom_of_commutator M + lie_hom_of_commutator (y f) + 2 * g * (ν + 2 * r)) / J := by ring
      _ ≤ γ := div_le_div_of_nonneg_right key h_loc_16021.le
  obtain ⟨f₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hΘ
  have h_loc_5653 : 0 ≤ ν := (hlh _ 0).2.2.2.1.trans (hn f₀ true).2.1
  have h_le_7619 : 0 ≤ ν' := (hlh _ 0).2.2.2.1.trans (hyc f₀).1
  have h_ne_zero_669 : 0 ≤ γ := by
    have : 0 ≤ (N : ℝ) * number_field_log_bound F := mul_nonneg lie_103 (by linarith)
    exact div_nonneg (add_nonneg (add_nonneg this h_le_7619) (mul_nonneg (by positivity)
      (by linarith))) h_loc_16021.le
  have h_loc_21509 : ((G (G (5 * g + 2) + 2) : ℕ) : ℝ) * number_field_log_bound F ≤ J :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_5576.trans (hL.2 g)) (by linarith)).trans blo_104
  have hU : derivation_finset_prod (Algebra.norm ℤ U) < _ := filtration_pairing (polynomial_index_data ζ φ) (arithmetic_polynomial_family_1 ι φ)
    (bounded_arithmetic_polynomials S z β (2 * g)) polynomial_index_rightmost_zero (G (5 * g + 2) + 2) (by rw [polynomial_index_cardinality]; exact hsize)
    (auxiliary_polynomial_size_bound hS (by omega) (by rw [Fintype.card_prod, Fintype.card_bool]; omega))
    F (by omega) J γ x _ τ h_loc_21509 hzero'
    (fun l => ⟨by rw [div_mul_cancel₀ _ h_loc_16021.ne'], by rw [div_le_iff₀ h_loc_16021]; exact hxs l⟩) h_ne_zero_669 h_loc_2456
  have hT : ((2 * g * ((g + 1) * G (5 * g + 2) + 4 * g * g) : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast h_le_3117.trans (hL.2 g)
  push_cast at hT
  refine mul_lt_of_auxiliary_parameter_bounds (Nat.cast_nonneg g) (by exact_mod_cast hd) lie_103 hNX hD1 hr h_loc_23715 hT
    (g₁ := ((G (5 * g + 2) + 2 : ℕ) : ℝ)) (γ := γ) (P := derivation_finset_prod (Algebra.norm ℤ U))
    (by exact_mod_cast (show 2 * g ≤ G (5 * g + 2) + 2 by omega)) h_loc_16021
    (by rw [hγ, div_mul_cancel₀ _ h_loc_16021.ne']) (by rw [add_mul, one_div_mul_eq_div] at hU; exact hU)
    h_loc_11950

end w_arith.scalar_extension_condition_1.EffectiveForm_1
