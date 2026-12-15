import P.ResidueBasisLifts_M39371
import P.Place_M37035
import P.BombieriLangHeightConjectureHolds_M88644

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open MvPolynomial NumberField Height Module Real w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition DenseRationalPlaceSystem

private theorem window_linear_and_square_le {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b + b + 2 ≤ G b ∧ b * b ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  constructor <;> nlinarith

private theorem factorial_le_prime_power_window_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b.factorial ≤ G b :=
  (Nat.factorial_le_pow b).trans ((Nat.pow_le_pow_left (by omega) b).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)))

private theorem kernel_generator_bound {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99) (s : ℕ) : G^[k] s ≤ G' s :=
  (hL.1.1.monotone_iterate_of_le_map (by have := window_linear_and_square_le hL.1 s; omega) hk).trans (hL.2 s)

private theorem alg_111 {g g' : ℕ} {ι K : Type} [CommRing K] {y : ι → K} {x : K} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem differential_coordinate_criterion {n : ℕ} {X : Mie_100 n} {E : Type} [Field E] {z : AbsoluteValueExtensionPoint X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.DifferentialCoordinateSystem z e') : X.DifferentialCoordinateSystem z e :=
  fun f hf => hz f (alg_111 h hf)

private theorem invariant_siegel_family_mono_2 {n r : ℕ} {X : Mie_100 n} {s s' : ℕ} {e : Fin r → X.K} (h : s ≤ s') (he : X.Inv_100 s e) :
    X.Inv_100 s' e :=
  ⟨he.1.trans h, fun i => alg_111 h (he.2 i)⟩

private theorem over_mono {n : ℕ} {X : Mie_100 n} {F E : Type} [Field F] [Field E] [Algebra F E] {z : AbsoluteValueExtensionPoint X.K E}
    {s s' : ℕ} (h : s ≤ s') (hz : X.Over z F s) : X.Over z F s' := by
  obtain ⟨hn, hτ, r, w, hw, hgen, hadj⟩ := hz
  exact ⟨hn.trans h, hτ, r, w, invariant_siegel_family_mono_2 h hw, hgen, hadj⟩

private theorem polynomial_direction_transfer {n : ℕ} {X : Mie_100 n} {F E : Type} [Field F] [Field E] [Algebra F E] {z : AbsoluteValueExtensionPoint X.K E}
    {s s' : ℕ} (h : s ≤ s') (hz : X.Over z F s) : polynomial_direction_condition_1 s' X.τ := by
  obtain ⟨hn, -, r, w, ⟨hr, hw⟩, hgen, -⟩ := hz
  exact ⟨X.basis.1, hn.trans h, r, hr.trans h, w, fun l => alg_111 h (hw l), hgen⟩

private theorem etale_solution_mono_1 {n : ℕ} {X : Mie_100 n} {E : Type} [Field E] [NumberField E]
    {P : ∀ {r : ℕ}, (Fin r → X.K) → ℕ → X.K → Prop} {val : X.K → E} {w : Place_1 E} {s s' m : ℕ} {b : X.K}
    (h : s ≤ s') (hb : X.EtaleSolution P val w s m b) : X.EtaleSolution P val w s' m b := by
  obtain ⟨analytic_polynomial_condition_of_special_linear, hbs, r, t, ht, hlo_166, hP⟩ := hb
  exact ⟨analytic_polynomial_condition_of_special_linear, alg_111 h hbs, r, t, invariant_siegel_family_mono_2 h ht, hlo_166, hP⟩

private theorem local_vojta_condition_mono {n : ℕ} {X : Mie_100 n} {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E]
    {z : AbsoluteValueExtensionPoint X.K E} {v : FinitePlace E} {s s' m : ℕ} {b : X.K} (h : s ≤ s') (hb : X.local_vojta_condition z F v s m b) :
    X.local_vojta_condition z F v s' m b := by
  obtain ⟨Y, ι, r, w, b', hι, hw, hgen, h_loc_19963, hb', hat⟩ := hb
  exact ⟨Y, ι, r, w, b', hι, invariant_siegel_family_mono_2 h hw, hgen, h_loc_19963, hb', etale_solution_mono_1 h hat⟩

private theorem algebraic_size_of_local_vojta (hM : valuation_extension_property_3) {n : ℕ} {X : Mie_100 n} {F E : Type} [Field F] [Field E]
    [NumberField E] [Algebra F E] {z : AbsoluteValueExtensionPoint X.K E} {v : FinitePlace E} {s m : ℕ} {b : X.K}
    (hb : X.local_vojta_condition z F v s m b) : Alg_102 s X.τ b := by
  obtain ⟨Y, ι, -, -, b', hι, -, -, -, rfl, hat⟩ := hb
  exact (((hM n X).1 Y ι hι).2.2.1 s b').2 hat.2.1

private theorem point_growth_bound {n : ℕ} (X : Mie_100 n) (l : Fin n) : Alg_102 2 X.τ (X.τ l) := by
  have hX : ∀ i, Bounded_1 1 (MvPolynomial.X i : MvPolynomial (Option (Fin n)) ℤ) :=
    (bombieri_lang_height_conjecture_holds_1 (Option (Fin n)) (Option (Fin n)) 1 1 0 0).2.2.1
  have hneg := (bombieri_lang_height_conjecture_holds_1 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X (some l)) 0).2.2.2.2.1 (hX _)
  have hsum := (bombieri_lang_height_conjecture_holds_1 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X none)
    (-MvPolynomial.X (some l))).2.2.2.2.2.1 (hX none) hneg
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some l), ?_, by rw [sub_eq_add_neg]; exact hsum, by simp⟩
  exact sub_ne_zero.mpr ((MvPolynomial.X_injective (R := ℤ)).ne (by simp))

private theorem place_norm_map_one {E : Type} [Field E] [NumberField E] (w : Place_1 E) : w.norm 1 = 1 := by
  cases w <;> simp [Place_1.norm]

private theorem lie_word_height_nonneg (hP : AbsoluteValueExtensionLaws) {n : ℕ} {X : Mie_100 n} {E : Type} [Field E] [NumberField E]
    (z : AbsoluteValueExtensionPoint X.K E) : 0 ≤ X.height_1 z := by
  have hx1 : (Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E) ≠ 0 := fun h => by
    have := congrFun h 0
    simp at this
  unfold Mie_100.height_1
  rw [(hP E).2.2.2.2 (Fin (n + 1)) _ hx1]
  refine finsum_nonneg fun w => Real.log_nonneg ?_
  have h0 : w.norm ((Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E) 0) = 1 := by simp [place_norm_map_one]
  exact h0 ▸ le_ciSup (f := fun i => w.norm ((Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E) i))
    (Set.finite_range _).bddAbove 0

private theorem log_norm_coordinate_bound {n : ℕ} {X : Mie_100 n} {E : Type} [Field E] [NumberField E] {z : AbsoluteValueExtensionPoint X.K E} {w : Place_1 E}
    {m : ℕ} {b : X.K} {c : ℝ} (hc0 : 0 ≤ c) (hb : log (w.norm (z.val b)) ≤ c)
    (hτ : ∀ l, log (w.norm (z.val (X.τ l))) ≤ c) : 0 ≤ X.evaluation_at_injective_places z w m b ∧ X.evaluation_at_injective_places z w m b ≤ (1 + 2 * m * n) * c := by
  have hpos : ∀ x : ℝ, log x ≤ c → log⁺ x ≤ c := fun x hx => by
    rw [Real.posLog_def]
    exact max_le hc0 hx
  have h2 : ∑ l, log⁺ (w.norm (z.val (X.τ l))) ≤ n * c := by
    calc _ ≤ ∑ _l : Fin n, c := Finset.sum_le_sum fun l _ => hpos _ (hτ l)
      _ = n * c := by simp
  have h3 : 0 ≤ ∑ l, log⁺ (w.norm (z.val (X.τ l))) := Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
  have h1 := hpos _ hb
  have hm : (0 : ℝ) ≤ 2 * m := by positivity
  unfold Mie_100.evaluation_at_injective_places
  constructor
  · have := mul_nonneg hm h3
    linarith [Real.posLog_nonneg (x := w.norm (z.val b))]
  · have := mul_le_mul_of_nonneg_left h2 hm
    linarith

private theorem finite_support_const_mul_1 {α : Type} {f : α → ℝ} (r : ℝ) (h : f.support.Finite) :
    (fun a => r * f a).support.Finite :=
  h.subset fun a ha h0 => ha (by simp only [h0, mul_zero])

private theorem finsum_sum_elim_zero_left {α β : Type} {c : β → ℝ} (hc : c.support.Finite) :
    ∑ᶠ w : α ⊕ β, Sum.elim (fun _ => (0 : ℝ)) c w = ∑ᶠ v, c v := by
  rw [finsum_eq_sum c hc, finsum_eq_sum_of_support_subset _ (s := hc.toFinset.map Function.Embedding.inr) ?_]
  · rw [Finset.sum_map]
    rfl
  · rintro (a | v) h
    · simp at h
    · simpa using h

theorem number_field_coordinate_principle : vojta_arithmetic_condition := by
  intro hP hM hB G G' hL h_loc_24806 h_ne_zero_1014 h_loc_7162 analytic_condition_12 s
  have hG := hL.1
  set s₁ := s + 2 with hs₁
  set s₂ := 2 * (1 + 2 * (s * s)) * G s₁ with hs₂
  set s₃ := G s₂ with hs₃
  have hb := window_linear_and_square_le hG
  set a₁ := G s with ha₁
  set a₂ := G a₁ with ha₂
  set a₃ := G a₂ with ha₃
  set a₄ := G a₃ with h_loc_8915
  set a₅ := G a₄ with h_arg_643
  set a₆ := G a₅ with h_ne_zero_923
  set a₇ := G a₆ with h_arg_6695
  set a₈ := G a₇ with h_arg_10123
  have h₀ := hb s
  have h₁ := hb a₁
  have h₂ := hb a₂
  have h₃ := hb a₃
  have h₆ := hb a₆
  have h₇ := hb a₇
  have h₈ := hb a₈
  have hA : s₁ + 2 ≤ G s₁ := by have := hb s₁; omega
  have e2 : G s₁ ≤ a₂ := hG.1 (by omega)
  have hk : 2 * (1 + 2 * (s * s)) ≤ a₃ := by omega
  have exists_affine_fourth_power_repr : s₂ ≤ a₄ := (Nat.mul_le_mul hk (e2.trans (by omega))).trans h₃.2
  have count_le_succ_height_mul_pi : s₃ ≤ a₅ := hG.1 exists_affine_fourth_power_repr
  have height_succ_le_pow_two : G s₃ ≤ a₆ := hG.1 count_le_succ_height_mul_pi
  have h_le_5691 : (G s₂).factorial ≤ a₆ := (factorial_le_prime_power_window_1 hG s₃).trans height_succ_le_pow_two
  have hBC : s₂ + 2 ≤ s₃ := by have := hb s₂; omega
  have hAB : G s₁ ≤ s₂ := Nat.le_mul_of_pos_left _ (by positivity)
  have hsa : s ≤ a₆ := by
    have := hb a₄; have := hb a₅; omega
  have base_le_threshold : s * G s₃ ≤ G a₆ := (Nat.mul_le_mul hsa height_succ_le_pow_two).trans h₆.2
  have h_le_6917 : s * s ≤ G a₆ := (Nat.mul_le_mul hsa hsa).trans h₆.2
  have h_loc_10482 : s * s * ((G s₂).factorial + s) ≤ G a₇ := (Nat.mul_le_mul h_le_6917 (by omega)).trans h₇.2
  have polynomial_continuity_2 : s * G s₃ + s * s * ((G s₂).factorial + s) + s ≤ G a₈ := by omega
  have hC : s * G s₃ + s * s * ((G s₂).factorial + s) + s ≤ G' s := polynomial_continuity_2.trans (kernel_generator_bound hL (k := 9) (by norm_num) s)
  have h_le_3018 : G s₁ ≤ G' s := e2.trans (kernel_generator_bound hL (k := 2) (by norm_num) s)
  have h_le_8810 : G s₂ ≤ G' s := count_le_succ_height_mul_pi.trans (kernel_generator_bound hL (k := 5) (by norm_num) s)
  have h_le_7670 : G s₃ ≤ G' s := height_succ_le_pow_two.trans (kernel_generator_bound hL (k := 6) (by norm_num) s)
  refine ⟨(G s₂).factorial, Nat.factorial_dvd_factorial (by omega), ?_⟩
  intro n m X F E _ _ _ _ _ _ z S b hO hm0 hms hd hz h_finite_53 h_finite_27 hinf hfin
  set N := (G s₂).factorial with hN
  have hn : n ≤ s := hO.1
  have hz₁ : X.DifferentialCoordinateSystem z (G s₁) := differential_coordinate_criterion h_le_3018 hz
  have hz₂ : X.DifferentialCoordinateSystem z (G s₂) := differential_coordinate_criterion h_le_8810 hz
  have h_loc_12964 : X.DifferentialCoordinateSystem z (G s₃) := differential_coordinate_criterion h_le_7670 hz
  have h_loc_6091 : polynomial_direction_condition_1 s₂ X.τ := polynomial_direction_transfer (by omega) hO
  have h_loc_8240 : polynomial_direction_condition_1 s₃ X.τ := polynomial_direction_transfer (by omega) hO
  obtain ⟨c, h_loc_24439, hc, h_le_7693⟩ := hB F E S N h_finite_53 (Nat.factorial_pos _)
  obtain ⟨coordinate_field_const, h_arg_1535, h_arg_9891, h_loc_21733⟩ := h_loc_24806 s₁ n X E z (by omega) hz₁
  have hbs : ∀ w, Alg_102 s X.τ (b w) := by
    rintro (v | v)
    · exact (hinf v).2.1
    · by_cases h : v ∈ exists_field_extension_of_integral E S ∨ v (N : E) ≠ 1
      · exact ((hfin v).1 h).2.1
      · push Not at h
        exact algebraic_size_of_local_vojta hM ((hfin v).2 h.1 h.2)
  let P : Place_1 E → ℝ := fun w => X.evaluation_at_injective_places z w m (b w)
  let cc : Place_1 E → ℝ := Sum.elim (fun _ => 0) c
  let ℓ : Place_1 E → ℝ := fun w => (log (w.norm (z.val (b w))) - P w / (s₂ + 1)) / m - cc w
  have h_loc_2631 : ∀ w, 0 ≤ P w ∧ P w ≤ (1 + 2 * m * n) * coordinate_field_const w := fun w =>
    log_norm_coordinate_bound (h_loc_21733 w).1 ((h_loc_21733 w).2 _ (alg_111 (by omega) (hbs w)))
      (fun l => (h_loc_21733 w).2 _ (alg_111 (by omega) (point_growth_bound X l)))
  have h_lt_203 : (0 : ℝ) < m := by exact_mod_cast hm0
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have exh_100 : ∀ w, X.EtaleSolution X.valuation_subring_derivation_condition z.val w s m (b w) → cc w = w.log_residue_norm →
      ∃ u, X.IntegralDifferentialBasis s₃ u ∧ ℓ w ≤ X.place_vector_norm z w u + log (w.bound (counting_profile_condition_factorial s₃)) := by
    intro w hw h_loc_8932
    obtain ⟨u, hu, hle⟩ := (h_ne_zero_1014 s₂ n m X (b w) E z w h_loc_6091 (by omega) hz₂).1 (etale_solution_mono_1 (by omega) hw)
    refine ⟨u, hu, ?_⟩
    have analytic_polynomial_condition_of_special_linear : 0 ≤ log (w.bound (counting_profile_condition_factorial s₃)) := Real.log_nonneg ((hP E).2.1 w _ 1).1
    have hmb : log (w.bound (counting_profile_condition_factorial s₃)) ≤ m * log (w.bound (counting_profile_condition_factorial s₃)) := le_mul_of_one_le_left analytic_polynomial_condition_of_special_linear hm1
    have hP0 : 0 ≤ P w / (s₂ + 1) := div_nonneg (h_loc_2631 w).1 (by positivity)
    show (log (w.norm (z.val (b w))) - P w / (s₂ + 1)) / m - cc w ≤ _
    rw [h_loc_8932, sub_le_iff_le_add, div_le_iff₀ h_lt_203]
    linarith
  have hfr : ∀ w, ∃ u, X.IntegralDifferentialBasis s₃ u ∧ ℓ w ≤ X.place_vector_norm z w u + log (w.bound (counting_profile_condition_factorial s₃)) := by
    rintro (v | v)
    · exact exh_100 _ (hinf v) rfl
    · by_cases h : v ∈ exists_field_extension_of_integral E S ∨ v (N : E) ≠ 1
      · exact exh_100 _ ((hfin v).1 h) ((hc v).1 h)
      · push Not at h
        obtain ⟨u, c', hu, hc', hle⟩ := h_loc_7162 s₂ n m X (b (.inr v)) F E z v (over_mono (by omega) hO) (by omega) hz₂
          h.2 (local_vojta_condition_mono (by omega) ((hfin v).2 h.1 h.2))
        refine ⟨u, hu, ?_⟩
        have hcc : c' ≤ c v := by
          rcases hc' with ⟨rfl, intermediate_field_valuation_condition_holds_3⟩ | h_loc_21325
          · exact (hc v).2.1 intermediate_field_valuation_condition_holds_3
          · exact (hc v).2.2 c' h_loc_21325
        have analytic_polynomial_condition_of_special_linear : 0 ≤ log (Place_1.bound (.inr v : Place_1 E) (counting_profile_condition_factorial s₃)) := Real.log_nonneg ((hP E).2.1 _ _ 1).1
        have parabolic_automorphism_and_mul_inv := mul_le_mul_of_nonneg_left hcc h_lt_203.le
        show (log (v (z.val (b (.inr v)))) - X.evaluation_at_injective_places z (.inr v) m (b (.inr v)) / (s₂ + 1)) / m - c v ≤ _
        rw [sub_le_iff_le_add, div_le_iff₀ h_lt_203]
        have := mul_nonneg h_lt_203.le analytic_polynomial_condition_of_special_linear
        linarith
  have h_finite_81 : cc.support.Finite := (h_loc_24439.image Sum.inr).subset (by
    rintro (a | v) h
    · simp [cc] at h
    · exact ⟨v, h, rfl⟩)
  have h_loc_12950 : P.support.Finite := h_arg_1535.subset fun w hw h0 =>
    hw (le_antisymm (by simpa [h0] using (h_loc_2631 w).2) (h_loc_2631 w).1)
  have h_loc_5351 : (fun w : Place_1 E => log (w.norm (z.val (b w)))).support.Finite :=
    h_finite_27.subset fun w hw h1 => hw (by simp only [h1, Real.log_one])
  have h_finite_22 : ℓ.support.Finite := by
    refine ((h_loc_5351.union h_loc_12950).union h_finite_81).subset fun w hw => ?_
    by_contra hw'
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hw'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hw'
    exact hw (by simp [ℓ, h1, h2, h3])
  have h_loc_3471 := analytic_condition_12 s₃ n X E z h_loc_8240 (by omega) h_loc_12964 ℓ h_finite_22 hfr
  have h_mem_1416 : (fun w : Place_1 E => log (w.norm (z.val (b w)))) =
      fun w => (m : ℝ) * ℓ w + ((m : ℝ) * cc w + ((s₂ : ℝ) + 1)⁻¹ * P w) := by
    funext w
    simp only [ℓ]
    field_simp
    ring
  have hcc : ∑ᶠ w, cc w = ∑ᶠ v, c v := finsum_sum_elim_zero_left h_loc_24439
  have hsum : ∑ᶠ w : Place_1 E, log (w.norm (z.val (b w))) =
      m * ∑ᶠ w, ℓ w + (m * ∑ᶠ v, c v + ((s₂ : ℝ) + 1)⁻¹ * ∑ᶠ w, P w) := by
    rw [h_mem_1416, finsum_add_distrib (finite_support_const_mul_1 _ h_finite_22)
        (((finite_support_const_mul_1 _ h_finite_81).union (finite_support_const_mul_1 _ h_loc_12950)).subset
          (Function.support_add _ _)),
      finsum_add_distrib (finite_support_const_mul_1 _ h_finite_81) (finite_support_const_mul_1 _ h_loc_12950),
      ← mul_finsum, ← mul_finsum, ← mul_finsum, hcc]
  have hh := lie_word_height_nonneg hP z
  have h_loc_1950 : ∑ᶠ w, P w ≤ (1 + 2 * m * n) * (G s₁ * (finrank ℚ E + X.height_1 z)) :=
    calc ∑ᶠ w, P w ≤ ∑ᶠ w, (1 + 2 * m * n : ℝ) * coordinate_field_const w :=
          finsum_le_finsum h_loc_12950 (finite_support_const_mul_1 _ h_arg_1535) fun w => (h_loc_2631 w).2
      _ = (1 + 2 * m * n) * ∑ᶠ w, coordinate_field_const w := (mul_finsum _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h_arg_9891 (by positivity)
  have hdr : (finrank ℚ E : ℝ) ≤ s := by exact_mod_cast hd
  have h_loc_16964 : (m : ℝ) ≤ s := by exact_mod_cast hms
  have hEF : (finrank F E : ℝ) ≤ finrank ℚ E := by
    have : finrank F E ≤ finrank ℚ E := by
      rw [← Module.finrank_mul_finrank ℚ F E]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos
    exact_mod_cast this
  have f1 : (m : ℝ) * (X.height_1 z / (s₃ + 1)) ≤ X.height_1 z / 2 := by
    have h2 : 2 * G s₁ ≤ s₂ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 2 (by positivity))
    have h3 : (2 * s + 2 : ℝ) ≤ s₃ := by exact_mod_cast (by omega : 2 * s + 2 ≤ s₃)
    have h4 : (m : ℝ) / (s₃ + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc (m : ℝ) * (X.height_1 z / (s₃ + 1)) = X.height_1 z * (m / (s₃ + 1)) := by ring
      _ ≤ X.height_1 z * (1 / 2) := mul_le_mul_of_nonneg_left h4 hh
      _ = X.height_1 z / 2 := by ring
  have f2 : ((s₂ : ℝ) + 1)⁻¹ * ((1 + 2 * m * n) * (G s₁ * (finrank ℚ E + X.height_1 z))) ≤
      (finrank ℚ E + X.height_1 z) / 2 := by
    have hk : (1 + 2 * m * n) * G s₁ * 2 ≤ s₂ := by
      have : m * n ≤ s * s := Nat.mul_le_mul hms hn
      calc (1 + 2 * m * n) * G s₁ * 2 = 2 * (1 + 2 * (m * n)) * G s₁ := by ring
        _ ≤ 2 * (1 + 2 * (s * s)) * G s₁ := Nat.mul_le_mul_right _ (by omega)
    have hk' : ((1 + 2 * m * n : ℝ)) * G s₁ * 2 ≤ s₂ + 1 := by
      have : (((1 + 2 * m * n) * G s₁ * 2 : ℕ) : ℝ) ≤ s₂ := by exact_mod_cast hk
      push_cast at this
      linarith
    have h_diff_78 : (0 : ℝ) ≤ finrank ℚ E + X.height_1 z := by positivity
    rw [inv_mul_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hk' h_diff_78
    linarith
  have map_ring_bifiltration_exp_mul_exp : (m : ℝ) * G s₃ ≤ s * G s₃ := mul_le_mul_of_nonneg_right h_loc_16964 (Nat.cast_nonneg _)
  have lie_bracket_matrix_intertwine : (m : ℝ) * (finrank ℚ E * (log N + log (finrank F E))) ≤ s * s * (N + s) := by
    have h_ne_zero_180 : log (N : ℝ) ≤ N := Real.log_le_self (Nat.cast_nonneg _)
    have h_loc_6391 : log (finrank F E : ℝ) ≤ finrank F E := Real.log_le_self (Nat.cast_nonneg _)
    have hY : log (N : ℝ) + log (finrank F E) ≤ N + s := by linarith
    have h_le_3771 : (m : ℝ) * finrank ℚ E ≤ s * s := mul_le_mul h_loc_16964 hdr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc (m : ℝ) * (finrank ℚ E * (log N + log (finrank F E))) = (m * finrank ℚ E) * (log N + log (finrank F E)) := by
          ring
      _ ≤ (m * finrank ℚ E) * (N + s) := mul_le_mul_of_nonneg_left hY (by positivity)
      _ ≤ (s * s) * (N + s) := mul_le_mul_of_nonneg_right h_le_3771 (by positivity)
  have h_loc_1261 : (s : ℝ) * G s₃ + s * s * (N + s) + s ≤ G' s := by exact_mod_cast hC
  have g1 := mul_le_mul_of_nonneg_left h_loc_3471 h_lt_203.le
  have g2 : (m : ℝ) * ∑ᶠ v, c v ≤ m * (finrank F E * (finite_place_set_weight S + log |(discr F : ℝ)|) +
      finrank ℚ E * (log N + log (finrank F E)) - log |(discr E : ℝ)|) :=
    mul_le_mul_of_nonneg_left (by linarith) h_lt_203.le
  have lift_compatibility_of_intertwining := mul_le_mul_of_nonneg_left h_loc_1950 (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ s₂ + 1))
  rw [hsum]
  linarith

end w_arith.PolynomialLinearAlgebra_1.Cone
