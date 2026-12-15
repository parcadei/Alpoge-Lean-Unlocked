import P.MapProductLeDegreeFiltration_M38354
import P.SeparatingFormFamily_M85440

noncomputable section

namespace w_arith.PlaneOctic_1

open NumberField IsDedekindDomain Height Module w_arith.LevelSeven_1 w_arith.LevelSeven_1.Field w_arith.BaseValGeom w_arith.ValueGroupArithmetic

namespace intermediate_field_valuation_condition_holds_5

theorem map_four_term_expression_1 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (u : Fin 4 → R) :
    f (four_term_expression u) = four_term_expression (f ∘ u) := by
  simp only [four_term_expression, theta_quartic_addition_formula, Function.comp_apply, map_sub, map_mul, map_add, map_pow, map_ofNat]

theorem four_term_expression_smul {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    four_term_expression (c • u) = c ^ 8 * four_term_expression u := by
  simp only [four_term_expression, theta_quartic_addition_formula, Pi.smul_apply, smul_eq_mul]
  ring

theorem finite_four_term_parameters {F : Type} [Field F] [CharZero F] (j : Fin 3) :
    {r : F | four_term_expression ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ conjugate_dual_list_criterion j) = 0}.Finite := by
  let V : Fin 4 → Polynomial F := ![Polynomial.C 2, -1, Polynomial.X, -1 - Polynomial.X]
  let p : Polynomial F := four_term_expression (V ∘ conjugate_dual_list_criterion j)
  have exi_115 : ∀ r : F, p.eval r = four_term_expression ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ conjugate_dual_list_criterion j) := by
    intro r
    have h := map_four_term_expression_1 (Polynomial.evalRingHom r) (V ∘ conjugate_dual_list_criterion j)
    rw [Polynomial.coe_evalRingHom] at h
    rw [h]
    congr 1
    funext i
    simp only [Function.comp_apply]
    generalize conjugate_dual_list_criterion j i = k
    fin_cases k <;> simp [V]
  have hp : p ≠ 0 := by
    intro h0
    have h1 := exi_115 1
    rw [h0, Polynomial.eval_zero] at h1
    fin_cases j <;> norm_num [four_term_expression, theta_quartic_addition_formula, conjugate_dual_list_criterion, Equiv.swap_apply_def] at h1
  refine (Polynomial.finite_setOfPred_isRoot hp).subset fun r hr => ?_
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, exi_115] at hr ⊢
  exact hr

theorem exists_lipschitz_remainder {α : Type} (s : Set α) (hs : s.Finite) (f : α → ℝ) :
    ∃ M : ℝ, ∀ x ∈ s, f x ≤ M := by
  obtain ⟨M, hM⟩ := (hs.image f).bddAbove
  exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩

theorem wei_123 {F : Type} [Field F] [NumberField F] (a : Fin 4 → F) (i j : Fin 4) :
    logHeight₁ (a i / a j) ≤ logHeight a := by
  rw [logHeight₁_div_eq_logHeight]
  have h : ![a i, a j] = a ∘ ![i, j] := by
    funext k
    fin_cases k <;> rfl
  rw [h]
  exact logHeight_comp_le _ _

theorem finite_of_bounded_ratio_heights {F : Type} [Field F] [NumberField F]
    (T : Set (Projectivization F (Fin 4 → F))) (B : ℝ)
    (h : ∀ P ∈ T, ∀ i j, logHeight₁ ((P.rep i / P.rep j) ^ 8) ≤ B) : T.Finite := by
  have hR := NumberField.finite_setOfPred_logHeight₁_le F (B / 8)
  have hI : Set.InjOn (fun P : Projectivization F (Fin 4 → F) => fun i j => P.rep i / P.rep j)
      T := by
    intro P _ Q _ hPQ
    obtain ⟨k, hk⟩ : ∃ k, P.rep k ≠ 0 := by
      by_contra hc
      push Not at hc
      exact P.rep_nonzero (funext hc)
    have e : ∀ i, P.rep i / P.rep k = Q.rep i / Q.rep k := fun i => congrFun (congrFun hPQ i) k
    have hk' : Q.rep k ≠ 0 := by
      intro h0
      have h1 := e k
      rw [div_self hk, h0, div_zero] at h1
      exact one_ne_zero h1
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep k / Q.rep k, funext fun i => ?_⟩
    have h1 := e i
    rw [div_eq_div_iff hk hk'] at h1
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff hk']
    linear_combination -h1
  have hfin : (Set.pi Set.univ fun _ : Fin 4 => Set.pi Set.univ fun _ : Fin 4 =>
      {x : F | logHeight₁ x ≤ B / 8}).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => hR
  refine Set.Finite.of_finite_image (hfin.subset ?_) hI
  rintro _ ⟨P, hP, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, forall_const]
  intro i j
  have h1 := h P hP i j
  rw [logHeight₁_pow] at h1
  push_cast at h1
  linarith


def valuation_exponent_multiple_of_eight {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (w : F) : Prop :=
  ∃ n : ℤ, v.valuation F w = WithZero.exp (8 * n)

def integral_outside_places_1 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (w : F) :
    Prop :=
  ∀ v ∉ S, w = 0 ∨ valuation_exponent_multiple_of_eight v w

theorem valuation_exponent_pow_eight {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (hx : x ≠ 0) : valuation_exponent_multiple_of_eight v (x ^ 8) := by
  obtain ⟨k, hk⟩ := w_arith.LevelSeven_1.Field.number_field_finiteness_condition_holds.exists_valuation_eq_exp v hx
  refine ⟨k, ?_⟩
  rw [map_pow, hk, ← WithZero.exp_nsmul, nsmul_eq_mul]
  norm_cast

theorem eight_divisible_valuation_neg {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {w : F}
    (h : valuation_exponent_multiple_of_eight v w) : valuation_exponent_multiple_of_eight v (-w) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [Valuation.map_neg, hn]⟩

theorem exponent_multiple_div {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {w w' : F}
    (h : valuation_exponent_multiple_of_eight v w) (h' : valuation_exponent_multiple_of_eight v w') : valuation_exponent_multiple_of_eight v (w / w') := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := h'
  refine ⟨n - m, ?_⟩
  rw [map_div₀, hn, hm, ← WithZero.exp_sub]
  congr 1
  ring

theorem height_one_condition_eighth_pow {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (x : F) :
    integral_outside_places_1 S (x ^ 8) := by
  intro v _
  by_cases hx : x = 0
  · left
    rw [hx]
    ring
  · exact Or.inr (valuation_exponent_pow_eight v hx)

theorem height_one_condition_neg {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))} {w : F}
    (h : integral_outside_places_1 S w) : integral_outside_places_1 S (-w) := by
  intro v wed_100
  rcases h v wed_100 with h0 | h0
  · left
    rw [h0, neg_zero]
  · exact Or.inr (eight_divisible_valuation_neg h0)

theorem height_condition_two_mul {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (h2 : ∀ v ∉ S, v.valuation F 2 = 1) {w : F} (h : integral_outside_places_1 S w) : integral_outside_places_1 S (2 * w) := by
  intro v wed_100
  rcases h v wed_100 with h0 | ⟨n, hn⟩
  · left
    rw [h0, mul_zero]
  · exact Or.inr ⟨n, by rw [map_mul, h2 v wed_100, one_mul, hn]⟩

theorem full_smul_of_valuation_multiple {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (a : Fin 4 → F) (h : ∀ i, integral_outside_places_1 S (a i)) : Full_1 S a := by
  intro v wed_100 k hk i
  rw [map_div₀]
  rcases h i v wed_100 with h0 | ⟨n, hn⟩
  · right
    rw [h0, map_zero, zero_div]
    exact zero_le
  rcases h k v wed_100 with h0 | ⟨m, hm⟩
  · right
    rw [h0, map_zero, div_zero]
    exact zero_le
  have hle := hk i
  rw [hn, hm, WithZero.exp_le_exp] at hle
  rw [hn, hm, ← WithZero.exp_sub]
  rcases eq_or_lt_of_le hle with he | hlt
  · left
    rw [he, sub_self, WithZero.exp_zero]
  · right
    rw [WithZero.exp_le_exp]
    omega

theorem not_square_neg_thirty_two_mul {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (wed_100 : v.valuation F 2 = WithZero.exp (-1 : ℤ)) (g q : F) (hg : g ≠ 0) (hq : valuation_exponent_multiple_of_eight v q)
    (h : g ^ 2 = -32 * q) : False := by
  obtain ⟨m, hm⟩ := w_arith.LevelSeven_1.Field.number_field_finiteness_condition_holds.exists_valuation_eq_exp v hg
  obtain ⟨n, hn⟩ := hq
  have h32 : (-32 : F) = -(2 ^ 5) := by norm_num
  have h1 := congrArg (fun w => v.valuation F w) h
  rw [map_pow, map_mul, h32, Valuation.map_neg, map_pow, wed_100, hm, hn, ← WithZero.exp_nsmul,
    ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_inj] at h1
  simp only [nsmul_eq_mul] at h1
  push_cast at h1
  omega

theorem log_height_ratio_le {F : Type} [Field F] [NumberField F] (b c d : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) (h1 : logHeight₁ (c / b) ≤ B) (h2 : logHeight₁ (d / b) ≤ B) (x y : F)
    (hx : x = b ∨ x = c ∨ x = d) (hy : y = b ∨ y = c ∨ y = d) : logHeight₁ (x / y) ≤ 2 * B := by
  have hinv : ∀ s t : F, logHeight₁ (s / t) = logHeight₁ (t / s) := fun s t => by
    rw [← inv_div, logHeight₁_inv]
  have hcd : logHeight₁ (c / d) ≤ 2 * B := by
    have e : c / d = (c / b) * (d / b)⁻¹ := by field_simp
    rw [e]
    have := logHeight₁_mul_le (c / b) (d / b)⁻¹
    rw [logHeight₁_inv] at this
    linarith
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first
    | (rw [div_self (by assumption), logHeight₁_one]; linarith)
    | linarith
    | (rw [hinv]; linarith)


theorem unit_equation_ratio_height_le {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (h2 : ∀ v ∉ S, v.valuation F 2 = 1) (B : ℝ)
    (hA : ∀ a : Fin 4 → F, system_label_condition a → Full_1 S a → admissible_quadruple a ∨ logHeight a ≤ B)
    (hR : ∀ r : F, (r = 1 ∨ r = -2 ∨
      ∃ j, four_term_expression ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ conjugate_dual_list_criterion j) = 0) →
      logHeight₁ r ≤ B ∧ logHeight₁ (-1 - r) ≤ B)
    (b c d : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hs : b + c + d = 0) (h_arg_7596 : b + c ≠ 0)
    (h_arg_5648 : b + d ≠ 0) (exists_diagonalizing_matrix : integral_outside_places_1 S b) (exists_bounded_analytic_order : integral_outside_places_1 S c) (wd : integral_outside_places_1 S d) :
    logHeight₁ (c / b) ≤ B ∧ logHeight₁ (d / b) ≤ B := by
  have hdb : d / b = -1 - c / b := by
    field_simp
    linear_combination hs
  rw [hdb]
  by_cases hq : c = -2 * b ∨ c = b ∨ d = -2 * b ∨ d = b
  · apply hR
    rcases hq with h | h | h | h
    · right; left
      rw [h]
      field_simp
    · left
      rw [h, div_self hb]
    · left
      have e : c = b := by linear_combination hs - h
      rw [e, div_self hb]
    · right; left
      have e : c = -2 * b := by linear_combination hs - h
      rw [e]
      field_simp
  push Not at hq
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := hq
  let a : Fin 4 → F := ![2 * b, -b, c, d]
  have hP : system_label_condition a := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.sum_univ_four]
      show 2 * b + -b + c + d = 0
      linear_combination hs
    · intro i
      fin_cases i
      exacts [mul_ne_zero two_ne_zero hb, neg_ne_zero.2 hb, hc, hd]
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact absurd rfl hij
        | (intro h
           simp [a] at h
           first
             | exact hb (by linear_combination h)
             | exact bracket_quadratic_form_le (by linear_combination h)
             | exact definable_formula_exists_arrays (by linear_combination h)
             | exact eva_104 (by linear_combination h)
             | exact definable_exists_finite_coefficient_data (by linear_combination h)
             | exact hb (by linear_combination -h)
             | exact bracket_quadratic_form_le (by linear_combination -h)
             | exact definable_formula_exists_arrays (by linear_combination -h)
             | exact eva_104 (by linear_combination -h)
             | exact definable_exists_finite_coefficient_data (by linear_combination -h)
             | exact hb (by linear_combination hs - h)
)
  have hF : Full_1 S a := by
    refine full_smul_of_valuation_multiple S a fun i => ?_
    fin_cases i
    exacts [height_condition_two_mul h2 exists_diagonalizing_matrix, height_one_condition_neg exists_diagonalizing_matrix, exists_bounded_analytic_order, wd]
  rcases hA a hP hF with ⟨j, hj⟩ | hh
  · apply hR
    right; right
    refine ⟨j, ?_⟩
    let V : Fin 4 → F := ![2, -1, c / b, -1 - c / b]
    have hav : a = b • V := by
      funext i
      fin_cases i
      · show 2 * b = b * 2
        ring
      · show -b = b * -1
        ring
      · show c = b * (c / b)
        field_simp
      · show d = b * (-1 - c / b)
        field_simp
        linear_combination hs
    rw [hav] at hj
    have e : four_term_expression ((b • V) ∘ conjugate_dual_list_criterion j) = b ^ 8 * four_term_expression (V ∘ conjugate_dual_list_criterion j) :=
      four_term_expression_smul b (V ∘ conjugate_dual_list_criterion j)
    rw [e] at hj
    exact (mul_eq_zero.1 hj).resolve_left (pow_ne_zero 8 hb)
  · rw [← hdb]
    have e1 : logHeight₁ (c / b) = logHeight₁ (a 2 / a 1) := by
      show _ = logHeight₁ (c / -b)
      rw [div_neg, logHeight₁_neg]
    have e2 : logHeight₁ (d / b) = logHeight₁ (a 3 / a 1) := by
      show _ = logHeight₁ (d / -b)
      rw [div_neg, logHeight₁_neg]
    rw [e1, e2]
    exact ⟨(wei_123 a 2 1).trans hh, (wei_123 a 3 1).trans hh⟩

theorem galois_padic_limit_estimate {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (h2 : ∀ v ∉ S, v.valuation F 2 = 1) (B : ℝ) (hB : 0 ≤ B)
    (hA : ∀ a : Fin 4 → F, system_label_condition a → Full_1 S a → admissible_quadruple a ∨ logHeight a ≤ B)
    (hR : ∀ r : F, (r = 1 ∨ r = -2 ∨
      ∃ j, four_term_expression ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ conjugate_dual_list_criterion j) = 0) →
      logHeight₁ r ≤ B ∧ logHeight₁ (-1 - r) ≤ B)
    (a : Fin 4 → F) (z : Fin 4) (hz : a z = 0) (hs : ∑ i, a i = 0)
    (hp : ∀ i j, i ≠ j → a i + a j ≠ 0) (hw : ∀ i, integral_outside_places_1 S (a i)) :
    ∀ i j, logHeight₁ (a i / a j) ≤ 2 * B := by
  have eva_108 : ∀ k, k ≠ z → a k ≠ 0 := fun k hk h => hp z k (Ne.symm hk) (by rw [hz, h, add_zero])
  rw [Fin.sum_univ_four] at hs
  have key : ∀ b c d : Fin 4, b ≠ z → c ≠ z → d ≠ z → a b + a c + a d = 0 → b ≠ c → b ≠ d →
      ∀ i j, (i = z ∨ i = b ∨ i = c ∨ i = d) → (j = z ∨ j = b ∨ j = c ∨ j = d) →
      logHeight₁ (a i / a j) ≤ 2 * B := by
    intro b c d hb hc hd h_le_7763 hbc noe_100 i j hi hj
    obtain ⟨h1, h_loc_21736⟩ := unit_equation_ratio_height_le S h2 B hA hR (a b) (a c) (a d) (eva_108 b hb) (eva_108 c hc) (eva_108 d hd) h_le_7763
      (hp b c hbc) (hp b d noe_100) (hw b) (hw c) (hw d)
    rcases hi with rfl | hi
    · rw [hz, zero_div, logHeight₁_zero]
      linarith
    rcases hj with rfl | hj
    · rw [hz, div_zero, logHeight₁_zero]
      linarith
    exact log_height_ratio_le (a b) (a c) (a d) (eva_108 b hb) (eva_108 c hc) (eva_108 d hd) B hB h1 h_loc_21736 (a i) (a j)
      (by rcases hi with rfl | rfl | rfl <;> simp) (by rcases hj with rfl | rfl | rfl <;> simp)
  have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro i j
  obtain rfl | rfl | rfl | rfl := h4 z
  · exact key 1 2 3 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)
  · exact key 0 2 3 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)
  · exact key 0 1 3 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)
  · exact key 0 1 2 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)

theorem dyadic_zero_sum_constraint {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (wed_100 : v.valuation F 2 = WithZero.exp (-1 : ℤ)) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hE : ∀ i, valuation_exponent_multiple_of_eight v (a i)) (hs : ∑ i, a i = 0) (j : Fin 3) (hj : four_term_expression (a ∘ conjugate_dual_list_criterion j) = 0) :
    ∃ u : Fin 4 → F, (u 3 = -32 ∧ ∑ i, u i = 0 ∧ four_term_expression u = 0 ∧ u ∉ exists_bounded_integral_realization '' cubic_coeff_nonneg F) ∧
      ∀ i k, a i / a k = u (conjugate_dual_list_criterion j i) / u (conjugate_dual_list_criterion j k) := by
  have hσ : ∀ i, conjugate_dual_list_criterion j (conjugate_dual_list_criterion j i) = i := fun i => Equiv.swap_apply_self _ _ _
  set σ := conjugate_dual_list_criterion j
  set c : F := -32 / a (σ 3) with h_arg_12545
  have hc : c ≠ 0 := div_ne_zero (by norm_num) (ha _)
  have hu : ∀ i, (c • (a ∘ σ)) i = c * a (σ i) := fun i => rfl
  refine ⟨c • (a ∘ σ), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hu, h_arg_12545]
    field_simp [ha (σ 3)]
  · simp only [hu, ← Finset.mul_sum]
    rw [Equiv.sum_comp σ a, hs, mul_zero]
  · rw [four_term_expression_smul, hj, mul_zero]
  · rintro ⟨P, -, hP⟩
    have h0 := congrFun hP 0
    have h3 := congrFun hP 3
    rw [hu] at h0 h3
    simp [exists_bounded_integral_realization] at h0 h3
    have hg : (P.1 ^ 2 + 3 - 2 * P.2) ^ 2 = -32 * (a (σ 0) / a (σ 3)) := by
      rw [h0, h_arg_12545]
      ring
    refine not_square_neg_thirty_two_mul v wed_100 (P.1 ^ 2 + 3 - 2 * P.2) (a (σ 0) / a (σ 3)) ?_ (exponent_multiple_div (hE _) (hE _)) hg
    intro h
    apply mul_ne_zero hc (ha (σ 0))
    rw [← h0, h]
    ring
  · intro i k
    rw [hu, hu, hσ, hσ, mul_div_mul_left _ _ hc]


theorem height_ratio_pow_eq_signed {F : Type} [Field F] [NumberField F] (x : Fin 4 → F) (i j : Fin 4) :
    logHeight₁ ((x i / x j) ^ 8) =
      logHeight₁ ((![x 0 ^ 8, x 1 ^ 8, -x 2 ^ 8, -x 3 ^ 8] : Fin 4 → F) i /
        (![x 0 ^ 8, x 1 ^ 8, -x 2 ^ 8, -x 3 ^ 8] : Fin 4 → F) j) := by
  rw [div_pow]
  fin_cases i <;> fin_cases j <;> simp [neg_div, div_neg, logHeight₁_neg]

theorem prime_specialization_of_uniformizer : four_term_condition_of_octic_finiteness := by
  intro h_lt_1164 h_loc_3740 F _ _ wed_100
  obtain ⟨v0, height_cons_one_le_sum⟩ := wed_100
  set S : Set (HeightOneSpectrum (𝓞 F)) := {v | v.valuation F 2 ≠ 1} with h_loc_17124
  have hS : S.Finite := w_arith.LevelSeven_1.Field.number_field_finiteness_condition_holds.finite_valuation_support_2 (2 : F) two_ne_zero
  have h2 : ∀ v ∉ S, v.valuation F 2 = 1 := fun v wed_100 => by simpa [h_loc_17124] using wed_100
  obtain ⟨vector_submodule_of_matrix, hA⟩ : ∃ vector_submodule_of_matrix : ℝ, ∀ a : Fin 4 → F, system_label_condition a → Full_1 S a →
      admissible_quadruple a ∨ logHeight a ≤ vector_submodule_of_matrix :=
    ⟨_, fun a hp hf => h_lt_1164 F S hS a hp hf⟩
  have h_loc_5629 : ∀ (u : Fin 4 → F) (i k : Fin 4),
      logHeight₁ (u i / u k) ≤ ∑ i', ∑ k', logHeight₁ (u i' / u k') := by
    intro u i k
    calc logHeight₁ (u i / u k) ≤ ∑ k', logHeight₁ (u i / u k') :=
          Finset.single_le_sum (f := fun k' => logHeight₁ (u i / u k'))
            (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ k)
      _ ≤ _ := Finset.single_le_sum (f := fun i' => ∑ k', logHeight₁ (u i' / u k'))
            (fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ i)
  obtain ⟨differential_field_condition_11, submodule_independence⟩ := exists_lipschitz_remainder _ (h_loc_3740 F) fun u => ∑ i', ∑ k', logHeight₁ (u i' / u k')
  have h_loc_9449 : {r : F | r = 1 ∨ r = -2 ∨
      ∃ j, four_term_expression ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ conjugate_dual_list_criterion j) = 0}.Finite := by
    refine ((Set.finite_singleton (1 : F)).union ((Set.finite_singleton (-2 : F)).union
      (Set.finite_iUnion fun j => finite_four_term_parameters (F := F) j))).subset ?_
    rintro r (h | h | ⟨j, hj⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Set.mem_iUnion.2 ⟨j, hj⟩))
  obtain ⟨block_matrix_data, finite_module_eq⟩ := exists_lipschitz_remainder _ h_loc_9449 fun r => logHeight₁ r + logHeight₁ (-1 - r)
  set B := |vector_submodule_of_matrix| + |differential_field_condition_11| + |block_matrix_data| with h_arg_4920
  have hB0 : 0 ≤ B := by positivity
  have hA' : ∀ a : Fin 4 → F, system_label_condition a → Full_1 S a → admissible_quadruple a ∨ logHeight a ≤ B := by
    intro a hp hf
    rcases hA a hp hf with h | h
    · exact Or.inl h
    · right
      have := le_abs_self vector_submodule_of_matrix
      have := abs_nonneg differential_field_condition_11
      have := abs_nonneg block_matrix_data
      linarith
  have hR' : ∀ r : F, (r = 1 ∨ r = -2 ∨
      ∃ j, four_term_expression ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ conjugate_dual_list_criterion j) = 0) →
      logHeight₁ r ≤ B ∧ logHeight₁ (-1 - r) ≤ B := by
    intro r hr
    have h := finite_module_eq r hr
    have := zero_le_logHeight₁ r
    have := zero_le_logHeight₁ (-1 - r)
    have := le_abs_self block_matrix_data
    have := abs_nonneg vector_submodule_of_matrix
    have := abs_nonneg differential_field_condition_11
    constructor <;> linarith
  apply finite_of_bounded_ratio_heights _ (2 * B)
  rintro P ⟨heq, eva_108, h_ne_143, h_loc_5483⟩ i j
  rw [height_ratio_pow_eq_signed]
  set x := P.rep
  set a : Fin 4 → F := ![x 0 ^ 8, x 1 ^ 8, -x 2 ^ 8, -x 3 ^ 8] with h_loc_17518
  have hsum : ∑ i, a i = 0 := by
    rw [Fin.sum_univ_four]
    show x 0 ^ 8 + x 1 ^ 8 + -x 2 ^ 8 + -x 3 ^ 8 = 0
    linear_combination heq
  have h_loc_7251 : ∀ i j, i ≠ j → a i + a j ≠ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | (intro h
         simp [a] at h
         first
           | exact eva_108 (by linear_combination h)
           | exact eva_108 (by linear_combination -h)
           | exact h_ne_143 (by linear_combination h)
           | exact h_ne_143 (by linear_combination -h)
           | exact h_loc_5483 (by linear_combination h)
           | exact h_loc_5483 (by linear_combination -h)
           | exact eva_108 (by linear_combination h + heq)
           | exact eva_108 (by linear_combination -h + heq)
           | exact eva_108 (by linear_combination h - heq)
           | exact eva_108 (by linear_combination -h - heq)
           | exact h_ne_143 (by linear_combination h + heq)
           | exact h_ne_143 (by linear_combination -h + heq)
           | exact h_ne_143 (by linear_combination h - heq)
           | exact h_ne_143 (by linear_combination -h - heq)
           | exact h_loc_5483 (by linear_combination h + heq)
           | exact h_loc_5483 (by linear_combination -h + heq)
)
  have ten_101 : ∀ i, integral_outside_places_1 S (a i) := by
    intro i
    fin_cases i
    exacts [height_one_condition_eighth_pow S _, height_one_condition_eighth_pow S _, height_one_condition_neg (height_one_condition_eighth_pow S _),
      height_one_condition_neg (height_one_condition_eighth_pow S _)]
  revert i j
  by_cases hz : ∃ z, a z = 0
  · obtain ⟨z, hz⟩ := hz
    exact galois_padic_limit_estimate S h2 B hB0 hA' hR' a z hz hsum h_loc_7251 ten_101
  push Not at hz
  have e0 : ∀ i, a i = 0 ↔ x i = 0 := by
    intro i
    fin_cases i <;> simp [a]
  have hx : ∀ i, x i ≠ 0 := fun i h => hz i ((e0 i).2 h)
  have hE : ∀ i, valuation_exponent_multiple_of_eight v0 (a i) := by
    intro i
    fin_cases i
    exacts [valuation_exponent_pow_eight v0 (hx 0), valuation_exponent_pow_eight v0 (hx 1), eight_divisible_valuation_neg (valuation_exponent_pow_eight v0 (hx 2)),
      eight_divisible_valuation_neg (valuation_exponent_pow_eight v0 (hx 3))]
  intro i j
  rcases hA' a ⟨hsum, hz, h_loc_7251⟩ (full_smul_of_valuation_multiple S a ten_101) with ⟨sec_103, h_loc_15441⟩ | hh
  · obtain ⟨u, hu, log_height_rat_cast_le_1⟩ := dyadic_zero_sum_constraint v0 height_cons_one_le_sum a hz hE hsum sec_103 h_loc_15441
    rw [log_height_rat_cast_le_1]
    have h1 := (h_loc_5629 u (conjugate_dual_list_criterion sec_103 i) (conjugate_dual_list_criterion sec_103 j)).trans (submodule_independence u hu)
    have := le_abs_self differential_field_condition_11
    have := abs_nonneg vector_submodule_of_matrix
    have := abs_nonneg block_matrix_data
    linarith
  · have := wei_123 a i j
    linarith

end intermediate_field_valuation_condition_holds_5

theorem intermediate_field_valuation_condition_holds_5 : four_term_condition_of_octic_finiteness := by
  exact intermediate_field_valuation_condition_holds_5.prime_specialization_of_uniformizer

end w_arith.PlaneOctic_1
