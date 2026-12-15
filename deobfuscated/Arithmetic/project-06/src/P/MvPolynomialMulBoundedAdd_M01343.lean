module
public import P.LevelLeOfParameterSubset_M89751
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.IsIntegralMonoBase_M19023

@[expose] public section

noncomputable section
namespace w_arith.LogarithmicHeights_1
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.log_derivative_unit_det_criterion

private theorem alg_of_size_mono_1 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hx⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hx⟩

private theorem is_integral_of_mem_subalgebra_3 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} {x : K} (hx : x ∈ R) :
    IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

section Bounded
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem polynomial_bounded_mono_2 (h : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P := (bombieri_lang_height_conjecture_holds_1 σ σ g g' P 0).1 h hP

private theorem degree_coeff_bound_variable (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) := (bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.1 i

private theorem bounded_neg (hP : Bounded_1 g P) : Bounded_1 g (-P) := (bombieri_lang_height_conjecture_holds_1 σ σ g g P 0).2.2.2.2.1 hP

private theorem bounded_add_2 (hP : Bounded_1 g P) (hQ : Bounded_1 g Q) : Bounded_1 (g + 1) (P + Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem mv_polynomial_mul_bounded_add (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_rename_of_le (f : σ → τ) (hP : Bounded_1 g P) : Bounded_1 g (rename f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem height_bound_option_equiv_left_1 {R : MvPolynomial (Option σ) ℤ} (hR : Bounded_1 g R) :
    height_polynomial_bound g (optionEquivLeft ℤ σ R) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR

end Bounded

section Size
variable {σ K : Type} [Field K]

private theorem alg_of_size_normalized_eval (y : σ → K) {g : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded_1 g p) :
    Alg_102 (g + 2) y (aeval y p) := by
  refine ⟨X none - rename some p, fun h0 => ?_, ?_, ?_⟩
  · have e := congrArg (aeval fun o : Option σ => o.elim (aeval y p + 1) y) h0
    rw [map_sub, aeval_X, aeval_rename, map_zero] at e
    change aeval y p + 1 - aeval y p = 0 at e
    rw [add_sub_cancel_left] at e
    exact one_ne_zero e
  · rw [sub_eq_add_neg]
    exact bounded_add_2 (polynomial_bounded_mono_2 (by omega) (degree_coeff_bound_variable none))
      (bounded_neg (polynomial_bounded_mono_2 (by omega) (bounded_rename_of_le some hp)))
  · rw [map_sub, aeval_X, aeval_rename]
    change aeval y p - aeval y p = 0
    exact sub_self _

private theorem algebraic_size_of_quotient {w : σ → K} {g : ℕ} {x : K} (hx : Quo_100 g w x) :
    Alg_102 (g + 2) w x := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := hx
  refine ⟨X none * rename some b - rename some a, fun h0 => analytic_polynomial_condition_of_special_linear ?_, ?_, ?_⟩
  · have e := congrArg (aeval fun o : Option σ => o.elim (x + 1) w) h0
    rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename, map_zero] at e
    change (x + 1) * aeval w b - aeval w a = 0 at e
    linear_combination e - hab
  · rw [sub_eq_add_neg]
    exact polynomial_bounded_mono_2 (by omega) (bounded_add_2 (mv_polynomial_mul_bounded_add (degree_coeff_bound_variable none) (bounded_rename_of_le some hb))
      (bounded_neg (polynomial_bounded_mono_2 (by omega) (bounded_rename_of_le some ha))))
  · rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename]
    change x * aeval w b - aeval w a = 0
    rw [← hab]
    ring

private theorem aeval_eq_eval_option_equiv {γ : Type} (w : Option γ → K) (p : MvPolynomial (Option γ) ℤ) :
    aeval w p = ((optionEquivLeft ℤ γ p).map (aeval (w ∘ some)).toRingHom).eval (w none) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem rational_eval_of_projective_valuation [CharZero K] {w : σ → K} (hw : AlgebraicIndependent ℚ w) {p : MvPolynomial σ ℤ}
    (hp : p ≠ 0) : aeval w p ≠ 0 := by
  intro h
  have h' : aeval w (map (algebraMap ℤ ℚ) p) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h0 := (injective_iff_map_eq_zero (aeval w : MvPolynomial σ ℚ →ₐ[ℚ] K)).1 hw _ h'
  exact hp (map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int (by rw [h0, map_zero]))

end Size

section Deriv
variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

private theorem log_deriv_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem derivation_div_log_formula {x y : K} (hy : y ≠ 0) : D (x / y) = x / y * (D x / x - D y / y) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

private theorem log_derivation_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  rw [derivation_div_log_formula D hy, mul_div_cancel_left₀ _ (div_ne_zero hx hy)]

private theorem log_derivative_prod_linear (s : Multiset K) (hs : ∀ x ∈ s, x ≠ 0) :
    s.prod ≠ 0 ∧ D s.prod / s.prod = (s.map fun x => D x / x).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := hs x (Multiset.mem_cons_self x s)
    obtain ⟨h0, h⟩ := ih fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    refine ⟨by rw [Multiset.prod_cons]; exact mul_ne_zero hx h0, ?_⟩
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, log_deriv_mul D hx h0, h]

private theorem deriv_ratio_identity {t a b : K} {q : ℚ} (hD : D (t - a) = q • (t - a)) (hb : t - b ≠ 0) :
    D (t - b) / (t - b) = q * ((t - a) / (t - b)) + D (a - b) / (a - b) * (1 - (t - a) / (t - b)) := by
  have hsum : D (t - b) = q * (t - a) + D (a - b) := by
    rw [← Rat.smul_def, ← hD, ← map_add]
    congr 1
    ring
  by_cases hab : a - b = 0
  · have e : a = b := sub_eq_zero.mp hab
    subst e
    rw [hsum, sub_self, map_zero, add_zero, zero_div, zero_mul, add_zero]
    field_simp
  · rw [hsum]
    field_simp
    ring

end Deriv

theorem logarithmic_height_valuation_bound : LogarithmicHeights_1.local_valuation_of_lift_and_global_bounds := by
  classical
  intro global_valuation_condition_holds_1 a G G' exists_square_parameter_configuration M γ ι _ _ _ _ O g c ξ R hc hR
  obtain ⟨hT, hG⟩ := exists_square_parameter_configuration
  have h_ne_zero_631 : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => (hT.maj_100 hi le_rfl).trans (hG g)
  have hg1 : g + 1 ≤ G' g := (hT.add_le_iterate_succ_of_le_iterate_2 1 g).trans (h_ne_zero_631 1 (by omega))
  have hg2 : g + 2 ≤ G' g := (hT.add_le_iterate_succ_of_le_iterate_2 2 g).trans (h_ne_zero_631 2 (by omega))
  have hg3 : G (G (g + 1)) ≤ G' g :=
    (hT.apply_le_iterate_succ (hT.apply_le_iterate_succ (hT.add_le_iterate_succ_of_le_iterate_2 1 g))).trans (h_ne_zero_631 3 (by omega))
  set τ := c none
  set y : γ → M := c ∘ some
  have hy : AlgebraicIndependent ℚ y := hc.comp some (Option.some_injective γ)
  have eva_108 : ∀ {k : ℕ} {b : M}, Alg_102 k y b → τ - b ≠ 0 := by
    intro k b hb h
    obtain ⟨H, h_ne_zero_173, -, h_loc_24104⟩ := hb
    have e : (fun o : Option γ => o.elim b y) = c := by
      funext o
      cases o with
      | none => exact (sub_eq_zero.mp h).symm
      | some j => rfl
    rw [e] at h_loc_24104
    exact rational_eval_of_projective_valuation hc h_ne_zero_173 h_loc_24104
  set B : Set M := {b | Alg_102 (g + 1) y b}
  have h_finite_41 : B.Finite := (global_valuation_condition_holds_1 M γ (g + 1) y hy).1
  have h_loc_6961 : (0 : M) ∈ B :=
    ⟨X none, X_ne_zero _, polynomial_bounded_mono_2 (by omega) (degree_coeff_bound_variable none), by simp⟩
  obtain ⟨α, h_loc_24293, h_arg_200⟩ := Set.exists_min_image B (fun b => O.valuation (τ - b)) h_finite_41 ⟨0, h_loc_6961⟩
  have hα0 : τ - α ≠ 0 := eva_108 h_loc_24293
  have h_mem_540 : ∀ b ∈ B, (τ - α) / (τ - b) ∈ O := fun b hb => by
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (h_arg_200 b hb) zero_le'
  have hsub : ∀ b ∈ B, Alg_102 (G' g) y (α - b) := by
    intro b hb
    have am := hT.alg_size_arithmetic ⟨M, γ, y, hy⟩
    have hα' : Alg_102 (G (g + 1)) y α := alg_of_size_mono_1 (by have := hT.lev_100 (g + 1); omega) h_loc_24293
    have hnb : Alg_102 (G (g + 1)) y (-b) := (am (g + 1) b b hb hb).2.2.1
    rw [sub_eq_add_neg]
    exact alg_of_size_mono_1 hg3 (am (G (g + 1)) α (-b) hα' hnb).1
  set Q : Set M := {s | Quo_100 g c s ∧ s ∈ O}
  have h_finite_9 : Q.Finite :=
    (global_valuation_condition_holds_1 M (Option γ) (g + 2) c hc).1.subset fun s hs => algebraic_size_of_quotient hs.1
  set T : Set M := (fun b => (τ - α) / (τ - b)) '' B ∪ Q
  have hTfin : T.Finite := (h_finite_41.image _).union h_finite_9
  have h_loc_9731 : ∀ s ∈ T, s ∈ O := by
    rintro s (⟨b, hb, rfl⟩ | hs)
    · exact h_mem_540 b hb
    · exact hs.2
  obtain ⟨h_arg_10736, h_loc_7541, -, h_loc_13804⟩ := hR
  set R' : Subalgebra ℚ M := R ⊔ Algebra.adjoin ℚ T
  have hle : R ≤ R' := le_sup_left
  have hTR : ∀ s ∈ T, s ∈ R' := fun s hs => (le_sup_right : Algebra.adjoin ℚ T ≤ R') (Algebra.subset_adjoin hs)
  refine ⟨α, R', alg_of_size_mono_1 hg1 h_loc_24293, h_arg_10736.sup (by simpa using Subalgebra.fg_adjoin_finset (R := ℚ) hTfin.toFinset),
    ?_, fun s hs h_loc_7349 => hTR s (Or.inr ⟨hs, h_loc_7349⟩), fun D hD => ?_⟩
  · let A : Subalgebra ℚ M := { O.toSubring with algebraMap_mem' := fun q => h_loc_7541 _ (R.algebraMap_mem q) }
    have hRA : R' ≤ A := sup_le (fun r hr => h_loc_7541 r hr) (Algebra.adjoin_le h_loc_9731)
    exact fun r hr => hRA hr
  obtain ⟨q, hq⟩ := hD none
  simp only [Option.elim] at hq
  obtain ⟨h_mem_2035, h_le_6475⟩ := h_loc_13804 D fun j => hD (some j)
  have h_le_1333 : ∀ r : ℚ, IsIntegral R' (r : M) := fun r =>
    is_integral_of_mem_subalgebra_3 (R := R') (x := (r : M)) (by rw [← eq_ratCast (algebraMap ℚ M) r]; exact R'.algebraMap_mem r)
  have exh_100 : ∀ b ∈ B, IsIntegral R' (D (τ - b) / (τ - b)) := by
    intro b hb
    rw [deriv_ratio_identity D hq (eva_108 hb)]
    have hu := is_integral_of_mem_subalgebra_3 (hTR _ (Or.inl ⟨b, hb, rfl⟩))
    exact ((h_le_1333 q).mul hu).add
      ((is_integral_mono_base hle (h_le_6475 _ (hsub b hb))).mul (isIntegral_one.sub hu))
  have h_loc_14607 : ∀ b ∈ B, IsIntegral R' (D ((τ - α) / (τ - b))) := by
    intro b hb
    rw [derivation_div_log_formula D (eva_108 hb), hq, Rat.smul_def, mul_div_cancel_right₀ _ hα0]
    exact (is_integral_of_mem_subalgebra_3 (hTR _ (Or.inl ⟨b, hb, rfl⟩))).mul ((h_le_1333 q).sub (exh_100 b hb))
  have exists_mvpolynomial_of_bivariate : ∀ p : MvPolynomial (Option γ) ℤ, Bounded_1 g p → aeval c p ≠ 0 →
      IsIntegral R' (D (aeval c p) / aeval c p) := by
    intro p hp hp0
    set P : Polynomial M := (optionEquivLeft ℤ γ p).map (aeval y).toRingHom with hP
    have exi_115 : aeval c p = P.eval τ := aeval_eq_eval_option_equiv c p
    have hP0 : P ≠ 0 := fun h => hp0 (by rw [exi_115, h, Polynomial.eval_zero])
    have scaled_root_bound : ∀ β ∈ P.roots, β ∈ B := fun β hβ =>
      alg_of_size_mono_1 (Nat.le_succ g) ⟨p, fun h => hp0 (by rw [h, map_zero]), hp, by
        rw [aeval_eq_eval_option_equiv]; exact (Polynomial.mem_roots hP0).1 hβ⟩
    have hfac : aeval c p = P.leadingCoeff * (P.roots.map fun β => τ - β).prod := by
      rw [exi_115]
      conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.card_roots_eq_natDegree (p := P))]
      simp [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def]
    have hlo_154 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hlead : Alg_102 (G' g) y P.leadingCoeff := by
      have e : P.leadingCoeff = aeval y ((optionEquivLeft ℤ γ p).coeff P.natDegree) := by
        rw [Polynomial.leadingCoeff, hP, Polynomial.coeff_map]
        rfl
      rw [e]
      exact alg_of_size_mono_1 hg2 (alg_of_size_normalized_eval y ((height_bound_option_equiv_left_1 hp).2 _))
    obtain ⟨h_ne_zero_42, height_bound_prod⟩ := log_derivative_prod_linear D (P.roots.map fun β => τ - β) (by
      intro x hx
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hx
      exact eva_108 (scaled_root_bound β hβ))
    rw [hfac, log_deriv_mul D hlo_154 h_ne_zero_42, height_bound_prod, Multiset.map_map]
    refine (is_integral_mono_base hle (h_le_6475 _ hlead)).add
      (Multiset.sum_induction _ _ (fun _ _ => IsIntegral.add) isIntegral_zero ?_)
    intro x hx
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hx
    exact exh_100 β (scaled_root_bound β hβ)
  have hquot : ∀ s, Quo_100 g c s → IsIntegral R' (D s / s) := by
    rintro s ⟨p, p', hp, hp', h_ne_zero_691, hs⟩
    by_cases hs0 : s = 0
    · rw [hs0, div_zero]
      exact isIntegral_zero
    have hp0 : aeval c p ≠ 0 := by rw [← hs]; exact mul_ne_zero h_ne_zero_691 hs0
    have e : s = aeval c p / aeval c p' := by rw [← hs]; field_simp
    rw [e, log_derivation_div D hp0 h_ne_zero_691]
    exact (exists_mvpolynomial_of_bivariate p hp hp0).sub (exists_mvpolynomial_of_bivariate p' hp' h_ne_zero_691)
  refine ⟨fun r hr => ?_, fun s hs => hquot s hs⟩
  have hr' : r ∈ Algebra.adjoin ℚ ((R : Set M) ∪ T) := by
    rwa [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine (integral_deriv_of_mem_adjoin R' D _ ?_ r hr').2
  rintro s (hs | hs)
  · exact ⟨is_integral_of_mem_subalgebra_3 (hle hs), is_integral_mono_base hle (h_mem_2035 s hs)⟩
  refine ⟨is_integral_of_mem_subalgebra_3 (hTR s hs), ?_⟩
  rcases hs with ⟨b, hb, rfl⟩ | ⟨hsq, h_loc_7349⟩
  · exact h_loc_14607 b hb
  · by_cases hs0 : s = 0
    · rw [hs0, map_zero]
      exact isIntegral_zero
    have e : D s = s * (D s / s) := by field_simp
    rw [e]
    exact (is_integral_of_mem_subalgebra_3 (hTR s (Or.inr ⟨hsq, h_loc_7349⟩))).mul (hquot s hsq)

end w_arith.LogarithmicHeights_1
