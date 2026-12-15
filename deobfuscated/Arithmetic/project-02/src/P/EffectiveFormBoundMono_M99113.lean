module

public import P.StableLiftOfPrimePowerWindow_M96912
public import P.Jump_M35996
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.ExistsDerivationOnTranscendenceBasis_M98637
public import P.LogHeightLeSumLogHeight_M61191

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Lang_1
open AbcStatement_1 NumberField Height MvPolynomial Module

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (hg : g ≤ g') : Bounded_1 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  simp [Bounded_1, Nat.one_le_two_pow]

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : Alg_102 g y x) (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, effective_form_bound_mono hb hg, hx⟩

private theorem mv_polynomial_mul_bounded_add {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q
  exact h hP hQ

private theorem bounded_finset_prod {σ τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded_1 g (f i)) : Bounded_1 (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ τ g g 0 0
  exact (h s f hf).2

private theorem height_bound_option_equiv_left_1 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : Bounded_1 g R) : height_polynomial_bound g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0
  exact h R hR

private theorem aeval_option_eq_eval {σ A : Type} [CommRing A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim a v) P =
      (optionEquivLeft ℤ σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem aeval_ne_zero_of_independent_vars {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {c : MvPolynomial τ ℤ} (hc : c ≠ 0) : aeval y c ≠ 0 := by
  intro h
  rw [← MvPolynomial.aeval_map_algebraMap ℚ] at h
  refine hc (map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
  rw [algebraicIndependent_iff.1 hy _ h, map_zero]

private theorem valuation_aeval {ι K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (Q : MvPolynomial ι ℤ) :
    aeval w Q ∈ z.A ∧ z.val (aeval w Q) = aeval (z.val ∘ w) Q := by
  classical
  set ψ : MvPolynomial ι ℤ →+* z.A := eval₂Hom (Int.castRingHom z.A) fun l => ⟨w l, hw l⟩
  have h1 : z.A.subtype.comp ψ = (aeval w).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ]
  have h2 : z.φ.comp ψ = (aeval (z.val ∘ w)).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ, FieldValuedPoint.val, hw l]
  have e : aeval w Q = ψ Q := (congrArg (· Q) h1).symm
  have hmem : aeval w Q ∈ z.A := e ▸ (ψ Q).2
  refine ⟨hmem, ?_⟩
  rw [FieldValuedPoint.val, dite_eq_left hmem, show (⟨aeval w Q, hmem⟩ : z.A) = ψ Q from Subtype.ext e]
  exact congrArg (· Q) h2

private theorem place_val_zero {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  rw [FieldValuedPoint.val, dite_eq_left z.A.zero_mem]
  exact map_zero z.φ

private theorem residue_congr_mul {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {a b : K}
    (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [FieldValuedPoint.val, dite_eq_left (z.A.mul_mem ha hb), FieldValuedPoint.val, dite_eq_left ha, FieldValuedPoint.val,
    dite_eq_left hb, ← map_mul]
  rfl

private theorem specialization_bound_of_alg_size {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {a : K} (ha : a ≠ 0)
    (h : a ∈ z.A) (h' : a⁻¹ ∈ z.A) : z.val a ≠ 0 := by
  have e := congrArg z.φ (show (⟨a, h⟩ : z.A) * ⟨a⁻¹, h'⟩ = 1 from Subtype.ext (mul_inv_cancel₀ ha))
  rw [map_mul, map_one] at e
  rw [FieldValuedPoint.val, dite_eq_left h]
  exact left_ne_zero_of_mul_eq_one e

private theorem archimedean_height_estimate_1 {F : Type} [Field F] [AdmissibleAbsValues F] {N : ℕ}
    (v : Fin N → F) (i j : Fin N) : logHeight₁ (v i / v j) ≤ logHeight v := by
  rw [logHeight₁_div_eq_logHeight,
    show (![v i, v j] : Fin 2 → F) = v ∘ ![i, j] by ext k; fin_cases k <;> rfl]
  exact logHeight_comp_le _ _

private theorem clear_coordinate_denominators {σ K : Type} [Field K] {N : ℕ} (x : σ → K) (f : Fin (N + 1) → K)
    (a b : Fin (N + 1) → MvPolynomial σ ℤ)
    (hab : ∀ i, aeval x (b i) * (f i / f 0) = aeval x (a i)) (i : Fin (N + 1)) :
    (∏ j, aeval x (b j)) / f 0 * f i = aeval x (a i * ∏ j ∈ Finset.univ.erase i, b j) := by
  rw [map_mul, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← hab i]
  ring

theorem number_field_extension_condition_holds_2 : number_field_extension_condition_10 := by
  intro G G' hG hL h_loc_11712 hR g P T f h_loc_24806 hind hq
  classical
  have h_le_422 := hG.1
  obtain ⟨h_mem_1466, h_loc_22492, hlo_138, -, -, -, -, -, h_loc_23042, -⟩ := hL
  let E : FinitelyIndexedField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_loc_24806.2.1 }
  set ρ : Fin P.n → P.K := fun i => f i.succ / f 0 with hρ
  have hxs : ∀ l, Alg_102 g E.y (P.x l) := h_loc_24806.2.2.1
  have h_le_6177 : ∀ i, Alg_102 (G^[1] g) E.y (ρ i) := fun i =>
    (h_loc_22492 E g (Fin (P.M + 1))).1 P.x (ρ i) hxs (hq i.succ)
  choose a b ha hb analytic_polynomial_condition_of_special_linear hab using hq
  set p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ :=
    fun i => a i * ∏ j ∈ Finset.univ.erase i, b j with hp
  set q : P.K := (∏ j, aeval P.x (b j)) / f 0 with h_arg_8980
  have hqf : ∀ i, q * f i = aeval P.x (p i) := clear_coordinate_denominators P.x f a b hab
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T h_loc_24806.2.1.injective.of_comp
  have hg1 : g ≤ G^[1] g := h_le_422.le_iterate_of_growth 1 g
  have hn1 : P.n + 1 ≤ G^[1] g := by have := h_le_422.add_two_le_majorant_1 g; have := h_loc_24806.1; simp; omega
  have hM1 : P.M + 1 ≤ G^[1] g := by have := h_le_422.add_two_le_majorant_1 g; have := h_loc_24806.1; simp; omega
  have form_nonneg_of_mem : P.n ≤ G^[1] g := (Nat.le_succ _).trans hn1
  have h_loc_16641 : P.n + (P.M + 1) + 1 ≤ G^[3] g :=
    h_le_422.lev_100 (h_le_422.lev_100 form_nonneg_of_mem hM1) ((by omega : 1 ≤ P.M + 1).trans (h_le_422.up hM1 (by norm_num)))
  have hpb : ∀ i, Bounded_1 (G^[3] g) (p i) := fun i => by
    refine effective_form_bound_mono (mv_polynomial_mul_bounded_add (ha i) (bounded_finset_prod _ _ fun j _ => hb j)) ?_
    have hc : (Finset.univ.erase i).card ≤ G^[1] g := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel]
      exact form_nonneg_of_mem
    exact h_le_422.lev_100 (h_le_422.up hg1 (by norm_num)) (h_le_422.mat_101 hc hg1)
  have h_linIndep_45 : ∀ l, ∃ R : MvPolynomial (Option (Fin P.n)) ℤ, R ≠ 0 ∧ Bounded_1 (G^[2] g) R ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x l) ρ) R = 0 := fun l => by
    refine hlo_138 E (G^[1] g) (Option (Fin P.n)) _ ⟨?_, ?_, ?_⟩ ?_
    · exact (Fintype.card_fin _).trans_le form_nonneg_of_mem
    · simpa using hn1
    · rintro (_ | i)
      exacts [alg_111 (hxs l) hg1, h_le_6177 i]
    · intro hi
      refine w_arith.V.PolynomialFieldExtensions.not_algebraic_independent_of_derivation_rank P.aev_100 (Fin.cons (P.x l) ρ) ?_
      have e : (Fin.cons (P.x l) ρ : Fin (P.n + 1) → P.K) =
          (fun o : Option (Fin P.n) => o.elim (P.x l) ρ) ∘ finSuccEquiv P.n := by
        ext k
        refine Fin.cases ?_ (fun i => ?_) k <;> simp
      rw [e]
      exact hi.comp _ (finSuccEquiv P.n).injective
  choose R hlo_118 hRb h_loc_15028 using h_linIndep_45
  set c : Fin (P.M + 1) → MvPolynomial (Fin P.n) ℤ :=
    fun l => (optionEquivLeft ℤ (Fin P.n) (R l)).leadingCoeff with hc
  have hc0 : ∀ l, c l ≠ 0 := fun l =>
    Polynomial.leadingCoeff_ne_zero.2 (by simpa using hlo_118 l)
  have hcs : ∀ l, Alg_102 (G^[4] g) E.y (aeval ρ (c l))⁻¹ := fun l => by
    have h1 : Alg_102 (G^[3] g) E.y (aeval ρ (c l)) :=
      (h_loc_22492 E (G^[2] g) (Fin P.n)).1 ρ _
        (fun i => alg_111 (h_le_6177 i) (h_le_422.iterate_le_size_add_mul (by norm_num) le_rfl))
        ⟨c l, 1, (height_bound_option_equiv_left_1 (hRb l)).2 _, bounded_of_variable_or_constant _, by simp, by simp⟩
    exact (h_mem_1466 E _ _ _ h1 h1).2.2.2.1
  have h_loc_13377 : Alg_102 (G^[5] g) E.y (aeval P.x (p 0))⁻¹ := by
    have h1 : Alg_102 (G^[4] g) E.y (aeval P.x (p 0)) :=
      (h_loc_22492 E (G^[3] g) (Fin (P.M + 1))).1 P.x _
        (fun l => alg_111 (hxs l) (h_le_422.le_iterate_of_growth 3 g))
        ⟨p 0, 1, hpb 0, bounded_of_variable_or_constant _, by simp, by simp⟩
    exact (h_mem_1466 E _ _ _ h1 h1).2.2.2.1
  set 𝒢 : Finset P.K := insert (aeval P.x (p 0))⁻¹
    (Finset.univ.image ρ ∪ Finset.univ.image fun l => (aeval ρ (c l))⁻¹) with h𝒢
  have h_loc_15553 : Field.subgroup_growth_condition (G^[5] g) E.y 𝒢 := by
    refine ⟨?_, ?_⟩
    · have hcard : 𝒢.card ≤ P.n + (P.M + 1) + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (Finset.card_image_le.trans (by simp))
            (Finset.card_image_le.trans (by simp)))) 1)
      exact hcard.trans (h_le_422.up h_loc_16641 (by norm_num))
    · intro w hw
      rw [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hw
      rcases hw with rfl | ⟨i, -, rfl⟩ | ⟨l, -, rfl⟩
      · exact h_loc_13377
      · exact alg_111 (h_le_6177 i) (h_le_422.iterate_le_size_add_mul (by norm_num) le_rfl)
      · exact alg_111 (hcs l) (h_le_422.iterate_le_size_add_mul (by norm_num) le_rfl)
  obtain ⟨h, h_loc_13043, hhx, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := h_loc_11712 E (G^[5] g) (Fin (P.M + 1)) P.x 𝒢
    ⟨(Fintype.card_fin _).trans_le (h_le_422.up form_nonneg_of_mem (by norm_num)),
      (Fintype.card_fin _).trans_le (h_le_422.up hM1 (by norm_num)),
      fun l => alg_111 (hxs l) (h_le_422.le_iterate_of_growth 5 g)⟩ P.integral_comparison_eq h_loc_15553
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩ := h_loc_23042 E (G^[6] g) (Fin (P.M + 1)) P.x T h rfl
    (fun l => alg_111 (hxs l) (h_le_422.le_iterate_of_growth 6 g)) h_loc_13043 hhx
  refine ⟨p, q, fun i => ⟨effective_form_bound_mono (hpb i) (hG.le le_rfl (by norm_num)), hqf i⟩, ?_⟩
  intro F _ _ y hy
  by_cases hhy : aeval y h = 0
  · exact Or.inl ⟨H, h_ne_zero_173, effective_form_bound_mono h_loc_24104 (hG.le (i := 7) le_rfl (by norm_num)), h_loc_9833 F y hy hhy⟩
  right
  obtain ⟨z, h_loc_22566, hzx⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings F y hy hhy
  have hxA : ∀ l, P.x l ∈ z.A := fun l => (hzx l).1
  have com_102 : ∀ Q, z.val (aeval P.x Q) = aeval y Q := fun Q => by
    rw [(valuation_aeval z P.x hxA Q).2]
    exact congrArg (aeval · Q) (funext fun l => (hzx l).2)
  have h_le_5125 : ∀ i, ρ i ∈ z.A := fun i =>
    h_loc_22566 _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i))))
  have h_loc_24499 : ∀ l, (aeval ρ (c l))⁻¹ ∈ z.A := fun l =>
    h_loc_22566 _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ l))))
  set filtered_coefficient_height_estimate : Fin (P.n + 1) → F := fun i => aeval y (p i) with hpy
  have h_loc_1999 : ∀ i, logHeight₁ (z.val (ρ i)) ≤ logHeight filtered_coefficient_height_estimate := fun i => by
    have eq_zero_of_rat_mul_integral : f 0 ≠ 0 := fun h0 => by
      have h := hind.transcendental i
      rw [show ρ i = 0 by simp [hρ, h0]] at h
      exact h isAlgebraic_zero
    have hp0 : aeval P.x (p 0) ≠ 0 := by
      rw [← hqf 0]
      exact mul_ne_zero (div_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => analytic_polynomial_condition_of_special_linear j) eq_zero_of_rat_mul_integral) eq_zero_of_rat_mul_integral
    have hrel : aeval P.x (p 0) * ρ i = aeval P.x (p i.succ) := by
      rw [← hqf 0, ← hqf i.succ, hρ]
      field_simp
    have h_loc_18262 := (valuation_aeval z P.x hxA (p 0)).1
    have hu0 : filtered_coefficient_height_estimate 0 ≠ 0 := by
      rw [show filtered_coefficient_height_estimate 0 = aeval y (p 0) from rfl, ← com_102]
      exact specialization_bound_of_alg_size z hp0 h_loc_18262 (h_loc_22566 _ (Finset.mem_insert_self _ _))
    have e : z.val (ρ i) = filtered_coefficient_height_estimate i.succ / filtered_coefficient_height_estimate 0 := by
      rw [eq_div_iff hu0, show filtered_coefficient_height_estimate i.succ = aeval y (p i.succ) from rfl,
        show filtered_coefficient_height_estimate 0 = aeval y (p 0) from rfl, ← com_102, ← com_102, ← hrel, residue_congr_mul z h_loc_18262 (h_le_5125 i),
        mul_comm]
    rw [e]
    exact archimedean_height_estimate_1 filtered_coefficient_height_estimate i.succ 0
  have scaled_root_bound : ∀ l, ht (y l) ≤ G (G^[2] g) * (1 + ∑ i, ht (z.val (ρ i))) := fun l => by
    have h_analytic_18 : ∀ o : Option (Fin P.n), o.elim (P.x l) ρ ∈ z.A := by
      rintro (_ | i)
      exacts [hxA l, h_le_5125 i]
    have h_loc_21327 := (valuation_aeval z _ h_analytic_18 (R l)).2
    rw [h_loc_15028 l, place_val_zero] at h_loc_21327
    have e : z.val ∘ (fun o : Option (Fin P.n) => o.elim (P.x l) ρ) =
        fun o => o.elim (y l) (z.val ∘ ρ) := by
      funext o
      cases o <;> simp [(hzx l).2]
    rw [e, aeval_option_eq_eval] at h_loc_21327
    refine hR (G^[2] g) F (Fin P.n) (z.val ∘ ρ) (y l) _ (height_bound_option_equiv_left_1 (hRb l))
      ⟨(optionEquivLeft ℤ (Fin P.n) (R l)).natDegree, ?_⟩ h_loc_21327.symm
    have wed_100 := valuation_aeval z ρ h_le_5125 (c l)
    change aeval (z.val ∘ ρ) (c l) ≠ 0
    rw [← wed_100.2]
    exact specialization_bound_of_alg_size z (aeval_ne_zero_of_independent_vars hind (hc0 l)) wed_100.1 (h_loc_24499 l)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_lt_325 : 0 ≤ logHeight filtered_coefficient_height_estimate := logHeight_nonneg _
  set vanishing_of_many_curve_points_2 : ℝ := (G (G^[2] g) : ℝ) with matrix_geometry_identity
  have matrix_geometry_identity : 0 ≤ vanishing_of_many_curve_points_2 := Nat.cast_nonneg _
  have h_loc_18213 : ∀ l, logHeight₁ (y l) ≤ vanishing_of_many_curve_points_2 * (finrank ℚ F + P.n * logHeight filtered_coefficient_height_estimate) := fun l => by
    have h2 : ∑ i, ht (z.val (ρ i)) ≤ P.n * (logHeight filtered_coefficient_height_estimate / finrank ℚ F) :=
      (Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right (h_loc_1999 i) hd.le).trans
        (by simp)
    have h3 : logHeight₁ (y l) = finrank ℚ F * ht (y l) := by
      rw [ht]; field_simp
    rw [h3]
    calc (finrank ℚ F : ℝ) * ht (y l)
        ≤ finrank ℚ F * (vanishing_of_many_curve_points_2 * (1 + P.n * (logHeight filtered_coefficient_height_estimate / finrank ℚ F))) :=
          mul_le_mul_of_nonneg_left ((scaled_root_bound l).trans
            (mul_le_mul_of_nonneg_left (by linarith) matrix_geometry_identity)) hd.le
      _ = vanishing_of_many_curve_points_2 * (finrank ℚ F + P.n * logHeight filtered_coefficient_height_estimate) := by field_simp
  have hconst : (P.M + 1) * (P.n + 1) * G (G^[2] g) ≤ G' g := by
    have h4 : (P.M + 1) * (P.n + 1) ≤ G^[4] g :=
      h_le_422.mat_101 (h_le_422.up hM1 (by norm_num : 1 ≤ 3)) (h_le_422.up hn1 (by norm_num : 1 ≤ 3))
    have h3 : G (G^[2] g) ≤ G^[4] g :=
      h_le_422.up (Function.iterate_succ_apply' G 2 g).ge (by norm_num : 3 ≤ 4)
    exact hG.le (h_le_422.mat_101 h4 h3) (by norm_num : 5 ≤ 99)
  calc logHeight y ≤ ∑ l, logHeight₁ (y l) := w_arith.V.PolynomialFieldExtensions.log_height_le_sum_log_height y
    _ ≤ ∑ _l : Fin (P.M + 1), vanishing_of_many_curve_points_2 * (finrank ℚ F + P.n * logHeight filtered_coefficient_height_estimate) :=
      Finset.sum_le_sum fun l _ => h_loc_18213 l
    _ = (P.M + 1) * vanishing_of_many_curve_points_2 * (finrank ℚ F + P.n * logHeight filtered_coefficient_height_estimate) := by simp; ring
    _ ≤ (P.M + 1) * vanishing_of_many_curve_points_2 * ((P.n + 1) * (finrank ℚ F + logHeight filtered_coefficient_height_estimate)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = ((P.M + 1) * (P.n + 1) * G (G^[2] g) : ℕ) * (finrank ℚ F + logHeight filtered_coefficient_height_estimate) := by
      push_cast; ring
    _ ≤ G' g * (finrank ℚ F + logHeight filtered_coefficient_height_estimate) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hconst) (by positivity)

end w_arith.V.EffectiveForm_1.Lang_1
