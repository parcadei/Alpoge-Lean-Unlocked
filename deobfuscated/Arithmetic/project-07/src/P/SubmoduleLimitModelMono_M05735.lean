module
public import P.IntermediateFieldBound_M38959

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel

private theorem abc_height_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem binary_height_nonneg {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ height_1 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abc_height_nonneg _

private theorem degree_le_mono {k : Type} [Field k] {P : k[X][X]} {g g' : ℕ} (hg : g ≤ g') (h : DegreeLe_1 P g) :
    DegreeLe_1 P g' :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

private theorem submodule_limit_model_mono_1 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y : K} {g g' : ℕ}
    {H H' : ℝ} {f : K} (hg : g ≤ g') (hH : H ≤ H') (h : SubmoduleLimitModel F t y g H f) : SubmoduleLimitModel F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_8034, h_ne_zero_85, he⟩ := h
  exact ⟨A, B, hB, degree_le_mono hg hA, h_le_2249.trans hg, fun i j => (h_loc_8034 i j).trans hH,
    fun j => (h_ne_zero_85 j).trans hH, he⟩

private theorem differential_continuity_mono {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : chart_representation_and_extension_laws G) : chart_representation_and_extension_laws G' := by
  intro F K _ _ _ _ P t y D g H hM hD hP0 hH
  have H0 : 0 ≤ H := (binary_height_nonneg P).trans hH
  have h_le_422 : (G g : ℝ) ≤ G' g := by exact_mod_cast h g
  obtain ⟨h1, h2⟩ := hP F K P t y D g H hM hD hP0 hH
  refine ⟨h1.trans (by exact_mod_cast h g), fun a b ha hb => ?_⟩
  obtain ⟨r1, r2, add_le_mul_add_div⟩ := h2 a b ha hb
  refine ⟨fun f hf => submodule_limit_model_mono_1 (h g) ?_ (r1 f hf), fun ha0 => ?_, fun h_loc_21159 => ?_⟩
  · exact mul_le_mul_of_nonneg_right h_le_422 (by linarith)
  · refine (Set.encard_le_encard fun O hO => ?_).trans ((r2 ha0).trans (by exact_mod_cast h g))
    rcases hO with hO | hO
    · exact Or.inl hO
    · refine Or.inr (lt_of_le_of_lt ?_ hO)
      exact mul_le_mul_of_nonneg_right h_le_422
        (by have := abc_height_nonneg (value_1 O t); have := abc_height_nonneg (value_1 O y); linarith)
  · refine (Set.encard_le_encard fun O hO => ?_).trans ((add_le_mul_add_div h_loc_21159).trans (by exact_mod_cast h g))
    simp only [Set.mem_ofPred_eq] at hO ⊢
    refine lt_of_le_of_lt ?_ hO
    exact mul_le_mul_of_nonneg_right h_le_422 (by have := abc_height_nonneg (value_1 O a); linarith)

private theorem algebraic_field_bound_mono {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : window_growth_condition G) :
    window_growth_condition G' := by
  intro k K _ _ _ _ P t y n hC hM hD
  obtain ⟨h1, h2⟩ := hP k K P t y n hC hM hD
  refine ⟨fun hp => (h1 hp).trans ?_, h2.trans (h n)⟩
  gcongr
  exact_mod_cast h n

private theorem abs_value_bound_mono {F : Type} [Field F] {w : AbsoluteValue F ℝ} {N N' : ℕ} {x : F} {B B' : ℝ} (hN : N ≤ N')
    (hB : B ≤ B') (hB0 : 0 ≤ B) (h : abs_value_bound w N x B) : abs_value_bound w N' x B' := by
  refine ⟨h.1.trans ?_, fun hw => (h.2 hw).trans hB⟩
  exact mul_le_mul (by exact_mod_cast hN) hB hB0 (Nat.cast_nonneg _)

private theorem absolute_value_bound_mono_1 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : absolute_value_bound_condition_5 G) : absolute_value_bound_condition_5 G' := by
  intro F K _ _ _ _ 𝓑 P y g H hS
  have H0 : 0 ≤ H := (binary_height_nonneg P).trans hS.height_le
  have h_le_422 : (G g : ℝ) ≤ G' g := by exact_mod_cast h g
  obtain ⟨Ξ, S, hcard, h_loc_23822, hSc, h_loc_3471⟩ := hP F K 𝓑 P y g H hS
  refine ⟨Ξ, S, hcard.trans (h g), fun u hu => ⟨(h_loc_23822 u hu).1, submodule_limit_model_mono_1 (h g)
    (mul_le_mul_of_nonneg_right h_le_422 (by linarith)) (h_loc_23822 u hu).2⟩,
    fun c hc => ⟨(hSc c hc).1, (hSc c hc).2.trans (mul_le_mul_of_nonneg_right h_le_422 (by linarith))⟩, ?_⟩
  intro O H' hPl wed_100 w
  obtain ⟨ha, hb⟩ := h_loc_3471 O H' hPl wed_100 w
  refine ⟨fun ν hν hc => ?_, hb⟩
  obtain ⟨u, hu, hu'⟩ := ha ν hν hc
  refine ⟨u, hu, fun a => abs_value_bound_mono (h g) ?_ ?_ (hu' a)⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hν (h g)) (AbsoluteValue.nonneg _ _)
  · exact mul_nonneg (pow_nonneg (by linarith) _) (AbsoluteValue.nonneg _ _)

private theorem ht_nonneg_1 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem bivariate_height_nonneg {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ height_1 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_1 _

private theorem submodule_limit_model_mono {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ}
    {H H' : ℝ} (hr : SubmoduleLimitModel F t y g H f) (hg : g ≤ g') (hH : H ≤ H') : SubmoduleLimitModel F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_13737, hBc, he⟩ := hr
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_le_2249.trans hg,
    fun i j => (h_loc_13737 i j).trans hH, fun j => (hBc j).trans hH, he⟩

private theorem mv_polynomial_bound_mono {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : absolute_height_condition G) : absolute_height_condition G' := by
  intro F K _ _ _ _ 𝓑 P₀ y g D₀ H q P z hS hPl hN hE v wed_100
  exact hP F K 𝓑 P₀ y g D₀ H q P z hS hPl hN hE v fun e he D h1 h2 => wed_100 e he D h1 (h2.trans (h _))

private theorem finite_family_bound_mono {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : global_height_bound G) :
    global_height_bound G' := by
  intro F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hE e he D β
  have hH : 0 ≤ 1 + H := by linarith [hS.height_le, bivariate_height_nonneg P₀]
  exact (hP F K 𝓑 P₀ y g H q P z hS hPl hN hE e he D β).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h _) hH)

private theorem finite_set_bound_mono_1 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : monomial_coeff_membership_condition G) :
    monomial_coeff_membership_condition G' := by
  intro F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hE
  have hH : 0 ≤ 1 + H := by linarith [hS.height_le, bivariate_height_nonneg P₀]
  obtain ⟨Γ, hc, hR, hV⟩ := hP F K 𝓑 P₀ y g H q P z hS hPl hN hE
  refine ⟨Γ, hc.trans (h g), fun f hf => submodule_limit_model_mono (hR f hf) (h g)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h g) hH), ?_⟩
  intro M _ _ _ x k D L S hM hx hD hL hT e he β
  exact S.mono _ _ _ _ _ le_rfl (h _) (hV M x k D L S hM hx ((h _).trans hD) hL hT e he β)

private theorem ht_nonneg_3 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem polynomial_pair_height_nonneg {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ height_1 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_3 _

private theorem finite_set_estimate_mono {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : coordinate_height_estimate_condition G) : coordinate_height_estimate_condition G' := by
  intro N Q err h_le_6850 F K _ _ _ _ P₀ t y D g g' H A M φ _ _ _ _ _ P q Φ 𝒰 S T hM hD exists_weighted_homogeneous_monic_relation hH hq hcard h_loc_4793 h𝒰 hS hg'
    hQ hT
  obtain ⟨x, z, hx, hz, hu, h_loc_23822⟩ := hP N Q err h_le_6850 F K P₀ t y D g g' H A M φ P q Φ 𝒰 S T hM hD exists_weighted_homogeneous_monic_relation hH hq hcard
    h_loc_4793 h𝒰 hS ((h g).trans hg') hQ (lt_of_le_of_lt (by exact_mod_cast h (g + N g')) hT)
  refine ⟨x, z, hx, hz, hu, fun Ξ h_loc_1905 h_arg_3508 => ?_⟩
  have hS' := h_loc_23822 Ξ h_loc_1905 h_arg_3508
  have hX : 0 ≤ 1 + H + ∑ i, (ht (value_1 (x i) t) + ht (value_1 (x i) y)) := by
    have h0 : 0 ≤ H := (polynomial_pair_height_nonneg P₀).trans hH
    have : 0 ≤ ∑ i, (ht (value_1 (x i) t) + ht (value_1 (x i) y)) :=
      Finset.sum_nonneg fun i _ => add_nonneg (ht_nonneg_3 _) (ht_nonneg_3 _)
    linarith
  have hle : (G g : ℝ) * (1 + H + ∑ i, (ht (value_1 (x i) t) + ht (value_1 (x i) y))) / (g' + 1) +
      max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) ≤
      (G' g : ℝ) * (1 + H + ∑ i, (ht (value_1 (x i) t) + ht (value_1 (x i) y))) / (g' + 1) +
      max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) := by
    gcongr
    exact_mod_cast h g
  exact fun a b ha hb hw => (hS' a b ha hb hw).trans hle

private theorem matrix_bound_mono {G G' : ℕ → ℕ} (hpos : ∀ b, 0 < G b) (h : ∀ b, G b ≤ G' b)
    (hP : absolute_value_property G) : absolute_value_property G' := by
  intro F K _ _ _ _ 𝓑 y H B q M _ _ P j o a₀ a₁ x z hC hS ho hM hPl hE dif_105 h_loc_16134 log_height_rat_cast_le_1
  obtain ⟨P', t', y', hm, hd, hh⟩ := hP F K 𝓑 y H B q M P j o a₀ a₁ x z hC hS ho hM hPl hE dif_105 h_loc_16134 log_height_rat_cast_le_1
  refine ⟨P', t', y', hm, hd, ?_⟩
  by_cases hB : 0 ≤ 1 + B
  · exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h _) hB)
  · exfalso
    have h0 := polynomial_pair_height_nonneg P'
    have hg : (0 : ℝ) < G (prime_matrix_condition_of_siegel_geometry F K) := by exact_mod_cast hpos _
    have : (G (prime_matrix_condition_of_siegel_geometry F K) : ℝ) * (1 + B) < 0 := mul_neg_of_pos_of_neg hg (by linarith)
    linarith

private theorem field_extension_bound_mono {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : curve_model_descent_with_point_lifting G) :
    curve_model_descent_with_point_lifting G' := by
  intro F₀ F K _ _ _ _ _ _ _ P t y g hC hD hM
  obtain ⟨K₀, ist_101, ite_101, t₀, y₀, B, h1, h2, h3, hB, h5, abv_100⟩ := hP F₀ F K P t y g hC hD hM
  exact ⟨K₀, ist_101, ite_101, t₀, y₀, B, h1, h2, h3, hB.trans (by exact_mod_cast h g), h5, abv_100⟩

private theorem log_abs_discr_nonneg_1 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := NumberField.discr_ne_zero F
  have h1 : (1 : ℤ) ≤ |discr F| := Int.one_le_abs h
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := Int.cast_le.mpr h1
  simpa [Int.cast_abs] using h2

private theorem error_bound_mono_3 {N N' : ℕ → ℕ} {Q : ℕ → ℕ → Prop} {err err' : ℕ → ℕ → ℝ → ℝ}
    (hN : ∀ g, N g ≤ N' g) (hlo_101 : ∀ g d L, 0 ≤ L → err g d L ≤ err' g d L) (hP : rational_fiber_card_bound N Q err) :
    rational_fiber_card_bound N' Q err' := by
  intro g Z σ ν _ _ _ _ _ ρ hcard hB F _ _ hQ z T hV hD
  have hD' : point_set_condition (N g) T := fun H hH exists_weighted_homogeneous_monic_relation => hD H hH (exists_weighted_homogeneous_monic_relation.trans (hN g))
  obtain ⟨p, hp, hs⟩ := hP g Z σ ν ρ hcard hB F hQ z T hV hD'
  refine ⟨p, hp, fun a b ha hb => (hs a b ha hb).trans ?_⟩
  have := hlo_101 g (finrank ℚ F) _ (log_abs_discr_nonneg_1 F)
  linarith

private theorem growth_condition_mono_2 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : linear_ideal_degree_growth_condition G) : linear_ideal_degree_growth_condition G' := by
  refine error_bound_mono_3 h (fun g d L hL => ?_) hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h _) (by linarith)

private theorem degree_bound_mono_1 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : degree_bound_condition_1 G) :
    degree_bound_condition_1 G' := by
  refine error_bound_mono_3 h (fun g d L _ => ?_) hP
  have : (G g : ℝ) ≤ G' g := by exact_mod_cast h g
  linarith

private theorem intermediate_field_bound_mono {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : field_growth_function_condition G) :
    field_growth_function_condition G' := by
  intro F _ _
  obtain ⟨h1, h2⟩ := hP F
  refine ⟨fun T H hT hH hx => (h1 T H hT hH hx).trans ?_, fun H => (h2 H).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h _) (by linarith)
  · exact_mod_cast h _

private theorem one_add_log_abs_discr_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := NumberField.discr_ne_zero F
    exact_mod_cast Int.one_le_abs this
  linarith [Real.log_nonneg h]

private theorem logarithmic_bound_mono_1 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : intermediate_field_height_bound_spec G) :
    intermediate_field_height_bound_spec G' := by
  intro F _ _ K _ _ hC hg h_mem_1423
  obtain ⟨P, t, y, hM, hD, hH⟩ := hP F K hC hg (lt_of_le_of_lt (by exact_mod_cast h _) h_mem_1423)
  refine ⟨P, t, y, hM, ⟨hD.1.trans (h _), fun i => (hD.2 i).trans (h _)⟩, hH.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h _) (one_add_log_abs_discr_nonneg F)

private theorem growth_condition_mono {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : unary_growth_condition_1 G) :
    unary_growth_condition_1 G' := by
  intro F _ _ K _ _ hC hg
  exact (hP F K hC hg).trans (by exact_mod_cast h _)

private theorem auxiliary_growth_condition_mono {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : nat_function_growth_condition_2 G) :
    nat_function_growth_condition_2 G' := by
  intro n F _ _ K _ _ P t y h1 h2 h3 h4 h5
  exact (hP n F K P t y h1 h2 h3 h4 h5).trans (by exact_mod_cast h _)

public theorem intermediate_field_bound_23 : intermediate_field_bound_6 := by
  intro h_loc_12207 h_arg_7112 h_subset_62 h_le_6322 hKr h_le_5382 h_mem_1663 analytic_polynomial_condition_13 h_arg_991 h_loc_10887 differential_condition hRE h_mem_2241 hSE h_ne_zero_828 h_arg_10622 h_loc_9028 h_arg_13205 hFE h_loc_14001 hBN h_mem_1944 h_loc_9608 h_mem_389
    hAB h_arg_10659 h_le_4621 h_le_891 h_loc_14366 h_loc_108 h_loc_19122 h_loc_8440 h_loc_2549 h_loc_18551 h_arg_3451 h_arg_1828 h_arg_5513 analytic_condition_12 hNF h_loc_17465 h_arg_12960 h_loc_23420 h_mem_1894 h_mem_2400 hNM residue_constant_3 hKW hUS h_le_8462 h_le_5373 G G' blo_104
  obtain ⟨hG, h_le_5336⟩ := blo_104
  have h_loc_11848 : weighted_polynomial_filtration_extension := h_arg_10659 h_le_6322
  have h_loc_15869 : truncation_filtration_criterion := h_le_4621 h_le_6322
  have h_loc_15349 : absolute_value_bound_4 := h_loc_108 h_subset_62
  have h_loc_13185 : BoundedCurveFrames genus_bound_1 := h_loc_19122 hSE h_mem_2241
  obtain ⟨-, -, h_arg_6744, h_arg_11280, -, -, -, h_arg_12342, h_le_743, h_arg_31, -⟩ := h_loc_12207 G hG
  obtain ⟨-, -, h_arg_3345, -, -, -, -, -, h_arg_7149, h_arg_7654, -⟩ := h_loc_12207 (jump_1 G) h_arg_6744
  obtain ⟨-, -, -, h_arg_9235, -, -, -, h_arg_6407, h_arg_12084, -, -⟩ := h_loc_12207 (jump_1 (jump_1 G)) h_arg_3345
  have h_loc_8026 : Lift G G^[99 ^ 1] := by
    have h := h_arg_12342 0 1 (by norm_num)
    rwa [pow_zero, Function.iterate_one] at h
  have continuous_polynomial_condition_36 : Lift G^[99 ^ 1] G^[99 ^ 2] := h_arg_12342 1 2 (by norm_num)
  have h_loc_5246 : Lift G^[99 ^ 2] G^[99 ^ 3] := h_arg_12342 2 3 (by norm_num)
  have diagonal_exponent_le_add_one : ∀ b, G^[99 ^ 1] b ≤ G^[99 ^ 2] b := fun b => h_arg_11280 _ _ b b (by norm_num) le_rfl
  have h_le_303 : ∀ b, G^[99 ^ 1] b ≤ jump_1 G b := fun b => h_le_743 1 (by norm_num) b
  have h_le_6931 : ∀ b, G^[99 ^ 2] b ≤ jump_1 G b := fun b => h_le_743 2 (by norm_num) b
  have h_le_5647 : ∀ b, G^[99 ^ 3] b ≤ jump_1 G b := fun b => h_le_743 3 (by norm_num) b
  have h_le_742 : ∀ b, G b ≤ jump_1 G b := fun b => by
    have h := h_le_743 0 (by norm_num) b
    rwa [pow_zero, Function.iterate_one] at h
  have h_loc_13563 : theta_locus_at 1 G (jump_1 G) := by
    have h := h_arg_31 1 0
    rwa [Nat.add_zero, Function.iterate_one] at h
  have h_loc_18449 : theta_locus_at 1 (jump_1 G) (jump_1 (jump_1 G)) := by
    have h := h_arg_7654 1 0
    rwa [Nat.add_zero, Function.iterate_one] at h
  have h_le_8320 : ∀ b, jump_1 G b ≤ jump_1 (jump_1 G) b := fun b => by
    have h := h_arg_7149 0 (by norm_num) b
    rwa [pow_zero, Function.iterate_one] at h
  have h_loc_16735 : Lift (jump_1 (jump_1 G)) (jump_1 (jump_1 G))^[99 ^ 1] := by
    have h := h_arg_6407 0 1 (by norm_num)
    rwa [pow_zero, Function.iterate_one] at h
  have h_loc_2893 : Lift (jump_1 (jump_1 G))^[99 ^ 1] (jump_1 (jump_1 G))^[99 ^ 2] := h_arg_6407 1 2 (by norm_num)
  have h_loc_22148 : Lift (jump_1 (jump_1 G))^[99 ^ 2] (jump_1 (jump_1 G))^[99 ^ 3] := h_arg_6407 2 3 (by norm_num)
  have h_le_7616 : ∀ b, jump_1 (jump_1 G) b ≤ (jump_1 (jump_1 G))^[99 ^ 1] b := fun b => by
    have h := h_arg_9235 1 (99 ^ 1) b b (by norm_num) le_rfl
    rwa [Function.iterate_one] at h
  have h_le_920 : ∀ b, jump_1 (jump_1 G) b ≤ (jump_1 (jump_1 G))^[99 ^ 2] b := fun b => by
    have h := h_arg_9235 1 (99 ^ 2) b b (by norm_num) le_rfl
    rwa [Function.iterate_one] at h
  have spe_100 : jump_1^[3] G = jump_1 (jump_1 (jump_1 G)) := rfl
  have h_le_8786 : ∀ b, jump_1 (jump_1 (jump_1 G)) b ≤ G' b := fun b => by
    have h := (h_arg_31 3 2).2 b
    rw [spe_100] at h
    exact h.trans (h_le_5336 b)
  have h_le_7794 : ∀ b, (jump_1 (jump_1 G))^[99 ^ 2] b ≤ G' b := fun b => (h_arg_12084 2 (by norm_num) b).trans (h_le_8786 b)
  have h_le_8035 : ∀ b, (jump_1 (jump_1 G))^[99 ^ 3] b ≤ G' b := fun b => (h_arg_12084 3 (by norm_num) b).trans (h_le_8786 b)
  have h_loc_8032 : chart_representation_and_extension_laws G^[99 ^ 1] := h_loc_8440 h_subset_62 G _ h_loc_8026
  have h_loc_1566 : filtered_series_congruence_spec G^[99 ^ 1] := h_le_891 h_le_6322 G _ h_loc_8026
  have h_loc_4144 : field_extension_growth_condition G^[99 ^ 1] := analytic_condition_12 G _ h_loc_8026
  have h_loc_16243 : field_growth_function_condition G^[99 ^ 1] := h_arg_3451 G _ h_loc_8026
  have h_loc_14870 : window_growth_condition G^[99 ^ 1] := h_arg_1828 differential_condition G _ h_loc_8026
  have h_loc_16722 : curve_model_descent_with_point_lifting G^[99 ^ 1] := h_arg_5513 h_subset_62 analytic_polynomial_condition_13 h_arg_991 h_loc_10887 G _ h_loc_8026
  have h_loc_18488 : absolute_value_property G^[99 ^ 1] := hNM h_subset_62 h_mem_2241 h_loc_13185 G _ h_loc_8026
  have h_loc_13397 : absolute_value_bound_condition_5 G^[99 ^ 2] := h_loc_18551 h_subset_62 h_mem_2241 _ _ continuous_polynomial_condition_36 h_loc_8032
  have FiniteCombinatorics_1 : number_field_polynomial_growth G^[99 ^ 2] := h_loc_17465 h_subset_62 _ _ continuous_polynomial_condition_36 h_loc_8032
  have h_loc_4333 : absolute_height_condition G^[99 ^ 2] := hNF hKr hAB h_mem_2241 h_mem_1944 h_subset_62 _ _ continuous_polynomial_condition_36 h_loc_8032 h_loc_4144
  have h_loc_16131 : monomial_coeff_membership_condition G^[99 ^ 2] :=
    h_loc_23420 h_ne_zero_828 h_arg_10622 h_loc_15349 h_loc_9028 h_arg_13205 hFE h_loc_14001 hBN h_mem_1944 h_le_6322 h_loc_11848 h_loc_15869 _ _ continuous_polynomial_condition_36 h_loc_8032 h_loc_1566
  have h_loc_18762 : coordinate_height_estimate_condition G^[99 ^ 2] := h_mem_1894 h_subset_62 h_loc_15349 h_arg_7112 _ _ continuous_polynomial_condition_36 h_loc_8032
  have root_coroot_compatible_card_bound : chart_representation_and_extension_laws G^[99 ^ 2] := differential_continuity_mono diagonal_exponent_le_add_one h_loc_8032
  have h_loc_3119 : global_height_bound G^[99 ^ 3] := h_arg_12960 h_subset_62 _ _ h_loc_5246 root_coroot_compatible_card_bound FiniteCombinatorics_1
  have h_loc_22495 : growth_window_condition (jump_1 G) := h_loc_14366 h_loc_12207 h_le_6322 h_loc_11848 G _ h_loc_13563
  have h_loc_5757 : chart_representation_and_extension_laws (jump_1 G) := differential_continuity_mono h_le_303 h_loc_8032
  have h_loc_10570 : absolute_value_bound_condition_5 (jump_1 G) := absolute_value_bound_mono_1 h_le_6931 h_loc_13397
  have h_loc_10198 : absolute_height_condition (jump_1 G) := mv_polynomial_bound_mono h_le_6931 h_loc_4333
  have h_loc_13419 : global_height_bound (jump_1 G) := finite_family_bound_mono h_le_5647 h_loc_3119
  have h_loc_2608 : monomial_coeff_membership_condition (jump_1 G) := finite_set_bound_mono_1 h_le_6931 h_loc_16131
  have h_loc_16360 : place_comparison_condition_1 (jump_1 (jump_1 G)) :=
    h_mem_2400 h_loc_12207 h_subset_62 h_ne_zero_828 h_loc_15349 h_mem_1944 h_mem_2241 h_loc_9608 h_mem_389 h_le_6322 h_loc_11848 h_arg_7112 _ _ h_loc_18449 h_loc_5757 h_loc_10570 h_loc_10198 h_loc_13419 h_loc_2608 h_loc_22495
  have h_loc_6370 : reduced_model_with_bounded_coordinates (jump_1 (jump_1 G)) := h_loc_2549 h_loc_12207 hRE differential_condition h_mem_2241 _ _ h_loc_18449 h_loc_5757
  have h_loc_24038 : chart_representation_and_extension_laws (jump_1 (jump_1 G)) := differential_continuity_mono h_le_8320 h_loc_5757
  have h_loc_22228 : absolute_value_bound_condition_5 (jump_1 (jump_1 G)) := absolute_value_bound_mono_1 h_le_8320 h_loc_10570
  have h_loc_10832 : coordinate_height_estimate_condition (jump_1 (jump_1 G)) := finite_set_estimate_mono (fun b => (h_le_6931 b).trans (h_le_8320 b)) h_loc_18762
  have h_lt_1342 : ∀ b, 0 < G^[99 ^ 1] b := fun b => by
    have h1 : G b ≤ G^[99 ^ 1] b := by
      have h := h_arg_11280 1 (99 ^ 1) b b (by norm_num) le_rfl
      rwa [Function.iterate_one] at h
    exact lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (hG.2 b)) h1
  have h_loc_4973 : absolute_value_property (jump_1 (jump_1 G)) :=
    matrix_bound_mono h_lt_1342 (fun b => (h_le_303 b).trans (h_le_8320 b)) h_loc_18488
  have modular_index_bound : number_field_norm_condition (jump_1 (jump_1 G))^[99 ^ 1] := hKW h_subset_62 h_mem_2241 h_ne_zero_828 _ _ h_loc_16735 h_loc_24038 h_loc_6370 h_loc_10832 h_loc_16360 h_loc_4973
  have RankedValueSpace : exceptional_height_cardinality_bound (jump_1 (jump_1 G))^[99 ^ 1] := residue_constant_3 h_subset_62 h_mem_2241 _ _ h_loc_16735 h_loc_24038 h_loc_6370 h_loc_22228 h_loc_10832
  have h_le_6706 : ∀ b, G b ≤ (jump_1 (jump_1 G))^[99 ^ 1] b := fun b =>
    ((h_le_742 b).trans (h_le_8320 b)).trans (h_le_7616 b)
  have h_le_5841 : ∀ b, G^[99 ^ 1] b ≤ (jump_1 (jump_1 G))^[99 ^ 1] b := fun b =>
    ((h_le_303 b).trans (h_le_8320 b)).trans (h_le_7616 b)
  constructor
  · intro h_loc_6384
    have US := hUS h_le_5382 _ _ h_loc_2893 RankedValueSpace modular_index_bound (growth_condition_mono_2 h_le_6706 h_loc_6384)
    exact logarithmic_bound_mono_1 h_le_7794 US
  · intro h_arg_5033
    have h_loc_3447 := h_le_8462 h_subset_62 h_le_5382 h_mem_1663 _ _ h_loc_2893 (intermediate_field_bound_mono h_le_5841 h_loc_16243) (field_extension_bound_mono h_le_5841 h_loc_16722) RankedValueSpace modular_index_bound
      (degree_bound_mono_1 h_le_6706 h_arg_5033)
    have h_le_7337 : ∀ b, G^[99 ^ 1] b ≤ (jump_1 (jump_1 G))^[99 ^ 2] b := fun b =>
      ((h_le_303 b).trans (h_le_8320 b)).trans (h_le_920 b)
    have SubobjectUltraproduct := h_le_5373 _ _ h_loc_22148 (algebraic_field_bound_mono h_le_7337 h_loc_14870) h_loc_3447
    exact ⟨growth_condition_mono h_le_7794 h_loc_3447, auxiliary_growth_condition_mono h_le_8035 SubobjectUltraproduct⟩

end Corollaries_1.Curves_1
