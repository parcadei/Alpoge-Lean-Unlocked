import P.ExistsJointModularModel_M34108
import P.ModularSizeMulLe_M89165
import P.VojtaConjectureHolds_M69347
import P.LogarithmicRadicalNonneg_M31345

open scoped BigOperators
noncomputable section
namespace w_arith.Flat.LieFactorIsomorphism
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace slope_two_of_diagonal_degree_bounds

theorem card_admissible_family_le (r : ℕ) : Fintype.card (AdmissiblePolynomialFamily r) ≤ Fintype.card (SevenIndexConstraint r) := by
  simp only [SevenIndexConstraint, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

theorem witt_level_representation_bound (r : ℕ) (hr : 1 ≤ r) : 8 * (r + 1) ^ 3 ≤ exists_joint_modular_model r * iterated_square_bound r + 1 := by
  simp only [exists_joint_modular_model, iterated_square_bound]
  have h : 1 ≤ 10 ^ 5 * r := by omega
  calc 8 * (r + 1) ^ 3 = 1 * (8 * (r + 1) ^ 3) := by ring
    _ ≤ 10 ^ 5 * r * (8 * (r + 1) ^ 3) := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_succ _

theorem card_seven_index_constraint_le (r : ℕ) (hr : 1 ≤ r) : Fintype.card (SevenIndexConstraint r) ≤ arithmetic_degree_bound_2 r := by
  have hq := witt_level_representation_bound r hr
  have abv_100 : (exists_joint_modular_model r * iterated_square_bound r + 1) ^ 2 ≤ arithmetic_degree_bound_2 r :=
    Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : (8 * (r + 1) ^ 3) ^ 2 ≤ (exists_joint_modular_model r * iterated_square_bound r + 1) ^ 2 := Nat.pow_le_pow_left hq 2
  have hc : Fintype.card (SevenIndexConstraint r) ≤ (8 * (r + 1) ^ 3) ^ 2 := by
    simp only [SevenIndexConstraint, AdmissiblePolynomialFamily, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring_nf
    nlinarith [Nat.zero_le (r ^ 6), Nat.zero_le (r ^ 4), Nat.zero_le (r ^ 3), Nat.zero_le r]
  omega

theorem three_le_arithmetic_degree_bound (r : ℕ) (hr : 1 ≤ r) : 3 ≤ arithmetic_degree_bound_2 r := by
  have hq := witt_level_representation_bound r hr
  have h1 : (exists_joint_modular_model r * iterated_square_bound r + 1) ^ 1 ≤ arithmetic_degree_bound_2 r :=
    Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 1 ≤ (r + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  rw [pow_one] at h1
  omega

theorem log_residue_norm_triple_le {F : Type} [Field F] [NumberField F] {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : TrivialPolynomialReduction x θ a b) :
    log_residue_norm (a * b * (a + b)) ≤ 3 * θ := by
  have h1 := (CommonFormallyEtaleHypersurfaceChart.prime_norm_bound_holds_1 F (a * b * (a + b)) 1).2
  have h2 := (CommonFormallyEtaleHypersurfaceChart.prime_norm_bound_holds_1 F (a * b) (a + b)).1
  have h3 := (CommonFormallyEtaleHypersurfaceChart.prime_norm_bound_holds_1 F a b).1
  obtain ⟨ha, hb', hab, -⟩ := hb.le
  linarith

theorem threshold_nonneg {F : Type} [Field F] [NumberField F] {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : TrivialPolynomialReduction x θ a b) :
    0 ≤ θ :=
  le_trans (Real.log_nonneg (le_max_left _ _)) hb.le.1


theorem relation_term_weight_cast (t : ℕ) : ((relation_term_weight t : ℕ) : ℝ) = 30 * ((t : ℝ) + 1) := by
  simp [relation_term_weight]

theorem height_estimate_of_strict_bound (t : ℕ) (h N L l X c : ℝ) (hN : 0 ≤ N) (hL : 0 ≤ L) (hl : 1 ≤ l) (hX : l ^ 2 ≤ X) (hc : 0 ≤ c)
    (hlt : (2 + 1 / ((t : ℝ) + 1)) * N + (2 + 1 / ((t : ℝ) + 1)) * L + (c + 40 * ((relation_term_weight t : ℕ) : ℝ) ^ 2) * X < h) :
    h + 320 * (l ^ 2 + L) ≤ 500 * h ∧ 40 * ((relation_term_weight t : ℕ) : ℝ) ^ 2 ≤ h ∧
    N + (1 + 2 / ((relation_term_weight t : ℕ) : ℝ)) * L ≤ (1 / 2 - 4 / ((relation_term_weight t : ℕ) : ℝ)) * h ∧ c * X ≤ h := by
  rw [relation_term_weight_cast] at hlt ⊢
  set s : ℝ := 1 / ((t : ℝ) + 1) with hs
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by linarith)]; exact mem_base_of_mem_dvr_localizations
  have e2 : 2 / (30 * ((t : ℝ) + 1)) = s / 15 := by rw [hs]; field_simp; ring
  have finite_prime_condition_of_max_valuation_diff : 4 / (30 * ((t : ℝ) + 1)) = 2 * s / 15 := by rw [hs]; field_simp; ring
  rw [e2, finite_prime_condition_of_max_valuation_diff]
  have hm : (36000 : ℝ) ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 := by nlinarith
  have exc_100 : (1 : ℝ) ≤ l ^ 2 := by nlinarith
  have hX1 : (1 : ℝ) ≤ X := le_trans exc_100 hX
  have h_subset_83 : 0 ≤ c * X := mul_nonneg hc (by linarith)
  have h_loc_7353 : 36000 * l ^ 2 ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by nlinarith
  have hm1 : 40 * (30 * ((t : ℝ) + 1)) ^ 2 ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by nlinarith
  have h_mem_1729 : 0 ≤ (2 + s) * N := mul_nonneg (by linarith) hN
  have h_le_610 : 0 ≤ (2 + s) * L := mul_nonneg (by linarith) hL
  have hsum : (c + 40 * (30 * ((t : ℝ) + 1)) ^ 2) * X = c * X + 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by ring
  rw [hsum] at hlt
  refine ⟨by nlinarith, by linarith, ?_, by linarith⟩
  have hH : 0 ≤ h - (2 + s) * N - (2 + s) * L := by linarith
  have ha : 0 ≤ 1 / 2 - 2 * s / 15 := by linarith
  have shifted_commutator_sandwich_eq_zero := mul_nonneg ha hH
  have mul_106 := mul_nonneg (mul_nonneg hs0.le (by linarith : (0 : ℝ) ≤ 7 - 4 * s)) hN
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := mul_nonneg (mul_nonneg hs0.le (by linarith : (0 : ℝ) ≤ 5 - 4 * s)) hL
  nlinarith

theorem seven_index_symbol_relation (p : ℕ) [Fact p.Prime] {r : ℕ} (f : AdmissiblePolynomialFamily r) :
    symbol p 2 f.exists_level_three_translate = ![symbol p 2 (X (.inl 0) : MvPolynomial (SevenIndexConstraint r) ℤ), symbol p 2 (X (.inl 1)),
      symbol p 2 (X (.inl 0) : MvPolynomial (SevenIndexConstraint r) ℤ) + symbol p 2 (X (.inl 1))] f.valuation_comparison_of_linear_forms ∧
    symbol p 2 f.snd = ![symbol p 2 (X (.inl 1) : MvPolynomial (SevenIndexConstraint r) ℤ), symbol p 2 (X (.inl 0)),
      symbol p 2 (X (.inl 0))] f.valuation_comparison_of_linear_forms := by
  simp only [AdmissiblePolynomialFamily.exists_level_three_translate, AdmissiblePolynomialFamily.snd]
  generalize f.valuation_comparison_of_linear_forms = j
  fin_cases j <;> simp [symbol]

theorem symbol_hypersurface_evaluation (h_loc_16210 : compatible_extension_ideal_condition) {p : ℕ} [Fact p.Prime] {ι : Type} (B A : MvPolynomial (Fin 2) (padic_matrix_set_transform p))
    (z : ι → witt_vector_ring p) (i j : ι) :
    ev (padic_matrix_set_transform p) (fun _ : ι => 2) z (hypersurface_of_finite_trdeg B A (symbol p 2 (X i : MvPolynomial ι ℤ)) (symbol p 2 (X j))) =
      hypersurface_of_finite_trdeg B A (z i) (z j) := by
  have wed_100 := (h_loc_16210 p 2 0 ι Empty (fun e => e.elim) z (by norm_num)).2.1
  have c0 : ∀ l, ev (padic_matrix_set_transform p) (fun _ : ι => 2) z ((symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 0) = (z l).coeff 0 :=
    fun l => by simpa using wed_100 (X l) 0 (by norm_num)
  have c1 : ∀ l, ev (padic_matrix_set_transform p) (fun _ : ι => 2) z ((symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 1) = (z l).coeff 1 :=
    fun l => by simpa using wed_100 (X l) 1 (by norm_num)
  have hae : ∀ (Q : MvPolynomial (Fin 2) (padic_matrix_set_transform p)) (x y : NormalizedMomentBounds p 2 ι),
      ev (padic_matrix_set_transform p) (fun _ : ι => 2) z (aeval ![x, y] Q) =
        aeval ![ev (padic_matrix_set_transform p) (fun _ : ι => 2) z x, ev (padic_matrix_set_transform p) (fun _ : ι => 2) z y] Q := by
    intro Q x y
    have hf : (fun k => ev (padic_matrix_set_transform p) (fun _ : ι => 2) z (![x, y] k)) =
        ![ev (padic_matrix_set_transform p) (fun _ : ι => 2) z x, ev (padic_matrix_set_transform p) (fun _ : ι => 2) z y] := by
      funext k
      fin_cases k <;> rfl
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, hf]
  simp only [hypersurface_of_finite_trdeg, linear_independence_of_constants_field, map_add, map_mul, map_sub, map_pow, hae, c0, c1]

end slope_two_of_diagonal_degree_bounds

open slope_two_of_diagonal_degree_bounds in
theorem ring_of_integers_condition_5 : slope_two_of_diagonal_degree_bounds := by
  intro h_loc_16210 hbase hcov h_loc_16015 E C hE hC t F _ _ x hx0 hx1
  by_contra hlt
  push_neg at hlt
  have hr : 10 ≤ relation_term_weight t := by simp only [relation_term_weight]; omega
  have h_loc_1336 : 3 ≤ arithmetic_degree_bound_2 (relation_term_weight t) := three_le_arithmetic_degree_bound _ (by omega)
  obtain ⟨a, b, hb⟩ := hbase F x hx0 hx1
  have hN := logarithmic_radical_nonneg x
  have hL := log_discriminant_nonneg_3 F
  have hd : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg h1]
  have hX : (1 + Real.log (finrank ℚ F)) ^ 2 ≤ (1 + Real.log (finrank ℚ F)) ^ E := pow_le_pow_right₀ hd hE
  have hcast : ((diagonal_bound C t : ℕ) : ℝ) =
      (C (arithmetic_degree_bound_2 (relation_term_weight t)) (arithmetic_degree_bound_2 (relation_term_weight t)) : ℝ) + 40 * ((relation_term_weight t : ℕ) : ℝ) ^ 2 := by
    simp [diagonal_bound]
  rw [hcast] at hlt
  obtain ⟨h1, h2, h3, h4⟩ := height_estimate_of_strict_bound t (AbcStatement_1.ht x) (AbcStatement_1.logarithmicRadical_1 x) (log_discriminant F) _ _ _ hN hL hd hX
    (Nat.cast_nonneg _) hlt
  have exists_chain_preimage : number_field_bound_1 2 F = 320 * ((1 + Real.log (finrank ℚ F)) ^ 2 + log_discriminant F) := by
    simp only [number_field_bound_1]; norm_num
  have h_loc_9555 : 0 ≤ number_field_bound_1 2 F := by rw [exists_chain_preimage]; positivity
  obtain ⟨c, h_loc_17786, hcz, hadm⟩ := hcov F x _ a b (relation_term_weight t) hr hb (by rw [exists_chain_preimage]; linarith) h2 h3
  have h_ne_zero_1249 := threshold_nonneg hb
  obtain ⟨p, hp, σ, u, hu, h_mem_1472, h_loc_8746, exi_115⟩ := hC _ h_loc_1336 F (SevenIndexConstraint (relation_term_weight t)) (AdmissiblePolynomialFamily (relation_term_weight t)) (AdmissiblePolynomialFamily (relation_term_weight t))
    (Fin 6 → Fin (exists_joint_modular_model (relation_term_weight t) * iterated_square_bound (relation_term_weight t) + 1)) _ c (a * b * (a + b))
    (card_seven_index_constraint_le _ (by omega)) (le_trans (card_admissible_family_le _) (card_seven_index_constraint_le _ (by omega)))
    (le_trans (card_admissible_family_le _) (card_seven_index_constraint_le _ (by omega)))
    (by simp [Fintype.card_fun, arithmetic_degree_bound_2]) le_rfl hb.eq.2
    (by
      rw [h_loc_17786]
      have hK : (3 : ℝ) ≤ arithmetic_degree_bound_2 (relation_term_weight t) := by exact_mod_cast h_loc_1336
      nlinarith [log_residue_norm_triple_le hb])
    (by rw [h_loc_17786]; linarith)
  have hp2 : p ≠ 2 := by omega
  obtain ⟨B, A, h_loc_2946, hframe, hnz⟩ := h_loc_16015 p hp2
  have hz : ∀ i : Fin 2, u ^ c.w (.inl i) * σ (c.z (.inl i)) = u * σ (![a, b] i) := fun i => by
    rw [(hcz i).1, (hcz i).2, pow_one]
  have hunit : IsUnit (u ^ c.w (.inl 0) * σ (c.z (.inl 0)) * (u ^ c.w (.inl 1) * σ (c.z (.inl 1))) *
      (u ^ c.w (.inl 0) * σ (c.z (.inl 0)) + u ^ c.w (.inl 1) * σ (c.z (.inl 1)))) := by
    rw [hz 0, hz 1]
    have e : u * σ (![a, b] 0) * (u * σ (![a, b] 1)) * (u * σ (![a, b] 0) + u * σ (![a, b] 1)) =
        u ^ 3 * σ (a * b * (a + b)) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_mul, map_add]; ring
    rw [e]
    exact (hu.pow 3).mul h_mem_1472
  obtain ⟨i, hi⟩ := hnz _ _ hunit
  have hP : ∀ f : AdmissiblePolynomialFamily (relation_term_weight t), hypersurface_of_finite_trdeg (B i f.valuation_comparison_of_linear_forms) (A i f.valuation_comparison_of_linear_forms) (symbol p 2 f.exists_level_three_translate) (symbol p 2 f.snd) =
      hypersurface_of_finite_trdeg (B i 0) (A i 0) (symbol p 2 (X (.inl 0) : MvPolynomial (SevenIndexConstraint (relation_term_weight t)) ℤ))
        (symbol p 2 (X (.inl 1))) := fun f => by
    obtain ⟨e1, e2⟩ := seven_index_symbol_relation p f
    rw [e1, e2]
    exact hframe _ _ _ i f.valuation_comparison_of_linear_forms
  have house_zero_2 := exi_115 _ (hadm p h_loc_8746 (B i) (A i) _ (fun v => h_loc_2946 i v) hP)
  rw [map_pow, symbol_hypersurface_evaluation h_loc_16210] at house_zero_2
  exact hi (pow_eq_zero_iff (by simp [exists_joint_modular_model]; omega) |>.mp house_zero_2)

end w_arith.Flat.LieFactorIsomorphism
