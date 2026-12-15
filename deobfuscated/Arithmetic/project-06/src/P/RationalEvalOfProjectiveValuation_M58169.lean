module
public import P.LevelLeOfParameterSubset_M89751
public import P.EffectiveFormBoundMono_M06258
public import P.LogHeightLeSumLogHeight_M49236

@[expose] public section

noncomputable section
namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds
open w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1
open w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition (alg_111 val_eq_hom_of_mem residue_congr_mul specialize_mv_polynomial)

namespace submodule_group_condition_2

theorem eval_two_option_equiv_left_eq_aeval_1 {σ F : Type} [Field F] (w : σ → F) (y : F) (P : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ P).eval₂ (aeval w).toRingHom y = aeval (fun o => o.elim y w) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    congr 1
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem rational_eval_of_projective_valuation {K τ : Type} [Field K] [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {c : MvPolynomial τ ℤ} (hc : c ≠ 0) : aeval y c ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  apply hc
  have h₀ : MvPolynomial.map (algebraMap ℤ ℚ) c = 0 := hy (h.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h₀.trans (map_zero _).symm)

theorem prime_power_window_aux_bounds {a : ℕ} {G G' : ℕ → ℕ} (hS : SiegelGeneratorStep a G G') {g M n : ℕ} (hn : n ≤ a) (hM : M + 1 ≤ a) :
    (M + 1) * G^[4] g * (n + 1) ≤ G' g := by
  have hG := hS.1
  have a1 : 4 * ((M + 1) * G^[4] g + (M + 1) + G^[4] g + 1) ≤ G^[5] g :=
    hG.add_mul_le_iterate (by omega) (Nat.le_add_left _ _)
  have h_le_2793 : (M + 1) * G^[4] g ≤ G^[5] g := by omega
  have h5 : n + 1 ≤ a + G^[5] g := by have := hG.add_le_iterate_succ_of_le_iterate_2 5 g; omega
  have a2 : 4 * ((M + 1) * G^[4] g * (n + 1) + (M + 1) * G^[4] g + (n + 1) + 1) ≤ G^[6] g :=
    hG.add_mul_le_iterate (h_le_2793.trans (Nat.le_add_left _ _)) h5
  have a2' : (M + 1) * G^[4] g * (n + 1) ≤ G^[6] g := by omega
  exact a2'.trans (hS.le (by norm_num) le_rfl)

end submodule_group_condition_2

open submodule_group_condition_2 in
theorem submodule_group_condition_5 : LogarithmicHeights_1.submodule_group_condition_2 := by
  intro a G G' hS g P T f hT hP hf hind F _ _ z hz
  classical
  have hG := hS.1
  set r : Fin P.n → P.K := fun i => f i.succ / f 0 with h_arg_5195
  have law := hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1
  have am := hG.alg_size_arithmetic ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have hle : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi => hS.le hi le_rfl
  have hgi : ∀ i, g ≤ G^[i] g := fun i => hG.le_iterate_of_growth i g
  have h_le_7478 : g ≤ G g := by simpa using hgi 1
  have hmem : ∀ i, i ≤ 99 → ∀ x, Alg_102 (G^[i] g) (P.x ∘ T) x → x ∈ z.A :=
    fun i hi x hx => hz _ (alg_111 (hle i hi) hx)
  have h_loc_2861 : Alg_102 (G g) (P.x ∘ T) (f 0)⁻¹ := (am g (f 0) (f 0) (hf 0) (hf 0)).2.2.2.1
  have hr : ∀ l, Alg_102 (G^[2] g) (P.x ∘ T) (r l) := fun l => by
    have := (am (G g) (f l.succ) (f 0)⁻¹ (alg_111 h_le_7478 (hf l.succ)) h_loc_2861).2.1
    simpa [h_arg_5195, div_eq_mul_inv] using this
  have hbasis : IsTranscendenceBasis ℚ r :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite hT.1.cardinalMk_eq_trdeg.symm.le
  have halg : ∀ x : P.K, IsAlgebraic (Algebra.adjoin ℚ (Set.range r)) x := fun x => by
    haveI := hbasis.isAlgebraic
    exact Algebra.IsAlgebraic.isAlgebraic x
  have hcard : Fintype.card (Fin P.n) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    have := hT.2.1
    exact (by omega : P.n ≤ a + 2).trans (Nat.le_self_pow (by norm_num) _)
  have h_loc_3417 : z.val 0 = 0 := by rw [val_eq_hom_of_mem z z.A.zero_mem]; exact map_zero z.φ
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  set w : Fin P.n → F := z.val ∘ r with h_arg_5646
  have h_loc_18213 : ∀ b, logHeight₁ (z.val (P.x b)) ≤ G^[4] g * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
    intro b
    have hxb : Alg_102 (G^[3] g) r (P.x b) :=
      law.base (G^[2] g) (Fin P.n) r (P.x b) hind hr (alg_111 (hgi 2) (hP.2.2.1 b)) (halg _)
    obtain ⟨H, h_ne_zero_173, h_loc_24104, h_mem_1351⟩ := hxb
    set R := optionEquivLeft ℤ (Fin P.n) H with h_loc_18331
    have hRb : height_polynomial_bound (G^[3] g) R := height_bound_option_equiv_left_1 h_loc_24104
    have hlo_118 : R ≠ 0 := fun h => h_ne_zero_173 ((optionEquivLeft ℤ (Fin P.n)).injective (h.trans (map_zero _).symm))
    obtain ⟨k, hk⟩ : ∃ k, R.coeff k ≠ 0 := by
      by_contra szp_100
      push_neg at szp_100
      exact hlo_118 (Polynomial.ext fun k => by simp [szp_100 k])
    have hq : Quo_100 (G^[3] g) r (aeval r (R.coeff k)) := by
      have bounded_field_representation_one : Bounded_1 (G^[3] g) (1 : MvPolynomial (Fin P.n) ℤ) := by
        have := bounded_int_const (σ := Fin P.n) (g := G^[3] g) (m := 1) (by simpa using Nat.one_le_two_pow)
        simpa using this
      exact ⟨R.coeff k, 1, hRb.2 k, bounded_field_representation_one, by simp, by simp⟩
    have h_loc_24499 : Alg_102 (G^[4] g) (P.x ∘ T) (aeval r (R.coeff k)) :=
      law.quot (G^[3] g) (Fin P.n) r _ hcard (fun l => alg_111 (hG.maj_100 (by norm_num) le_rfl)
        (hr l)) hq
    have hc0 := rational_eval_of_projective_valuation hind hk
    have hcz := hG.specialization_bound_of_alg_size hT.1.1 (hle 5 (by norm_num)) hz h_loc_24499 hc0
    have h_le_1793 : ∀ l, r l ∈ z.A := fun l => hmem 2 (by norm_num) _ (hr l)
    obtain ⟨-, h_le_1258⟩ := specialize_mv_polynomial z r h_le_1793 (R.coeff k)
    have h_loc_16179 : ∃ k, aeval w (R.coeff k) ≠ 0 := by
      refine ⟨k, ?_⟩
      intro h0
      have : z.val (aeval r (R.coeff k)) = 0 := by rw [h_le_1258]; exact h0
      rw [this, zero_mul] at hcz
      exact zero_ne_one hcz
    have h_loc_13839 : ∀ o : Option (Fin P.n), o.elim (P.x b) r ∈ z.A := by
      rintro (_ | l)
      · exact hmem 0 (by norm_num) _ (hP.2.2.1 b)
      · exact h_le_1793 l
    have h_loc_24996 : (fun o : Option (Fin P.n) => z.val (o.elim (P.x b) r)) = fun o => o.elim (z.val (P.x b)) w := by
      funext o
      cases o <;> rfl
    have scaled_root_bound : R.eval₂ (aeval w).toRingHom (z.val (P.x b)) = 0 := by
      rw [eval_two_option_equiv_left_eq_aeval_1, ← h_loc_24996]
      obtain ⟨-, wed_100⟩ := specialize_mv_polynomial z (fun o : Option (Fin P.n) => o.elim (P.x b) r) h_loc_13839 H
      rw [← wed_100, h_mem_1351, h_loc_3417]
    have h := hG.root (G^[3] g) F (Fin P.n) w (z.val (P.x b)) R hRb h_loc_16179 scaled_root_bound
    have integral_extension_eq : (0 : ℝ) ≤ G^[4] g := Nat.cast_nonneg _
    simp only [AbcStatement_1.ht, ← Finset.sum_div] at h
    have h2 := mul_le_mul_of_nonneg_right h hd.le
    rw [div_mul_cancel₀ _ hd.ne'] at h2
    calc logHeight₁ (z.val (P.x b)) ≤ G (G^[3] g) * (1 + (∑ l, logHeight₁ (w l)) / finrank ℚ F) * finrank ℚ F := h2
      _ = G^[4] g * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
        rw [show G (G^[3] g) = G^[4] g from rfl]
        field_simp
  have hw : ∀ l, logHeight₁ (w l) ≤ logHeight (z.val ∘ f) := fun l => by
    by_cases h0 : f 0 = 0
    · have : w l = 0 := by simp [h_arg_5646, h_arg_5195, h0, h_loc_3417]
      rw [this, logHeight₁_zero]
      exact logHeight_nonneg _
    · have eq_zero_of_rat_mul_integral := hG.specialization_bound_of_alg_size hT.1.1 (hle 1 (by norm_num)) hz (hf 0) h0
      have hfA : ∀ i, f i ∈ z.A := fun i => hmem 0 (by norm_num) _ (hf i)
      have h_loc_24839 : (f 0)⁻¹ ∈ z.A := hmem 1 (by norm_num) _ h_loc_2861
      have hq : w l = z.val (f l.succ) / z.val (f 0) := by
        simp only [h_arg_5646, h_arg_5195, Function.comp_apply, div_eq_mul_inv]
        rw [residue_congr_mul z (hfA l.succ) h_loc_24839, eq_inv_of_mul_eq_one_right eq_zero_of_rat_mul_integral]
      rw [hq, logHeight₁_div_eq_logHeight]
      have he : ![z.val (f l.succ), z.val (f 0)] = (z.val ∘ f) ∘ ![l.succ, 0] := by
        funext k
        fin_cases k <;> rfl
      rw [he]
      exact logHeight_comp_le _ _
  have hsum : ∑ l, logHeight₁ (w l) ≤ P.n * logHeight (z.val ∘ f) := by
    calc ∑ l, logHeight₁ (w l) ≤ ∑ _l : Fin P.n, logHeight (z.val ∘ f) := Finset.sum_le_sum fun l _ => hw l
      _ = P.n * logHeight (z.val ∘ f) := by simp
  set transform_lift_condition_1 := logHeight (z.val ∘ f)
  set d : ℝ := (finrank ℚ F : ℝ)
  have h_loc_6203 : 0 ≤ transform_lift_condition_1 := logHeight_nonneg _
  have integral_extension_eq : (0 : ℝ) ≤ G^[4] g := Nat.cast_nonneg _
  have bounded_field_representation_one : ∀ b, logHeight₁ (z.val (P.x b)) ≤ G^[4] g * (d + P.n * transform_lift_condition_1) := fun b =>
    (h_loc_18213 b).trans (mul_le_mul_of_nonneg_left (by linarith) integral_extension_eq)
  have h_le_3987 : logHeight (z.val ∘ P.x) ≤ (P.M + 1) * (G^[4] g * (d + P.n * transform_lift_condition_1)) := by
    calc logHeight (z.val ∘ P.x) ≤ ∑ b, logHeight₁ (z.val (P.x b)) := w_arith.V.Bounded_1.log_height_le_sum_log_height _
      _ ≤ ∑ _b : Fin (P.M + 1), G^[4] g * (d + P.n * transform_lift_condition_1) := Finset.sum_le_sum fun b _ => bounded_field_representation_one b
      _ = (P.M + 1) * (G^[4] g * (d + P.n * transform_lift_condition_1)) := by simp
  have h_le_1542 := prime_power_window_aux_bounds hS hT.2.1 hT.2.2 (g := g)
  have hC : ((P.M : ℝ) + 1) * G^[4] g * (P.n + 1) ≤ G' g := by exact_mod_cast h_le_1542
  have form_nonneg_of_mem : (0 : ℝ) ≤ P.n := Nat.cast_nonneg _
  have first_period_eq : (0 : ℝ) ≤ P.M + 1 := by positivity
  have h_le_6266 : 0 ≤ d + transform_lift_condition_1 := by linarith
  calc logHeight (z.val ∘ P.x) ≤ (P.M + 1) * (G^[4] g * (d + P.n * transform_lift_condition_1)) := h_le_3987
    _ ≤ ((P.M : ℝ) + 1) * G^[4] g * (P.n + 1) * (d + transform_lift_condition_1) := by
      have : d + P.n * transform_lift_condition_1 ≤ (P.n + 1) * (d + transform_lift_condition_1) := by nlinarith
      have := mul_le_mul_of_nonneg_left this (mul_nonneg first_period_eq integral_extension_eq)
      nlinarith
    _ ≤ G' g * (d + transform_lift_condition_1) := mul_le_mul_of_nonneg_right hC h_le_6266

end w_arith.LogarithmicHeights_1
