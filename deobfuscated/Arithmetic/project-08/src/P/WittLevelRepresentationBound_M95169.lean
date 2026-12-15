module
public import P.BoundedDegreeValues_M35595

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel

section Bounds
variable {G : ℕ → ℕ}

private theorem iterate_mono_2 (hB : iterate_and_jump_growth_laws) (hG : Num_100 G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (hB G hG).2.2.2.1 i j b b' hij hb

private theorem iterate_bound_mono (hB : iterate_and_jump_growth_laws) (hG : Num_100 G) {x i j b : ℕ} (hx : x ≤ G^[i] b)
    (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (iterate_mono_2 hB hG hij le_rfl)

private theorem le_iterate_of_prime_power_window_2 (hB : iterate_and_jump_growth_laws) (hG : Num_100 G) (i b : ℕ) : b ≤ G^[i] b :=
  iterate_mono_2 hB hG (Nat.zero_le i) le_rfl

private theorem constant_le_iterate (hB : iterate_and_jump_growth_laws) (hG : Num_100 G) {c i : ℕ} (b : ℕ) (hc : c ≤ 10 ^ 9)
    (hi : 3 ≤ i) : c ≤ G^[i] b :=
  iterate_bound_mono hB hG (hc.trans ((hB G hG).2.2.2.2.2.1 b)) hi

private theorem add_le_iterate_succ_of_le_iterate_1 (hB : iterate_and_jump_growth_laws) (hG : Num_100 G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b :=
  ((hB G hG).2.2.2.2.1 i b x y hx hy).1

private theorem mul_le_next_iterate_of_height_bound (hB : iterate_and_jump_growth_laws) (hG : Num_100 G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b :=
  ((hB G hG).2.2.2.2.1 i b x y hx hy).2.1

private theorem pow_le_next_iterate (hB : iterate_and_jump_growth_laws) (hG : Num_100 G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x ^ y ≤ G^[i + 1] b :=
  ((hB G hG).2.2.2.2.1 i b x y hx hy).2.2.1

private theorem iterate_prime_power_window_le (hB : iterate_and_jump_growth_laws) (hG : Num_100 G) {x i b : ℕ} (k : ℕ)
    (hx : x ≤ G^[i] b) : G^[k] x ≤ G^[k + i] b := by
  rw [Function.iterate_add_apply]
  exact iterate_mono_2 hB hG le_rfl hx

private theorem one_add_le_iterate_succ (hB : iterate_and_jump_growth_laws) (hG : Num_100 G) {x i b : ℕ} (hx : x ≤ G^[i] b)
    (hi : 3 ≤ i) : 1 + x ≤ G^[i + 1] b :=
  add_le_iterate_succ_of_le_iterate_1 hB hG (constant_le_iterate hB hG b (by norm_num) hi) hx

private theorem one_le_positive_iterate (hB : iterate_and_jump_growth_laws) (hG : Num_100 G) {i : ℕ} (b : ℕ) (hi : 0 < i) :
    1 ≤ G^[i] b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [Function.iterate_succ_apply']
  exact (Nat.zero_le _).trans_lt ((hB G hG).1 _)

end Bounds

private theorem nat_mul_one_add_nonneg {c : ℕ} {X : ℝ} (hX : 0 ≤ X) : 0 ≤ (c : ℝ) * (1 + X) :=
  mul_nonneg (Nat.cast_nonneg _) (by linarith)

private theorem comparison_family_bound {c : ℕ} {X : ℝ} (hc : 1 ≤ c) (hX : 0 ≤ X) : X ≤ (c : ℝ) * (1 + X) := by
  have : (1 : ℝ) ≤ c := by exact_mod_cast hc
  nlinarith

private theorem witt_level_representation_bound {c c' : ℕ} {X H : ℝ} (hH : 0 ≤ H) (hX : X ≤ (c' : ℝ) * (1 + H)) :
    (c : ℝ) * (1 + X) ≤ ((c * (1 + c') : ℕ) : ℝ) * (1 + H) := by
  have h1 : 1 + X ≤ (1 + (c' : ℝ)) * (1 + H) := by nlinarith
  push_cast
  calc (c : ℝ) * (1 + X) ≤ c * ((1 + c') * (1 + H)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = c * (1 + c') * (1 + H) := by ring

private theorem nat_mul_one_add_mono {c c' : ℕ} {X X' : ℝ} (hc : c ≤ c') (hX : X ≤ X') (h_loc_24386 : 0 ≤ X) :
    (c : ℝ) * (1 + X) ≤ (c' : ℝ) * (1 + X') :=
  mul_le_mul (by exact_mod_cast hc) (by linarith) (by linarith) (Nat.cast_nonneg _)

section CommonModulusApproximation_1
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem submodule_limit_model_mono_1 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : SubmoduleLimitModel F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : SubmoduleLimitModel F t y g' H' f := by
  obtain ⟨A, B, hB0, hA, h_le_2249, h_loc_13737, hBc, heq⟩ := h
  exact ⟨A, B, hB0, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_le_2249.trans hg,
    fun i j => (h_loc_13737 i j).trans hH, fun j => (hBc j).trans hH, heq⟩

private theorem exists_submodule_limit_model_1 {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) : SubmoduleLimitModel F t y g H 1 := by
  refine ⟨1, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [Polynomial.coeff_one]
    split_ifs <;> simp
  · rw [Polynomial.coeff_one]
    split_ifs
    · rw [Polynomial.coeff_one]
      split_ifs <;> simp [AbcStatement_1.ht, hH]
    · simp [AbcStatement_1.ht, hH]
  · rw [Polynomial.coeff_one]
    split_ifs <;> simp [AbcStatement_1.ht, hH]

end CommonModulusApproximation_1

private theorem degree_le_mono {k : Type} [Field k] {P : k[X][X]} {g g' : ℕ} (h : DegreeLe_1 P g)
    (hg : g ≤ g') : DegreeLe_1 P g' :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

theorem intermediate_field_valuation_condition_7 : valuation_extension_condition_146 := by
  intro h_le_7493 h_loc_20694 h_arg_6179 h_arg_21 h_arg_14732 h_arg_14177 h_loc_9872 hRS hB hRE differential_condition G hG h_loc_8440 F K _ _ _ _ t y P e g H
    hK hM h_monic_17 exists_weighted_homogeneous_monic_relation h_loc_19600 he hH hinf hrep
  have hlift : Lift G G^[99] := ⟨hG, fun _ => le_rfl⟩
  have trace_bound_of_entry_bounds : Transcendental F t := hM.transcendental
  have exc_101 : t ≠ 0 := fun h => trace_bound_of_entry_bounds (h ▸ isAlgebraic_zero)
  have hH₁ : (0 : ℝ) ≤ (G^[3] g : ℕ) * (1 + H) := nat_mul_one_add_nonneg hH
  obtain ⟨hΔ, h_le_6955, h_arg_5291, r, h_arg_6734, h_arg_11568, h_loc_23720, h_arg_13151⟩ :=
    h_le_7493 G G^[99] hlift F K P t y (G^[3] g) _ hM h_monic_17 exists_weighted_homogeneous_monic_relation h_loc_19600
  have h_loc_7545 : aeval t P.discr ≠ 0 := fun h0 => trace_bound_of_entry_bounds ⟨P.discr, hΔ, h0⟩
  obtain ⟨h_arg_4187, h_arg_10788, -, -⟩ := hRE F K hK t trace_bound_of_entry_bounds
  have h_loc_9617 : h_arg_4187.D t = 1 := h_arg_10788 ▸ h_arg_4187.derivation_eq
  have h_le_986 := h_loc_20694 differential_condition
  have hInt := h_arg_6179 h_le_986 F K P t y r h_arg_4187.D P.discr.natDegree (P.natDegree * P.discr.natDegree)
    hK hM h_monic_17 h_loc_9617 h_arg_6734 h_loc_23720 le_rfl
  have h_le_1259 := h_arg_21 h_le_986 F K P t y r h_arg_4187.D P.discr.natDegree (P.natDegree * P.discr.natDegree)
    hK hM h_monic_17 h_loc_9617 h_arg_6734 h_loc_23720 le_rfl
  have hn : P.natDegree ≤ G^[3] g := exists_weighted_homogeneous_monic_relation.1
  have hδ : P.discr.natDegree ≤ G^[5] g := h_le_6955.trans
    (mul_le_next_iterate_of_height_bound hB hG (constant_le_iterate hB hG g (by norm_num) (by norm_num))
      (pow_le_next_iterate hB hG le_rfl (constant_le_iterate hB hG g (by norm_num) le_rfl)))
  have h_le_454 : P.natDegree * P.discr.natDegree ≤ G^[6] g :=
    mul_le_next_iterate_of_height_bound hB hG (iterate_bound_mono hB hG hn (by norm_num)) hδ
  have hr : r.natDegree ≤ P.discr.natDegree := natDegree_le_of_dvd h_arg_11568 hΔ
  have h_loc_21707 : G^[3] g ≤ G^[6] g := iterate_mono_2 hB hG (by norm_num) le_rfl
  have h_le_210 : G^[5] g ≤ G^[6] g := iterate_mono_2 hB hG (by norm_num) le_rfl
  obtain ⟨H₂, hH₂⟩ : ∃ X : ℝ, X = (G^[99] (G^[3] g) : ℕ) * (1 + (G^[3] g : ℕ) * (1 + H)) :=
    ⟨_, rfl⟩
  rw [← hH₂] at h_arg_5291 h_arg_13151
  have h_le_5189 : 0 ≤ H₂ := hH₂ ▸ nat_mul_one_add_nonneg hH₁
  have h_le_6976 : height_1 P ≤ H₂ := hH₂ ▸ h_loc_19600.trans (comparison_family_bound (one_le_positive_iterate hB hG _ (by norm_num)) hH₁)
  have h_loc_12389 := h_arg_14732 G hG h_loc_8440 F K P t y r h_arg_4187.D (G^[6] g) (P.natDegree * P.discr.natDegree) H₂ hM
    h_loc_9617 (degree_le_mono exists_weighted_homogeneous_monic_relation h_loc_21707) h_le_6976 h_le_5189 hΔ (hδ.trans h_le_210) (hr.trans (hδ.trans h_le_210)) h_le_454 h_arg_5291 h_arg_13151
  obtain ⟨a, ha⟩ : ∃ a, a = (G^[6] g + 2) ^ 9 + 6 := ⟨_, rfl⟩
  obtain ⟨g₃, hg₃⟩ : ∃ x, x = G^[(G^[6] g + 2) ^ 9] (G^[6] g) := ⟨_, rfl⟩
  rw [← hg₃] at h_loc_12389
  have h_loc_12430 : g₃ = G^[a] g := by rw [hg₃, ha, Function.iterate_add_apply]
  have h_le_4934 : a ≤ G^[9] g := ha ▸ add_le_iterate_succ_of_le_iterate_1 hB hG
    (pow_le_next_iterate hB hG
      (add_le_iterate_succ_of_le_iterate_1 hB hG le_rfl (constant_le_iterate hB hG g (by norm_num) (by norm_num)))
      (constant_le_iterate hB hG g (by norm_num) (by norm_num)))
    (constant_le_iterate hB hG g (by norm_num) (by norm_num))
  have h_le_5614 : 7 ≤ a := by
    have : 1 ≤ (G^[6] g + 2) ^ 9 := Nat.one_le_pow _ _ (by omega)
    omega
  have h_le_6940 : G^[7] g ≤ g₃ := h_loc_12430 ▸ iterate_mono_2 hB hG h_le_5614 le_rfl
  obtain ⟨H₃, h_le_3335⟩ : ∃ X : ℝ, X = (g₃ : ℝ) * (1 + H₂) := ⟨_, rfl⟩
  rw [← h_le_3335] at h_loc_12389
  have h_le_8459 : 0 ≤ H₃ := h_le_3335 ▸ nat_mul_one_add_nonneg h_le_5189
  have h_le_853 : 1 ≤ g₃ := (one_le_positive_iterate hB hG g (by norm_num : 0 < 7)).trans h_le_6940
  have h_le_6465 : height_1 P ≤ H₃ := h_le_3335 ▸ h_le_6976.trans (comparison_family_bound h_le_853 h_le_5189)
  have h_le_4182 : G^[3] g ≤ g₃ := (iterate_mono_2 hB hG (by norm_num) le_rfl).trans h_le_6940
  have hSp := h_arg_14177 G G^[99] hlift F K P t y e g₃ H₃ (Fin P.natDegree × Fin (2 * P.discr.natDegree))
    (fun p => valuation_transition h_arg_4187.D t r P.natDegree (P.natDegree * P.discr.natDegree)
      (t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ) / aeval t P.discr)) hK hM h_monic_17 (degree_le_mono exists_weighted_homogeneous_monic_relation h_le_4182) h_le_6465
    (he.trans h_le_4182) (by
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact (mul_le_next_iterate_of_height_bound hB hG (iterate_bound_mono hB hG hn (by norm_num))
        (mul_le_next_iterate_of_height_bound hB hG (constant_le_iterate hB hG g (by norm_num) (by norm_num)) hδ)).trans h_le_6940)
    hinf hrep (fun p => ⟨hInt _ (C (X ^ (p.2 : ℕ)) * X ^ (p.1 : ℕ)) (by
        rw [mul_div_cancel₀ _ h_loc_7545, eval₂_mul, eval₂_C, eval₂_X_pow]
        simp), h_loc_12389 _ _ p.2.2 p.1.2⟩)
    (fun x hx => by
      obtain ⟨A, c, hx⟩ := h_le_1259 x hx
      refine ⟨A, fun p => c p.1 p.2, ?_⟩
      rw [hx, Fintype.sum_prod_type]
      congr 1
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range])
  choose s hs using hSp
  have ten_101 : ∀ j < P.natDegree,
      IsIntegral (Algebra.adjoin F {t⁻¹}) (y ^ j / t ^ (e * P.natDegree)) := by
    intro j hj
    obtain ⟨k, hk⟩ : ∃ k, e * P.natDegree = e * j + k :=
      ⟨_, (Nat.add_sub_cancel' (Nat.mul_le_mul_left e hj.le)).symm⟩
    have hinv : IsIntegral (Algebra.adjoin F {t⁻¹}) t⁻¹ :=
      isIntegral_algebraMap (R := Algebra.adjoin F {t⁻¹}) (A := K)
        (x := ⟨t⁻¹, Algebra.self_mem_adjoin_singleton F _⟩)
    have heq : y ^ j / t ^ (e * P.natDegree) = (y / t ^ e) ^ j * t⁻¹ ^ k := by
      rw [hk, pow_add, pow_mul, div_pow, inv_pow]
      field_simp
    rw [heq]
    exact (hinf.pow j).mul (hinv.pow k)
  obtain ⟨𝓑, h_arg_2005, hint, h_arg_14766, hdl, h_loc_968, h_arg_6023⟩ :=
    h_loc_9872 hRE F K P t y (e * P.natDegree) s hK hM h_monic_17 ten_101
      (fun d _ => ⟨fun b hb => ((hs d).2.1 b hb).1, (hs d).2.2⟩)
  subst h_arg_2005
  have h_le_2598 : e * P.natDegree ≤ G^[4] g :=
    mul_le_next_iterate_of_height_bound hB hG he hn
  obtain ⟨g₄, hg₄⟩ : ∃ x, x = G^[99] (g₃ + e * P.natDegree) := ⟨_, rfl⟩
  have h_le_2880 : g₃ + e * P.natDegree ≤ g₄ := hg₄ ▸ le_iterate_of_prime_power_window_2 hB hG _ _
  obtain ⟨H₄, h_le_4673⟩ : ∃ X : ℝ, X = (g₄ : ℝ) * (1 + H₃) := ⟨_, rfl⟩
  have h_le_3959 : 0 ≤ H₄ := h_le_4673 ▸ nat_mul_one_add_nonneg h_le_8459
  have h_le_6059 : 1 ≤ g₄ := h_le_853.trans (le_of_add_le_left h_le_2880)
  have h_le_3570 : height_1 P ≤ H₄ := h_le_4673 ▸ h_le_6465.trans (comparison_family_bound h_le_6059 h_le_8459)
  have h_le_8399 : G^[3] g ≤ g₄ := h_le_4182.trans (le_of_add_le_left h_le_2880)
  have h_loc_7643 := (hRS G G^[99] hlift F K 𝓑 P y g₄ H₄ hK hM h_monic_17 (degree_le_mono exists_weighted_homogeneous_monic_relation h_le_8399) h_le_3570
    (fun l => (hdl l).trans (le_of_add_le_right h_le_2880))).1
  obtain ⟨h_arg_10700, h_loc_17674⟩ : ∃ x, x = G^[99] g₄ := ⟨_, rfl⟩
  obtain ⟨h_arg_13637, h_arg_14482⟩ : ∃ X : ℝ, X = (h_arg_10700 : ℝ) * (1 + H₄) := ⟨_, rfl⟩
  rw [← h_loc_17674, ← h_arg_14482] at h_loc_7643
  have h_le_7140 : g₄ ≤ h_arg_10700 := h_loc_17674 ▸ le_iterate_of_prime_power_window_2 hB hG _ _
  have h_le_6919 : 0 ≤ h_arg_13637 := h_arg_14482 ▸ nat_mul_one_add_nonneg h_le_3959
  have h_le_485 : 1 ≤ h_arg_10700 := h_le_6059.trans h_le_7140
  have h_le_7048 : height_1 P ≤ h_arg_13637 := h_arg_14482 ▸ h_le_3570.trans (comparison_family_bound h_le_485 h_le_3959)
  have h_loc_316 : ∀ l, SubmoduleLimitModel F 𝓑.t y h_arg_10700 h_arg_13637 (𝓑.ω l) := by
    intro l
    by_cases hl : l = 0
    · rw [hl, h_loc_968]
      exact exists_submodule_limit_model_1 h_le_6919
    · obtain ⟨b, hb, heq⟩ := h_arg_6023 l hl
      rw [heq]
      have h_le_472 : G^[99] (g₃ + 𝓑.d l) ≤ g₄ :=
        hg₄ ▸ iterate_mono_2 hB hG le_rfl (Nat.add_le_add_left (hdl l) _)
      exact h_loc_7643 b (submodule_limit_model_mono_1 ((hs _).2.1 b hb).2 h_le_472 (h_le_4673 ▸ nat_mul_one_add_mono h_le_472 le_rfl h_le_8459))
  have h_loc_24315 := (hRS G G^[99] hlift F K 𝓑 P y h_arg_10700 h_arg_13637 hK hM h_monic_17
    (degree_le_mono exists_weighted_homogeneous_monic_relation (h_le_8399.trans h_le_7140)) h_le_7048
    (fun l => ((hdl l).trans (le_of_add_le_right h_le_2880)).trans h_le_7140)).2 h_loc_316
  obtain ⟨h_arg_9140, h_le_3581⟩ : ∃ x, x = G^[99] h_arg_10700 := ⟨_, rfl⟩
  obtain ⟨h_arg_2099, h_arg_7520⟩ : ∃ X : ℝ, X = (h_arg_9140 : ℝ) * (1 + h_arg_13637) := ⟨_, rfl⟩
  rw [← h_le_3581, ← h_arg_7520] at h_loc_24315
  have h_le_3255 : h_arg_10700 ≤ h_arg_9140 := h_le_3581 ▸ le_iterate_of_prime_power_window_2 hB hG _ _
  have h_le_227 : h_arg_13637 ≤ h_arg_2099 := h_arg_7520 ▸ comparison_family_bound (h_le_485.trans h_le_3255) h_le_6919
  have blo_104 : ∀ x k, x ≤ G^[a + k] g → k ≤ 307 → x ≤ jump_1 G g := by
    intro x k hx hk
    have hk' : k ≤ G^[9] g := constant_le_iterate hB hG g (hk.trans (by norm_num)) (by norm_num)
    have hak : a + k ≤ G^[99] g :=
      iterate_bound_mono hB hG (add_le_iterate_succ_of_le_iterate_1 hB hG h_le_4934 hk') (by norm_num)
    exact hx.trans (iterate_mono_2 hB hG hak le_rfl)
  have hc₁ : G^[3] g ≤ G^[a] g := iterate_mono_2 hB hG (by omega) le_rfl
  have hc₂ : G^[99] (G^[3] g) * (1 + G^[3] g) ≤ G^[a + 103] g :=
    mul_le_next_iterate_of_height_bound hB hG (iterate_bound_mono hB hG (iterate_prime_power_window_le hB hG 99 (le_refl (G^[3] g)))
      (by omega)) (iterate_bound_mono hB hG (one_add_le_iterate_succ hB hG hc₁ (by omega)) (by omega))
  have hc₃ : g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g)) ≤ G^[a + 105] g :=
    mul_le_next_iterate_of_height_bound hB hG (iterate_bound_mono hB hG h_loc_12430.le (by omega))
      (one_add_le_iterate_succ hB hG hc₂ (by omega))
  have h_le_7654 : g₄ ≤ G^[a + 106] g := by
    rw [hg₄]
    refine iterate_bound_mono hB hG (iterate_prime_power_window_le hB hG 99 (add_le_iterate_succ_of_le_iterate_1 hB hG h_loc_12430.le
      (iterate_bound_mono hB hG h_le_2598 (by omega)))) (by omega)
  have hc₄ : g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g))) ≤ G^[a + 107] g :=
    mul_le_next_iterate_of_height_bound hB hG h_le_7654 (iterate_bound_mono hB hG (one_add_le_iterate_succ hB hG hc₃ (by omega)) (by omega))
  have h_le_8394 : h_arg_10700 ≤ G^[a + 206] g := by
    rw [h_loc_17674]
    exact iterate_bound_mono hB hG (iterate_prime_power_window_le hB hG 99 h_le_7654) (by omega)
  have h_loc_11719 : h_arg_10700 * (1 + g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g)))) ≤ G^[a + 207] g :=
    mul_le_next_iterate_of_height_bound hB hG h_le_8394 (iterate_bound_mono hB hG (one_add_le_iterate_succ hB hG hc₄ (by omega)) (by omega))
  have h_le_344 : h_arg_9140 ≤ G^[a + 306] g := by
    rw [h_le_3581]
    exact iterate_bound_mono hB hG (iterate_prime_power_window_le hB hG 99 h_le_8394) (by omega)
  have h_loc_21644 : h_arg_9140 * (1 + h_arg_10700 * (1 + g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g))))) ≤
      G^[a + 307] g :=
    mul_le_next_iterate_of_height_bound hB hG h_le_344 (iterate_bound_mono hB hG (one_add_le_iterate_succ hB hG h_loc_11719 (by omega)) (by omega))
  have h_loc_1738 : h_arg_2099 ≤ ((h_arg_9140 * (1 + h_arg_10700 * (1 + g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g))))) :
      ℕ) : ℝ) * (1 + H) := by
    rw [h_arg_7520]; refine witt_level_representation_bound hH ?_
    rw [h_arg_14482]; refine witt_level_representation_bound hH ?_
    rw [h_le_4673]; refine witt_level_representation_bound hH ?_
    rw [h_le_3335]; refine witt_level_representation_bound hH ?_
    rw [hH₂]; exact witt_level_representation_bound hH le_rfl
  have h_le_8722 : h_arg_2099 ≤ (jump_1 G g : ℝ) * (1 + H) :=
    h_loc_1738.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast blo_104 _ _ h_loc_21644 le_rfl) (by linarith))
  have h_loc_14347 : h_arg_9140 ≤ jump_1 G g := blo_104 _ _ h_le_344 (by norm_num)
  have hcard : Fintype.card 𝓑.sta_100 ≤ P.natDegree * (e * P.natDegree) := by
    have hm : 𝓑.m + 1 = P.natDegree := by
      rw [hM.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
    rw [Fintype.card_sigma]
    calc ∑ l, Fintype.card (Fin (𝓑.d l - 1)) ≤ ∑ _l : Fin (𝓑.m + 1), e * P.natDegree :=
          Finset.sum_le_sum fun l _ => by
            rw [Fintype.card_fin]
            exact (Nat.sub_le _ _).trans (hdl l)
      _ = (𝓑.m + 1) * (e * P.natDegree) := by simp
      _ = P.natDegree * (e * P.natDegree) := by rw [hm]
  refine ⟨𝓑, rfl, hint, h_arg_14766, hcard.trans (blo_104 _ 0 ?_ (by norm_num)),
    fun l => (hdl l).trans (blo_104 _ 0 (iterate_bound_mono hB hG h_le_2598 (by omega)) (by norm_num)),
    fun l => ⟨submodule_limit_model_mono_1 (h_loc_316 l) ((h_le_3255.trans h_loc_14347)) (h_le_227.trans h_le_8722),
      submodule_limit_model_mono_1 (h_loc_24315.1 l) h_loc_14347 h_le_8722⟩, fun l l' b j => (h_loc_24315.2 l l' b j).trans h_le_8722⟩
  exact iterate_bound_mono hB hG
    (mul_le_next_iterate_of_height_bound hB hG (iterate_bound_mono hB hG hn (by norm_num)) h_le_2598) (by omega)

end Corollaries_1.Curves_1
