module
public import P.EncardGeOfShortVector_M38007

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix Height w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound

namespace matrix_column_independence_condition

lemma rational_matrix_bound_antitone {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (h : G' ≤ G) (hg : rational_matrix_bound_3 x V U G) : rational_matrix_bound_3 x V U G' := by
  obtain ⟨o, hf, hG, ho⟩ := hg
  exact ⟨o, hf, h.trans hG, ho⟩

lemma genus_bound_mono_1 {a b : ℕ} (k : ℕ) (h : a ≤ b) : submodule_dimension_bound_of_span a k ≤ submodule_dimension_bound_of_span b k :=
  Nat.pow_le_pow_left (by omega) k

lemma eval_weighted_scale_nonneg {𝒢 : Germ ℚ} {a X L L' : ℕ} {J : ℝ} (h : 𝒢.Wro_100 a X L L' J) : 0 ≤ J := by
  obtain ⟨-, -, -, hX, m, hm, -⟩ := h
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  exact le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hX1)) hm

lemma wronskian_product_bounds_mono (h_loc_1609 : absolute_value_integral_condition) {𝒢 : Germ ℚ} {a X L L' a₁ L₁ L₁' : ℕ} {J : ℝ}
    (h : 𝒢.Wro_100 a X L L' J) (hs : 𝒢.s ≤ a₁) (ha : a₁ ≤ L₁) (hL : 0 < L₁) (hL' : L₁' ≤ L') :
    𝒢.Wro_100 a₁ X L₁ L₁' J :=
  (((h_loc_1609 ℚ 𝒢 a X L).2.2.2.2.2.2 L' J h).2 a₁ L₁ L₁' hs ha hL).1 hL'

lemma derivation_bound_mono (h_loc_1609 : absolute_value_integral_condition) {𝒢 : Germ ℚ} {a a₂ X L L₂ : ℕ} {J : ℝ} {ι β : Type} [Fintype ι]
    [Fintype β] {r : ℕ} {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K}
    (ha : a ≤ a₂) (hL : L ≤ L₂) (hX : 1 ≤ X) (blo_104 : 0 ≤ J) (h : 𝒢.matrix_independence_condition_6 a X L J f v u) :
    𝒢.matrix_independence_condition_6 a₂ X L₂ J f v u := by
  obtain ⟨⟨⟨hc, hf⟩, hsum⟩, hli, ⟨⟨h_loc_18471, h_loc_306⟩, hcard⟩, hinv⟩ := h
  have mono : ∀ g, 𝒢.EquivariantDomainMap X L g → 𝒢.EquivariantDomainMap X L₂ g := fun g hg => (h_loc_1609 ℚ 𝒢 a X L).1 X L₂ g hX le_rfl hL hg
  refine ⟨⟨⟨hc.trans ha, fun l => ⟨mono _ (hf l).1, (hf l).2⟩⟩, hsum.trans ?_⟩, hli,
    ⟨⟨h_loc_18471, fun b i => mono _ (h_loc_306 b i)⟩, hcard⟩, hinv⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) blo_104

lemma derivation_rank_of_independence (h_loc_24042 : rational_matrix_bound_transfer_and_empty_rows) {𝒢 : Germ ℚ} {ι β : Type} [Fintype β] [DecidableEq β] {r m : ℕ}
    (f : ι → 𝒢.K) (f' : Fin m → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) {G : ℝ}
    (h : 𝒢.linear_independence_bound_5 f v u G) : 𝒢.linear_independence_bound_5 (Sum.elim f f') v u G :=
  h_loc_24042.1 ι (ι ⊕ Fin m) (Fin r) (Fin r) β β (𝒢.z.val ∘ Sum.elim f f') Sum.inl (𝒢.exists_complementary_rank_minor v f) (𝒢.exists_complementary_rank_minor u f)
    (𝒢.exists_complementary_rank_minor v (Sum.elim f f')) (𝒢.exists_complementary_rank_minor u (Sum.elim f f')) 1 0 1 (Equiv.refl β) G G le_rfl
    (by rw [Matrix.one_mul]; rfl) (by rw [Matrix.zero_mul, zero_add, Matrix.one_mul]; rfl) (by simp) h

lemma linear_independent_minor_rows {𝒢 : Germ ℚ} {ι : Type} {m : ℕ} (f : ι → 𝒢.K) (f' : Fin m → 𝒢.K)
    (h : LinearIndependent ℚ (𝒢.exists_complementary_rank_minor 𝒢.D f).row) : LinearIndependent ℚ (𝒢.exists_complementary_rank_minor 𝒢.D (Sum.elim f f')).row :=
  LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ Sum.inl) h

lemma div_le_twice_div_add {n r k : ℕ} {J : ℝ} (hr : r ≤ n) (blo_104 : 0 ≤ J) :
    ((n : ℝ) + 2) ^ 2 * J / k ≤
      (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * J / k + min (-(J / k)) (r * -(J / k)) - 2 * J / k := by
  have ht : 0 ≤ J / k := div_nonneg blo_104 (Nat.cast_nonneg k)
  have hr' : (r : ℝ) ≤ n := by exact_mod_cast hr
  have stable_subspace_of_commuting_span : -((r : ℝ) + 1) * (J / k) ≤ min (-(J / k)) (r * -(J / k)) :=
    le_min (by nlinarith [mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) ht]) (by nlinarith)
  rw [mul_div_assoc, mul_div_assoc, mul_div_assoc]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hr') ht, mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) ht]

lemma div_le_sq_mul_div (n k : ℕ) {J : ℝ} (blo_104 : 0 ≤ J) : 2 * J / k ≤ ((n : ℝ) + 2) ^ 2 * J / k := by
  have ht : 0 ≤ J / k := div_nonneg blo_104 (Nat.cast_nonneg k)
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) ht

end matrix_column_independence_condition

open matrix_column_independence_condition in
theorem linear_independence_matrix_criterion : matrix_column_independence_condition := by
  intro h_loc_24042 h_loc_1609 h_arg_14534 h_arg_6150 h_arg_5196 h_arg_9267 n
  induction n with
  | zero => intro 𝒢 a k X L r J ι β _ _ _ f v u hr; exact absurd hr (Nat.not_lt_zero r)
  | succ n ih =>
  intro 𝒢 a k X L r J ι β _ _ _ f v u hr hk hka h_loc_9909 h_loc_20530 hQ
  have hrn : r ≤ n := Nat.lt_succ_iff.mp hr
  have blo_104 : 0 ≤ J := eval_weighted_scale_nonneg h_loc_9909
  have hs : 𝒢.s ≤ a := h_loc_9909.1
  have h_lt_325 : 0 < L := h_loc_9909.2.2.1
  have hX : 1 ≤ X := by have := h_loc_9909.2.2.2.1; omega
  set a' := up n a
  set b := up n a'
  set S := valuation_exponent_bound n b ^ 4
  have h_le_8769 : a ≤ a' := (h_arg_14534.1 n n a a le_rfl le_rfl).1
  have h_le_2999 : a' ≤ b := (h_arg_14534.1 n n a' a' le_rfl le_rfl).1
  have h_le_4263 : up r a ≤ a' := (h_arg_14534.1 r n a a hrn le_rfl).2.1
  have h_le_4604 : up r a' ≤ b := (h_arg_14534.1 r n a' a' hrn le_rfl).2.1
  have h_le_3715 : b ≤ S := (h_arg_14534.1 n n b b le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)
  have hsym : valuation_exponent_bound r a' ^ 4 ≤ S :=
    Nat.pow_le_pow_left (h_arg_14534.1 r n a' b hrn h_le_2999).2.2.2.1 4
  have h_lt_203 : 0 < encard_ge_of_short_vector n b := (h_arg_14534.1 n n b b le_rfl le_rfl).2.2.2.2.1
  have h_le_4858 : a' ≤ S := h_le_2999.trans h_le_3715
  set L₁ := S * L with hL₁
  set L₂ := L₁ + submodule_dimension_bound_of_span a' 7 with hL₂
  have h_le_2838 : S ≤ L₁ := Nat.le_mul_of_pos_right S h_lt_325
  have h_le_17 : S ≤ L₂ := h_le_2838.trans (Nat.le_add_right _ _)
  have h_lt_812 : 0 < L₁ := by omega
  have h_lt_740 : 0 < L₂ := by omega
  set c := 1000 * (S + 1) with hc
  set Y := submodule_dimension_bound_of_span S 13 * encard_ge_of_short_vector n b with hY
  set A := submodule_dimension_bound_of_span b 10 * encard_ge_of_short_vector n b with hA
  have h_loc_2456 : encard_ge_of_short_vector (n + 1) a = Y ^ (2 * n + 6) := rfl
  have h_loc_3226 : ∀ j, submodule_dimension_bound_of_span S j = c ^ j := fun j => rfl
  have hSc : S ≤ c := by omega
  have hc1 : 1 ≤ c := by omega
  have h_le_7358 : submodule_dimension_bound_of_span b 10 ≤ c ^ 10 := (genus_bound_mono_1 10 h_le_3715).trans (h_loc_3226 10).le
  have h_le_2400 : submodule_dimension_bound_of_span a' 7 ≤ c ^ 7 := (genus_bound_mono_1 7 h_le_4858).trans (h_loc_3226 7).le
  have h_le_8298 : encard_ge_of_short_vector n b ≤ A := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hY' : Y = c ^ 13 * encard_ge_of_short_vector n b := by rw [hY, h_loc_3226]
  clear_value a' b S c Y A L₁ L₂
  subst hY' hA
  clear hY
  have h_le_6454 : 1 ≤ c ^ 13 * encard_ge_of_short_vector n b := Nat.mul_pos (Nat.pow_pos hc1) h_lt_203
  have h_le_108 : c ^ 8 ≤ c ^ 13 * encard_ge_of_short_vector n b :=
    (Nat.pow_le_pow_right hc1 (by norm_num)).trans (Nat.le_mul_of_pos_right _ h_lt_203)
  have h_le_7119 : submodule_dimension_bound_of_span b 10 * encard_ge_of_short_vector n b ≤ c ^ 13 * encard_ge_of_short_vector n b :=
    Nat.mul_le_mul_right _ (h_le_7358.trans (Nat.pow_le_pow_right hc1 (by norm_num)))
  have h_le_8198 : L₂ ≤ c ^ 8 * L := by
    have h1 : S * L ≤ c ^ 7 * L := Nat.mul_le_mul_right _ (hSc.trans (Nat.le_self_pow (by norm_num) c))
    have h2 : submodule_dimension_bound_of_span a' 7 ≤ c ^ 7 * L := h_le_2400.trans (Nat.le_mul_of_pos_right _ h_lt_325)
    have h3 : 2 * (c ^ 7 * L) ≤ c ^ 8 * L := by
      calc 2 * (c ^ 7 * L) ≤ c * (c ^ 7 * L) := Nat.mul_le_mul_right _ (by omega)
        _ = c ^ 8 * L := by rw [pow_succ' c 7, mul_assoc]
    omega
  have h_le_6967 : ∀ j, j ≤ 2 * n + 6 → (c ^ 13 * encard_ge_of_short_vector n b) ^ j * L ≤ encard_ge_of_short_vector (n + 1) a * L := fun j hj => by
    rw [h_loc_2456]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h_le_6454 hj)
  have h_loc_18554 : 𝒢.Wro_100 a' X L₁ (L₁ + submodule_dimension_bound_of_span a' 7) J := by
    refine wronskian_product_bounds_mono h_loc_1609 h_loc_9909 (hs.trans h_le_8769) (h_le_4858.trans h_le_2838) h_lt_812 ?_
    rw [← hL₂]
    calc L₂ ≤ c ^ 8 * L := h_le_8198
      _ ≤ (c ^ 13 * encard_ge_of_short_vector n b) ^ 1 * L := Nat.mul_le_mul_right _ (by rw [pow_one]; exact h_le_108)
      _ ≤ _ := h_le_6967 1 (by omega)
  have h_loc_18259 : 𝒢.matrix_independence_condition_6 a X L₁ J f v u :=
    derivation_bound_mono h_loc_1609 le_rfl (hL₁ ▸ Nat.le_mul_of_pos_left L (by omega)) hX blo_104 h_loc_20530
  rcases h_arg_6150 𝒢 a a' k X L₁ r J ι β f v u hk hka h_le_4263 h_loc_18554 h_loc_18259 with hSA | hAlg
  ·
    rw [← hL₂] at hSA
    obtain ⟨m, f', backward_orbit_weight, h_mem_130⟩ := hSA
    have h_loc_7230 : 𝒢.matrix_independence_condition_6 a' X L₂ J (Sum.elim f f') v u := by
      obtain ⟨-, hli, hbasis, hinv⟩ := derivation_bound_mono (L₂ := L₂) h_loc_1609 h_le_8769 (by omega) hX blo_104 h_loc_18259
      exact ⟨backward_orbit_weight, linear_independent_minor_rows f f' hli, hbasis, hinv⟩
    have h_loc_11239 : 𝒢.Wro_100 b X L₂ ((submodule_dimension_bound_of_span b 10 * encard_ge_of_short_vector n b) ^ (2 * r + 3) * L₂) J := by
      refine wronskian_product_bounds_mono h_loc_1609 h_loc_9909 (hs.trans (h_le_8769.trans h_le_2999)) (h_le_3715.trans h_le_17) h_lt_740 ?_
      calc (submodule_dimension_bound_of_span b 10 * encard_ge_of_short_vector n b) ^ (2 * r + 3) * L₂ ≤
            (c ^ 13 * encard_ge_of_short_vector n b) ^ (2 * r + 3) * ((c ^ 13 * encard_ge_of_short_vector n b) * L) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h_le_7119 _) (h_le_8198.trans (Nat.mul_le_mul_right _ h_le_108))
        _ = (c ^ 13 * encard_ge_of_short_vector n b) ^ (2 * r + 3 + 1) * L := by rw [← mul_assoc, ← pow_succ]
        _ ≤ _ := h_le_6967 _ (by omega)
    have hne_106 : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * J / k :=
      div_nonneg (mul_nonneg (sq_nonneg _) blo_104) (Nat.cast_nonneg k)
    have hΛ : -J ≤ -(J / k) := neg_le_neg (div_le_self blo_104 (by exact_mod_cast hk))
    obtain ⟨𝒢', X', L', m', r', b', f'', v', u', hr', h_arg_13621, h_loc_25181, hQ'⟩ :=
      h_arg_9267 𝒢 a' b k (submodule_dimension_bound_of_span b 10 * encard_ge_of_short_vector n b) X L₂ r J _ (-(J / k)) (ι ⊕ Fin m) β (Sum.elim f f') v u hk
        (hka.trans h_le_8769) h_le_4604 (Nat.le_mul_of_pos_right _ h_lt_203) h_loc_11239 h_loc_7230 hne_106
        (derivation_rank_of_independence h_loc_24042 f f' v u hQ) hΛ (by rwa [neg_neg])
    have h_loc_17592 : 𝒢'.Wro_100 b X' L' (encard_ge_of_short_vector n b * L') J :=
      wronskian_product_bounds_mono h_loc_1609 h_arg_13621 h_arg_13621.1 h_arg_13621.2.1 h_arg_13621.2.2.1 (Nat.mul_le_mul_right _ h_le_8298)
    exact ih 𝒢' b k X' L' r' J (Fin m') (Fin b') f'' v' u' (by omega) hk (hka.trans (h_le_8769.trans h_le_2999))
      h_loc_17592 h_loc_25181 (rational_matrix_bound_antitone (div_le_twice_div_add hrn blo_104) hQ')
  ·
    rw [← hL₂] at hAlg
    have h_loc_13870 : 𝒢.Wro_100 S X L₂ (submodule_dimension_bound_of_span S 11 * L₂) J := by
      refine wronskian_product_bounds_mono h_loc_1609 h_loc_9909 (hs.trans (h_le_8769.trans h_le_4858)) h_le_17 h_lt_740 ?_
      calc submodule_dimension_bound_of_span S 11 * L₂ ≤ c ^ 11 * (c ^ 8 * L) := Nat.mul_le_mul (le_of_eq (h_loc_3226 11)) h_le_8198
        _ = c ^ 19 * L := by rw [← mul_assoc, ← pow_add]
        _ ≤ (c ^ 13) ^ 2 * L := by
          rw [← pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc1 (by norm_num))
        _ ≤ (c ^ 13 * encard_ge_of_short_vector n b) ^ 2 * L := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
            (Nat.le_mul_of_pos_right _ h_lt_203) 2)
        _ ≤ _ := h_le_6967 2 (by omega)
    exact h_arg_5196 𝒢 a' S k X L₂ r J ι β f v u hk (hka.trans h_le_8769) hsym h_loc_13870
      (derivation_bound_mono (L₂ := L₂) h_loc_1609 h_le_8769 (by omega) hX blo_104 h_loc_18259) hAlg
      (rational_matrix_bound_antitone (div_le_sq_mul_div (n + 1) k blo_104) hQ)

end w_arith.V.number_field_polynomial_2
