module
public import P.Constants_M67427
public import P.PlaceAeval_M02678
public import P.RationalPlaceNormPos_M37300
public import P.RationalPlaceNormMul_M27164

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix Height w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound
open Fintype (card)

namespace mv_polynomial_reduction_condition_1
open PolynomialSubstitution_25

theorem genus_bound_absorb {a a' k L : ℕ} (ha : a ≤ a') (hk : k ≤ 10) (hL : 1 ≤ L) :
    L + 2 * submodule_dimension_bound_of_span a k ≤ submodule_dimension_bound_of_span a' 11 * L := by
  have h1 : submodule_dimension_bound_of_span a k ≤ submodule_dimension_bound_of_span a' 10 := genus_bound_mono_1 ha hk
  have h2 : submodule_dimension_bound_of_span a' 11 = 1000 * (a' + 1) * submodule_dimension_bound_of_span a' 10 := genus_bound_of_span_succ a' 10
  have h3 : 1 ≤ submodule_dimension_bound_of_span a' 10 := one_le_one_add_log_discr_1 a' 10
  have h4 : 3 * submodule_dimension_bound_of_span a' 10 ≤ submodule_dimension_bound_of_span a' 11 := by rw [h2]; nlinarith
  nlinarith

theorem genus_bound_mul_add_le {a' L : ℕ} (hL : 1 ≤ L) : submodule_dimension_bound_of_span a' 9 * (L + submodule_dimension_bound_of_span a' 1) ≤ submodule_dimension_bound_of_span a' 11 * L := by
  have h1 : submodule_dimension_bound_of_span a' 9 * submodule_dimension_bound_of_span a' 1 = submodule_dimension_bound_of_span a' 10 := (genus_bound_add a' 9 1).symm
  have h2 : submodule_dimension_bound_of_span a' 11 = 1000 * (a' + 1) * submodule_dimension_bound_of_span a' 10 := genus_bound_of_span_succ a' 10
  have h3 : submodule_dimension_bound_of_span a' 9 ≤ submodule_dimension_bound_of_span a' 10 := genus_bound_mono a' (by norm_num)
  have h4 : 2 * submodule_dimension_bound_of_span a' 10 ≤ submodule_dimension_bound_of_span a' 11 := by rw [h2]; nlinarith [one_le_one_add_log_discr_1 a' 10]
  nlinarith

theorem local_log_height_sum_bound {a' L : ℕ} (h1 : 1 ≤ a') (h : a' ≤ L) :
    a' ^ 2 * (a' + 2) * (2 * size (L + submodule_dimension_bound_of_span a' 6) + 4 * a') ≤ 2 ^ size (submodule_dimension_bound_of_span a' 11 * L) := by
  set P := L + submodule_dimension_bound_of_span a' 6 with h_loc_20177
  have hP2 : 2 ≤ P := by have := one_le_one_add_log_discr_1 a' 6; omega
  have hPL : P + 1 ≤ submodule_dimension_bound_of_span a' 11 * L := by
    have := genus_bound_absorb (a := a') (k := 6) le_rfl (by norm_num) (by omega : 1 ≤ L)
    have := one_le_one_add_log_discr_1 a' 6
    omega
  set Q := 2 ^ P with h_loc_22225
  have h_le_8379 : 4 ≤ Q := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) hP2
  have hS : size P = 2 ^ Q := rfl
  have hPQ : P < Q := Nat.lt_two_pow_self
  have h_lt_508 : Q < 2 ^ Q := Nat.lt_two_pow_self
  have haS : a' ≤ 2 ^ Q := by omega
  have hbound : a' ^ 2 * (a' + 2) * (2 * size P + 4 * a') ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := by
    rw [hS]
    have hS1 : 1 ≤ 2 ^ Q := Nat.one_le_two_pow
    have e1 : a' ^ 2 ≤ (2 ^ Q) ^ 2 := Nat.pow_le_pow_left haS 2
    have e2 : a' + 2 ≤ 3 * 2 ^ Q := by omega
    have spe_100 : 2 * 2 ^ Q + 4 * a' ≤ 6 * 2 ^ Q := by omega
    calc a' ^ 2 * (a' + 2) * (2 * 2 ^ Q + 4 * a') ≤ (2 ^ Q) ^ 2 * (3 * 2 ^ Q) * (6 * 2 ^ Q) :=
          Nat.mul_le_mul (Nat.mul_le_mul e1 e2) spe_100
      _ = 18 * (2 ^ Q) ^ 4 := by ring
      _ ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := by norm_num; exact Nat.mul_le_mul_right _ (by norm_num)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 4 * Q + 5 ≤ 2 ^ (2 * Q) := by
    have : Q + 1 ≤ 2 ^ Q := h_lt_508
    calc 4 * Q + 5 ≤ (Q + 1) ^ 2 := by nlinarith
      _ ≤ (2 ^ Q) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 2 ^ (2 * Q) := by rw [← pow_mul, mul_comm]
  have hsize : 2 ^ (2 * Q) ≤ size (submodule_dimension_bound_of_span a' 11 * L) := by
    have : size (P + 1) = 2 ^ (2 * Q) := by
      simp only [size, h_loc_22225, pow_succ]; ring_nf
    rw [← this]; exact polynomial_size_bounds_mono_2 hPL
  calc a' ^ 2 * (a' + 2) * (2 * size P + 4 * a') ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := hbound
    _ = 2 ^ (4 * Q + 5) := by rw [← pow_mul, ← pow_add, mul_comm Q 4, add_comm]
    _ ≤ 2 ^ 2 ^ (2 * Q) := Nat.pow_le_pow_right (by norm_num) parabolic_lie_automorphism_exp_of_nilpotent_ad
    _ ≤ 2 ^ size (submodule_dimension_bound_of_span a' 11 * L) := Nat.pow_le_pow_right (by norm_num) hsize

theorem six_le_valuation_exponent_bound (r a : ℕ) : 6 ≤ valuation_exponent_bound r a := by
  have h3 : 3 ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) :=
    (by omega : 3 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))
  calc 6 ≤ 2 ^ 3 := by norm_num
    _ ≤ valuation_exponent_bound r a     := Nat.pow_le_pow_right (by norm_num) h3


variable {𝒢 : Germ ℚ}

theorem ne_zero_of_point_ne_zero {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {x : K} (h : z.val x ≠ 0) :
    x ≠ 0 := by
  rintro rfl
  apply h
  unfold FieldValuedPoint.val
  simp only [z.A.zero_mem, dite_true]
  exact map_zero z.φ

theorem finite_derivation_apply {K α : Type} [Field K] [CharZero K] (s : Finset α) (g : α → Derivation ℚ K K) (x : K) :
    (∑ b ∈ s, g b) x = ∑ b ∈ s, g b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih]

theorem valuation_aeval_zero {K γ : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (y : γ → K)
    (hy : ∀ k, D (y k) = 0) (P : MvPolynomial γ ℤ) : D (MvPolynomial.aeval y P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C z => rw [MvPolynomial.aeval_C, eq_intCast (algebraMap ℤ K) z, D.map_intCast]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp => rw [map_mul, MvPolynomial.aeval_X, D.leibniz, hp, hy, smul_zero, smul_zero, add_zero]

theorem scale_separation_of_linear_independence (hR : absolute_value_integral_condition) (h_loc_3778 : polynomial_family_hypothesis_2) {a X L : ℕ} {ι : Type} [Fintype ι]
    (f : ι → 𝒢.K) (hX : 2 ≤ X) (h2 : 𝒢.ArithmeticScaleConditions a X L 2) (h2' : 𝒢.ArithmeticScaleConditions a X (L + submodule_dimension_bound_of_span a 2) 2)
    (hf : 𝒢.ScaleSeparationBounds a X L f) (hD : LinearIndependent ℚ (𝒢.exists_complementary_rank_minor 𝒢.D f).row) :
    LinearIndependent 𝒢.K (Matrix.of fun i l => 𝒢.D i (f l)).row := by
  have hreg : ∀ i l, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2) ((Matrix.of fun i l => 𝒢.D i (f l)) i l) := fun i l =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (𝒢.D i) h2 (hf.2 l).1 (fun j => (independent_triple_of_integral_condition hR 𝒢 hX).2 i j)
  have hrank := (h_loc_3778 ℚ 𝒢 a X (L + submodule_dimension_bound_of_span a 2) h2').1 (Fin 𝒢.s) ι _ hf.1 hreg
  rw [linearIndependent_iff_card_eq_finrank_span] at hD ⊢
  rw [Set.finrank] at hD ⊢
  rw [← Matrix.rank_eq_finrank_span_row] at hD ⊢
  rw [← hrank]
  exact hD

theorem derivation_scale_estimate (hR : absolute_value_integral_condition) (h_loc_3778 : polynomial_family_hypothesis_2) (h_loc_6143 : exists_diagonal_derivations)
    (hC : eval_eq_zero_imp_zero_of_derivations) {a X L r n : ℕ} {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (I : Fin r → ι)
    (y : Fin n → 𝒢.K) (hX : 2 ≤ X) (h2 : 𝒢.ArithmeticScaleConditions a X L 2) (h2' : 𝒢.ArithmeticScaleConditions a X (L + submodule_dimension_bound_of_span a 2) 2)
    (h3 : 𝒢.ArithmeticScaleConditions a X L 3) (hf : 𝒢.ScaleSeparationBounds a X L f) (hD : LinearIndependent ℚ (𝒢.exists_complementary_rank_minor 𝒢.D f).row)
    (hb : 𝒢.derivation_family_bound X L v u) (hr : r ≤ a) (hn : n ≤ a) (h_loc_2086 : der_108 v (f ∘ I) ≠ 0)
    (hy : ∀ k, 𝒢.EquivariantDomainMap X L (y k) ∧ ∀ i, v i (y k) = 0) (halg : bounded_algebraic_relation_1 a y (f ∘ I) f) :
    LinearIndependent ℚ (𝒢.exists_complementary_rank_minor u y).row := by
  have ht : 𝒢.ScaleSeparationBounds a X L (f ∘ I) := ⟨by simpa using hr, fun k => hf.2 (I k)⟩
  have wed_100 : 𝒢.IndependentTriple X L v := weighted_valuation_extension_compatibility hb.1 Sum.inl Sum.inl_injective
  obtain ⟨P, hP⟩ := h_loc_6143 ℚ 𝒢 a X L (Fin r) (f ∘ I) v h3 ht wed_100 h_loc_2086
  dsimp only at hP
  have h_loc_16134 := hP.2.2.2.2.1
  have exc_101 : ∀ k, f (I k) ≠ 0 := fun k => ne_zero_of_point_ne_zero _ (ht.2 k).2
  have h_loc_975 : ∀ i k, (∑ b, P i b • v b) (f (I k)) = 0 ↔ i ≠ k := by
    intro i k
    have := h_loc_16134 i k
    simp only [Function.comp_apply] at this
    rw [this]
    split_ifs with h <;> simp [h, exc_101]
  have h_loc_8446 : ∀ i k, (∑ b, P i b • v b) (y k) = 0 := by
    intro i k
    rw [finite_derivation_apply]
    simp [(hy k).2]
  have h_loc_5765 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ k, d (y k) = 0) → (∀ i, d (f (I i)) = 0) → d = 0 := by
    intro d hdy hdt
    have transformed_vector_eigenvalue : ∀ l, d (f l) = 0 := by
      intro l
      obtain ⟨G, -, hG, scaled_root_bound⟩ := halg l
      exact nonzero_substitution_estimate hC y (f ∘ I) (fun i => ∑ b, P i b • v b) h_loc_975 h_loc_8446 G hG (f l) scaled_root_bound d hdy hdt
    have house_zero_2 := (Fintype.linearIndependent_iff.1 (scale_separation_of_linear_independence hR h_loc_3778 f hX h2 h2' hf hD))
      (fun i => d (𝒢.T i)) (by
        funext l
        have := congrArg (fun e : Derivation ℚ 𝒢.K 𝒢.K => e (f l)) ((hR ℚ 𝒢 0 0 0).2.2.1 d)
        simp only [finite_derivation_apply, Derivation.smul_apply, smul_eq_mul, transformed_vector_eigenvalue l] at this
        simp [Finset.sum_apply, Matrix.row, this])
    exact derivation_constraint_of_etale hR 𝒢 d house_zero_2
  have hN : LinearIndependent 𝒢.K (Matrix.of fun b k => u b (y k)).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h_loc_17223 : ∀ k, (∑ b, c b • u b) (y k) = 0 := by
      intro k
      have := congrFun hc k
      simpa [finite_derivation_apply, Finset.sum_apply, Matrix.row] using this
    have hd := h_loc_5765 ((∑ b, c b • u b) - ∑ i, ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b)
      (fun k => by simp [h_loc_17223 k, h_loc_8446])
      (fun k => by
        have hk := fun i => h_loc_16134 i k
        simp only [Function.comp_apply] at hk
        rw [Derivation.sub_apply, finite_derivation_apply Finset.univ
          (fun i => ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b) (f (I k))]
        simp only [Derivation.smul_apply, smul_eq_mul, hk, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
        rw [div_mul_cancel₀ _ (exc_101 k), sub_self])
    have he := sub_eq_zero.1 hd
    have hA : ∑ b' : Fin r, (-∑ i : Fin r, ((∑ b, c b • u b) (f (I i)) / f (I i)) * P i b') • v b' =
        -∑ i : Fin r, ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b := by
      simp only [neg_smul, Finset.sum_neg_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
    have hsum : ∑ j, (Sum.elim (fun b' : Fin r => -∑ i : Fin r, ((∑ b, c b • u b) (f (I i)) / f (I i)) * P i b') c j) •
        Sum.elim v u j = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [hA, neg_add_eq_zero]
      exact he.symm
    have h_loc_22623 := Fintype.linearIndependent_iff.1 hb.1.1 _ hsum
    intro b
    exact h_loc_22623 (Sum.inr b)
  have h_loc_24080 : ∀ b k, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2) ((Matrix.of fun b k => u b (y k)) b k) := fun b k =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 (y k) (u b) h2 (hy k).1 (fun i => hb.1.2 (Sum.inr b) i)
  have hrank := (h_loc_3778 ℚ 𝒢 a X (L + submodule_dimension_bound_of_span a 2) h2').1 β (Fin n) _ (by simpa using hn) h_loc_24080
  rw [linearIndependent_iff_card_eq_finrank_span] at hN ⊢
  rw [Set.finrank] at hN ⊢
  rw [← Matrix.rank_eq_finrank_span_row] at hN ⊢
  change _ = (Matrix.map (Matrix.of fun b k => u b (y k)) 𝒢.z.val).rank
  rw [hrank]
  exact hN

theorem one_le_of_log_product_le {J T : ℝ} {X : ℕ} (hX : 2 ≤ X) (hT : 2 ≤ T) (blo_104 : T * Real.log X ≤ J) : 1 ≤ J := by
  have h_le_3053 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have h_loc_5194 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  nlinarith

theorem le_three_mul_square_mul {g a J h s : ℝ} (hh : h ≤ g * Real.log 2 + 2 * g * s) (hs : s ≤ a * J) (h_le_4758 : a ≤ g)
    (hg : 1 ≤ g) (blo_104 : 1 ≤ J) : h ≤ 3 * g ^ 2 * J := by
  have exc_100 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h1 : g * Real.log 2 ≤ g ^ 2 * J := by nlinarith
  have h2 : 2 * g * s ≤ 2 * g ^ 2 * J := by
    have e1 : 2 * g * s ≤ 2 * g * (a * J) := mul_le_mul_of_nonneg_left hs (by linarith)
    have e2 : 2 * g * (a * J) ≤ 2 * g * (g * J) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_4758 (by linarith)) (by linarith)
    have spe_100 : 2 * g * (g * J) = 2 * g ^ 2 * J := by ring
    linarith
  linarith

theorem quadratic_factor_le {N g a' J : ℝ} (hN : N ≤ 2 * g) (hg : 6 ≤ g) (h_le_4488 : g ^ 4 ≤ a') (blo_104 : 0 ≤ J) :
    N * (3 * g ^ 2 * J) ≤ a' * J := by
  have h1 : N * (3 * g ^ 2 * J) ≤ 2 * g * (3 * g ^ 2 * J) :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  have h2 : 6 * g ^ 3 ≤ g ^ 4 := by
    have : 0 ≤ g ^ 3 := by positivity
    nlinarith
  have h3 : 2 * g * (3 * g ^ 2 * J) = 6 * g ^ 3 * J := by ring
  have h4 : 6 * g ^ 3 * J ≤ a' * J := mul_le_mul_of_nonneg_right (h2.trans h_le_4488) blo_104
  linarith

theorem div_le_twice_div_add {J k a' nβ S B : ℝ} (hk : 0 < k) (hka : k ≤ a') (h_ne_zero_1056 : 0 ≤ nβ) (hβ : nβ ≤ a') (hS : -B ≤ S)
    (hB : 0 ≤ B) (h_le_3117 : a' ^ 2 * B ≤ J) : J / a' ≤ 2 * J / k + nβ * S := by
  have ha' : 0 < a' := hk.trans_le hka
  have blo_104 : 0 ≤ J := le_trans (by positivity) h_le_3117
  have h1 : nβ * (-B) ≤ nβ * S := mul_le_mul_of_nonneg_left hS h_ne_zero_1056
  have h2 : -(a' * B) ≤ nβ * (-B) := by nlinarith
  have h3 : 2 * J / a' ≤ 2 * J / k := div_le_div_of_nonneg_left (by linarith) hk hka
  have h4 : a' * B ≤ J / a' := by
    rw [le_div_iff₀ ha']; nlinarith
  have h5 : 2 * J / a' = J / a' + J / a' := by ring
  linarith

theorem logarithmic_projection_estimate {a' : ℕ} {J lx lower_block_projection_1 T : ℝ} (h_le_2154 : Real.log 2 ≤ lx) (ha' : 1 ≤ (a' : ℝ))
    (hT : (a' : ℝ) ^ 2 * (a' + 2) * (2 * lower_block_projection_1 + 4 * a') ≤ T) (blo_104 : T * lx ≤ J) :
    (a' : ℝ) ^ 2 * ((a' + 2) * (2 * (lower_block_projection_1 * lx) + 2 * Real.log (a' + 1))) ≤ J := by
  have h_loc_5194 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h_le_2021 : 0 ≤ lx := by linarith
  have h_le_7367 : Real.log (a' + 1) ≤ 2 * a' * lx := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < a' + 1)
    nlinarith
  have hB : (a' + 2) * (2 * (lower_block_projection_1 * lx) + 2 * Real.log (a' + 1)) ≤ (a' + 2) * (2 * lower_block_projection_1 + 4 * a') * lx := by
    have : (0 : ℝ) ≤ a' + 2 := by positivity
    nlinarith
  calc (a' : ℝ) ^ 2 * ((a' + 2) * (2 * (lower_block_projection_1 * lx) + 2 * Real.log (a' + 1)))
      ≤ (a' : ℝ) ^ 2 * ((a' + 2) * (2 * lower_block_projection_1 + 4 * a') * lx) := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (a' : ℝ) ^ 2 * (a' + 2) * (2 * lower_block_projection_1 + 4 * a') * lx := by ring
    _ ≤ T * lx := mul_le_mul_of_nonneg_right hT h_le_2021
    _ ≤ J := blo_104

theorem weighted_log_sum_nonneg {M : ℕ} (hM : 1 ≤ M) (a' : ℕ) :
    0 ≤ ((a' : ℝ) + 2) * (2 * Real.log M + 2 * Real.log (a' + 1)) := by
  have h1 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have h2 : 0 ≤ Real.log ((a' : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg a' : (0 : ℝ) ≤ a')])
  positivity

end mv_polynomial_reduction_condition_1

theorem polynomial_reduction_condition_holds_3 : mv_polynomial_reduction_condition_1 := by
  intro hP hB hR h_loc_3778 h_loc_6143 hC hM h_le_2234 h_arg_12599 𝒢 a a' k X L r J ι β _ _ _ f v u hk hka qua_113 hle_126 h_arg_3132 halg h_loc_4271
  obtain ⟨h_loc_9611, h_arg_9278, hb, -⟩ := h_arg_3132
  obtain ⟨I, n, y, h_loc_2086, hna, hy, hyh, h_loc_18858⟩ := halg
  have h_le_7684 : 𝒢.s ≤ a' := hle_126.1
  have h_le_3904 : a' ≤ L := hle_126.2.1
  have h_lt_325 : 0 < L := hle_126.2.2.1
  have hX : 2 ≤ X := hle_126.2.2.2.1
  have h_loc_8935 := (hR ℚ 𝒢 a' X L).2.2.2.2.2.2 _ J hle_126
  have h_le_5511 : 𝒢.s ≤ card ι := by
    have := h_arg_9278.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using this
  have hsa : 𝒢.s ≤ a := h_le_5511.trans h_loc_9611.1.1
  have h_le_4758 : a ≤ valuation_exponent_bound r a := (hM.1 r r a a le_rfl le_rfl).2.2.1
  have h_le_3966 : 6 ≤ valuation_exponent_bound r a := mv_polynomial_reduction_condition_1.six_le_valuation_exponent_bound r a
  have hg2 : valuation_exponent_bound r a ^ 2 ≤ a' := (Nat.pow_le_pow_right (by omega) (by norm_num)).trans qua_113
  have h_loc_21574 : valuation_exponent_bound r a ≤ a' := (Nat.le_self_pow (by norm_num) _).trans qua_113
  have h2g : 2 * valuation_exponent_bound r a ≤ a' := by
    have : 2 * valuation_exponent_bound r a ≤ valuation_exponent_bound r a ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have h_le_8769 : a ≤ a' := h_le_4758.trans h_loc_21574
  have h_le_2970 : 1 ≤ a' := by omega
  have hβ : card β ≤ a' := by have := hb.2; simp only [Fintype.card_fin] at this; omega
  have hr : r ≤ a := by have := hb.2; simp only [Fintype.card_fin] at this; omega
  have h_le_389 : 𝒢.ArithmeticScaleConditions a X L 2 := (h_loc_8935.2 a L 0 hsa (h_le_8769.trans h_le_3904) h_lt_325).2.1 2
    (by have := mv_polynomial_reduction_condition_1.genus_bound_absorb (k := 2) h_le_8769 (by norm_num) h_lt_325; omega)
  have h_loc_16710 : 𝒢.ArithmeticScaleConditions a X (L + submodule_dimension_bound_of_span a 2) 2 := (h_loc_8935.2 a (L + submodule_dimension_bound_of_span a 2) 0 hsa (by omega) (by omega)).2.1 2
    (by have := mv_polynomial_reduction_condition_1.genus_bound_absorb (k := 2) h_le_8769 (by norm_num) h_lt_325; omega)
  have h_loc_21996 : 𝒢.ArithmeticScaleConditions a X L 3 := (h_loc_8935.2 a L 0 hsa (h_le_8769.trans h_le_3904) h_lt_325).2.1 3
    (by have := mv_polynomial_reduction_condition_1.genus_bound_absorb (k := 3) h_le_8769 (by norm_num) h_lt_325; omega)
  have h_loc_13756 : 𝒢.ArithmeticScaleConditions a' X L 6 := (h_loc_8935.2 a' L 0 h_le_7684 h_le_3904 h_lt_325).2.1 6
    (by have := mv_polynomial_reduction_condition_1.genus_bound_absorb (k := 6) (le_refl a') (by norm_num) h_lt_325; omega)
  have hrows := mv_polynomial_reduction_condition_1.derivation_scale_estimate hR h_loc_3778 h_loc_6143 hC f v u I y hX h_le_389 h_loc_16710 h_loc_21996 h_loc_9611.1 h_arg_9278 hb hr hna
    h_loc_2086 hy h_loc_18858
  obtain ⟨N, τ, h_mem_1872⟩ := h_le_2234 ℚ 𝒢 a a' X L r ι (Fin n) β f y I v u hg2 hsa h_loc_13756 h_loc_9611.1 hb (by simpa using hna)
    (fun k => ⟨(hy k).1, _, rfl⟩) (fun k => ⟨_, rfl⟩) (fun i k => (hy k).2 i) h_loc_2086 hrows h_loc_18858
  dsimp only at h_mem_1872
  obtain ⟨hτ, h_le_4107, h_arg_2100, hlifts⟩ := h_mem_1872
  have hM1 : 1 ≤ X ^ size (L + submodule_dimension_bound_of_span a' 6) := Nat.one_le_pow _ _ (by omega)
  have h_loc_4210 := mv_polynomial_reduction_condition_1.rational_matrix_local_weight_bound (𝒢.z.val ∘ f)
    (𝒢.z.val ∘ fun l => MvPolynomial.aeval y (τ l)) (𝒢.exists_complementary_rank_minor v f) (𝒢.exists_complementary_rank_minor u f)
    (𝒢.exists_complementary_rank_minor u fun l => MvPolynomial.aeval y (τ l)) (2 * J / k) (mv_polynomial_reduction_condition_1.local_prime_weight_2 a' (X ^ size (L + submodule_dimension_bound_of_span a' 6)))
    (mv_polynomial_reduction_condition_1.local_prime_weight_ne_zero a' _ hM1) (mv_polynomial_reduction_condition_1.finite_support_local_prime_weight_sub_one a' _)
    (fun w c hc => mv_polynomial_reduction_condition_1.derivation_condition_of_surjective_map hP hB hM1 f _ v u (fun l => (h_loc_9611.1.2 l).2)
      (fun l => (h_le_4107.2 l).2) hlifts w c hc) h_loc_4271
  have hJ1 : 1 ≤ J := by
    refine mv_polynomial_reduction_condition_1.one_le_of_log_product_le hX ?_ h_loc_8935.1
    have : 2 ≤ 2 ^ size (submodule_dimension_bound_of_span a' 11 * L) :=
      Nat.le_self_pow (by have := PolynomialSubstitution_25.two_le_twice_floor_exp_add_one (submodule_dimension_bound_of_span a' 11 * L); omega) 2
    exact_mod_cast this
  have h_le_2133 : ∑ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l))) ≤ a' * J := by
    have hyA : ∀ k, y k ∈ 𝒢.z.A := fun k => (hy k).1.1
    have bounded_field_representation_one : ∀ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l))) ≤ 3 * (valuation_exponent_bound r a : ℝ) ^ 2 * J := by
      intro l
      rw [(mv_polynomial_reduction_condition_1.place_aeval 𝒢.z y hyA (τ l)).2]
      exact mv_polynomial_reduction_condition_1.le_three_mul_square_mul (mv_polynomial_reduction_condition_1.log_height_aeval_le_of_total_degree_le (hτ l) _) hyh (by exact_mod_cast h_le_4758)
        (by exact_mod_cast (by omega : 1 ≤ valuation_exponent_bound r a)) hJ1
    calc ∑ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l)))
        ≤ ∑ _l : Fin N, 3 * (valuation_exponent_bound r a : ℝ) ^ 2 * J := Finset.sum_le_sum fun l _ => bounded_field_representation_one l
      _ = N * (3 * (valuation_exponent_bound r a : ℝ) ^ 2 * J) := by simp
      _ ≤ a' * J := mv_polynomial_reduction_condition_1.quadratic_factor_le (by exact_mod_cast (by simpa using h_le_4107.1 : N ≤ 2 * valuation_exponent_bound r a))
          (by exact_mod_cast h_le_3966) (by exact_mod_cast qua_113) (by linarith only [hJ1])
  have hgate := h_arg_12599 𝒢 a' X (L + submodule_dimension_bound_of_span a' 1) J (Fin N) (Fin r) β (fun l => MvPolynomial.aeval y (τ l)) v u
    (by omega) ((h_loc_8935.2 a' (L + submodule_dimension_bound_of_span a' 1) _ h_le_7684 (by omega) (by omega)).1 (mv_polynomial_reduction_condition_1.genus_bound_mul_add_le h_lt_325))
    ⟨PolynomialSubstitution_25.scale_separation_bounds_mono (by omega) h2g le_rfl le_rfl h_le_4107, h_le_2133⟩
    ⟨PolynomialSubstitution_25.independent_triple_mono (by omega) le_rfl (by omega) hb.1, hb.2⟩
    (fun i l => mv_polynomial_reduction_condition_1.valuation_aeval_zero (v i) y (fun k => (hy k).2 i) (τ l)) h_arg_2100
  apply hgate
  refine mv_polynomial_reduction_condition_1.rational_matrix_bound_antitone ?_ h_loc_4210
  have h_le_3117 := mv_polynomial_reduction_condition_1.logarithmic_projection_estimate (a' := a') (J := J) (lx := Real.log X) (lower_block_projection_1 := size (L + submodule_dimension_bound_of_span a' 6))
    (T := ((2 ^ size (submodule_dimension_bound_of_span a' 11 * L) : ℕ) : ℝ)) (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
    (by exact_mod_cast h_le_2970) (by exact_mod_cast mv_polynomial_reduction_condition_1.local_log_height_sum_bound h_le_2970 h_le_3904) h_loc_8935.1
  have h_le_2254 : Real.log ((X ^ size (L + submodule_dimension_bound_of_span a' 6) : ℕ) : ℝ) = size (L + submodule_dimension_bound_of_span a' 6) * Real.log X := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [← h_le_2254] at h_le_3117
  have hB0 := mv_polynomial_reduction_condition_1.weighted_log_sum_nonneg hM1 a'
  exact mv_polynomial_reduction_condition_1.div_le_twice_div_add (by exact_mod_cast hk) (by exact_mod_cast hka.trans h_le_8769) (Nat.cast_nonneg _)
    (by exact_mod_cast hβ) (mv_polynomial_reduction_condition_1.finsum_log_prime_weight_lower_bound a' _ hM1) hB0 h_le_3117

end w_arith.V.number_field_polynomial_2
