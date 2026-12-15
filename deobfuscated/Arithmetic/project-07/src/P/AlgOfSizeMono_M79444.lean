module
public import P.DerivationExtensionCriterion_M12791
public import P.ResidueCongrMul_M76217
public import P.ExistsPrimePowerFiberScaling_M11021
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
open AbcStatement_1 Module Matrix w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
open w_arith.V.weighted_order_bound.is_surjective_mod_prime.SiegelGeneratorStep (derivation_matrix det_map_derivation_matrix_ne_zero derivation_combination_map eq_of_matrix_sums_eq
  derivation_embedding_linear_combination)
open Fintype (card)

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x :=
  let ⟨H, h0, hb, hz⟩ := hx; ⟨H, h0, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem zero_alg_of_size {τ K : Type} [CommRing K] {y : τ → K} {g : ℕ} (hg : 1 ≤ g) :
    Alg_102 g y (0 : K) := by
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · simpa [MvPolynomial.support_X, MvPolynomial.coeff_X] using Nat.one_le_two_pow

private theorem polynomial_size_bounds_mono_2 {X : AnalyticLocalSection} {g g' : ℕ} (h : g ≤ g') (hX : X.Pol_100 g) : X.Pol_100 g' :=
  ⟨hX.indep, hX.base, hX.top, hX.card_le.trans h, fun j => alg_111 h (hX.size.1 j),
    fun l => alg_111 h (hX.size.2.1 l), fun i => alg_111 h (hX.size.2.2 i)⟩

private theorem genus_height_bound_mono {X : AnalyticLocalSection} {g g' : ℕ} {J : ℝ} (h : g ≤ g') (blo_104 : 0 ≤ J) (hX : X.genus_height_bound_2 g J) :
    X.genus_height_bound_2 g' J :=
  have e : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) blo_104
  ⟨fun l => (hX.1 l).trans e, fun i => (hX.2 i).trans e⟩

private theorem prime_power_fiber_scaling_mono {X : AnalyticLocalSection} {g g' : ℕ} {Φ : Finset X.K} (h : g ≤ g') (hΦ : X.PrimePowerFiberScaling g Φ) :
    X.PrimePowerFiberScaling g' Φ :=
  ⟨⟨hΦ.1.1.trans h, fun x hx => alg_111 h (hΦ.1.2 x hx)⟩, hΦ.2⟩

private theorem separated_basis_data_mono {X : AnalyticLocalSection} {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K} (h : g ≤ g')
    (wed_100 : X.SeparatedBasisData g v) : X.SeparatedBasisData g' v :=
  ⟨wed_100.1, wed_100.2.1, fun a i => alg_111 h (wed_100.2.2 a i)⟩

private def reconstruction_field (X : AnalyticLocalSection) (h : AlgebraicIndependent ℚ X.y) : FinitelyIndexedField where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := h

private theorem alg_size_arithmetic {G : ℕ → ℕ} (hL : Pol_100.EquivariantRadialContraction G) {X : AnalyticLocalSection} (hi : AlgebraicIndependent ℚ X.y) {g : ℕ}
    {a b : X.K} (ha : Alg_102 g X.y a) (hb : Alg_102 g X.y b) :
    Alg_102 (G g) X.y (a + b) ∧ Alg_102 (G g) X.y (a * b) ∧ Alg_102 (G g) X.y (-a) ∧
      Alg_102 (G g) X.y a⁻¹ ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → Alg_102 (G g) X.y (m : X.K) :=
  let ⟨h1, h2, h3, h4, _, abv_100⟩ := hL.1 (reconstruction_field X hi) g a b ha hb; ⟨h1, h2, h3, h4, abv_100⟩

private theorem alg_of_size_zero_one {G : ℕ → ℕ} (hL : Pol_100.EquivariantRadialContraction G) {X : AnalyticLocalSection} (hi : AlgebraicIndependent ℚ X.y) {g : ℕ}
    (hg : 1 ≤ g) : Alg_102 (G g) X.y (0 : X.K) ∧ Alg_102 (G g) X.y (1 : X.K) := by
  have hm := (alg_size_arithmetic hL hi (zero_alg_of_size hg) (zero_alg_of_size hg)).2.2.2.2
  exact ⟨by simpa using hm 0 (by simp), by simpa using hm 1 (by simpa using Nat.one_le_two_pow)⟩

private theorem algebraic_size_coordinate {G : ℕ → ℕ} (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) (hD : prime_absolute_value_condition_4 G) {X : AnalyticLocalSection}
    {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hX : X.Pol_100 g) (wed_100 : X.SeparatedBasisData g v) {f : X.K}
    (hf : Alg_102 g X.y f) (a : Fin r) : Alg_102 (G^[3] g) X.y (v a f / f) := by
  have hf₁ : Alg_102 (G g) X.y f := alg_111 (hG.weight_lt_of_boundary_bound g).le hf
  have hvf : Alg_102 (G (G g)) X.y (v a f) :=
    alg_111 (hG.weight_lt_of_boundary_bound _).le ((hD X g (Fin r) v hX wed_100).2.1 a f hf)
  rw [div_eq_mul_inv]
  exact (alg_size_arithmetic hL hX.indep hvf (alg_size_arithmetic hL hX.indep hf₁ hf₁).2.2.2.1).2.1

private theorem invertible_matrix_size_bound {G : ℕ → ℕ} (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) {X : AnalyticLocalSection}
    (hi : AlgebraicIndependent ℚ X.y) {g r : ℕ} (hg : 1 ≤ g) (hr : 2 * r ≤ G g)
    (M N : Matrix (Fin r) (Fin r) X.K) (γ : Fin r → X.K) (hM : M.det ≠ 0)
    (hMs : ∀ a k, Alg_102 g X.y (M a k)) (h_mem_1729 : ∀ a k, Alg_102 g X.y (N a k))
    (hγ : ∀ k, Alg_102 g X.y (γ k)) (k : Fin r) : Alg_102 (G^[4] g) X.y ((M⁻¹ *ᵥ (N *ᵥ γ)) k) := by
  classical
  set A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) X.K := Matrix.fromBlocks M (-N) 0 1 with h_arg_14139
  set b : Fin r ⊕ Fin r → X.K := Sum.elim 0 γ with h_arg_12842
  set x : Fin r → X.K := M⁻¹ *ᵥ (N *ᵥ γ) with h_arg_1444
  have hA : IsUnit A.det := isUnit_iff_ne_zero.2 (by
    rwa [h_arg_14139, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one])
  have h_loc_19519 : A *ᵥ Sum.elim x γ = b := by
    rw [h_arg_14139, Matrix.fromBlocks_mulVec]
    funext p
    rcases p with a | l
    · have hx : M *ᵥ x = N *ᵥ γ := by
        rw [h_arg_1444, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM), Matrix.one_mulVec]
      have e1 : (Sum.elim x γ ∘ Sum.inl) = x := rfl
      have e2 : (Sum.elim x γ ∘ Sum.inr) = γ := rfl
      simp only [Sum.elim_inl, e1, e2, hx, Matrix.neg_mulVec, add_neg_cancel, h_arg_12842, Pi.zero_apply]
    · simp only [Sum.elim_inr, show (Sum.elim x γ ∘ Sum.inr) = γ from rfl, Matrix.zero_mulVec,
        Matrix.one_mulVec, zero_add, h_arg_12842]
  have hy : Sum.elim x γ = A.det⁻¹ • Matrix.cramer A b := by
    have : Sum.elim x γ = A⁻¹ *ᵥ b := by
      rw [← h_loc_19519, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
    rw [this, Matrix.inv_def, Matrix.smul_mulVec, Matrix.cramer_eq_adjugate_mulVec, Ring.inverse_eq_inv']
  have hxk : x k = A.det⁻¹ * (A.updateCol (Sum.inl k) b).det := by
    simpa [Matrix.cramer_apply] using congrFun hy (Sum.inl k)
  obtain ⟨h0, h1⟩ := alg_of_size_zero_one hL hi hg
  have up : ∀ {z : X.K}, Alg_102 g X.y z → Alg_102 (G g) X.y z := fun hz => alg_111 (Num_100.weight_lt_of_boundary_bound hG g).le hz
  have hAs : ∀ p q, Alg_102 (G g) X.y (A p q) := by
    intro p q
    rcases p with a | l <;> rcases q with c | c
    · exact up (hMs a c)
    · exact (alg_size_arithmetic hL hi (h_mem_1729 a c) (h_mem_1729 a c)).2.2.1
    · exact h0
    · simp only [h_arg_14139, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      split_ifs; exacts [h1, h0]
  have hbs : ∀ p, Alg_102 (G g) X.y (b p) := fun p => by
    rcases p with a | l; exacts [h0, up (hγ l)]
  have hcard : Fintype.card (Fin r ⊕ Fin r) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have dif_105 : Alg_102 (G (G g)) X.y A.det := (hL.2.1 (reconstruction_field X hi) (G g) (Fin r ⊕ Fin r)).2 A hcard hAs
  have h_loc_19317 : Alg_102 (G (G g)) X.y (A.updateCol (Sum.inl k) b).det := by
    refine (hL.2.1 (reconstruction_field X hi) (G g) (Fin r ⊕ Fin r)).2 _ hcard fun p q => ?_
    rw [Matrix.updateCol_apply]
    split_ifs; exacts [hbs p, hAs p q]
  have hinv : Alg_102 (G (G (G g))) X.y A.det⁻¹ := (alg_size_arithmetic hL hi dif_105 dif_105).2.2.2.1
  have h_loc_21297 : Alg_102 (G (G (G g))) X.y (A.updateCol (Sum.inl k) b).det := alg_111 (Num_100.weight_lt_of_boundary_bound hG _).le h_loc_19317
  show Alg_102 (G (G (G (G g)))) X.y (x k)
  rw [hxk]
  exact (alg_size_arithmetic hL hi hinv h_loc_21297).2.1

private theorem height_div_le_2 (a b : ℚ) : ht (a / b) ≤ ht a + ht b := by
  simp only [ht, Module.finrank_self, Nat.cast_one, div_one]
  rw [div_eq_mul_inv]
  refine (Height.logHeight₁_mul_le a b⁻¹).trans (le_of_eq ?_)
  rw [Height.logHeight₁_inv]

private theorem specialize_mul_vec {K : Type} [Field K] (z : w_arith.V.FieldValuedPoint K ℚ) {r : ℕ} (M : Matrix (Fin r) (Fin r) K)
    (x : Fin r → K) (hM : ∀ a k, M a k ∈ z.A) (hx : ∀ k, x k ∈ z.A) (a : Fin r) :
    z.val ((M *ᵥ x) a) = ((M.map z.val) *ᵥ fun k => z.val (x k)) a := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.place_val_linear_combination z _ _ fun k _ => z.A.mul_mem (hM a k) (hx k)]
  exact Finset.sum_congr rfl fun k _ => w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.residue_congr_mul z (hM a k) (hx k)

private theorem exists_intermediate_prime_power_window {G G₁ H G' : ℕ → ℕ} (hA : PadicSectionData G G₁ H G') :
    Num_100 G ∧ Num_100 H ∧ (∀ b, G^[99] b ≤ G₁ b) ∧ (∀ n b, G^[n] b ≤ H^[n] b) ∧ ∀ b, H^[99] b ≤ G' b := by
  obtain ⟨⟨hG, h_loc_7617⟩, h_arg_2886, hH, h_loc_3050⟩ := hA
  have hle : ∀ b, G b ≤ H b := fun b =>
    (hG.iterate_le_size_add_mul (i := 1) (j := 99) (by norm_num) le_rfl).trans ((h_loc_7617 b).trans (h_arg_2886 b))
  refine ⟨hG, hH, h_loc_7617, fun n => ?_, h_loc_3050⟩
  induction n with
  | zero => exact fun b => le_rfl
  | succ n ih =>
    intro b
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hle _).trans (hH.1 (ih b))

private theorem wronskian_bound_and_pos {H G' : ℕ → ℕ} (hH : Num_100 H) (h_loc_3050 : ∀ b, H^[99] b ≤ G' b) {X : AnalyticLocalSection} {g : ℕ} {J : ℝ}
    (hX : X.Wro_100 G' g J) : ((H^[99] g : ℕ) : ℝ) ≤ J ∧ 0 ≤ J ∧ 1 ≤ J := by
  obtain ⟨-, -, g', hg', hs, -⟩ := hX
  have h₁ : H^[99] g ≤ G' g' := (hH.iterate_le_size_add_mul le_rfl hg').trans (h_loc_3050 g')
  have h₂ : ((H^[99] g : ℕ) : ℝ) ≤ J := le_trans (by exact_mod_cast h₁) hs.1
  have h₄ : (1 : ℝ) ≤ J := le_trans (by exact_mod_cast le_trans (by omega) (hH.add_le_iterate_succ_of_le_iterate_2 99 g)) h₂
  exact ⟨h₂, by linarith, h₄⟩

private theorem iterated_scale_and_wronskian_bounds (wronskian_product_bounds_mono_1 : wronskian_product_bounds_transfer) {G G' : ℕ → ℕ} (values : ded_100 G) (hG : Num_100 G) {X : AnalyticLocalSection}
    {g k : ℕ} {J : ℝ} (hGG' : ∀ b ≥ g, G^[k + 4] b ≤ G' b) (hX : X.Wro_100 G' g J) :
    X.ArithmeticScaleConditions (G^[k] g) (G (G^[k] g)) J ∧ X.Wro_100 G (G^[k + 1] g) J := by
  have hD : X.Wro_100 G (G^[k + 1] g) J :=
    wronskian_product_bounds_mono_1 G G' X g (G^[k + 1] g) (k + 1) J hG (hG.le_iterate_of_growth _ _) le_rfl
      (fun b hb => by simpa [show k + 1 + 3 = k + 4 by omega] using hGG' b hb) hX
  obtain ⟨-, -, exists_bounded_automorphy_factor_1, hgen⟩ := (values X (G^[k + 1] g) J).1 hD
  have blo_104 : 0 ≤ J := let ⟨_, _, _, _, hs, _⟩ := hX; le_trans (Nat.cast_nonneg _) hs.1
  have he : G (G^[k] g) = G^[k + 1] g := (Function.iterate_succ_apply' G k g).symm
  exact ⟨⟨polynomial_size_bounds_mono_2 (hG.le_iterate_of_growth k g) hX.1, genus_height_bound_mono (hG.le_iterate_of_growth k g) blo_104 hX.2.1, he ▸ exists_bounded_automorphy_factor_1,
    he ▸ hgen⟩, hD⟩

private theorem pow_le_window_iterate {G : ℕ → ℕ} (hG : Num_100 G) {g r n : ℕ} (hr : r ≤ g) (hn : n ≤ g) :
    n ^ r ≤ G^[1] g :=
  (Nat.pow_le_pow_left (by omega) r).trans ((Nat.pow_le_pow_right (by omega) (by omega :
    r ≤ g + 2)).trans (hG.2 g))

private theorem iterated_growth_absorbs_sum {G : ℕ → ℕ} (hG : Num_100 G) {g r n : ℕ} {J : ℝ} (blo_104 : 1 ≤ J) (hr : r ≤ g)
    (hn : n ≤ g) : 2 * (g * J + r + ((n ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J)) ≤ ((G^[12] g : ℕ) : ℝ) * J := by
  have hP : n ^ r * r ≤ G^[9] g :=
    hG.up (hG.mat_101 (pow_le_window_iterate hG hr hn) (hr.trans (hG.le_iterate_of_growth 1 g))) (by norm_num)
  have hP' : n ^ r * r * G^[9] g ≤ G^[10] g := hG.mat_101 hP le_rfl
  have h2 : 2 ≤ G^[1] g := by
    have := hG.add_two_le_majorant_1 g
    simp only [Function.iterate_one]; omega
  have h2g : 2 * g ≤ G^[10] g := hG.up (hG.mat_101 h2 (hG.le_iterate_of_growth 1 g)) (by norm_num)
  have hs : 2 * g + n ^ r * r * G^[9] g ≤ G^[11] g := hG.lev_100 h2g hP'
  have hN : 2 * (2 * g + n ^ r * r * G^[9] g) ≤ G^[12] g :=
    hG.mat_101 (hG.up h2 (by norm_num)) hs
  have log_size_le : ((2 * (2 * g + n ^ r * r * G^[9] g) : ℕ) : ℝ) ≤ ((G^[12] g : ℕ) : ℝ) := by exact_mod_cast hN
  have h_loc_16021 : (0 : ℝ) ≤ J := by linarith
  have h_mem_1104 : (r : ℝ) ≤ g * J := by
    have : (r : ℝ) ≤ g := by exact_mod_cast hr
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  calc 2 * (g * J + r + ((n ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J))
      ≤ 2 * (g * J + g * J + ((n ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J)) := by linarith
    _ = ((2 * (2 * g + n ^ r * r * G^[9] g) : ℕ) : ℝ) * J := by push_cast; ring
    _ ≤ ((G^[12] g : ℕ) : ℝ) * J := mul_le_mul_of_nonneg_right log_size_le h_loc_16021

private theorem iterate_le_normalized_wronskian_bound {G H : ℕ → ℕ} (hH : Num_100 H) (hGH : ∀ n b, G^[n] b ≤ H^[n] b)
    {g g₁ : ℕ} {J : ℝ} (hg₁ : g₁ ≤ H (G^[12] g)) (blo_104 : ((H^[99] g : ℕ) : ℝ) ≤ J) :
    3 / 2 * ((G (G^[10] g₁) : ℕ) : ℝ) ≤ J / (g + 1) := by
  have ha : G (G^[10] g₁) ≤ H^[24] g := by
    rw [← Function.iterate_succ_apply' G 10 g₁]
    refine (hGH 11 g₁).trans ?_
    have h1 : g₁ ≤ H^[13] g := by
      refine hg₁.trans ?_
      rw [Function.iterate_succ_apply']
      exact hH.1 (hGH 12 g)
    have h2 := (hH.1.iterate 11) h1
    rwa [← Function.iterate_add_apply] at h2
  have hg : g + 1 ≤ H^[24] g := le_trans (by omega) (hH.add_le_iterate_succ_of_le_iterate_2 24 g)
  have h2 : 2 ≤ H^[25] g := le_trans (by omega) (hH.add_le_iterate_succ_of_le_iterate_2 25 g)
  have hm : (g + 1) * H^[24] g ≤ H^[25] g := hH.mat_101 hg le_rfl
  have par_101 : 2 * ((g + 1) * H^[24] g) ≤ H^[99] g := hH.up (hH.mat_101 h2 hm) (by norm_num)
  have h_loc_17422 : (2 : ℝ) * ((g + 1) * ((G (G^[10] g₁) : ℕ) : ℝ)) ≤ J := by
    have h3 : ((2 * ((g + 1) * G (G^[10] g₁)) : ℕ) : ℝ) ≤ ((H^[99] g : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (g + 1) ha)).trans par_101
    push_cast at h3
    linarith
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  rw [le_div_iff₀ hg0]
  have hx : (0 : ℝ) ≤ ((G (G^[10] g₁) : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem power_sum_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) {g r n g₁ : ℕ} (hr : r ≤ g) (hn : n ≤ g)
    (hg₁ : G^[12] g ≤ g₁) : n + n ^ r * (r * r * 2) ≤ G^[8] g₁ := by
  have ten_101 := pow_le_window_iterate hG hr hn
  have h2 : 2 ≤ G^[1] g := by
    have := hG.add_two_le_majorant_1 g
    simp only [Function.iterate_one]; omega
  have h_loc_5812 : r * r ≤ G^[1] g := hG.mat_101 (i := 0) (by simpa using hr) (by simpa using hr)
  have h_le_4321 : r * r * 2 ≤ G^[2] g := hG.mat_101 h_loc_5812 h2
  have hp : n ^ r * (r * r * 2) ≤ G^[3] g := hG.mat_101 (hG.up ten_101 (by norm_num)) h_le_4321
  have hs : n + n ^ r * (r * r * 2) ≤ G^[4] g :=
    hG.lev_100 (hG.up (i := 0) (by simpa using hn) (by norm_num)) hp
  exact (hG.up hs (by norm_num : 4 ≤ 12)).trans (hg₁.trans (hG.le_iterate_of_growth 8 g₁))

private theorem valuation_le_sup_coordinate_2 {G : ℕ → ℕ} (hG : Num_100 G) (x : ℕ) : 4 * x + 2 ≤ G x := by
  have h1 : 4 * x + 2 ≤ (x + 2) ^ 2 := by nlinarith
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact h1.trans (h2.trans (hG.2 x))

private theorem discriminant_error_absorption {Λ Λ' : ℝ} (h : Λ ≤ Λ') (w : Option Nat.Primes) : bound Λ w ≤ bound Λ' w := by
  cases w <;> [exact Real.exp_le_exp.2 h; exact le_rfl]

private theorem matrix_map_mul_of_mem {K : Type} [Field K] (z : w_arith.V.FieldValuedPoint K ℚ) {r : ℕ} (M N : Matrix (Fin r) (Fin r) K)
    (hM : ∀ a k, M a k ∈ z.A) (hN : ∀ a k, N a k ∈ z.A) : (M * N).map z.val = M.map z.val * N.map z.val := by
  ext a k
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.place_val_linear_combination z _ _ fun l _ => z.A.mul_mem (hM a l) (hN l k)]
  exact Finset.sum_congr rfl fun l _ => w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.residue_congr_mul z (hM a l) (hN l k)

private theorem theta_product_size_bound {G : ℕ → ℕ} (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) {X : AnalyticLocalSection}
    (hi : AlgebraicIndependent ℚ X.y) {n : ℕ} (hn : 1 ≤ n) {a b : X.K} (ha : Alg_102 n X.y a)
    (hb : Alg_102 n X.y b) : Alg_102 (G^[2] n) X.y (a / b) ∧ Alg_102 (G^[3] n) X.y (1 + a / b) := by
  have hinv : Alg_102 (G n) X.y b⁻¹ := (alg_size_arithmetic hL hi hb hb).2.2.2.1
  have ha' : Alg_102 (G n) X.y a := alg_111 (hG.weight_lt_of_boundary_bound n).le ha
  have height_ratio_le : Alg_102 (G (G n)) X.y (a / b) := by
    rw [div_eq_mul_inv]; exact (alg_size_arithmetic hL hi ha' hinv).2.1
  exact ⟨height_ratio_le, (alg_size_arithmetic hL hi (alg_111 (hG.weight_lt_of_boundary_bound _).le (alg_of_size_zero_one hL hi hn).2) height_ratio_le).1⟩

theorem prime_absolute_value_bound_5 : arithmetic_polynomial_of_padic_section := by
  intro wronskian_product_bounds_mono_1 finite_submodule_data quadratic_differences h_arg_8544 G G₁ H G' hA radial_contraction_of_theta_locus h_arg_7452 values truncated_coefficient_linear_map h_arg_583 presentation_relation scaled_span_pow_mul_mem local_exponent_sum_sub_correction adjoin
    X E Φ r g v Λ J hle_126 hΦ wed_100 hΛ complex_function_pairing
  obtain ⟨hG, hH, h_loc_7617, hGH, h_loc_3050⟩ := exists_intermediate_prime_power_window hA
  obtain ⟨h_le_6230, h_loc_16021, hJ1⟩ := wronskian_bound_and_pos hH h_loc_3050 hle_126
  have hGG' : ∀ k ≤ 99, ∀ b, G^[k] b ≤ G' b := fun k hk b =>
    (hGH k b).trans ((hH.iterate_le_size_add_mul hk le_rfl).trans (h_loc_3050 b))
  obtain ⟨h_le_2285, -⟩ := iterated_scale_and_wronskian_bounds (k := 8) wronskian_product_bounds_mono_1 values hG (fun b _ => hGG' 12 (by norm_num) b) hle_126
  have hsize : X.Pol_100 g := hle_126.1
  have hi : AlgebraicIndependent ℚ X.y := hsize.indep
  have hrs : r ≤ g := by
    have h1 := (truncated_coefficient_linear_map X g (Fin r) v hsize wed_100.1).1
    have := hsize.card_le; rw [Fintype.card_fin] at h1; omega
  have hgen : ∀ x, Alg_102 (G^[8] g) X.y x → x ∈ X.z.A := fun x hx =>
    h_le_2285.2.2.2 x (alg_111 (hG.weight_lt_of_boundary_bound _).le hx)
  have h_ne_126 := (values X (G^[8] g) J).2 h_le_2285
  have h_loc_576 : ∀ f : X.K, f ∈ Φ → ∀ a, Alg_102 (G^[3] g) X.y (v a f / f) := fun f hf a =>
    algebraic_size_coordinate hG radial_contraction_of_theta_locus truncated_coefficient_linear_map hsize wed_100.1 (hΦ.1.2 f hf) a
  have h_loc_10445 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → ∀ a k, derivation_matrix v f a k ∈ X.z.A := fun f hf a k =>
    hgen _ (alg_111 (hG.iterate_le_size_add_mul (by norm_num) le_rfl) (h_loc_576 _ (hf k) a))
  have h_loc_6354 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → der_108 v f ≠ 0 →
      ((derivation_matrix v f).map X.z.val).det ≠ 0 := by
    intro f hf hj
    rw [← w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.det_mem_and_map_1 X.z _ (h_loc_10445 f hf)]
    have hs : Alg_102 (G (G^[3] g)) X.y (derivation_matrix v f).det :=
      (radial_contraction_of_theta_locus.2.1 (reconstruction_field X hi) (G^[3] g) (Fin r)).2 (M := (derivation_matrix v f : Matrix (Fin r) (Fin r) X.K))
        (by rw [Fintype.card_fin]; exact hrs.trans (hG.le_iterate_of_growth 3 g)) fun a k => h_loc_576 _ (hf k) a
    exact (h_ne_126 _ (alg_111 (hG.iterate_le_size_add_mul (i := 4) (j := 8) (by norm_num) le_rfl) hs)).1 hj
  obtain ⟨θ, hθ, h_loc_24452⟩ := complex_function_pairing
  obtain ⟨f₀, h_arg_3685, h_arg_3527, hf₀, -⟩ := h_loc_24452 none
  have h_mem_108 : ∀ k, f₀ k ∈ Φ := fun k => (h_arg_3527 k).1
  have h_ne_zero_289 : ((derivation_matrix v f₀).map X.z.val).det ≠ 0 := h_loc_6354 f₀ h_mem_108 hf₀
  have h_ne_zero_130 : (derivation_matrix v f₀).det ≠ 0 := hf₀
  obtain ⟨c₀, h_arg_12687⟩ : ∃ c₀ : Fin r → ℚ, (derivation_matrix v f₀).map X.z.val *ᵥ c₀ = θ :=
    ⟨((derivation_matrix v f₀).map X.z.val)⁻¹ *ᵥ θ, by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h_ne_zero_289), one_mulVec]⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, c₀ i₀ ≠ 0 := by
    by_contra h; push Not at h
    exact hθ (by rw [← h_arg_12687, show c₀ = 0 from funext h, mulVec_zero])
  have height_bihomogeneous_le : ∀ f : Fin r → X.K, ∀ c : Fin r → ℚ, (∀ a, θ a = ∑ k, c k * X.row v (f k) a) →
      (derivation_matrix v f).map X.z.val *ᵥ c = θ := fun f c h => funext fun a => by
    rw [h a]; simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h_le_2055 : ∀ k, ht (c₀ k) ≤ g * J + r + ((Φ.card ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J) := by
    have h_loc_24195 : ∀ f : Fin r → X.K, (∀ i, f i ∈ Φ) → ∀ k l,
        Alg_102 (G^[8] g) X.y (((derivation_matrix v f₀)⁻¹ * derivation_matrix v f) k l) := by
      intro f hf k l
      have h4 := hG.le_iterate_of_growth 4 g
      have h1 : 1 ≤ G^[3] g := le_trans (by omega) (hG.add_le_iterate_succ_of_le_iterate_2 3 g)
      have hc := alg_of_size_zero_one radial_contraction_of_theta_locus hi h1
      have hs := invertible_matrix_size_bound hG radial_contraction_of_theta_locus hi (g := G^[4] g) (le_trans (by omega) (hG.add_le_iterate_succ_of_le_iterate_2 4 g))
        (le_trans (by omega : 2 * r ≤ 4 * G^[4] g + 2) (valuation_le_sup_coordinate_2 hG _)) (derivation_matrix v f₀) (derivation_matrix v f)
        (Pi.single l 1) h_ne_zero_130
        (fun a i => alg_111 (hG.weight_lt_of_boundary_bound _).le (h_loc_576 _ (h_mem_108 i) a))
        (fun a i => alg_111 (hG.weight_lt_of_boundary_bound _).le (h_loc_576 _ (hf i) a))
        (fun i => by
          rcases eq_or_ne i l with rfl | h
          · rw [Pi.single_eq_same]; exact hc.2
          · rw [Pi.single_eq_of_ne h]; exact hc.1) k
      rwa [mulVec_mulVec, mulVec_single_one] at hs
    have h_loc_15132 : ∀ f : Fin r → X.K, (∀ i, f i ∈ Φ) →
        ((derivation_matrix v f₀)⁻¹ * derivation_matrix v f).map X.z.val =
          ((derivation_matrix v f₀).map X.z.val)⁻¹ * (derivation_matrix v f).map X.z.val := by
      intro f hf
      have hA : ∀ a l, ((derivation_matrix v f₀)⁻¹ * derivation_matrix v f) a l ∈ X.z.A := fun a l => hgen _ (h_loc_24195 f hf a l)
      have hmul : derivation_matrix v f₀ * ((derivation_matrix v f₀)⁻¹ * derivation_matrix v f) = derivation_matrix v f :=
        mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 h_ne_zero_130)
      have is_unit_of_matrix_base_change := congrArg (fun M => Matrix.map M X.z.val) hmul
      rw [matrix_map_mul_of_mem X.z _ _ (h_loc_10445 f₀ h_mem_108) hA] at is_unit_of_matrix_base_change
      rw [← is_unit_of_matrix_base_change, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 h_ne_zero_289)]
    intro k
    have h_loc_22623 : ∀ w, ∃ (l : Fin r → (Fin r → Φ) × Fin r) (c : Fin r → ℚ),
        (∀ i, rational_place_norm w (c i) ≤ bound (g * J) w) ∧
        c₀ k = ∑ i, c i * (fun p : (Fin r → Φ) × Fin r =>
          X.z.val (((derivation_matrix v f₀)⁻¹ * derivation_matrix v fun i' => (p.1 i' : X.K)) k p.2)) (l i) := by
      intro w
      obtain ⟨f, c, hfc, hf, h_cont_15⟩ := h_loc_24452 w
      let F : Fin r → Φ := fun i => ⟨f i, (hfc i).1⟩
      refine ⟨fun i => (F, i), c, fun i => (hfc i).2.2.trans (discriminant_error_absorption (by linarith) w), ?_⟩
      have h_loc_17017 : c₀ = ((derivation_matrix v f₀).map X.z.val)⁻¹ *ᵥ θ := by
        rw [← h_arg_12687, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h_ne_zero_289), one_mulVec]
      have h_loc_23831 : c₀ = (((derivation_matrix v f₀)⁻¹ * derivation_matrix v f).map X.z.val) *ᵥ c := by
        rw [h_loc_15132 f (fun i => (hfc i).1), ← mulVec_mulVec, height_bihomogeneous_le f c h_cont_15, h_loc_17017]
      rw [h_loc_23831]
      simp only [mulVec, dotProduct, Matrix.map_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h := quadratic_differences ((Fin r → Φ) × Fin r) r (fun p : (Fin r → Φ) × Fin r =>
      X.z.val (((derivation_matrix v f₀)⁻¹ * derivation_matrix v fun i' => (p.1 i' : X.K)) k p.2)) (c₀ k) (g * J)
      (mul_nonneg (Nat.cast_nonneg _) h_loc_16021) h_loc_22623
    have hsum : ∑ p : (Fin r → Φ) × Fin r,
        ht (X.z.val (((derivation_matrix v f₀)⁻¹ * derivation_matrix v fun i => (p.1 i : X.K)) k p.2)) ≤
          ((Φ.card ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J) := by
      calc _ ≤ ∑ _p : (Fin r → Φ) × Fin r, ((G^[9] g : ℕ) * J : ℝ) := Finset.sum_le_sum fun p _ => by
            have := (h_ne_126 _ (h_loc_24195 _ (fun i => (p.1 i).2) k p.2)).2.1
            rwa [← Function.iterate_succ_apply' G 8 g] at this
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp [Fintype.card_prod, Fintype.card_coe]
    linarith [h, hsum]
  let ω : {k : Fin r // k ≠ i₀} → ℚ := fun k => c₀ k / c₀ i₀
  have h_le_662 : ∀ k, ht (ω k) ≤ ((G^[12] g : ℕ) : ℝ) * J := fun k => by
    linarith [h_le_2055 k, h_le_2055 i₀, iterated_growth_absorbs_sum hG hJ1 hrs hΦ.1.1 (r := r), height_div_le_2 (c₀ k) (c₀ i₀)]
  have h_loc_18751 : X.Wro_100 H (G^[12] g) J :=
    wronskian_product_bounds_mono_1 H G' X g (G^[12] g) 12 J hH (hG.le_iterate_of_growth 12 g) (hGH 12 g)
      (fun b _ => (hH.iterate_le_size_add_mul (by norm_num) le_rfl).trans (h_loc_3050 b)) hle_126
  have hcard : card {k : Fin r // k ≠ i₀} ≤ G^[12] g :=
    (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin]; exact hrs.trans (hG.le_iterate_of_growth 12 g))
  obtain ⟨X', ε, g₁, ⟨a, h_arg_5364, h_arg_4570⟩, h_mem_2223, h_le_2344, h_lt_575⟩ := adjoin X (G^[12] g) J _ ω hcard h_le_662 h_loc_18751
  obtain ⟨h_loc_21560, h_arg_13300⟩ := iterated_scale_and_wronskian_bounds (k := 10) wronskian_product_bounds_mono_1 values hG
    (fun b _ => (hG.iterate_le_size_add_mul (by norm_num) le_rfl).trans (h_loc_7617 b)) h_lt_575
  have hsize' : X'.Pol_100 g₁ := h_lt_575.1
  have hi' : AlgebraicIndependent ℚ X'.y := hsize'.indep
  have hg₁ : 1 ≤ g₁ := le_trans (by have := hG.add_le_iterate_succ_of_le_iterate_2 12 g; omega) h_mem_2223
  have h_le_5533 : g + 12 ≤ g₁ := (hG.add_le_iterate_succ_of_le_iterate_2 12 g).trans h_mem_2223
  have h_loc_18392 : ∀ x, Alg_102 (G^[10] g₁) X'.y x → x ∈ X'.z.A := fun x hx =>
    h_loc_21560.2.2.2 x (alg_111 (hG.weight_lt_of_boundary_bound _).le hx)
  have h_mem_2187 : ∀ x ∈ X.z.A, X'.z.val (ε.j x) = X.z.val x := fun x hx => (ε.val x hx).2
  let γ : Fin r → X'.K := fun k => if h : k = i₀ then 1 else X'.w (a ⟨k, h⟩)
  have h_loc_6591 : ∀ k, Alg_102 (G g₁) X'.y (γ k) := fun k => by
    simp only [γ]; split_ifs
    exacts [(alg_of_size_zero_one radial_contraction_of_theta_locus hi' hg₁).2, alg_111 (hG.weight_lt_of_boundary_bound g₁).le (hsize'.size.2.1 _)]
  have h_loc_22688 : ∀ k, X'.z.val (γ k) * c₀ i₀ = c₀ k := fun k => by
    simp only [γ]; split_ifs with h
    · subst h; rw [w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation.val_100, one_mul]
    · rw [h_arg_5364]; exact div_mul_cancel₀ _ hi₀
  obtain ⟨r', v', h_arg_5226, h_arg_244, hsurj, hinv⟩ := finite_submodule_data X X' ε r g v wed_100.1
  have hA₀ := det_map_derivation_matrix_ne_zero ε.j v f₀ hf₀
  have h_loc_462 : ∀ y : Fin r → X'.K, ∃ u ∈ Submodule.span X'.K (Set.range v'),
      ∀ k, u (ε.j (f₀ k)) / ε.j (f₀ k) = y k := by
    intro y
    obtain ⟨u, hu, h_loc_24253⟩ := hsurj (y ᵥ* ((derivation_matrix v f₀).map ε.j)⁻¹)
    refine ⟨u, hu, fun k => ?_⟩
    rw [derivation_embedding_linear_combination ε.j v u _ h_loc_24253, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA₀), vecMul_one]
  have hsep : ∀ u ∈ Submodule.span X'.K (Set.range v'),
      (∀ k, u (ε.j (f₀ k)) / ε.j (f₀ k) = 0 ∧ u (γ k) = 0) → u = 0 := by
    intro u hu h
    obtain ⟨h_loc_5765, c, hc⟩ := (h_arg_244 u).1 hu
    have hc0 : c = 0 := eq_zero_of_vecMul_eq_zero hA₀ (funext fun k => by
      rw [← derivation_embedding_linear_combination ε.j v u c hc]
      exact (h k).1)
    refine h_arg_4570 u h_loc_5765 (fun x => by rw [hc x, hc0]; simp) fun t => ?_
    simpa only [γ, dite_eq_right t.2] using (h t.1).2
  have h_le_6827 : r ≤ G g₁ := hrs.trans ((by omega : g ≤ g₁).trans (hG.weight_lt_of_boundary_bound g₁).le)
  obtain ⟨exists_uniform_power_eq, cn, b, h_loc_16199, uniform_point_valuation_bound, h_loc_20294, hlo_136, h_loc_2629, exists_det_difference_representation, h_loc_20204, h_loc_1568, dif_105⟩ :=
    presentation_relation X' (G g₁) r r' v' (fun k => ε.j (f₀ k)) γ (polynomial_size_bounds_mono_2 (hG.weight_lt_of_boundary_bound g₁).le hsize')
      (separated_basis_data_mono (by have := hG.weight_lt_of_boundary_bound g₁; omega) h_arg_5226) h_le_6827
      (fun i => ⟨alg_111 ((by omega : g ≤ g₁).trans (hG.weight_lt_of_boundary_bound g₁).le)
        (ε.size g _ (hΦ.1.2 _ (h_mem_108 i))), h_loc_6591 i⟩)
      (hinv wed_100) ⟨i₀, dite_eq_left rfl⟩ h_loc_462 hsep
  let matrix_coordinate_polynomial : (Fin r → X.K) → Matrix (Fin r) (Fin r) X'.K := fun f => (derivation_matrix v f).map ε.j
  let h_loc_14258 : (Fin r → X.K) → Fin r → X'.K := fun f => (matrix_coordinate_polynomial f)⁻¹ *ᵥ (matrix_coordinate_polynomial f₀ *ᵥ γ)
  have h_mem_239 : ∀ f, der_108 v f ≠ 0 → matrix_coordinate_polynomial f *ᵥ h_loc_14258 f = matrix_coordinate_polynomial f₀ *ᵥ γ := fun f hf => by
    simp only [h_loc_14258]
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_map_derivation_matrix_ne_zero ε.j v f hf)), one_mulVec]
  have h_loc_5608 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → ∀ a k, Alg_102 (G g₁) X'.y (matrix_coordinate_polynomial f a k) :=
    fun f hf a k => alg_111 ((hG.iterate_le_size_add_mul (by norm_num : 3 ≤ 12) le_rfl).trans
      (h_mem_2223.trans (hG.weight_lt_of_boundary_bound g₁).le)) (ε.size _ _ (h_loc_576 _ (hf k) a))
  have h_loc_7692 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → der_108 v f ≠ 0 →
      ∀ k, Alg_102 (G^[5] g₁) X'.y (h_loc_14258 f k) := fun f hf differentiable_matrix_germ k =>
    invertible_matrix_size_bound hG radial_contraction_of_theta_locus hi' (g := G g₁) (le_trans hg₁ (hG.weight_lt_of_boundary_bound g₁).le)
      (le_trans (by omega) (valuation_le_sup_coordinate_2 hG (G g₁))) (matrix_coordinate_polynomial f) (matrix_coordinate_polynomial f₀) γ (det_map_derivation_matrix_ne_zero ε.j v f differentiable_matrix_germ)
      (h_loc_5608 f hf) (h_loc_5608 f₀ h_mem_108) h_loc_6591 k
  let 𝒢 : Finset (Fin r → Φ) := by
    classical exact Finset.univ.filter fun F => der_108 v (fun k => (F k : X.K)) ≠ 0
  let q : (Fin r → Φ) → Fin r × Fin r → X'.K := fun F kl =>
    h_loc_14258 (fun k => (F k : X.K)) kl.1 / h_loc_14258 (fun k => (F k : X.K)) kl.2
  let S' : Finset X'.K := by
    classical exact Φ.image ε.j ∪ 𝒢.biUnion fun F => Finset.univ.biUnion fun kl => {q F kl, 1 + q F kl}
  have hS' : subgroup_growth_condition (G^[8] g₁) X'.y S' := by
    classical
    have h_le_3194 : g ≤ G^[8] g₁ := (by omega : g ≤ g₁).trans (hG.le_iterate_of_growth 8 g₁)
    refine ⟨?_, fun x hx => ?_⟩
    · refine (Finset.card_union_le _ _).trans ?_
      refine le_trans (add_le_add Finset.card_image_le (Finset.card_biUnion_le.trans ?_))
        (power_sum_le_iterate hG hrs hΦ.1.1 h_mem_2223)
      refine (Finset.sum_le_card_nsmul _ _ (r * r * 2) fun F _ => ?_).trans ?_
      · refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_card_nsmul _ _ 2 fun kl _ => Finset.card_le_two).trans ?_
        simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans
          (by simp [Fintype.card_coe, Fintype.card_fin]))
    · rcases Finset.mem_union.1 hx with h | h
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
        exact alg_111 h_le_3194 (ε.size g f (hΦ.1.2 f hf))
      · obtain ⟨F, hF, h⟩ := Finset.mem_biUnion.1 h
        obtain ⟨kl, -, h⟩ := Finset.mem_biUnion.1 h
        have hs := h_loc_7692 (fun k => (F k : X.K)) (fun k => (F k).2) (Finset.mem_filter.1 hF).2
        obtain ⟨h1, h2⟩ := theta_product_size_bound hG radial_contraction_of_theta_locus hi' (n := G^[5] g₁) (hg₁.trans (hG.le_iterate_of_growth 5 g₁))
          (hs kl.1) (hs kl.2)
        rcases Finset.mem_insert.1 h with rfl | h
        · exact alg_111 (hG.iterate_le_size_add_mul (i := 7) (j := 8) (by norm_num) le_rfl) h1
        · rw [Finset.mem_singleton.1 h]; exact h2
  obtain ⟨Φ', h_arg_7364, h_arg_10775⟩ := h_arg_8544 X' (G^[8] g₁) S' (polynomial_size_bounds_mono_2 (hG.le_iterate_of_growth 8 g₁) hsize') hS'
  have h_loc_8614 : X'.PrimePowerFiberScaling (G^[10] g₁) Φ' := prime_power_fiber_scaling_mono ((valuation_le_sup_coordinate_2 hG _).trans
    (hG.iterate_le_size_add_mul (i := 9) (j := 10) (by norm_num) le_rfl)) h_arg_7364
  have h_mem_1097 : ∀ f ∈ Φ, ε.j f ∈ Φ' := fun f hf => h_arg_10775 _ (by
    classical
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)) ((map_ne_zero ε.j).2 (hΦ.2.1 f hf))
  have h_le_7290 : X'.SeparatedBasisData (G^[10] g₁) b := separated_basis_data_mono
    (hG.iterate_le_size_add_mul (i := 2) (j := 10) (by norm_num) le_rfl) h_loc_20294
  have h_loc_5752 : ∀ w, ∃ f γ' : Fin r → X'.K, (∀ x, reflected_polynomial_derivation_bound f γ' (b x) = reflected_polynomial_derivation_bound (fun k => ε.j (f₀ k)) γ (b x)) ∧
      (∀ k l, (γ' k / γ' l = 0 ∨ γ' k / γ' l ∈ Φ') ∧ (1 + γ' k / γ' l = 0 ∨ 1 + γ' k / γ' l ∈ Φ')) ∧
      ∀ k, f k ∈ Φ' ∧ X'.parametrization_support_condition E w (f k) ∧ Alg_102 (G^[10] g₁) X'.y (γ' k) ∧
        rational_place_norm w (c₀ i₀ * X'.z.val (γ' k)) ≤ bound (-Λ) w := by
    intro w
    obtain ⟨f, bounded_weighted_family_estimate, hfc, hf, h_cont_15⟩ := h_loc_24452 w
    have h_mem_2454 : ∀ k, f k ∈ Φ := fun k => (hfc k).1
    let F : Fin r → Φ := fun k => ⟨f k, h_mem_2454 k⟩
    have hF : F ∈ 𝒢 := by simpa only [𝒢, Finset.mem_filter, Finset.mem_univ, true_and] using hf
    have h_mem_1534 : ∀ k, h_loc_14258 f k ∈ X'.z.A := fun k =>
      h_loc_18392 _ (alg_111 (hG.iterate_le_size_add_mul (i := 5) (j := 10) (by norm_num) le_rfl) (h_loc_7692 f h_mem_2454 hf k))
    have h_mem_998 : ∀ k, γ k ∈ X'.z.A := fun k =>
      h_loc_18392 _ (alg_111 (hG.iterate_le_size_add_mul (i := 1) (j := 10) (by norm_num) le_rfl) (h_loc_6591 k))
    have h_loc_3677 : ∀ f' : Fin r → X.K, (∀ k, f' k ∈ Φ) → ∀ a k, matrix_coordinate_polynomial f' a k ∈ X'.z.A := fun f' hf' a k =>
      (ε.val _ (h_loc_10445 f' hf' a k)).1
    have h_loc_1841 : ∀ f' : Fin r → X.K, (∀ k, f' k ∈ Φ) →
        (matrix_coordinate_polynomial f').map X'.z.val = (derivation_matrix v f').map X.z.val := fun f' hf' =>
      Matrix.ext fun a k => h_mem_2187 _ (h_loc_10445 f' hf' a k)
    have hsum : ∀ a, ∑ k, bounded_weighted_family_estimate k * (derivation_matrix v f).map X.z.val a k =
        ∑ k, (derivation_matrix v f).map X.z.val a k * (c₀ i₀ * X'.z.val (h_loc_14258 f k)) := by
      intro a
      have h1 : ∑ k, bounded_weighted_family_estimate k * (derivation_matrix v f).map X.z.val a k = θ a := (h_cont_15 a).symm
      have h4 : X'.z.val ((matrix_coordinate_polynomial f *ᵥ h_loc_14258 f) a) = X'.z.val ((matrix_coordinate_polynomial f₀ *ᵥ γ) a) := by rw [h_mem_239 f hf]
      rw [specialize_mul_vec X'.z _ _ (h_loc_3677 f h_mem_2454) h_mem_1534, specialize_mul_vec X'.z _ _ (h_loc_3677 f₀ h_mem_108) h_mem_998,
        h_loc_1841 f₀ h_mem_108, h_loc_1841 f h_mem_2454] at h4
      rw [h1, ← h_arg_12687]
      have h5 : ((derivation_matrix v f₀).map X.z.val *ᵥ c₀) a =
          c₀ i₀ * ((derivation_matrix v f₀).map X.z.val *ᵥ fun k => X'.z.val (γ k)) a := by
        simp only [mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [← h_loc_22688 k]; ring
      rw [h5, ← h4]
      simp only [mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h_loc_16179 : ∀ k, c₀ i₀ * X'.z.val (h_loc_14258 f k) = bounded_weighted_family_estimate k := fun k =>
      (congrFun (eq_of_matrix_sums_eq _ (h_loc_6354 f h_mem_2454 hf) bounded_weighted_family_estimate _ hsum) k).symm
    refine ⟨fun k => ε.j (f k), h_loc_14258 f, fun x => ?_, fun k l => ?_, fun k => ⟨?_, ?_, ?_, ?_⟩⟩
    · obtain ⟨-, c, hc⟩ := (h_arg_244 (b x)).1 (hlo_136 ▸ Submodule.subset_span ⟨x, rfl⟩)
      rw [derivation_combination_map ε.j v (b x) c hc f (h_loc_14258 f), derivation_combination_map ε.j v (b x) c hc f₀ γ]
      exact congrArg (c ⬝ᵥ ·) (h_mem_239 f hf)
    · classical
      have mem : ∀ y ∈ ({q F (k, l), 1 + q F (k, l)} : Finset X'.K), y = 0 ∨ y ∈ Φ' := fun y hy =>
        or_iff_not_imp_left.2 (h_arg_10775 y (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨F, hF, Finset.mem_biUnion.2 ⟨(k, l), Finset.mem_univ _, hy⟩⟩)))
      exact ⟨mem _ (Finset.mem_insert_self _ _), mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    · exact h_mem_1097 _ (h_mem_2454 k)
    · intro p hp hE
      rw [h_mem_2187 _ (hgen _ (alg_111 (hG.le_iterate_of_growth 8 g) (hΦ.1.2 _ (h_mem_2454 k))))]
      exact (hfc k).2.1 p hp hE
    · exact alg_111 (hG.iterate_le_size_add_mul (i := 5) (j := 10) (by norm_num) le_rfl) (h_loc_7692 f h_mem_2454 hf k)
    · rw [h_loc_16179 k]
      exact (hfc k).2.2
  have h_loc_4271 := local_exponent_sum_sub_correction X' E Φ' (G^[10] g₁) r exists_uniform_power_eq cn (fun k => ε.j (f₀ k)) γ b (c₀ i₀) Λ J h_loc_21560 h_loc_8614 h_le_7290
    (h_le_6827.trans (hG.iterate_le_size_add_mul (i := 1) (j := 10) (by norm_num) le_rfl))
    (fun i => ⟨alg_111 ((by omega : g ≤ g₁).trans (hG.le_iterate_of_growth 10 g₁))
        (ε.size g _ (hΦ.1.2 _ (h_mem_108 i))),
      alg_111 (hG.iterate_le_size_add_mul (i := 1) (j := 10) (by norm_num) le_rfl) (h_loc_6591 i)⟩)
    hi₀ (by rw [hlo_136]; exact hinv wed_100) exists_det_difference_representation h_loc_20204 h_loc_1568 dif_105 h_loc_5752
  let e := Fintype.equivFin ((Fin exists_uniform_power_eq ⊕ Fin cn) ⊕ Unit)
  have h_loc_12334 : Submodule.span X'.K (Set.range fun a => b (e.symm a)) = Submodule.span X'.K (Set.range b) :=
    congrArg _ (e.symm.surjective.range_comp b)
  have h_loc_8129 : X'.SeparatedBasisData (G^[10] g₁) fun a => b (e.symm a) :=
    ⟨fun a => h_le_7290.1 _, h_le_7290.2.1.comp _ e.symm.injective, fun a i => h_le_7290.2.2 _ i⟩
  have h_loc_23712 : G^[8] g ≤ G^[10] g₁ :=
    (hG.iterate_le_size_add_mul (by norm_num : 8 ≤ 12) le_rfl).trans (h_mem_2223.trans (hG.le_iterate_of_growth 10 g₁))
  have h_le_7551 := scaled_span_pow_mul_mem X X' ε E Φ Φ' r _ (G^[8] g) (G^[10] g₁) v (fun a => b (e.symm a)) J h_loc_23712 h_le_2285 h_loc_21560
    (prime_power_fiber_scaling_mono (hG.le_iterate_of_growth 8 g) hΦ) h_loc_8614 h_mem_1097 (separated_basis_data_mono (hG.le_iterate_of_growth 8 g) wed_100.1) h_loc_8129
    (fun u => by rw [h_loc_12334, hlo_136]; exact h_arg_244 u)
  have hvol := (h_arg_583 X' E Φ' (G^[10] g₁) _ (fun a => b (e.symm a)) J h_loc_21560 h_loc_8614 h_loc_8129).2.2.2 _ b h_le_7290 h_loc_12334.symm
  have hconst := iterate_le_normalized_wronskian_bound hH hGH h_le_2344 h_le_6230
  refine ⟨X', Φ', exists_uniform_power_eq, G^[11] g₁, fun a => b (.inl (.inl a)), h_loc_16199,
    (by have := hG.le_iterate_of_growth 11 g₁; omega), h_arg_13300, prime_power_fiber_scaling_mono (hG.iterate_le_size_add_mul (by norm_num) le_rfl) h_loc_8614,
    ⟨⟨fun a => h_le_7290.1 _, h_le_7290.2.1.comp _ (Sum.inl_injective.comp Sum.inl_injective),
      fun a i => alg_111 (hG.iterate_le_size_add_mul (by norm_num) le_rfl) (h_le_7290.2.2 _ i)⟩,
      fun a a' => h_loc_2629 _ (Submodule.subset_span ⟨a, rfl⟩) _ (Submodule.subset_span ⟨a', rfl⟩)⟩, ?_⟩
  have hn : ((cn : ℝ) + 2) ≤ 2 * r := by exact_mod_cast uniform_point_valuation_bound
  have key : 2 * min Λ (r * Λ) ≤ (cn + 2) * Λ := by
    rcases le_total 0 Λ with h | h
    · nlinarith [min_le_left Λ (r * Λ), Nat.cast_nonneg (α := ℝ) cn]
    · nlinarith [min_le_right Λ (r * Λ)]
  unfold AnalyticLocalSection.exists_large_parameter_threshold at h_le_7551 ⊢
  rw [hvol] at h_loc_4271
  linarith

end w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
