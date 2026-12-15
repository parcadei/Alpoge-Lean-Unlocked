module
public import P.DerivationExtensionCriterion_M12791
import P.HilbertGrowthBoundNonneg_M71644
import P.Jump_M35996
import P.ResidueCongrMul_M76217

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
open AbcStatement_1 Module w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
open w_arith.V.weighted_order_bound.is_surjective_mod_prime (exists_alg_closed_valuation_extension AbsoluteValueExtensionLaws)
open w_arith.V.weighted_order_bound.is_surjective_mod_prime.rational_matrix_bound_3 (bounded_coeff_linear_relation paired_rational_relation derivation_span_congr
  derivation_bound_of_vanishing ternary_weighted_coordinate selected_coordinate_1 derivation_eq_scaled_log_derivative log_derivative_factors_cases
  abs_one_add_eq_one_1 reflected_derivation_neg)
open w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation (place_val_zero val_100 has_value_at_add residue_congr_mul val_sub_1 place_val_linear_combination val_aeval_div
  det_mem_and_map_1)

section CommonModulusApproximation_1

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem zero_alg_of_size {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) {g : ℕ}
    (hg : 1 ≤ g) : Alg_102 g y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
    simpa using Nat.one_le_two_pow

variable {G : ℕ → ℕ}

private theorem alg_of_size_arithmetic (alg_size_arithmetic : Pol_100.integral_subfield_condition_1 G) (E : FinitelyIndexedField) {i h : ℕ} {a b : E.K}
    (ha : Alg_102 (G^[i] h) E.y a) (hb : Alg_102 (G^[i] h) E.y b) :
    Alg_102 (G^[i + 1] h) E.y (a + b) ∧ Alg_102 (G^[i + 1] h) E.y (a * b) ∧
      Alg_102 (G^[i + 1] h) E.y (-a) ∧ Alg_102 (G^[i + 1] h) E.y a⁻¹ := by
  rw [Function.iterate_succ_apply']
  obtain ⟨h1, h2, h3, h4, -⟩ := alg_size_arithmetic E _ a b ha hb
  exact ⟨h1, h2, h3, h4⟩

private theorem alg_of_size_iterate_mono (hG : Num_100 G) {τ K : Type} [CommRing K] {y : τ → K} {x : K} {i j h : ℕ}
    (hij : i ≤ j) (hx : Alg_102 (G^[i] h) y x) : Alg_102 (G^[j] h) y x :=
  alg_111 (hG.iterate_le_size_add_mul hij le_rfl) hx

private theorem small_int_has_bounded_size (hG : Num_100 G) (alg_size_arithmetic : Pol_100.integral_subfield_condition_1 G) (E : FinitelyIndexedField) (h : ℕ) (m : ℤ)
    (hm : m.natAbs ≤ 1) : Alg_102 (G^[2] h) E.y (m : E.K) := by
  have h0 : Alg_102 (G^[1] h) E.y (0 : E.K) :=
    zero_alg_of_size E.y ((Nat.le_add_left 1 h).trans (hG.add_le_iterate_succ_of_le_iterate_2 1 h))
  have := (alg_size_arithmetic E (G^[1] h) 0 0 h0 h0).2.2.2.2.2 m (hm.trans Nat.one_le_two_pow)
  rwa [← Function.iterate_succ_apply' G 1 h] at this

private theorem algebraic_size_sum (hG : Num_100 G) (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) (E : FinitelyIndexedField) {n h : ℕ} (hn : n ≤ h)
    (a : Fin n → E.K) (ha : ∀ i, Alg_102 h E.y (a i)) : Alg_102 (G^[5] h) E.y (∑ i, a i) := by
  classical
  have ha' : ∀ i, Alg_102 (G^[2] h) E.y (a i) := fun i =>
    alg_111 (hG.le_iterate_of_growth 2 h) (ha i)
  have h1 : Alg_102 (G^[2] h) E.y (1 : E.K) := by
    simpa using small_int_has_bounded_size hG exists_bihomogeneous_coordinates.1 E h 1 (by norm_num)
  have hm1 : Alg_102 (G^[2] h) E.y (-1 : E.K) := by
    simpa using small_int_has_bounded_size hG exists_bihomogeneous_coordinates.1 E h (-1) (by norm_num)
  set M : Matrix (Fin n) (Fin n) E.K :=
    1 + Matrix.replicateCol Unit (fun _ => (1 : E.K)) * Matrix.replicateRow Unit a with h_arg_5284
  have hM : ∀ i j, Alg_102 (G^[3] h) E.y (M i j) := by
    intro i j
    have e : M i j = (if i = j then 1 else 0) + a j := by
      simp [h_arg_5284, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol,
        Matrix.replicateRow]
    rw [e]
    split_ifs
    · exact (alg_of_size_arithmetic exists_bihomogeneous_coordinates.1 E h1 (ha' j)).1
    · rw [zero_add]; exact alg_of_size_iterate_mono hG (by norm_num) (ha' j)
  have dif_105 : Alg_102 (G^[4] h) E.y M.det := by
    have := (exists_bihomogeneous_coordinates.2.1 E (G^[3] h) (Fin n)).2 M (by simpa using hn.trans (hG.le_iterate_of_growth 3 h)) hM
    rwa [← Function.iterate_succ_apply' G 3 h] at this
  have com_102 : M.det = 1 + ∑ i, a i := by
    rw [h_arg_5284, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct]
  have hs : ∑ i, a i = M.det + -1 := by rw [com_102]; ring
  rw [hs]
  exact (alg_of_size_arithmetic exists_bihomogeneous_coordinates.1 E dif_105 (alg_of_size_iterate_mono hG (by norm_num) hm1)).1

end CommonModulusApproximation_1

section AffineRatioCover
variable {G : ℕ → ℕ}

private abbrev reconstruction_field (X : AnalyticLocalSection) {g : ℕ} (hX : X.Pol_100 g) : FinitelyIndexedField where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hX.indep

private theorem ht_nonneg_of_number_field (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem polynomial_size_bounds_mono_2 (X : AnalyticLocalSection) {g g' : ℕ} (h : g ≤ g') (hX : X.Pol_100 g) : X.Pol_100 g' :=
  ⟨hX.indep, hX.base, hX.top, hX.card_le.trans h, fun j => alg_111 h (hX.size.1 j),
    fun l => alg_111 h (hX.size.2.1 l), fun i => alg_111 h (hX.size.2.2 i)⟩

private theorem arithmetic_scale_of_bound_le (X : AnalyticLocalSection) {g g' e e' : ℕ} {J : ℝ} (hg : g ≤ g') (he : e' ≤ e)
    (hX : X.ArithmeticScaleConditions g e J) : X.ArithmeticScaleConditions g' e' J := by
  obtain ⟨hs, ⟨hw, hT⟩, ⟨blo_104, hc⟩, hgen⟩ := hX
  have h_loc_16021 : 0 ≤ J := (Nat.cast_nonneg _).trans blo_104
  have hgg : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) h_loc_16021
  have hee : (e' : ℝ) ≤ e := by exact_mod_cast he
  exact ⟨polynomial_size_bounds_mono_2 X hg hs, ⟨fun l => (hw l).trans hgg, fun i => (hT i).trans hgg⟩,
    ⟨hee.trans blo_104, fun k => (mul_le_mul_of_nonneg_right hee (ht_nonneg_of_number_field _)).trans (hc k)⟩,
    fun f hf => hgen f (alg_111 he hf)⟩

private theorem separated_basis_reindex (X : AnalyticLocalSection) {g : ℕ} {κ κ' : Type} {v : κ → Derivation ℚ X.K X.K}
    (wed_100 : X.SeparatedBasisData g v) {e : κ' → κ} (he : Function.Injective e) : X.SeparatedBasisData g (fun x => v (e x)) :=
  ⟨fun a => wed_100.1 (e a), wed_100.2.1.comp e he, fun a i => wed_100.2.2 (e a) i⟩

private theorem derivation_algebraic_size_bound_1 (hG : Num_100 G) (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) (X : AnalyticLocalSection) {g n : ℕ}
    (hX : X.Pol_100 g) (hn : n ≤ g) (D : Derivation ℚ X.K X.K) (f γ : Fin n → X.K)
    (hf : ∀ i, Alg_102 g X.y (f i))
    (hγ : ∀ i, Alg_102 g X.y (γ i)) (hD : ∀ i, Alg_102 (G g) X.y (D (f i))) :
    Alg_102 (G^[8] g) X.y (reflected_polynomial_derivation_bound f γ D) := by
  have h_loc_5629 : ∀ i, Alg_102 (G^[3] g) X.y (γ i * (D (f i) / f i)) := by
    intro i
    have hinv := (alg_of_size_arithmetic (i := 0) exists_bihomogeneous_coordinates.1 (reconstruction_field X hX) (hf i) (hf i)).2.2.2
    have hq := (alg_of_size_arithmetic (i := 1) exists_bihomogeneous_coordinates.1 (reconstruction_field X hX) (hD i) hinv).2.1
    rw [div_eq_mul_inv]
    exact (alg_of_size_arithmetic (i := 2) exists_bihomogeneous_coordinates.1 (reconstruction_field X hX) (alg_of_size_iterate_mono hG (i := 0) (by norm_num) (hγ i)) hq).2.1
  have := algebraic_size_sum hG exists_bihomogeneous_coordinates (reconstruction_field X hX) (hn.trans (hG.le_iterate_of_growth 3 g)) _ h_loc_5629
  rwa [← Function.iterate_add_apply] at this

private theorem composition_algebraic_size_bound (hG : Num_100 G) (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) (X : AnalyticLocalSection) {g n : ℕ}
    (hX : X.Pol_100 g) (hn : n ≤ g) (x y : Derivation ℚ X.K X.K) (f γ : Fin n → X.K)
    (hf : ∀ i, Alg_102 g X.y (f i))
    (hx : ∀ i, Alg_102 (G g) X.y (x (f i)) ∧ Alg_102 (G g) X.y (x (γ i)))
    (hy : ∀ i, Alg_102 (G g) X.y (y (f i)) ∧ Alg_102 (G g) X.y (y (γ i))) :
    Alg_102 (G^[10] g) X.y (alternating_log_derivation_pairing f γ x y) := by
  have h_loc_5629 : ∀ i,
      Alg_102 (G^[5] g) X.y (y (γ i) * (x (f i) / f i) - x (γ i) * (y (f i) / f i)) := by
    intro i
    have hinv := (alg_of_size_arithmetic (i := 0) exists_bihomogeneous_coordinates.1 (reconstruction_field X hX) (hf i) (hf i)).2.2.2
    have h_loc_6467 := (alg_of_size_arithmetic (i := 1) exists_bihomogeneous_coordinates.1 (reconstruction_field X hX) (hx i).1 hinv).2.1
    have h_loc_14388 := (alg_of_size_arithmetic (i := 1) exists_bihomogeneous_coordinates.1 (reconstruction_field X hX) (hy i).1 hinv).2.1
    have hp := (alg_of_size_arithmetic (i := 2) exists_bihomogeneous_coordinates.1 (reconstruction_field X hX)
      (alg_of_size_iterate_mono hG (i := 1) (by norm_num) (hy i).2) h_loc_6467).2.1
    have hp' := (alg_of_size_arithmetic (i := 2) exists_bihomogeneous_coordinates.1 (reconstruction_field X hX)
      (alg_of_size_iterate_mono hG (i := 1) (by norm_num) (hx i).2) h_loc_14388).2.1
    have hn' := (alg_of_size_arithmetic (i := 3) exists_bihomogeneous_coordinates.1 (reconstruction_field X hX) hp' hp').2.2.1
    rw [div_eq_mul_inv, div_eq_mul_inv, sub_eq_add_neg]
    exact (alg_of_size_arithmetic (i := 4) exists_bihomogeneous_coordinates.1 (reconstruction_field X hX) (alg_of_size_iterate_mono hG (by norm_num) hp) hn').1
  have := algebraic_size_sum hG exists_bihomogeneous_coordinates (reconstruction_field X hX) (hn.trans (hG.le_iterate_of_growth 5 g)) _ h_loc_5629
  rwa [← Function.iterate_add_apply] at this

open Classical in
private def local_derivation_weights (X : AnalyticLocalSection) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type}
    (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) : Φ → κ → ℚ :=
  fun f => if X.parametrization_support_condition E w f then X.row v f else 0

private theorem support_valuation_apply (X : AnalyticLocalSection) {E : Finset Nat.Primes} {Φ : Finset X.K}
    {κ : Type} {v : κ → Derivation ℚ X.K X.K} {w : Option Nat.Primes} {f : X.K} (hf : f ∈ Φ)
    (h : X.parametrization_support_condition E w f) (a : κ) : local_derivation_weights X E Φ v w ⟨f, hf⟩ a = X.z.val (v a f / f) := by
  simp [local_derivation_weights, h, AnalyticLocalSection.row]

private theorem local_derivation_bound_reindex (X : AnalyticLocalSection) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ κ' : Type}
    [Fintype κ'] [DecidableEq κ'] (v : κ → Derivation ℚ X.K X.K) (e : κ' → κ)
    (w : Option Nat.Primes) :
    X.local_derivation_bound_1 E Φ (fun x => v (e x)) w =
      hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (fun f => local_derivation_weights X E Φ v w f ∘ e) := by
  unfold AnalyticLocalSection.local_derivation_bound_1
  congr 1
  funext f
  unfold local_derivation_weights
  split_ifs <;> rfl

private theorem valuation_sum_product_sub {K : Type} [Field K] (z : FieldValuedPoint K ℚ) {n : ℕ}
    (a p q p' q' : Fin n → K) (ha : ∀ k, a k ∈ z.A) (hp : ∀ k, p k ∈ z.A) (hq : ∀ k, q k ∈ z.A)
    (hp' : ∀ k, p' k ∈ z.A)
    (hq' : ∀ k, q' k ∈ z.A) :
    z.val (∑ k, a k * (p k * q k - p' k * q' k)) =
      ∑ k, z.val (a k) * (z.val (p k) * z.val (q k) - z.val (p' k) * z.val (q' k)) := by
  have hm : ∀ k, p k * q k ∈ z.A := fun k => z.A.mul_mem (hp k) (hq k)
  have hm' : ∀ k, p' k * q' k ∈ z.A := fun k => z.A.mul_mem (hp' k) (hq' k)
  rw [place_val_linear_combination z _ _ fun k _ => z.A.mul_mem (ha k) (z.A.sub_mem (hm k) (hm' k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [residue_congr_mul z (ha k) (z.A.sub_mem (hm k) (hm' k)), val_sub_1 z (hm k) (hm' k),
    residue_congr_mul z (hp k) (hq k), residue_congr_mul z (hp' k) (hq' k)]

end AffineRatioCover

theorem prime_abs_value_condition_holds_1 : prime_abs_value_condition_2 := by
  intro exists_finsupp_finite_place_exponents prime_abs_value_condition_1 bracket G G' hGG' exists_bihomogeneous_coordinates values truncated_coefficient_linear_map prime_absolute_value_condition_5 filtered_piece_le_homogeneous_image h_arg_7547 X E Φ g n r c
    f₀ γ₀ b t Λ J h_le_2285 hΦ hb hn hsize exc_101 hinv exists_det_difference_representation hlast h_loc_1568 dif_105 hloc
  classical
  have hG : Num_100 G := hGG'.1
  obtain ⟨mat_106, hnon, -⟩ := exists_finsupp_finite_place_exponents
  have log_height_le_of_size_bound : X.Pol_100 g := h_le_2285.1
  have field_tower_polynomial_criterion : ∀ k, k ≤ 98 → G (G^[k] g) ≤ G' g := fun k hk =>
    hGG'.le (i := k + 1) (by rw [Function.iterate_succ_apply']) (by omega)
  have mem : ∀ k, k ≤ 98 → ∀ x, Alg_102 (G^[k] g) X.y x → x ∈ X.z.A := fun k hk x hx =>
    h_le_2285.2.2.2 x (alg_111 ((hG.weight_lt_of_boundary_bound _).le.trans (field_tower_polynomial_criterion k hk)) hx)
  have nz : ∀ k, k ≤ 98 → ∀ x, Alg_102 (G^[k] g) X.y x → x ≠ 0 → X.z.val x ≠ 0 :=
    fun k hk x hx hx0 =>
      ((values X (G^[k] g) J).2 (arithmetic_scale_of_bound_le X (hG.le_iterate_of_growth k g) (field_tower_polynomial_criterion k hk) h_le_2285) x hx).1 hx0
  have hR : X.ArithmeticScaleConditions g (G g) J := arithmetic_scale_of_bound_le X le_rfl (field_tower_polynomial_criterion 0 (by norm_num)) h_le_2285
  have hD := truncated_coefficient_linear_map X g _ b log_height_le_of_size_bound hb
  have hcard : r + c + 1 ≤ g := by
    have h1 := hD.1
    have h2 := log_height_le_of_size_bound.card_le
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h1
    omega
  have h_loc_7402 : ∀ z x, Alg_102 g X.y x → Alg_102 (G g) X.y (b z x) := hD.2.1
  have h_mem_1030 : ∀ f ∈ Φ, Alg_102 g X.y f := hΦ.1.2
  have hq : ∀ z f, f ∈ Φ → b z f / f ∈ X.z.A := fun z f hf =>
    (val_aeval_div X.z X.isLocal (mem 1 (by norm_num) _ (h_loc_7402 z f (h_mem_1030 f hf)))
      (mem 0 (by norm_num) _ (h_mem_1030 f hf)) (nz 0 (by norm_num) _ (h_mem_1030 f hf) (hΦ.2.1 f hf))).1
  have hb₁ : X.SeparatedBasisData g fun x : Fin r ⊕ Fin c => b (.inl x) := separated_basis_reindex X hb Sum.inl_injective
  have hu : X.SeparatedBasisData g fun a : Fin r => b (.inl (.inl a)) :=
    separated_basis_reindex X hb (Sum.inl_injective.comp Sum.inl_injective)
  have fiber_reduction_term := prime_absolute_value_condition_5 X E Φ g _ b J hR hΦ hb
  have V₁ := prime_absolute_value_condition_5 X E Φ g _ (fun x : Fin r ⊕ Fin c => b (.inl x)) J hR hΦ hb₁
  have V₀ := prime_absolute_value_condition_5 X E Φ g _ (fun a : Fin r => b (.inl (.inl a))) J hR hΦ hu
  set N₁ : ℝ := ((G (Fintype.card Φ + Fintype.card (Fin r ⊕ Fin c) + Fintype.card Unit +
    Fintype.card (Fin n)) : ℕ) : ℝ) with hN₁
  set N₂ : ℝ := ((G (Fintype.card Φ + Fintype.card (Fin r) + Fintype.card (Fin c) +
    Fintype.card (Fin n ⊕ Fin n)) : ℕ) : ℝ) with hN₂
  have hy₁ : t * X.z.val (reflected_polynomial_derivation_bound f₀ γ₀ (b (.inr ()))) ≠ 0 :=
    mul_ne_zero exc_101 (nz 8 (by norm_num) _ (derivation_algebraic_size_bound_1 hG exists_bihomogeneous_coordinates X log_height_le_of_size_bound hn _ f₀ γ₀
      (fun i => (hsize i).1) (fun i => (hsize i).2) fun i => h_loc_7402 _ _ (hsize i).1) hlast)
  set M : Matrix (Fin c) (Fin c) X.K :=
    Matrix.of fun a a' => reflected_polynomial_derivation_bound f₀ γ₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆ with h_arg_5284
  have h_loc_4604 : ∀ a a', Alg_102 (G^[10] g) X.y (M a a') := by
    intro a a'
    rw [h_arg_5284, Matrix.of_apply, bracket _ _ f₀ γ₀ _ _ (exists_det_difference_representation (.inr a)) (exists_det_difference_representation (.inr a'))]
    exact composition_algebraic_size_bound hG exists_bihomogeneous_coordinates X log_height_le_of_size_bound hn _ _ f₀ γ₀ (fun i => (hsize i).1)
      (fun i => ⟨h_loc_7402 _ _ (hsize i).1, h_loc_7402 _ _ (hsize i).2⟩)
      (fun i => ⟨h_loc_7402 _ _ (hsize i).1, h_loc_7402 _ _ (hsize i).2⟩)
  have hMdet : Alg_102 (G^[11] g) X.y M.det := by
    have := (exists_bihomogeneous_coordinates.2.1 (reconstruction_field X log_height_le_of_size_bound) (G^[10] g) (Fin c)).2 M
      (by simpa using (show c ≤ g by omega).trans (hG.le_iterate_of_growth 10 g)) h_loc_4604
    rwa [← Function.iterate_succ_apply' G 10 g] at this
  have h_loc_14559 : X.z.val M.det = (M.map X.z.val).det :=
    det_mem_and_map_1 X.z M fun a a' => mem 10 (by norm_num) _ (h_loc_4604 a a')
  have hy₂ : t ^ c * (M.map X.z.val).det ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ exc_101) (h_loc_14559 ▸ nz 11 (by norm_num) _ hMdet dif_105)
  have signed_level_compact_cover_criterion : ∀ w, ∃ f γ : Fin n → X.K, (∀ x, reflected_polynomial_derivation_bound f γ (b x) = reflected_polynomial_derivation_bound f₀ γ₀ (b x)) ∧
      (∀ k l, (γ k / γ l = 0 ∨ γ k / γ l ∈ Φ) ∧ (1 + γ k / γ l = 0 ∨ 1 + γ k / γ l ∈ Φ)) ∧
      (∀ k, f k ∈ Φ ∧ X.parametrization_support_condition E w (f k) ∧ γ k ∈ X.z.A) ∧ ∃ l, γ l ≠ 0 ∧ X.z.val (γ l) ≠ 0 ∧
        t * X.z.val (γ l) ≠ 0 ∧ exists_alg_closed_valuation_extension w (t * X.z.val (γ l)) ≤ bound (-Λ) w ∧
        ∀ k, exists_alg_closed_valuation_extension w (t * X.z.val (γ k)) ≤ exists_alg_closed_valuation_extension w (t * X.z.val (γ l)) := by
    intro w
    obtain ⟨f, γ, h_le_4758, log_height_rat_cast_le_1, hlo_148⟩ := hloc w
    obtain ⟨k₀, hk₀⟩ : ∃ k, γ k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hlast
      rw [← h_le_4758]
      simp [reflected_polynomial_derivation_bound, hcon]
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun k => exists_alg_closed_valuation_extension w (t * X.z.val (γ k)))
      ⟨k₀, Finset.mem_univ _⟩
    have hle : ∀ k, exists_alg_closed_valuation_extension w (t * X.z.val (γ k)) ≤ exists_alg_closed_valuation_extension w (t * X.z.val (γ l)) := fun k =>
      hl k (Finset.mem_univ _)
    have hρ : t * X.z.val (γ l) ≠ 0 := by
      intro h0
      have h := hle k₀
      rw [h0, map_zero] at h
      exact mul_ne_zero exc_101 (nz 0 (by norm_num) _ (hlo_148 k₀).2.2.1 hk₀)
        ((exists_alg_closed_valuation_extension w).eq_zero.1 (le_antisymm h ((exists_alg_closed_valuation_extension w).nonneg _)))
    have h_ne_zero_920 : γ l ≠ 0 := fun h0 => hρ (by rw [h0, place_val_zero, mul_zero])
    exact ⟨f, γ, h_le_4758, log_height_rat_cast_le_1, fun k => ⟨(hlo_148 k).1, (hlo_148 k).2.1, mem 0 (by norm_num) _ (hlo_148 k).2.2.1⟩,
      l, h_ne_zero_920, nz 0 (by norm_num) _ (hlo_148 l).2.2.1 h_ne_zero_920, hρ, by rw [mat_106]; exact (hlo_148 l).2.2.2, hle⟩
  have intermediate_field_elimination_condition_1 : ∀ w, rational_place_norm w (t * X.z.val (reflected_polynomial_derivation_bound f₀ γ₀ (b (.inr ())))) *
      X.local_derivation_bound_1 E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w ≤
        etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) N₁ * bound (-Λ) w ^ 1 * X.local_derivation_bound_1 E Φ b w := by
    intro w
    obtain ⟨f, γ, h_le_4758, -, hlo_148, l, -, -, hρ, h_loc_19218, hle⟩ := signed_level_compact_cover_criterion w
    have hsum : ∀ z, ∑ k, t * X.z.val (γ k) * local_derivation_weights X E Φ b w ⟨f k, (hlo_148 k).1⟩ z =
        t * X.z.val (reflected_polynomial_derivation_bound f₀ γ₀ (b z)) := by
      intro z
      rw [← h_le_4758 z, reflected_polynomial_derivation_bound, place_val_linear_combination X.z _ _ fun k _ => X.z.A.mul_mem (hlo_148 k).2.2 (hq z _ (hlo_148 k).1),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [support_valuation_apply X (hlo_148 k).1 (hlo_148 k).2.1,
        residue_congr_mul X.z (hlo_148 k).2.2 (hq z _ (hlo_148 k).1)]
      ring
    have h := bounded_coeff_linear_relation (exists_alg_closed_valuation_extension w) N₁
      (fun A c' l' => filtered_piece_le_homogeneous_image Φ (Fin r ⊕ Fin c) Unit (Fin n) ℚ (exists_alg_closed_valuation_extension w) A c' l')
      (local_derivation_weights X E Φ b w) (fun k => t * X.z.val (γ k)) (fun k => ⟨f k, (hlo_148 k).1⟩) _ _
      (fiber_reduction_term.1 w).1 hρ hle h_loc_19218 (fun a => (hsum (.inl a)).trans (by rw [exists_det_difference_representation a, place_val_zero, mul_zero]))
    rw [hsum (.inr ())] at h
    have e₁ : X.local_derivation_bound_1 E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w =
        hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (fun α => local_derivation_weights X E Φ b w α ∘ Sum.inl) :=
      local_derivation_bound_reindex X E Φ b Sum.inl w
    rw [pow_one, ← mat_106, e₁]
    exact h
  have h_loc_7622 : ∀ w, rational_place_norm w (t ^ c * (M.map X.z.val).det) *
      X.local_derivation_bound_1 E Φ (fun a : Fin r => b (.inl (.inl a))) w ^ 2 ≤
        etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) N₂ * bound (-Λ) w ^ c *
          X.local_derivation_bound_1 E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w ^ 2 := by
    intro w
    obtain ⟨f, γ, h_le_4758, log_height_rat_cast_le_1, hlo_148, l, h_ne_zero_920, h_ne_zero_17, hρ, h_loc_19218, hle⟩ := signed_level_compact_cover_criterion w
    have h_lt_112 : 0 < exists_alg_closed_valuation_extension w (t * X.z.val (γ l)) := (exists_alg_closed_valuation_extension w).pos hρ
    set R := local_derivation_weights X E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w with h_loc_18331
    have h_loc_21905 : ∀ k, γ k / γ l ∈ X.z.A ∧ X.z.val (γ k / γ l) = X.z.val (γ k) / X.z.val (γ l) :=
      fun k => val_aeval_div X.z X.isLocal (hlo_148 k).2.2 (hlo_148 l).2.2 h_ne_zero_17
    have h_mem_2411 : ∀ k, 1 + γ k / γ l ∈ X.z.A ∧ X.z.val (1 + γ k / γ l) = 1 + X.z.val (γ k / γ l) :=
      fun k => ⟨X.z.A.add_mem X.z.A.one_mem (h_loc_21905 k).1,
        by rw [has_value_at_add X.z X.z.A.one_mem (h_loc_21905 k).1, val_100]⟩
    have nor_101 : ∀ k, ¬ X.parametrization_support_condition E w (γ k / γ l) → (∃ q, w = some q) ∧ 1 + γ k / γ l ∈ Φ ∧
        X.parametrization_support_condition E w (1 + γ k / γ l) ∧ 1 + γ k / γ l ≠ 0 := by
      intro k hna
      simp only [AnalyticLocalSection.parametrization_support_condition, not_forall] at hna
      obtain ⟨q, hwq, -, hne1⟩ := hna
      subst hwq
      have e : t * X.z.val (γ k) = t * X.z.val (γ l) * X.z.val (γ k / γ l) := by
        rw [(h_loc_21905 k).2]; field_simp
      have hg1 : exists_alg_closed_valuation_extension (some q) (X.z.val (γ k / γ l)) ≤ 1 := by
        have h := hle k
        rw [e, map_mul] at h
        exact (mul_le_iff_le_one_right h_lt_112).1 h
      have hlt : exists_alg_closed_valuation_extension (some q) (X.z.val (γ k / γ l)) < 1 :=
        lt_of_le_of_ne hg1 (by rw [mat_106]; exact hne1)
      have h1 : exists_alg_closed_valuation_extension (some q) (X.z.val (1 + γ k / γ l)) = 1 := by
        rw [(h_mem_2411 k).2]; exact abs_one_add_eq_one_1 (hnon q) hlt
      have h_ne_zero_207 : 1 + γ k / γ l ≠ 0 := by
        intro h0; rw [h0, place_val_zero, map_zero] at h1; exact zero_ne_one h1
      refine ⟨⟨q, rfl⟩, ((log_height_rat_cast_le_1 k l).2.resolve_left h_ne_zero_207), ?_, h_ne_zero_207⟩
      intro q' hq' _
      cases hq'
      rw [← mat_106]; exact h1
    obtain ⟨χ, hχ⟩ : ∃ χ : Fin n → Fin 3, χ = fun k =>
        if γ k / γ l = 0 then 0 else if X.parametrization_support_condition E w (γ k / γ l) then 1 else 2 := ⟨_, rfl⟩
    have h_mem_2233 : ∀ k, (χ k = 0 ∧ γ k / γ l = 0) ∨
        (χ k = 1 ∧ γ k / γ l ≠ 0 ∧ X.parametrization_support_condition E w (γ k / γ l)) ∨
        (χ k = 2 ∧ γ k / γ l ≠ 0 ∧ ¬ X.parametrization_support_condition E w (γ k / γ l)) := by
      intro k; subst hχ
      by_cases h0 : γ k / γ l = 0
      · exact Or.inl ⟨by simp [h0], h0⟩
      · by_cases h1 : X.parametrization_support_condition E w (γ k / γ l)
        · exact Or.inr (Or.inl ⟨by simp [h0, h1], h0, h1⟩)
        · exact Or.inr (Or.inr ⟨by simp [h0, h1], h0, h1⟩)
    have ex := fun k => log_derivative_factors_cases f (fun k => γ k / γ l) χ k
    set e := ternary_weighted_coordinate (fun k => γ k / γ l) χ with h_arg_11472
    set φ := selected_coordinate_1 f (fun k => γ k / γ l) χ with h_loc_3056
    have h0 : ∀ k, χ k = 0 → γ k / γ l = 0 := fun k h => by
      rcases h_mem_2233 k with ⟨_, hg⟩ | ⟨h', -⟩ | ⟨h', -⟩
      · exact hg
      · exact absurd (h.symm.trans h') (by decide)
      · exact absurd (h.symm.trans h') (by decide)
    have h1 : ∀ k, χ k = 1 → γ k / γ l ≠ 0 := fun k h => by
      rcases h_mem_2233 k with ⟨h', -⟩ | ⟨_, hg, -⟩ | ⟨h', -⟩
      · exact absurd (h.symm.trans h') (by decide)
      · exact hg
      · exact absurd (h.symm.trans h') (by decide)
    have h2 : ∀ k, χ k ≠ 0 → χ k ≠ 1 → 1 + γ k / γ l ≠ 0 := fun k c0 c1 => by
      rcases h_mem_2233 k with ⟨h', -⟩ | ⟨h', -⟩ | ⟨_, -, hna⟩
      · exact absurd h' c0
      · exact absurd h' c1
      · exact (nor_101 k hna).2.2.2
    have hφ' : ∀ k, φ k ∈ Φ ∧ X.parametrization_support_condition E w (φ k) := by
      intro k
      rcases h_mem_2233 k with ⟨h, -⟩ | ⟨h, hg, ha⟩ | ⟨h, -, hna⟩
      · rw [((ex k).1 h).2]; exact ⟨(hlo_148 k).1, (hlo_148 k).2.1⟩
      · rw [((ex k).2.1 h).2]; exact ⟨(log_height_rat_cast_le_1 k l).1.resolve_left hg, ha⟩
      · rw [((ex k).2.2 h).2]; exact ⟨(nor_101 k hna).2.1, (nor_101 k hna).2.2.1⟩
    have h_mem_1801 : ∀ k, e k ∈ X.z.A := by
      intro k
      rcases h_mem_2233 k with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rw [((ex k).1 h).1]; exact X.z.A.zero_mem
      · rw [((ex k).2.1 h).1]; exact (h_loc_21905 k).1
      · rw [((ex k).2.2 h).1]; exact (h_mem_2411 k).1
    have h_le_6884 : ∀ k, γ l * e k ∈ X.z.A := fun k => X.z.A.mul_mem (hlo_148 l).2.2 (h_mem_1801 k)
    have h_le_5179 : ∀ k, exists_alg_closed_valuation_extension w (t * X.z.val (γ l * e k)) ≤ exists_alg_closed_valuation_extension w (t * X.z.val (γ l)) := by
      intro k
      rcases h_mem_2233 k with ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, -, hna⟩
      · rw [((ex k).1 h).1, mul_zero, place_val_zero, mul_zero, map_zero]; exact h_lt_112.le
      · rw [((ex k).2.1 h).1, mul_div_cancel₀ _ h_ne_zero_920]; exact hle k
      · obtain ⟨⟨q, hq'⟩, -⟩ := nor_101 k hna
        rw [((ex k).2.2 h).1, mul_add, mul_one, mul_div_cancel₀ _ h_ne_zero_920,
          has_value_at_add X.z (hlo_148 l).2.2 (hlo_148 k).2.2, mul_add]
        subst hq'
        exact ((hnon q) _ _).trans (max_le le_rfl (hle k))
    have he : ∀ k (D : Derivation ℚ X.K X.K), D (γ k / γ l) = e k * (D (φ k) / φ k) := fun k D =>
      derivation_eq_scaled_log_derivative f (fun k => γ k / γ l) χ k (h0 k) (h1 k) (h2 k) D
    have hmem : ∀ x y : Fin r ⊕ Fin c,
        ⁅b (.inl x), b (.inl y)⁆ ∈ Submodule.span X.K (Set.range b) := fun x y =>
      hinv _ (Submodule.subset_span ⟨_, rfl⟩) _ (Submodule.subset_span ⟨_, rfl⟩)
    have h_loc_22191 : ∀ x, reflected_polynomial_derivation_bound f γ (b (.inl x)) = 0 := fun x => (h_le_4758 _).trans (exists_det_difference_representation x)
    have h_loc_22674 : ∀ k x, R ⟨f k, (hlo_148 k).1⟩ x = X.z.val (b (.inl x) (f k) / f k) := fun k x =>
      support_valuation_apply X (hlo_148 k).1 (hlo_148 k).2.1 x
    have h_loc_12318 : ∀ k x, R ⟨φ k, (hφ' k).1⟩ x = X.z.val (b (.inl x) (φ k) / φ k) := fun k x =>
      support_valuation_apply X (hφ' k).1 (hφ' k).2 x
    have hB : ∀ x y : Fin r ⊕ Fin c,
        ∑ k, (t * X.z.val (γ l * e k) * R ⟨f k, (hlo_148 k).1⟩ x * R ⟨φ k, (hφ' k).1⟩ y -
          t * X.z.val (γ l * e k) * R ⟨φ k, (hφ' k).1⟩ x * R ⟨f k, (hlo_148 k).1⟩ y) =
        t * X.z.val (reflected_polynomial_derivation_bound f₀ γ₀ ⁅b (.inl x), b (.inl y)⁆) := by
      intro x y
      rw [← derivation_span_congr h_le_4758 (hmem x y),
        derivation_bound_of_vanishing bracket f γ e φ h_ne_zero_920 he _ _ (h_loc_22191 x) (h_loc_22191 y),
        valuation_sum_product_sub X.z _ _ _ _ _ h_le_6884 (fun k => hq _ _ (hlo_148 k).1) (fun k => hq _ _ (hφ' k).1)
          (fun k => hq _ _ (hφ' k).1) (fun k => hq _ _ (hlo_148 k).1), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h_loc_22674, h_loc_22674, h_loc_12318, h_loc_12318]
      ring
    have h := paired_rational_relation (exists_alg_closed_valuation_extension w) N₂
      (fun A c' l' r' => h_arg_7547 Φ (Fin r) (Fin c) (Fin n ⊕ Fin n) ℚ (exists_alg_closed_valuation_extension w) A c' l' r')
      R (fun k => t * X.z.val (γ l * e k)) (fun k => ⟨f k, (hlo_148 k).1⟩) (fun k => ⟨φ k, (hφ' k).1⟩)
      _ _ (V₁.1 w).1 hρ h_le_5179 h_loc_19218
      (fun a x => ⟨(hB (.inl a) x).trans (by rw [h_loc_1568 a x, place_val_zero, mul_zero]),
        (hB x (.inl a)).trans
          (by rw [← lie_skew, reflected_derivation_neg, h_loc_1568 a x, neg_zero, place_val_zero, mul_zero])⟩)
    have h_loc_21243 : (Matrix.of fun a a' : Fin c =>
        ∑ k, (t * X.z.val (γ l * e k) * R ⟨f k, (hlo_148 k).1⟩ (.inr a) * R ⟨φ k, (hφ' k).1⟩ (.inr a') -
          t * X.z.val (γ l * e k) * R ⟨φ k, (hφ' k).1⟩ (.inr a) * R ⟨f k, (hlo_148 k).1⟩ (.inr a'))) =
        t • M.map X.z.val := by
      ext a a'
      rw [Matrix.of_apply, hB (.inr a) (.inr a')]
      rfl
    rw [h_loc_21243, Matrix.det_smul, Fintype.card_fin] at h
    have e₀ : X.local_derivation_bound_1 E Φ (fun a : Fin r => b (.inl (.inl a))) w =
        hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (fun α => R α ∘ Sum.inl) :=
      local_derivation_bound_reindex X E Φ (fun x => b (.inl x)) Sum.inl w
    rw [← mat_106, e₀]
    exact h
  have lin := prime_abs_value_condition_1 (fun w => X.local_derivation_bound_1 E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w)
    (fun w => X.local_derivation_bound_1 E Φ b w) (-Λ) N₁ 1 _ hy₁ V₁.2.1 fiber_reduction_term.2.1
    fun w => ⟨(V₁.1 w).1, (fiber_reduction_term.1 w).1, intermediate_field_elimination_condition_1 w⟩
  have smooth_bilinear_compact_bound := prime_abs_value_condition_1 (fun w => X.local_derivation_bound_1 E Φ (fun a : Fin r => b (.inl (.inl a))) w ^ 2)
    (fun w => X.local_derivation_bound_1 E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w ^ 2) (-Λ) N₂ c _ hy₂
    (V₀.2.1.subset fun w hw =>
      right_ne_zero_of_mul (by rwa [Function.mem_support, Real.log_pow] at hw))
    (V₁.2.1.subset fun w hw =>
      right_ne_zero_of_mul (by rwa [Function.mem_support, Real.log_pow] at hw))
    fun w => ⟨pow_pos (V₀.1 w).1 2, pow_pos (V₁.1 w).1 2, h_loc_7622 w⟩
  simp only [Real.log_pow] at smooth_bilinear_compact_bound
  rw [← mul_finsum, ← mul_finsum] at smooth_bilinear_compact_bound
  have h4 : 4 * g ≤ G^[2] g := by
    have h1 : g + g ≤ G^[1] g := hG.lev_100 (i := 0) le_rfl le_rfl
    have h2 : g + g + (g + g) ≤ G^[2] g := hG.lev_100 (i := 1) h1 h1
    omega
  have h_cont_19 : Fintype.card Φ ≤ g := by rw [Fintype.card_coe]; exact hΦ.1.1
  have hN : 2 * N₁ + N₂ ≤ G' g := by
    have a₁ : G (Fintype.card Φ + Fintype.card (Fin r ⊕ Fin c) + Fintype.card Unit +
        Fintype.card (Fin n)) ≤ G^[3] g := hG.apply_le_iterate_succ (i := 2)
      (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
    have a₂ : G (Fintype.card Φ + Fintype.card (Fin r) + Fintype.card (Fin c) +
        Fintype.card (Fin n ⊕ Fin n)) ≤ G^[3] g := hG.apply_le_iterate_succ (i := 2)
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    have s₁ := hG.lev_100 a₁ a₁
    have s₂ := hG.lev_100 (i := 4) s₁ (hG.up a₂ (by norm_num))
    have := hGG'.le s₂ (by norm_num)
    rw [hN₁, hN₂]
    exact_mod_cast (show 2 * _ + _ ≤ G' g by omega)
  unfold AnalyticLocalSection.compact_chart_density_gluing
  push_cast at lin smooth_bilinear_compact_bound
  linarith

end w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
