module
public import P.DerivationRankConditions_M67838
public import P.PolynomialSizeBoundsMono_M20204

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2.is_independent_mod_prime
open Matrix Height w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound
open Fintype (card)

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem rational_matrix_bound_antitone {κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ} {V : Matrix κ ι ℚ}
    {U : Matrix β ι ℚ} {G G' : ℝ} (h : rational_matrix_bound_3 x V U G) (hG : G' ≤ G) : rational_matrix_bound_3 x V U G' := by
  obtain ⟨o, ho, hG₀, hw⟩ := h
  exact ⟨o, ho, hG.trans hG₀, hw⟩

namespace PrimeLinearIndependence_2

theorem valuation_sum_mul {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {σ : Type} [Fintype σ] (p q : σ → K)
    (hp : ∀ i, p i ∈ z.A) (hq : ∀ i, q i ∈ z.A) :
    z.val (∑ i, p i * q i) = ∑ i, z.val (p i) * z.val (q i) := by
  have hmem : ∑ i, p i * q i ∈ z.A := z.A.sum_mem fun i _ => z.A.mul_mem (hp i) (hq i)
  have e : (⟨∑ i, p i * q i, hmem⟩ : z.A) = ∑ i, ⟨p i, hp i⟩ * ⟨q i, hq i⟩ := by
    ext
    simp
  have key : ∀ (y : K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => by simp [FieldValuedPoint.val, h]
  rw [key _ hmem, e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, key _ (hp i), key _ (hq i)]

theorem finite_derivation_apply {K : Type} [Field K] [CharZero K] {σ : Type} (t : Finset σ) (d : σ → Derivation ℚ K K) (y : K) :
    (∑ i ∈ t, d i) y = ∑ i ∈ t, d i y := by
  have := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K)) d t) y
  simp only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] at this
  exact this

theorem evaluation_rows_linear_independent (h_loc_8440 : absolute_value_integral_condition) {𝒢 : Germ ℚ} {κ : Type} [Fintype κ]
    {w : κ → Derivation ℚ 𝒢.K 𝒢.K} (hw : LinearIndependent 𝒢.K w) :
    LinearIndependent 𝒢.K (Matrix.of fun c i => w c (𝒢.T i)).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  refine Fintype.linearIndependent_iff.1 hw g (PolynomialSubstitution_25.derivation_constraint_of_etale h_loc_8440 𝒢 _ fun j => ?_)
  have := congrFun hg j
  simpa [finite_derivation_apply, Derivation.smul_apply, Finset.sum_apply] using this

omit [Fintype ι] in
theorem weight_eq_sum_mul_matrix (h_loc_8440 : absolute_value_integral_condition) {𝒢 : Germ ℚ} {a X L : ℕ} (hX : 2 ≤ X) (hR : 𝒢.ArithmeticScaleConditions a X L 2) {κ : Type}
    [Fintype κ] {f : ι → 𝒢.K} (hf : ∀ l, 𝒢.EquivariantDomainMap X L (f l)) {w : κ → Derivation ℚ 𝒢.K 𝒢.K}
    (hw : ∀ c i, 𝒢.EquivariantDomainMap X L (w c (𝒢.T i))) :
    𝒢.exists_complementary_rank_minor w f = (Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val * 𝒢.exists_complementary_rank_minor 𝒢.D f := by
  ext c l
  have hDf : ∀ i, 𝒢.D i (f l) ∈ 𝒢.z.A := fun i =>
    ((h_loc_8440 ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (𝒢.D i) hR (hf l) fun j => (PolynomialSubstitution_25.independent_triple_of_integral_condition h_loc_8440 𝒢 hX).2 i j).1
  have h1 : w c (f l) = ∑ i, w c (𝒢.T i) * 𝒢.D i (f l) := by
    conv_lhs => rw [(h_loc_8440 ℚ 𝒢 a X L).2.2.1 (w c)]
    rw [finite_derivation_apply]
    simp [Derivation.smul_apply]
  simp only [Germ.exists_complementary_rank_minor, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, h1]
  exact valuation_sum_mul _ _ _ (fun i => (hw c i).1) hDf

theorem evaluation_determinant_is_unit (h_loc_8440 : absolute_value_integral_condition) (h_le_2234 : polynomial_family_hypothesis_2) {𝒢 : Germ ℚ} {a X L : ℕ} (hR : 𝒢.ArithmeticScaleConditions a X L 2)
    {w : Fin 𝒢.s → Derivation ℚ 𝒢.K 𝒢.K} (hw : 𝒢.IndependentTriple X L w) :
    IsUnit ((Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val).det := by
  have hN := evaluation_rows_linear_independent h_loc_8440 hw.1
  have hrank := (h_le_2234 ℚ 𝒢 a X L hR).1 (Fin 𝒢.s) (Fin 𝒢.s) (Matrix.of fun c i => w c (𝒢.T i))
    (by simpa using hR.1) fun c i => hw.2 c i
  have hind : LinearIndependent ℚ ((Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← Matrix.rank_eq_finrank_span_row, hrank,
      hN.rank_matrix]
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hind)

theorem quadratic_bound_le_two_pow_size {n : ℕ} (hn : 2 ≤ n) : 8 * (n + 1) ^ 2 ≤ 2 ^ size n := by
  unfold size
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : n - 1 < 2 ^ (n - 1) := Nat.lt_two_pow_self
  have hp : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have h3 : n + 2 ≤ 2 ^ n := by omega
  have h4 : 2 ^ (n + 2) ≤ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h3
  have h5 : 2 * n + 3 ≤ 2 ^ (n + 2) := by rw [pow_add]; norm_num; omega
  calc 8 * (n + 1) ^ 2 ≤ 8 * (2 ^ n) ^ 2 := by gcongr
    _ = 2 ^ (2 * n + 3) := by ring
    _ ≤ 2 ^ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (h5.trans h4)

theorem genus_bound_add_le_mul {a L : ℕ} (hL : 0 < L) : L + submodule_dimension_bound_of_span a 2 ≤ submodule_dimension_bound_of_span a 9 * L := by
  have h_loc_8971 : submodule_dimension_bound_of_span a 9 = submodule_dimension_bound_of_span a 2 * submodule_dimension_bound_of_span a 7 := PolynomialSubstitution_25.genus_bound_add a 2 7
  have h7 : 7 ≤ submodule_dimension_bound_of_span a 7 := PolynomialSubstitution_25.le_genus_bound_of_span a 7
  have h2 : 1 ≤ submodule_dimension_bound_of_span a 2 := PolynomialSubstitution_25.one_le_one_add_log_discr_1 a 2
  rw [h_loc_8971]
  generalize submodule_dimension_bound_of_span a 2 = c2 at h2 ⊢
  generalize submodule_dimension_bound_of_span a 7 = polynomial_reduction_of_finite_count at h7 ⊢
  nlinarith [Nat.mul_le_mul_right L (Nat.mul_le_mul_left c2 h7), Nat.mul_le_mul_left c2 hL,
    Nat.mul_le_mul_right L h2]

omit [Fintype ι] in
theorem rational_bound_of_prepend_empty_rows (h_loc_23519 : rational_matrix_bound_transfer_and_empty_rows) {κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {W : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G : ℝ} (h : rational_matrix_bound_3 x W U G) :
    rational_matrix_bound_3 x (Matrix.fromRows (empty_row_matrix ι) W) U G := by
  classical
  exact h_loc_23519.1 ι ι κ (Empty ⊕ κ) β β x id W U (Matrix.fromRows (empty_row_matrix ι) W) U (Matrix.fromRows 0 1) 0 1
    (Equiv.refl β) G G le_rfl (by simp [Matrix.fromRows_mul, empty_row_matrix]) (by simp) (by simp) h

end PrimeLinearIndependence_2

open PrimeLinearIndependence_2 in
theorem finite_index_derivation_criterion (h_arg_12599 : FiniteIndexData) (h_mem_251 : independence_bound_2) (h_loc_23519 : rational_matrix_bound_transfer_and_empty_rows) (h_loc_8440 : absolute_value_integral_condition) (h_le_2234 : polynomial_family_hypothesis_2)
    {𝒢 : Germ ℚ} {a X L : ℕ} {J G : ℝ} {β : Type} [Fintype β] [DecidableEq β] {r : ℕ} {f : ι → 𝒢.K}
    {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} (ha : 0 < a)
    (hD : 𝒢.Wro_100 a X L (submodule_dimension_bound_of_span a 9 * L) J) (hF : 𝒢.matrix_independence_condition_6 a X L J f v u) (hG : 0 ≤ G)
    (hQ : 𝒢.linear_independence_bound_5 f v u G) : ¬ rational_matrix_bound_3 (𝒢.z.val ∘ f) (empty_row_matrix ι) (𝒢.exists_complementary_rank_minor v f) (2 * J) := by
  classical
  intro h_loc_4271
  obtain ⟨backward_orbit_weight, h_arg_9278, h_arg_1597, -⟩ := hF
  obtain ⟨hs, h_ne_zero_72, h_lt_325, hX, -⟩ := id hD
  have hsr : r + card β = 𝒢.s := by simpa using h_arg_1597.2
  have h_loc_8935 := (h_loc_8440 ℚ 𝒢 a X L).2.2.2.2.2.2 (submodule_dimension_bound_of_span a 9 * L) J hD
  have hL' : L ≤ submodule_dimension_bound_of_span a 9 * L := Nat.le_mul_of_pos_left L (PolynomialSubstitution_25.genus_bound_pos a 9)
  have h_loc_102 : 9 ≤ submodule_dimension_bound_of_span a 9 := PolynomialSubstitution_25.le_genus_bound_of_span a 9
  have hL2 : 2 ≤ submodule_dimension_bound_of_span a 9 * L := by nlinarith
  have h_loc_15676 : (4 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ J := by
    have hN : 8 * (𝒢.s + 1) ^ 2 ≤ 2 ^ size (submodule_dimension_bound_of_span a 9 * L) :=
      (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 2)).trans (quadratic_bound_le_two_pow_size hL2)
    have h_loc_19003 : (8 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ ((2 ^ size (submodule_dimension_bound_of_span a 9 * L) : ℕ) : ℝ) := by exact_mod_cast hN
    have exh_100 : (1 / 2 : ℝ) < Real.log X := by
      have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
      have := Real.log_two_gt_d9
      linarith
    have hpos : (0 : ℝ) ≤ ((2 ^ size (submodule_dimension_bound_of_span a 9 * L) : ℕ) : ℝ) := by positivity
    calc (4 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ ((2 ^ size (submodule_dimension_bound_of_span a 9 * L) : ℕ) : ℝ) * (1 / 2) := by linarith
      _ ≤ ((2 ^ size (submodule_dimension_bound_of_span a 9 * L) : ℕ) : ℝ) * Real.log X := mul_le_mul_of_nonneg_left exh_100.le hpos
      _ ≤ J := h_loc_8935.1
  have blo_104 : 0 ≤ J := le_trans (by positivity) h_loc_15676
  have hk : L + submodule_dimension_bound_of_span a 2 ≤ submodule_dimension_bound_of_span a 9 * L := genus_bound_add_le_mul h_lt_325
  have h_le_389 : 𝒢.ArithmeticScaleConditions a X L 2 := (h_loc_8935.2 a L 0 hs h_ne_zero_72 h_lt_325).2.1 2 hk
  have hcard : card (Fin 𝒢.s) = card (Fin r ⊕ β) := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hsr]
  let e : Fin 𝒢.s ≃ Fin r ⊕ β := Fintype.equivOfCardEq hcard
  have hw : 𝒢.IndependentTriple X L fun c => Sum.elim v u (e c) := PolynomialSubstitution_25.weighted_valuation_extension_compatibility h_arg_1597.1 e e.injective
  have hrows := weight_eq_sum_mul_matrix h_loc_8440 (by omega) h_le_389 (fun l => (backward_orbit_weight.1.2 l).1) hw.2
  have hunit := evaluation_determinant_is_unit h_loc_8440 h_le_2234 h_le_389 hw
  set padic_matrix_condition := (Matrix.of fun c i => Sum.elim v u (e c) (𝒢.T i)).map 𝒢.z.val with h_loc_15339
  have h_linIndep_17 : LinearIndependent ℚ (𝒢.exists_complementary_rank_minor (fun c => Sum.elim v u (e c)) f).row := by
    rw [hrows, ← Matrix.vecMul_injective_iff]
    rw [← Matrix.vecMul_injective_iff] at h_arg_9278
    have h_inj_145 : Function.Injective padic_matrix_condition.vecMul :=
      Matrix.vecMul_injective_iff.2 (Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hunit))
    intro y y' h
    simp only [← Matrix.vecMul_vecMul] at h
    exact h_inj_145 (h_arg_9278 h)
  have hsub : (Matrix.fromRows (𝒢.exists_complementary_rank_minor v f) (𝒢.exists_complementary_rank_minor u f)).submatrix e id =
      𝒢.exists_complementary_rank_minor (fun c => Sum.elim v u (e c)) f := by
    ext c l
    rcases h : e c with b | b <;> simp [Germ.exists_complementary_rank_minor, h]
  have hx : ∀ l, (𝒢.z.val ∘ f) l ≠ 0 := fun l => (backward_orbit_weight.1.2 l).2
  let σ : (Empty ⊕ Fin r) ⊕ β ≃ Fin 𝒢.s :=
    (Equiv.sumCongr (Equiv.emptySum Empty (Fin r)) (Equiv.refl β)).trans e.symm
  have h_linIndep_53 : LinearIndependent ℚ (Matrix.fromRows (Matrix.fromRows (empty_row_matrix ι) (𝒢.exists_complementary_rank_minor v f)) (𝒢.exists_complementary_rank_minor u f)).row := by
    convert h_linIndep_17.comp σ σ.injective using 1
    funext k l
    rcases k with (k | k) | k
    · exact k.elim
    · simp [σ, Germ.exists_complementary_rank_minor]
    · simp [σ, Germ.exists_complementary_rank_minor]
  have log_height_add_le_of_finrank_le := h_mem_251 ι Empty (Fin r) β (𝒢.z.val ∘ f) (empty_row_matrix ι) (𝒢.exists_complementary_rank_minor v f) (𝒢.exists_complementary_rank_minor u f) G (2 * J) hx h_linIndep_53
    (rational_bound_of_prepend_empty_rows h_loc_23519 hQ) h_loc_4271
  have h_loc_15673 : 𝒢.derivation_family_bound X L (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 𝒢.D := by
    refine ⟨?_, by simp⟩
    have heq : (Sum.elim (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 𝒢.D) = 𝒢.D ∘ Equiv.emptySum Empty (Fin 𝒢.s) := by
      funext k
      rcases k with k | k
      · exact k.elim
      · rfl
    rw [heq]
    exact PolynomialSubstitution_25.weighted_valuation_extension_compatibility (PolynomialSubstitution_25.independent_triple_of_integral_condition h_loc_8440 𝒢 (by omega)) _ (Equiv.injective _)
  refine h_arg_12599 𝒢 a X L J ι Empty (Fin 𝒢.s) f Empty.elim 𝒢.D ha hD backward_orbit_weight h_loc_15673 (fun i => i.elim) h_arg_9278 ?_
  refine h_loc_23519.1 ι ι Empty Empty (Fin r ⊕ β) (Fin 𝒢.s) (𝒢.z.val ∘ f) id (empty_row_matrix ι)
    (Matrix.fromRows (𝒢.exists_complementary_rank_minor v f) (𝒢.exists_complementary_rank_minor u f)) (empty_row_matrix ι) (𝒢.exists_complementary_rank_minor 𝒢.D f) 0 0 padic_matrix_condition⁻¹ e _ _ ?_
    (Subsingleton.elim _ _) ?_ (Matrix.isUnit_nonsing_inv_det padic_matrix_condition hunit).ne_zero log_height_add_le_of_finrank_le
  · have hc : (card Empty + card (Fin r) + card β + 1 : ℕ) = 𝒢.s + 1 := by simp; omega
    have height_ratio_le : J / a ≤ J := div_le_self blo_104 (by exact_mod_cast ha)
    rw [hc]
    push_cast
    linarith
  · rw [hsub, Matrix.submatrix_id_id, Matrix.zero_mul, zero_add, hrows, Matrix.nonsing_inv_mul_cancel_left _ _ hunit]

theorem contracting_expansion_estimate (hPL : is_surjective_mod_prime.AbsoluteValueExtensionLaws) (h_loc_12207 : graded_expansion_absolute_value_independence) (automorphic_norm_condition_holds : valuation_comparison_hypothesis) {κ : Type} [Fintype κ]
    [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (θ : κ → ℚ) (ε : ℝ) (hx : ∀ l, x l ≠ 0)
    (hV : LinearIndependent ℚ V.row) (hS : ContractingGradedExpansion x V ε θ) (w : Option Nat.Primes) :
    ∃ I, (jacobian_minor x V I).det ≠ 0 ∧ ∀ i, rational_place_norm w (((jacobian_minor x V I)⁻¹ *ᵥ θ) i) ≤ w.elim ε fun _ => 1 := by
  classical
  obtain ⟨I, hI, hb⟩ := automorphic_norm_condition_holds ℚ ι κ (is_surjective_mod_prime.exists_alg_closed_valuation_extension w) x V hx hV
  refine ⟨I, hI, fun i => ?_⟩
  have hball : filtered_witt_bound w 1 x ((jacobian_minor x V I)⁻¹ i ᵥ* V) := by
    refine ((h_loc_12207 ι x hx).2 w 1 _).2 fun l => ?_
    rw [← hPL.1 w]
    exact hb i l
  exact hS w _ hball

theorem contracting_graded_expansion_bound (hFH : absolute_value_independence_condition_2) {r a : ℕ} {J Λ : ℝ} (x : ι → ℚ) (V : Matrix (Fin r) ι ℚ)
    (θ : Fin r → ℚ) (hx : ∀ l, x l ≠ 0) (h_loc_9611 : ∑ l, logHeight₁ (x l) ≤ a * J) (hr : ((r ^ 2 : ℕ) : ℝ) ≤ J)
    (hΛ : -J ≤ Λ) (hS : ContractingGradedExpansion x V (Real.exp (-Λ)) θ) (hng : ¬ rational_matrix_bound_3 x (empty_row_matrix ι) V (2 * J)) (I : Fin r → ι)
    (hI : (jacobian_minor x V I).det ≠ 0) : logHeight ((jacobian_minor x V I)⁻¹ *ᵥ θ) ≤ (2 * a + 4) * J := by
  have blo_104 : 0 ≤ J := le_trans (by positivity) hr
  have hS' : ContractingGradedExpansion x V (Real.exp (max 0 (-Λ))) θ := by
    intro w c hc
    have := hS w c hc
    cases w with
    | none => exact this.trans (Real.exp_le_exp.2 (le_max_right _ _))
    | some q => exact this
  have h := hFH ι (Fin r) x V θ (2 * J) (max 0 (-Λ)) hx (le_max_left _ _) hS' hng I hI
  have hm : max 0 (-Λ) ≤ J := max_le blo_104 (by linarith)
  simp only [Fintype.card_fin] at h
  push_cast at hr
  linarith

end w_arith.V.number_field_polynomial_2.is_independent_mod_prime
