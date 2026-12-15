module
public import P.MvPolynomialReductionCondition_M00728
public import P.ExistsDualCoordinateExpansion_M57344
public import P.Jump_M35996
public import P.ResidueCongrMul_M76217

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
open AbcStatement_1 Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
open w_arith.Variants_1.residue_model_polynomial_vector_condition
open w_arith.V.weighted_order_bound.is_surjective_mod_prime (exists_alg_closed_valuation_extension AbsoluteValueExtensionLaws)
open w_arith.V.weighted_order_bound.MatrixImplicationChain (exists_eventual_affine_exponent)
open w_arith.V.weighted_order_bound.MatrixImplicationChain.derivation_place_condition (derivation_matrix exists_dual_coordinate_expansion derivation_aeval_eq_aeval_pderiv derivation_mul_det_eq_update linear_exponent_bound valuation_one_add_eq_one)

variable {G : ℕ → ℕ}

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : Alg_102 a y x) : Alg_102 b y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨H, hH, ⟨h1.trans hab, h2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩, h3⟩

private theorem abc_height_nonneg (x : ℚ) : 0 ≤ ht x := by
  unfold ht; positivity

private theorem polynomial_size_bounds_mono_2 {X : AnalyticLocalSection} {g n : ℕ} (hgn : g ≤ n) (hX : X.Pol_100 g) : X.Pol_100 n :=
  ⟨hX.indep, hX.base, hX.top, hX.card_le.trans hgn,
    ⟨fun j => alg_111 hgn (hX.size.1 j), fun l => alg_111 hgn (hX.size.2.1 l),
      fun i => alg_111 hgn (hX.size.2.2 i)⟩⟩

private theorem separated_basis_data_mono {X : AnalyticLocalSection} {g n r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hgn : g ≤ n)
    (wed_100 : X.SeparatedBasisData g v) : X.SeparatedBasisData n v :=
  ⟨wed_100.1, wed_100.2.1, fun a i => alg_111 hgn (wed_100.2.2 a i)⟩

private theorem arithmetic_scale_of_bound_le {X : AnalyticLocalSection} {g n e e' : ℕ} {J : ℝ} (hgn : g ≤ n) (he : e' ≤ e)
    (hX : X.ArithmeticScaleConditions g e J) : X.ArithmeticScaleConditions n e' J := by
  obtain ⟨hS, hT, h_loc_7240, h_loc_8050⟩ := hX
  have blo_104 : 0 ≤ J := le_trans (Nat.cast_nonneg _) h_loc_7240.1
  have h_loc_9990 : (g : ℝ) ≤ n := Nat.cast_le.2 hgn
  have lie_bracket_eq_zero_of_ne : (e' : ℝ) ≤ e := Nat.cast_le.2 he
  refine ⟨polynomial_size_bounds_mono_2 hgn hS, ⟨fun l => (hT.1 l).trans (mul_le_mul_of_nonneg_right h_loc_9990 blo_104),
    fun i => (hT.2 i).trans (mul_le_mul_of_nonneg_right h_loc_9990 blo_104)⟩,
    ⟨lie_bracket_eq_zero_of_ne.trans h_loc_7240.1, fun k => le_trans (mul_le_mul_of_nonneg_right lie_bracket_eq_zero_of_ne (abc_height_nonneg _)) (h_loc_7240.2 k)⟩,
    fun f hf => h_loc_8050 f (alg_111 he hf)⟩

private def reconstruction_field (X : AnalyticLocalSection) {g : ℕ} (hX : X.Pol_100 g) : FinitelyIndexedField :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hX.indep }

private theorem algebraic_size_coordinate (hS : Pol_100.EquivariantRadialContraction G) (hD : prime_absolute_value_condition_4 G) {X : AnalyticLocalSection} {g n r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hX : X.Pol_100 g) (wed_100 : X.SeparatedBasisData g v) (hgn : g ≤ n) {h : X.K}
    (hh : Alg_102 n X.y h) (a : Fin r) : Alg_102 (G^[2] n) X.y (v a h / h) := by
  have h_loc_22134 := polynomial_size_bounds_mono_2 hgn hX
  have h1 : Alg_102 (G n) X.y (v a h) := (hD X n (Fin r) v h_loc_22134 (separated_basis_data_mono hgn wed_100)).2.1 a h hh
  have h2 : Alg_102 (G n) X.y h⁻¹ := (hS.1 (reconstruction_field X h_loc_22134) n h h hh hh).2.2.2.1
  rw [div_eq_mul_inv]
  exact (hS.1 (reconstruction_field X h_loc_22134) (G n) _ _ h1 h2).2.1

private theorem separated_basis_estimate_1 (hG : Num_100 G) (hS : Pol_100.EquivariantRadialContraction G) (hD : prime_absolute_value_condition_4 G) {X : AnalyticLocalSection} {g n r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hX : X.Pol_100 g) (wed_100 : X.SeparatedBasisData g v) (hgn : g ≤ n) {f : Fin r → X.K}
    (hf : ∀ k, Alg_102 n X.y (f k)) : Alg_102 (G^[3] n) X.y (der_108 v f) := by
  have h_loc_22134 := polynomial_size_bounds_mono_2 hgn hX
  have hr : r ≤ X.s := by simpa using (hD X g (Fin r) v hX wed_100).1
  have hs : X.s ≤ g := by have := hX.card_le; omega
  have rea_104 : Fintype.card (Fin r) ≤ G^[2] n := by
    rw [Fintype.card_fin]; exact (hr.trans hs).trans (hgn.trans (hG.le_iterate_of_growth 2 n))
  exact (hS.2.1 (reconstruction_field X h_loc_22134) (G^[2] n) (Fin r)).2 _ rea_104 fun a k => algebraic_size_coordinate hS hD hX wed_100 hgn (hf k) a

private theorem dual_expansion_vanishes_on_constants {X : AnalyticLocalSection} {r : ℕ} {v : Fin r → Derivation ℚ X.K X.K}
    (wed_100 : ∀ a, ∀ x ∈ X.κ, v a x = 0) (f : Fin r → X.K) (b : Fin r) : ∀ x ∈ X.κ, exists_dual_coordinate_expansion v f b x = 0 := by
  intro x hx
  rw [derivation_aeval_eq_aeval_pderiv]
  simp [wed_100 _ x hx]

private theorem algebraic_size_separated_coordinate (hG : Num_100 G) (hS : Pol_100.EquivariantRadialContraction G) (hD : prime_absolute_value_condition_4 G) {X : AnalyticLocalSection} {g n r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hX : X.Pol_100 g) (wed_100 : X.SeparatedBasisData g v) (hgn : g ≤ n) {f : Fin r → X.K}
    (hf : ∀ k, Alg_102 n X.y (f k)) (eq_zero_of_rat_mul_integral : der_108 v f ≠ 0) (b : Fin r) {h : X.K} (log_height_linear_family : h ≠ 0)
    (hh : Alg_102 n X.y h) : Alg_102 (G^[5] n) X.y (exists_dual_coordinate_expansion v f b h) := by
  have h_loc_22134 := polynomial_size_bounds_mono_2 hgn hX
  have local_valuation_transfer_of_variable_family : exists_dual_coordinate_expansion v f b h * der_108 v f = h * der_108 v (Function.update f b h) := derivation_mul_det_eq_update v f eq_zero_of_rat_mul_integral b log_height_linear_family
  have heq : exists_dual_coordinate_expansion v f b h = h * der_108 v (Function.update f b h) * (der_108 v f)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ eq_zero_of_rat_mul_integral]; exact local_valuation_transfer_of_variable_family
  have h1 := separated_basis_estimate_1 hG hS hD hX wed_100 hgn (f := Function.update f b h) (fun k => by
    by_cases hk : k = b
    · subst hk; simpa using hh
    · simpa [Function.update_apply, hk] using hf k)
  have h2 := separated_basis_estimate_1 hG hS hD hX wed_100 hgn hf
  have h3 : Alg_102 (G^[3] n) X.y h := alg_111 (hG.le_iterate_of_growth 3 n) hh
  have h4 : Alg_102 (G^[4] n) X.y (h * der_108 v (Function.update f b h)) :=
    (hS.1 (reconstruction_field X h_loc_22134) _ _ _ h3 h1).2.1
  have h5 : Alg_102 (G^[4] n) X.y (der_108 v f)⁻¹ := (hS.1 (reconstruction_field X h_loc_22134) _ _ _ h2 h2).2.2.2.1
  rw [heq]
  exact (hS.1 (reconstruction_field X h_loc_22134) _ _ _ h4 h5).2.1

private theorem projector_complexity_bound (hG : Num_100 G) (hS : Pol_100.EquivariantRadialContraction G) (hD : prime_absolute_value_condition_4 G) (hW : algebraic_size_bound_for_derivations G)
    {X : AnalyticLocalSection} {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hX : X.Pol_100 g) (wed_100 : X.SeparatedBasisData g v)
    (hT : ∀ i, X.T i ≠ 0) {f : Fin r → X.K} (hf : ∀ k, Alg_102 g X.y (f k)) (eq_zero_of_rat_mul_integral : der_108 v f ≠ 0) {j : ℕ}
    (hj : j ≤ g) (a : Fin j → Fin r) {x : X.K} (hx : Alg_102 g X.y x) :
    Alg_102 (G^[6] g) X.y (exists_eventual_affine_exponent (exists_dual_coordinate_expansion v f ∘ a) x) := by
  have h5 : g ≤ G^[5] g := hG.le_iterate_of_growth 5 g
  exact hW X (G^[5] g) j (exists_dual_coordinate_expansion v f ∘ a) x (polynomial_size_bounds_mono_2 h5 hX) (hj.trans h5)
    (fun l => ⟨dual_expansion_vanishes_on_constants wed_100.1 f (a l),
      fun i => algebraic_size_separated_coordinate hG hS hD hX wed_100 le_rfl hf eq_zero_of_rat_mul_integral (a l) (hT i) (hX.size.2.2 i)⟩)
    (alg_111 h5 hx)

private theorem rational_place_norm_mul (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) (w : Option Nat.Primes) (x y : ℚ) :
    rational_place_norm w (x * y) = rational_place_norm w x * rational_place_norm w y := by
  rw [← exists_finsupp_finite_place_exponents.1, map_mul, exists_finsupp_finite_place_exponents.1, exists_finsupp_finite_place_exponents.1]

private theorem rational_place_norm_nonneg_1 (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) (w : Option Nat.Primes) (x : ℚ) : 0 ≤ rational_place_norm w x := by
  rw [← exists_finsupp_finite_place_exponents.1]; exact (exists_alg_closed_valuation_extension w).nonneg x

private theorem derivative_place_norm_bound (X : AnalyticLocalSection) (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) (E : Finset Nat.Primes) (w : Option Nat.Primes)
    (Φ' : Finset X.K) (D : Derivation ℚ X.K X.K) (V V' : ℝ) (hV' : 0 ≤ V')
    (hlo_102 : ∀ h ∈ Φ', X.parametrization_support_condition E w h → rational_place_norm w (X.z.val (D h)) * V ≤ rational_place_norm w (X.z.val h) * V')
    (y : X.K) (hmem : y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ'))
    (hyA : y ∈ X.z.A) (hDA : y ≠ 0 → D (1 + y⁻¹) ∈ X.z.A) :
    rational_place_norm w (X.z.val (D y)) * V ≤ max 1 (rational_place_norm w (X.z.val y)) ^ 2 * V' := by
  have hab : ∀ x, rational_place_norm w x = exists_alg_closed_valuation_extension w x := fun x => (exists_finsupp_finite_place_exponents.1 w x).symm
  simp only [hab] at hlo_102 ⊢
  obtain ⟨t, htv⟩ : ∃ t, X.z.val y = t := ⟨_, rfl⟩
  rw [htv]
  have hM : 1 ≤ max 1 (exists_alg_closed_valuation_extension w t) := le_max_left _ _
  have h_loc_6215 : exists_alg_closed_valuation_extension w t ≤ max 1 (exists_alg_closed_valuation_extension w t) := le_max_right _ _
  have hM2 : max 1 (exists_alg_closed_valuation_extension w t) ≤ max 1 (exists_alg_closed_valuation_extension w t) ^ 2 := by nlinarith
  by_cases hy : y = 0
  · rw [hy, map_zero, AlgebraicComputation.place_val_zero, map_zero, zero_mul]
    exact mul_nonneg (by positivity) hV'
  obtain ⟨hyΦ, h_arg_8297, h2Φ⟩ := hmem hy
  have h_loc_14555 : X.z.val (1 + y) = 1 + t := by
    rw [AlgebraicComputation.has_value_at_add X.z X.z.A.one_mem hyA, AlgebraicComputation.val_100, htv]
  have h_loc_9107 : y = -1 → t = -1 := fun h => by
    rw [← htv, h, AlgebraicComputation.val_flip_signs X.z X.z.A.one_mem, AlgebraicComputation.val_100]
  by_cases hw : ∃ q, w = some q ∧ q ∉ E
  · obtain ⟨q, rfl, hq⟩ := hw
    have hna := exists_finsupp_finite_place_exponents.2.1 q
    have h_loc_22965 : ∀ h, exists_alg_closed_valuation_extension (some q) (X.z.val h) = 1 → X.parametrization_support_condition E (some q) h := by
      intro h h1 q' hq' _
      cases hq'
      rw [← exists_finsupp_finite_place_exponents.1]; exact h1
    rcases lt_trichotomy (exists_alg_closed_valuation_extension (some q) t) 1 with hlt | heq | hgt
    · have hne1 : 1 + y ≠ 0 := by
        intro h
        have h' := h_loc_9107 (by linear_combination h)
        rw [h', AbsoluteValue.map_neg, map_one] at hlt
        exact lt_irrefl _ hlt
      have hg : exists_alg_closed_valuation_extension (some q) (X.z.val (1 + y)) = 1 := by
        rw [h_loc_14555]; exact valuation_one_add_eq_one hna hlt
      have hk := hlo_102 (1 + y) (h_arg_8297 hne1) (h_loc_22965 _ hg)
      have hD : D (1 + y) = D y := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
      rw [hD, hg, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have hk := hlo_102 y hyΦ (h_loc_22965 _ (by rw [htv]; exact heq))
      rw [htv, heq, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have exc_101 : X.z.val y ≠ 0 := by
        intro h; rw [htv] at h; rw [h, map_zero] at hgt; linarith
      obtain ⟨h_loc_1265, hiv⟩ := AlgebraicComputation.map_inv_of_mem X.z X.isLocal hyA exc_101
      have hne1 : 1 + y⁻¹ ≠ 0 := by
        intro h
        have hy' : y = -1 := by
          have : y⁻¹ = -1 := by linear_combination h
          rw [← inv_inv y, this, inv_neg, inv_one]
        rw [h_loc_9107 hy', AbsoluteValue.map_neg, map_one] at hgt
        exact lt_irrefl _ hgt
      have hinv : exists_alg_closed_valuation_extension (some q) t⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have h_loc_9067 : X.z.val (1 + y⁻¹) = 1 + t⁻¹ := by
        rw [AlgebraicComputation.has_value_at_add X.z X.z.A.one_mem h_loc_1265, AlgebraicComputation.val_100, hiv, htv]
      have hg : exists_alg_closed_valuation_extension (some q) (X.z.val (1 + y⁻¹)) = 1 := by
        rw [h_loc_9067]; exact valuation_one_add_eq_one hna hinv
      have hk := hlo_102 (1 + y⁻¹) (h2Φ hne1) (h_loc_22965 _ hg)
      rw [hg, one_mul] at hk
      have hK : D y = -y ^ 2 * D (1 + y⁻¹) := by
        rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv, smul_eq_mul]
        field_simp
      have hy2 : y ^ 2 ∈ X.z.A := X.z.A.pow_mem hyA 2
      have h_loc_2970 : X.z.val (D y) = -t ^ 2 * X.z.val (D (1 + y⁻¹)) := by
        rw [hK, AlgebraicComputation.residue_congr_mul X.z (X.z.A.neg_mem hy2) (hDA hy), AlgebraicComputation.val_flip_signs X.z hy2,
          AlgebraicComputation.valuation_bound_of_curve_expansion X.z hyA, htv]
      rw [h_loc_2970, map_mul, AbsoluteValue.map_neg, map_pow, max_eq_right hgt.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
  · have hk := hlo_102 y hyΦ (fun q hq h_loc_22238 => absurd ⟨q, hq, h_loc_22238⟩ hw)
    rw [htv] at hk
    calc _ ≤ exists_alg_closed_valuation_extension w t * V' := hk
      _ ≤ _ := mul_le_mul_of_nonneg_right (h_loc_6215.trans hM2) hV'

theorem polynomial_degree_bound_holds_4 : polynomial_support_of_lift := by
  intro exists_finsupp_finite_place_exponents _ G G' hL hS _ hD h_arg_12820 hW X E Φ S r m g v J hR hΦ wed_100 h_finite_53 hm
  classical
  have hG := hL.1
  have hX := hR.1
  have adj_101 : ∀ i, X.T i ≠ 0 := fun i => hΦ.2.1 _ (hΦ.2.2 i).1
  have hΦs : ∀ h ∈ Φ, Alg_102 g X.y h := hΦ.1.2
  have exists_strip_exp_power : ∀ i j, G^[i] (G^[j] g) = G^[i + j] g := fun i j => (Function.iterate_add_apply G i j g).symm
  have hAn : ∀ (k : ℕ) (x : X.K), Alg_102 (G^[k] g) X.y x → k ≤ 99 → x ∈ X.z.A :=
    fun k x hx hk => hR.2.2.2 x (alg_111 (hL.le le_rfl hk) hx)
  have hr : r ≤ g := by
    have h1 : r ≤ X.s := by simpa using (hD X g (Fin r) v hX wed_100).1
    have := hX.card_le; omega
  let P : Finset (Fin r → X.K) := (Fintype.piFinset fun _ => Φ).filter fun f => der_108 v f ≠ 0
  let Y : Finset X.K := P.biUnion fun f => (Finset.range m).biUnion fun j =>
    (Finset.univ : Finset (Fin j → Fin r)).biUnion fun a => S.image fun x => exists_eventual_affine_exponent (exists_dual_coordinate_expansion v f ∘ a) x
  let Φ' : Finset X.K := Φ ∪ (Y.biUnion fun y => {y, 1 + y, y⁻¹, 1 + y⁻¹}).filter (· ≠ 0)
  have hsub : Φ ⊆ Φ' := Finset.subset_union_left
  have hP : ∀ f ∈ P, (∀ k, f k ∈ Φ) ∧ der_108 v f ≠ 0 := fun f hf => by
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hf; exact hf
  have h_ne_zero_309 : ∀ h ∈ Φ', h ≠ 0 := by
    intro h hh
    rcases Finset.mem_union.1 hh with h1 | h1
    · exact hΦ.2.1 h h1
    · exact (Finset.mem_filter.1 h1).2
  have h_mem_620 : ∀ y ∈ Y, y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ') := by
    intro y hy hy0
    refine ⟨?_, fun h => ?_, fun h => ?_⟩ <;>
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨y, hy, by simp⟩, by assumption⟩)
  have h_lt_323 : ∀ f ∈ P, ∀ j < m, ∀ (a : Fin j → Fin r), ∀ x ∈ S, exists_eventual_affine_exponent (exists_dual_coordinate_expansion v f ∘ a) x ∈ Y :=
    fun f hf j hj a x hx => Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj,
      Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩⟩⟩
  have h_mem_2168 : ∀ y ∈ Y, Alg_102 (G^[6] g) X.y y := by
    intro y hy
    simp only [Y, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and] at hy
    obtain ⟨f, hf, j, hj, a, x, hx, rfl⟩ := hy
    exact projector_complexity_bound hG hS hD hW hX wed_100 adj_101 (fun k => hΦs _ ((hP f hf).1 k)) (hP f hf).2 (by omega) a
      (h_finite_53.2 x hx)
  have h_mem_2337 : ∀ h ∈ Φ', Alg_102 (G^[8] g) X.y h := by
    intro h hh
    rcases Finset.mem_union.1 hh with h1 | h1
    · exact alg_111 (hG.le_iterate_of_growth 8 g) (hΦs h h1)
    · obtain ⟨h2, -⟩ := Finset.mem_filter.1 h1
      obtain ⟨y, hy, h3⟩ := Finset.mem_biUnion.1 h2
      have dominates_ackermann_of_graded_generators := h_mem_2168 y hy
      have mv_polynomial_continuity_condition := hS.1 (reconstruction_field X hX) (G^[6] g) y y dominates_ackermann_of_graded_generators dominates_ackermann_of_graded_generators
      have s1 : Alg_102 (G^[7] g) X.y 1 := by
        have h1 : ((1 : ℤ) : X.K) = 1 := Int.cast_one
        rw [← h1]
        exact mv_polynomial_continuity_condition.2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
      have h_loc_22490 : Alg_102 (G^[7] g) X.y y⁻¹ := mv_polynomial_continuity_condition.2.2.2.1
      have inv_seven_mem_valuation_subring : Alg_102 (G^[7] g) X.y y := alg_111 (hG.iterate_le_size_add_mul (by norm_num) le_rfl) dominates_ackermann_of_graded_generators
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl | rfl | rfl
      · exact alg_111 (hG.iterate_le_size_add_mul (by norm_num) le_rfl) dominates_ackermann_of_graded_generators
      · exact (hS.1 (reconstruction_field X hX) _ _ _ s1 inv_seven_mem_valuation_subring).1
      · exact alg_111 (hG.iterate_le_size_add_mul (by norm_num) le_rfl) h_loc_22490
      · exact (hS.1 (reconstruction_field X hX) _ _ _ s1 h_loc_22490).1
  have hinner : ∀ f : Fin r → X.K, ((Finset.range m).biUnion fun j =>
      (Finset.univ : Finset (Fin j → Fin r)).biUnion fun a => S.image fun x => exists_eventual_affine_exponent (exists_dual_coordinate_expansion v f ∘ a) x).card ≤
      m * ((r + 1) ^ m * S.card) := by
    intro f
    refine Finset.card_biUnion_le.trans ?_
    calc _ ≤ ∑ j ∈ Finset.range m, (r + 1) ^ m * S.card := Finset.sum_le_sum fun j hj => by
          refine Finset.card_biUnion_le.trans ?_
          calc _ ≤ ∑ a : Fin j → Fin r, S.card := Finset.sum_le_sum fun a _ => Finset.card_image_le
            _ = r ^ j * S.card := by simp
            _ ≤ (r + 1) ^ m * S.card := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.le_succ r) j).trans
                (Nat.pow_le_pow_right (Nat.succ_pos r) (Finset.mem_range.1 hj).le))
      _ = m * ((r + 1) ^ m * S.card) := by simp
  have h_le_4450 : P.card ≤ Φ.card ^ r := (Finset.card_filter_le _ _).trans (by simp [Fintype.card_piFinset])
  have h_le_4342 : Y.card ≤ Φ.card ^ r * (m * ((r + 1) ^ m * S.card)) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun f _ => hinner f).trans ?_)
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ h_le_4450
  have hcard : Φ'.card ≤ G^[8] g := by
    have h1 : Φ'.card ≤ Φ.card + 4 * Y.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      refine (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans ?_)
      calc _ ≤ ∑ y ∈ Y, 4 := Finset.sum_le_sum fun y _ => Finset.card_le_four
        _ = 4 * Y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hN : (g + 2) ^ (g + 2) ≤ G^[1] g := hG.2 g
    have h_cont_19 : Φ.card ≤ g := hΦ.1.1
    have hSc : S.card ≤ g := h_finite_53.1
    have a1 : Φ.card ^ r ≤ G^[1] g := le_trans (le_trans (Nat.pow_le_pow_left (by omega) r)
      (Nat.pow_le_pow_right (by omega) (by omega))) hN
    have a2 : (r + 1) ^ m ≤ G^[1] g := le_trans (le_trans (Nat.pow_le_pow_left (by omega) m)
      (Nat.pow_le_pow_right (by omega) (by omega))) hN
    have a3 : S.card ≤ G^[1] g := hSc.trans (hG.le_iterate_of_growth 1 g)
    have le_one_sub_inv_mul : (r + 1) ^ m * S.card ≤ G^[2] g := hG.mat_101 a2 a3
    have iterate_two_pow_le_ack : m * ((r + 1) ^ m * S.card) ≤ G^[3] g := hG.mat_101 (hm.trans (hG.le_iterate_of_growth 2 g)) le_one_sub_inv_mul
    have iterate_ack_le_higher_ack : Φ.card ^ r * (m * ((r + 1) ^ m * S.card)) ≤ G^[4] g := hG.mat_101 (hG.up a1 (by norm_num)) iterate_two_pow_le_ack
    have a7 : 4 * Y.card ≤ G^[5] g :=
      hG.mat_101 ((Nat.le_add_left 4 g).trans (hG.add_le_iterate_succ_of_le_iterate_2 4 g)) (h_le_4342.trans iterate_ack_le_higher_ack)
    have iterate_ack_six_le_ack_eight : Φ.card + 4 * Y.card ≤ G^[6] g := hG.lev_100 (h_cont_19.trans (hG.le_iterate_of_growth 5 g)) a7
    exact h1.trans (hG.up iterate_ack_six_le_ack_eight (by norm_num))
  have h_loc_9611 : ∀ n, G^[8] g ≤ n → X.PrimePowerFiberScaling n Φ' := fun n hn =>
    ⟨⟨hcard.trans hn, fun h hh => alg_111 hn (h_mem_2337 h hh)⟩, h_ne_zero_309,
      fun i => ⟨hsub (hΦ.2.2 i).1, hsub (hΦ.2.2 i).2.1, hsub (hΦ.2.2 i).2.2⟩⟩
  have h_le_663 : X.ArithmeticScaleConditions g (G g) J := arithmetic_scale_of_bound_le le_rfl (hL.le (i := 1) le_rfl (by norm_num)) hR
  have h_le_8852 : X.ArithmeticScaleConditions (G^[8] g) (G (G^[8] g)) J := by
    refine arithmetic_scale_of_bound_le (hG.le_iterate_of_growth 8 g) ?_ hR
    have : G (G^[8] g) = G^[9] g := by rw [← Function.iterate_succ_apply' G 8 g]
    rw [this]; exact hL.le le_rfl (by norm_num)
  have finite_condition_of_polynomial_condition := (h_arg_12820 X E Φ g (Fin r) v J h_le_663 hΦ wed_100).1
  have h_loc_8516 := (h_arg_12820 X E Φ' (G^[8] g) (Fin r) v J h_le_8852 (h_loc_9611 _ le_rfl) (separated_basis_data_mono (hG.le_iterate_of_growth 8 g) wed_100)).1
  refine ⟨Φ', h_loc_9611 _ (hL.le le_rfl (by norm_num)), hsub, ?_⟩
  intro w
  obtain ⟨h_lt_887, ⟨pair_eq_code_of_equality, eq_zero_of_rat_mul_integral, h_loc_2247, hV0⟩, -⟩ := finite_condition_of_polynomial_condition w
  obtain ⟨-, -, hle'⟩ := h_loc_8516 w
  have h_mem_2047 : pair_eq_code_of_equality ∈ P := Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun k => (eq_zero_of_rat_mul_integral k).1, h_loc_2247⟩
  have h_loc_6393 : ∀ k, Alg_102 (G^[8] g) X.y (pair_eq_code_of_equality k) :=
    fun k => alg_111 (hG.le_iterate_of_growth 8 g) (hΦs _ (eq_zero_of_rat_mul_integral k).1)
  have h_loc_14830 : (derivation_matrix v pair_eq_code_of_equality).det ≠ 0 := h_loc_2247
  refine ⟨pair_eq_code_of_equality, (derivation_matrix v pair_eq_code_of_equality)⁻¹, eq_zero_of_rat_mul_integral, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h_loc_14830), ?_⟩
  intro x hx hx1 a
  change rational_place_norm w (X.z.val (exists_eventual_affine_exponent (exists_dual_coordinate_expansion v pair_eq_code_of_equality ∘ a) x)) * X.local_derivation_bound_1 E Φ v w ^ 2 ^ m ≤
    X.local_derivation_bound_1 E Φ' v w ^ 2 ^ m
  obtain ⟨V, h_mem_425⟩ : ∃ V, X.local_derivation_bound_1 E Φ v w = V := ⟨_, rfl⟩
  obtain ⟨V', h_arg_4196⟩ : ∃ V', X.local_derivation_bound_1 E Φ' v w = V' := ⟨_, rfl⟩
  rw [h_mem_425] at h_lt_887 hV0
  rw [h_mem_425, h_arg_4196]
  simp only [h_arg_4196] at hle'
  have h_le_4700 : V ≤ V' := by
    rw [hV0]; exact hle' pair_eq_code_of_equality fun k => ⟨hsub (eq_zero_of_rat_mul_integral k).1, (eq_zero_of_rat_mul_integral k).2⟩
  have h_mem_2477 : ∀ b, ∀ h ∈ Φ', exists_dual_coordinate_expansion v pair_eq_code_of_equality b h ∈ X.z.A := by
    intro b h hh
    have hs := algebraic_size_separated_coordinate hG hS hD hX wed_100 (hG.le_iterate_of_growth 8 g) h_loc_6393 h_loc_2247 b (h_ne_zero_309 h hh) (h_mem_2337 h hh)
    rw [exists_strip_exp_power] at hs
    exact hAn (5 + 8) _ hs (by norm_num)
  have hlo_102 : ∀ b : Fin r, ∀ h ∈ Φ', X.parametrization_support_condition E w h →
      rational_place_norm w (X.z.val (exists_dual_coordinate_expansion v pair_eq_code_of_equality b h)) * V ≤ rational_place_norm w (X.z.val h) * V' := by
    intro b h hh h_loc_20700
    have log_height_linear_family := h_ne_zero_309 h hh
    have h_loc_12675 : ∀ k, Alg_102 (G^[8] g) X.y (Function.update pair_eq_code_of_equality b h k) := fun k => by
      by_cases hk : k = b
      · subst hk; simpa using h_mem_2337 h hh
      · simpa [Function.update_apply, hk] using h_loc_6393 k
    have dot_product_singleton_words : der_108 v pair_eq_code_of_equality ∈ X.z.A :=
      hAn 3 _ (separated_basis_estimate_1 hG hS hD hX wed_100 le_rfl fun k => hΦs _ (eq_zero_of_rat_mul_integral k).1) (by norm_num)
    have ad_cube_apply_eq_ad_apply : h ∈ X.z.A := hAn 8 _ (h_mem_2337 h hh) (by norm_num)
    have number_field_polynomial_data_2 : der_108 v (Function.update pair_eq_code_of_equality b h) ∈ X.z.A := by
      have hs := separated_basis_estimate_1 hG hS hD hX wed_100 (hG.le_iterate_of_growth 8 g) h_loc_12675
      rw [exists_strip_exp_power] at hs
      exact hAn (3 + 8) _ hs (by norm_num)
    have local_valuation_transfer_of_variable_family : exists_dual_coordinate_expansion v pair_eq_code_of_equality b h * der_108 v pair_eq_code_of_equality = h * der_108 v (Function.update pair_eq_code_of_equality b h) :=
      derivation_mul_det_eq_update v pair_eq_code_of_equality h_loc_2247 b log_height_linear_family
    have hv' := congrArg (fun z => rational_place_norm w (X.z.val z)) local_valuation_transfer_of_variable_family
    simp only [AlgebraicComputation.residue_congr_mul X.z (h_mem_2477 b h hh) dot_product_singleton_words, AlgebraicComputation.residue_congr_mul X.z ad_cube_apply_eq_ad_apply number_field_polynomial_data_2, rational_place_norm_mul exists_finsupp_finite_place_exponents] at hv'
    have height_linear_forms_le : rational_place_norm w (X.z.val (der_108 v (Function.update pair_eq_code_of_equality b h))) ≤ V' := by
      refine hle' _ fun k => ?_
      by_cases hk : k = b
      · subst hk; simpa using ⟨hh, h_loc_20700⟩
      · simpa [Function.update_apply, hk] using (⟨hsub (eq_zero_of_rat_mul_integral k).1, (eq_zero_of_rat_mul_integral k).2⟩ : pair_eq_code_of_equality k ∈ Φ' ∧ X.parametrization_support_condition E w (pair_eq_code_of_equality k))
    rw [hV0, hv']
    exact mul_le_mul_of_nonneg_left height_linear_forms_le (rational_place_norm_nonneg_1 exists_finsupp_finite_place_exponents _ _)
  have exists_square_parameter_configuration : ∀ j < m, ∀ (a : Fin j → Fin r) (b : Fin r),
      rational_place_norm w (X.z.val (exists_dual_coordinate_expansion v pair_eq_code_of_equality b (exists_eventual_affine_exponent (exists_dual_coordinate_expansion v pair_eq_code_of_equality ∘ a) x))) ≤
        V' / V * max 1 (rational_place_norm w (X.z.val (exists_eventual_affine_exponent (exists_dual_coordinate_expansion v pair_eq_code_of_equality ∘ a) x))) ^ 2 := by
    intro j hj a b
    have h_loc_7960 := h_lt_323 pair_eq_code_of_equality h_mem_2047 j hj a x hx
    have hyA : exists_eventual_affine_exponent (exists_dual_coordinate_expansion v pair_eq_code_of_equality ∘ a) x ∈ X.z.A := hAn 6 _ (h_mem_2168 _ h_loc_7960) (by norm_num)
    have hDA : exists_eventual_affine_exponent (exists_dual_coordinate_expansion v pair_eq_code_of_equality ∘ a) x ≠ 0 → exists_dual_coordinate_expansion v pair_eq_code_of_equality b (1 + (exists_eventual_affine_exponent (exists_dual_coordinate_expansion v pair_eq_code_of_equality ∘ a) x)⁻¹) ∈ X.z.A := by
      intro hy0
      by_cases h1 : 1 + (exists_eventual_affine_exponent (exists_dual_coordinate_expansion v pair_eq_code_of_equality ∘ a) x)⁻¹ = 0
      · rw [h1, map_zero]; exact X.z.A.zero_mem
      · exact h_mem_2477 b _ ((h_mem_620 _ h_loc_7960 hy0).2.2 h1)
    have h := derivative_place_norm_bound X exists_finsupp_finite_place_exponents E w Φ' (exists_dual_coordinate_expansion v pair_eq_code_of_equality b) V V' (h_lt_887.le.trans h_le_4700) (hlo_102 b) _ (h_mem_620 _ h_loc_7960) hyA hDA
    rw [div_mul_eq_mul_div, le_div_iff₀ h_lt_887]
    linarith
  have he : 1 ≤ V' / V := by rw [le_div_iff₀ h_lt_887, one_mul]; exact h_le_4700
  have hch := linear_exponent_bound (exists_dual_coordinate_expansion v pair_eq_code_of_equality) (fun z => rational_place_norm w (X.z.val z)) (fun z => rational_place_norm_nonneg_1 exists_finsupp_finite_place_exponents _ _) he
    hx1 exists_square_parameter_configuration m le_rfl a
  have h_ne_zero_861 := rational_place_norm_nonneg_1 exists_finsupp_finite_place_exponents w (X.z.val (exists_eventual_affine_exponent (exists_dual_coordinate_expansion v pair_eq_code_of_equality ∘ a) x))
  have h1 : rational_place_norm w (X.z.val (exists_eventual_affine_exponent (exists_dual_coordinate_expansion v pair_eq_code_of_equality ∘ a) x)) ≤ (V' / V) ^ 2 ^ m :=
    le_trans (le_mul_of_one_le_right h_ne_zero_861 he) hch
  calc rational_place_norm w (X.z.val (exists_eventual_affine_exponent (exists_dual_coordinate_expansion v pair_eq_code_of_equality ∘ a) x)) * V ^ 2 ^ m
      ≤ (V' / V) ^ 2 ^ m * V ^ 2 ^ m := mul_le_mul_of_nonneg_right h1 (pow_pos h_lt_887 _).le
    _ = V' ^ 2 ^ m := by rw [div_pow, div_mul_cancel₀ _ (pow_pos h_lt_887 _).ne']

end w_arith.V.EffectiveHeightBounds.MatrixImplicationChain
