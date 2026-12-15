module
public import P.DerivationExtensionCriterion_M12791
public import P.FiniteDerivationApply_M99553
public import P.Jump_M35996
public import P.ResidueCongrMul_M76217

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
open AbcStatement_1 Module w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
open w_arith.V.weighted_order_bound.is_surjective_mod_prime (exists_alg_closed_valuation_extension AbsoluteValueExtensionLaws)
open w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation (det_mem_and_map_1 two_sided_phase_product_identity residue_congr_mul has_value_at_add val_100 place_val_zero map_inv_of_mem)
open Fintype (card)

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ} (hgh : g ≤ h)
    (hx : Alg_102 g y x) : Alg_102 h y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans hgh, hb.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩, he⟩

private theorem ht_nonneg_2 (x : ℚ) : 0 ≤ ht x := by
  unfold ht
  positivity

private theorem arithmetic_scale_of_bound_le {X : AnalyticLocalSection} {g h e e' : ℕ} {J : ℝ} (hgh : g ≤ h) (he : e' ≤ e)
    (hX : X.ArithmeticScaleConditions g e J) : X.ArithmeticScaleConditions h e' J := by
  obtain ⟨hS, hT, h_loc_7240, hG⟩ := hX
  have blo_104 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) h_loc_7240.1
  have h_mem_609 : (g : ℝ) ≤ h := Nat.cast_le.2 hgh
  have lie_bracket_eq_zero_of_ne : (e' : ℝ) ≤ e := Nat.cast_le.2 he
  unfold AnalyticLocalSection.Pol_100 at hS
  refine ⟨?_, ⟨fun l => (hT.1 l).trans (mul_le_mul_of_nonneg_right h_mem_609 blo_104),
    fun i => (hT.2 i).trans (mul_le_mul_of_nonneg_right h_mem_609 blo_104)⟩,
    ⟨lie_bracket_eq_zero_of_ne.trans h_loc_7240.1, fun k => le_trans (mul_le_mul_of_nonneg_right lie_bracket_eq_zero_of_ne (ht_nonneg_2 _)) (h_loc_7240.2 k)⟩,
    fun f hf => hG f (alg_111 he hf)⟩
  exact ⟨hS.indep, hS.base, hS.top, hS.card_le.trans hgh, fun j => alg_111 hgh (hS.size.1 j),
    fun l => alg_111 hgh (hS.size.2.1 l), fun i => alg_111 hgh (hS.size.2.2 i)⟩

private theorem exists_nonsingular_evaluation_minor (expansion : arithmetic_field_extension_condition) (X : AnalyticLocalSection) {κ : Type} [Fintype κ]
    [DecidableEq κ] {v : κ → Derivation ℚ X.K X.K} (h0 : ∀ a, ∀ x ∈ X.κ, v a x = 0)
    (hli : LinearIndependent X.K v) :
    ∃ σ : κ → Fin X.s, (Matrix.of fun a k => v a (X.T (σ k))).det ≠ 0 := by
  classical
  set V : Matrix κ (Fin X.s) X.K := Matrix.of fun a j => v a (X.T j) with hV
  have height_bihomogeneous_le : LinearIndependent X.K V.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcj : ∀ j, ∑ a, c a * v a (X.T j) = 0 := fun j => by
      have := congrFun hc j
      simpa [hV, Matrix.row, Finset.sum_apply] using this
    have hE : (∑ a, c a • v a) = 0 := by
      have h_loc_23187 : ∀ x ∈ X.κ, (∑ a, c a • v a) x = 0 := fun x hx => by
        rw [w_arith.V.weighted_order_bound.is_surjective_mod_prime.valued_extension_condition_1.finite_derivation_apply]
        exact Finset.sum_eq_zero fun a _ => by rw [Derivation.smul_apply, h0 a x hx, smul_zero]
      rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩ _ h_loc_23187]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [w_arith.V.weighted_order_bound.is_surjective_mod_prime.valued_extension_condition_1.finite_derivation_apply]
      simp only [Derivation.smul_apply, smul_eq_mul]
      rw [hcj j, zero_smul]
    exact Fintype.linearIndependent_iff.1 hli c hE
  have hr : V.rank = card κ := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card height_bihomogeneous_le]
  obtain ⟨ι', p, hp, hlo_136, h_linIndep_29⟩ := exists_linearIndependent' X.K V.col
  have : Finite ι' := Finite.of_injective p hp
  let _ : Fintype ι' := Fintype.ofFinite ι'
  have hcard : card ι' = card κ := by
    rw [← finrank_span_eq_card h_linIndep_29, hlo_136, ← Matrix.rank_eq_finrank_span_cols, hr]
  let eq : κ ≃ ι' := (Fintype.equivOfCardEq hcard).symm
  refine ⟨p ∘ eq, ?_⟩
  have hunit := (Matrix.linearIndependent_cols_iff_isUnit
    (A := Matrix.of fun a k => v a (X.T ((p ∘ eq) k)))).1 (h_linIndep_29.comp eq eq.injective)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero

private def coordinate_transforms (X : AnalyticLocalSection) : Fin 3 → Fin X.s → X.K
  | 0, j => X.T j
  | 1, j => 1 + X.T j
  | 2, j => 1 + (X.T j)⁻¹

private def reciprocal_triple (X : AnalyticLocalSection) : Fin 3 → Fin X.s → X.K
  | 0, j => (X.T j)⁻¹
  | 1, j => (1 + X.T j)⁻¹
  | 2, j => -((X.T j)⁻¹ ^ 2) / (1 + (X.T j)⁻¹)

private theorem coordinate_transform_mem (X : AnalyticLocalSection) {g : ℕ} {Φ : Finset X.K} (hΦ : X.PrimePowerFiberScaling g Φ) (m : Fin 3)
    (j : Fin X.s) : coordinate_transforms X m j ∈ Φ := by
  match m with
  | 0 => exact (hΦ.2.2 j).1
  | 1 => exact (hΦ.2.2 j).2.1
  | 2 => exact (hΦ.2.2 j).2.2

private theorem coordinate_factor_ne_zero_2 (X : AnalyticLocalSection) {g : ℕ} {Φ : Finset X.K} (hΦ : X.PrimePowerFiberScaling g Φ) (m : Fin 3)
    (j : Fin X.s) : reciprocal_triple X m j ≠ 0 := by
  have h0 := hΦ.2.1 _ (hΦ.2.2 j).1
  have h1 := hΦ.2.1 _ (hΦ.2.2 j).2.1
  have h2 := hΦ.2.1 _ (hΦ.2.2 j).2.2
  match m with
  | 0 => exact inv_ne_zero h0
  | 1 => exact inv_ne_zero h1
  | 2 => exact div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero h0))) h2

private theorem log_deriv_coordinate_transform (X : AnalyticLocalSection) (d : Derivation ℚ X.K X.K) (m : Fin 3) (j : Fin X.s) :
    d (coordinate_transforms X m j) / coordinate_transforms X m j = reciprocal_triple X m j * d (X.T j) := by
  match m with
  | 0 => simp [coordinate_transforms, reciprocal_triple, div_eq_inv_mul]
  | 1 => simp [coordinate_transforms, reciprocal_triple, div_eq_inv_mul]
  | 2 =>
    simp only [coordinate_transforms, reciprocal_triple, map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv,
      smul_eq_mul]
    ring

private theorem derivation_minor_choice_bound (X : AnalyticLocalSection) {g : ℕ} {Φ : Finset X.K} (hΦ : X.PrimePowerFiberScaling g Φ) {κ : Type}
    [Fintype κ] [DecidableEq κ] {v : κ → Derivation ℚ X.K X.K} {σ : κ → Fin X.s}
    (hσ : (Matrix.of fun a k => v a (X.T (σ k))).det ≠ 0) (ch : κ → Fin 3) :
    der_108 v (fun k => coordinate_transforms X (ch k) (σ k)) ≠ 0 := by
  have hM : (Matrix.of fun a k => v a (coordinate_transforms X (ch k) (σ k)) / coordinate_transforms X (ch k) (σ k)) =
      Matrix.of fun a k => reciprocal_triple X (ch k) (σ k) * (Matrix.of fun a k => v a (X.T (σ k))) a k := by
    ext a k
    simp only [Matrix.of_apply]
    exact log_deriv_coordinate_transform X (v a) _ _
  rw [der_108, hM, Matrix.det_mul_row]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => coordinate_factor_ne_zero_2 X hΦ _ _) hσ

private theorem exists_transform_support (X : AnalyticLocalSection) (E : Finset Nat.Primes) (w : Option Nat.Primes) (j : Fin X.s)
    (h1 : X.z.val (1 + X.T j) = 1 + X.z.val (X.T j))
    (h2 : X.z.val (1 + (X.T j)⁻¹) = 1 + (X.z.val (X.T j))⁻¹) :
    ∃ m : Fin 3, X.parametrization_support_condition E w (coordinate_transforms X m j) := by
  rcases w with _ | q
  · exact ⟨0, fun q hq => by cases hq⟩
  · rcases w_arith.V.weighted_order_bound.is_surjective_mod_prime.valued_extension_condition_1.padic_norm_add_one_cases q (X.z.val (X.T j)) with h' | h' | h'
    · refine ⟨0, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [rational_place_norm, coordinate_transforms, h']
    · refine ⟨1, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [rational_place_norm, coordinate_transforms, h1, h']
    · refine ⟨2, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [rational_place_norm, coordinate_transforms, h2, h']

open Classical in
private def local_derivation_size (X : AnalyticLocalSection) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ]
    [DecidableEq κ] (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) (F : κ → Φ) : ℝ :=
  rational_place_norm w (if ∀ k, X.parametrization_support_condition E w (F k) then X.z.val (der_108 v fun k => (F k : X.K)) else 0)

open Classical in
private theorem local_derivation_bound_of_log_derivatives (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) (X : AnalyticLocalSection) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type}
    [Fintype κ] [DecidableEq κ] (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes)
    (hA : ∀ a, ∀ f ∈ Φ, v a f / f ∈ X.z.A) :
    X.local_derivation_bound_1 E Φ v w = ⨆ F : κ → Φ, local_derivation_size X E Φ v w F := by
  simp only [AnalyticLocalSection.local_derivation_bound_1, hilbert_growth_and_card_bound]
  refine iSup_congr fun F => ?_
  rw [exists_finsupp_finite_place_exponents.1, local_derivation_size]
  congr 1
  split_ifs with h
  · rw [der_108, det_mem_and_map_1 X.z (Matrix.of fun a k => v a (F k) / F k) (fun a k => hA a _ (F k).2),
      ← Matrix.det_transpose (Matrix.map _ _)]
    congr 1
    ext b a
    simp [h b, AnalyticLocalSection.row]
  · obtain ⟨b, hb⟩ := not_forall.1 h
    exact Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [hb]

private theorem rational_place_norm_nonnegative (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) (w : Option Nat.Primes) (x : ℚ) : 0 ≤ rational_place_norm w x := by
  rw [← exists_finsupp_finite_place_exponents.1]
  exact AbsoluteValue.nonneg _ _

private theorem rational_place_norm_mul_1 (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) (w : Option Nat.Primes) (x y : ℚ) :
    rational_place_norm w (x * y) = rational_place_norm w x * rational_place_norm w y := by
  rw [← exists_finsupp_finite_place_exponents.1, ← exists_finsupp_finite_place_exponents.1, ← exists_finsupp_finite_place_exponents.1, map_mul]

private theorem rational_place_norm_pos_of_ne_zero (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) (w : Option Nat.Primes) {x : ℚ} (hx : x ≠ 0) : 0 < rational_place_norm w x := by
  rw [← exists_finsupp_finite_place_exponents.1]
  exact (exists_alg_closed_valuation_extension w).pos hx

private theorem rational_place_norm_zero_1 (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) (w : Option Nat.Primes) : rational_place_norm w 0 = 0 := by
  rw [← exists_finsupp_finite_place_exponents.1]
  exact map_zero _

private theorem local_section_lift_bound (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) (expansion : arithmetic_field_extension_condition) {G G' : ℕ → ℕ}
    (h_le_5658 : Lift G G') (sizes : Pol_100.EquivariantRadialContraction G) (values : ded_100 G) (truncated_coefficient_linear_map : prime_absolute_value_condition_4 G) (X : AnalyticLocalSection)
    (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) (J : ℝ) (hX : X.ArithmeticScaleConditions g (G' g) J) (hΦ : X.PrimePowerFiberScaling g Φ)
    (wed_100 : X.SeparatedBasisData g v) :
    (∀ f : κ → X.K, (∀ k, f k ∈ Φ) → der_108 v f ∈ X.z.A) ∧
    (∀ w, 0 < X.local_derivation_bound_1 E Φ v w ∧ (∃ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.parametrization_support_condition E w (f k)) ∧ der_108 v f ≠ 0 ∧
        X.local_derivation_bound_1 E Φ v w = rational_place_norm w (X.z.val (der_108 v f))) ∧
      ∀ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.parametrization_support_condition E w (f k)) → rational_place_norm w (X.z.val (der_108 v f)) ≤
        X.local_derivation_bound_1 E Φ v w) ∧
    (Function.support fun w => Real.log (X.local_derivation_bound_1 E Φ v w)).Finite ∧ |X.compact_chart_density_gluing E Φ v| ≤ G' g * J := by
  classical
  have hG : Num_100 G := h_le_5658.1
  have blo_104 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) hX.2.2.1.1
  have hS : Sized_1 g X.toFieldWithFinitelyGeneratedSubfield X.y X.c X.w := hX.1
  have hsg : X.s ≤ g := by have := hS.card_le; omega
  have h_le_7361 : card κ ≤ X.s := (truncated_coefficient_linear_map X g κ v hX.1 wed_100).1
  let B : FinitelyIndexedField := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hS.indep }
  have hentry : ∀ a, ∀ f ∈ Φ, Alg_102 (G^[3] g) X.y (v a f / f) := by
    intro a f hf
    have eq_zero_of_rat_mul_integral : Alg_102 g X.y f := hΦ.1.2 f hf
    have hf1 : Alg_102 (G g) X.y f := alg_111 (hG.weight_lt_of_boundary_bound g).le eq_zero_of_rat_mul_integral
    have hd : Alg_102 (G g) X.y (v a f) := (truncated_coefficient_linear_map X g κ v hX.1 wed_100).2.1 a f eq_zero_of_rat_mul_integral
    have hi : Alg_102 (G (G g)) X.y f⁻¹ := (sizes.1 B (G g) f f hf1 hf1).2.2.2.1
    have hd' : Alg_102 (G (G g)) X.y (v a f) := alg_111 (hG.weight_lt_of_boundary_bound _).le hd
    rw [div_eq_mul_inv]
    exact (sizes.1 B (G (G g)) (v a f) f⁻¹ hd' hi).2.1
  have h_loc_18172 : ∀ f : κ → X.K, (∀ k, f k ∈ Φ) → Alg_102 (G^[4] g) X.y (der_108 v f) := fun f hf =>
    (sizes.2.1 B (G^[3] g) κ).2 (Matrix.of fun a k => v a (f k) / f k)
      ((h_le_7361.trans hsg).trans (hG.le_iterate_of_growth 3 g)) fun a k => hentry a (f k) (hf k)
  have h_iff_13 : ∀ x, ∀ i ≤ 99, Alg_102 (G^[i] g) X.y x → x ∈ X.z.A := fun x i hi hx =>
    hX.2.2.2 x (alg_111 (h_le_5658.le le_rfl hi) hx)
  have h_mem_611 : ∀ a, ∀ f ∈ Φ, v a f / f ∈ X.z.A := fun a f hf =>
    h_iff_13 _ 3 (by norm_num) (hentry a f hf)
  have h_loc_5613 : ∀ f : κ → X.K, (∀ k, f k ∈ Φ) → der_108 v f ∈ X.z.A := fun f hf =>
    h_iff_13 _ 4 (by norm_num) (h_loc_18172 f hf)
  have h_loc_23757 : G (G^[4] g) = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  have h_le_2285 : X.ArithmeticScaleConditions (G^[4] g) (G (G^[4] g)) J :=
    arithmetic_scale_of_bound_le (hG.le_iterate_of_growth 4 g) (h_le_5658.le (le_of_eq h_loc_23757) (by norm_num)) hX
  have com_102 := (values X (G^[4] g) J).2 h_le_2285
  have hT : ∀ j, X.z.val (1 + X.T j) = 1 + X.z.val (X.T j) ∧
      X.z.val (1 + (X.T j)⁻¹) = 1 + (X.z.val (X.T j))⁻¹ := fun j => by
    have h_mem_380 := X.mem.2.2 j
    have adj_101 : X.z.val (X.T j) ≠ 0 :=
      (com_102 _ (alg_111 (hG.le_iterate_of_growth 4 g) (hΦ.1.2 _ (hΦ.2.2 j).1))).1 (hΦ.2.1 _ (hΦ.2.2 j).1)
    obtain ⟨h_loc_1265, hiv⟩ := map_inv_of_mem X.z X.isLocal h_mem_380 adj_101
    refine ⟨by rw [has_value_at_add X.z X.z.A.one_mem h_mem_380, val_100], ?_⟩
    rw [has_value_at_add X.z X.z.A.one_mem h_loc_1265, val_100, hiv]
  obtain ⟨σ, hσ⟩ := exists_nonsingular_evaluation_minor expansion X wed_100.1 wed_100.2.1
  have hpos : ∀ w, ∃ F : κ → Φ, (∀ k, X.parametrization_support_condition E w (F k)) ∧
      X.z.val (der_108 v fun k => (F k : X.K)) ≠ 0 := fun w => by
    choose m hm using fun j => exists_transform_support X E w j (hT j).1 (hT j).2
    have hf : ∀ k, coordinate_transforms X (m (σ k)) (σ k) ∈ Φ := fun k => coordinate_transform_mem X hΦ _ _
    exact ⟨fun k => ⟨coordinate_transforms X (m (σ k)) (σ k), hf k⟩, fun k => hm _,
      (com_102 _ (h_loc_18172 _ hf)).1 (derivation_minor_choice_bound X hΦ hσ fun k => m (σ k))⟩
  have hvol := fun w => local_derivation_bound_of_log_derivatives exists_finsupp_finite_place_exponents X E Φ v w h_mem_611
  have hbdd : ∀ w, BddAbove (Set.range (local_derivation_size X E Φ v w)) := fun w => (Set.finite_range _).bddAbove
  have stable_subspace_of_commuting_span : ∀ w (F : κ → Φ), (∀ k, X.parametrization_support_condition E w (F k)) →
      local_derivation_size X E Φ v w F = rational_place_norm w (X.z.val (der_108 v fun k => (F k : X.K))) := fun w F h => by
    simp only [local_derivation_size, h, implies_true, ↓reduceIte]
  have hlocal : ∀ w, 0 < X.local_derivation_bound_1 E Φ v w ∧ ∃ F : κ → Φ, (∀ k, X.parametrization_support_condition E w (F k)) ∧
      X.z.val (der_108 v fun k => (F k : X.K)) ≠ 0 ∧
      X.local_derivation_bound_1 E Φ v w = rational_place_norm w (X.z.val (der_108 v fun k => (F k : X.K))) := fun w => by
    obtain ⟨F₀, hF₀, h_ne_zero_1210⟩ := hpos w
    have hlt : 0 < X.local_derivation_bound_1 E Φ v w := by
      rw [hvol w]
      exact lt_of_lt_of_le (by rw [stable_subspace_of_commuting_span w F₀ hF₀]; exact rational_place_norm_pos_of_ne_zero exists_finsupp_finite_place_exponents w h_ne_zero_1210) (le_ciSup (hbdd w) F₀)
    refine ⟨hlt, ?_⟩
    have : Nonempty (κ → Φ) := ⟨F₀⟩
    obtain ⟨F, hF⟩ := exists_eq_ciSup_of_finite (f := local_derivation_size X E Φ v w)
    have h_loc_15202 : X.local_derivation_bound_1 E Φ v w = local_derivation_size X E Φ v w F := by rw [hvol w, hF]
    have hFa : ∀ k, X.parametrization_support_condition E w (F k) := by
      by_contra hn
      have h0 : local_derivation_size X E Φ v w F = 0 := by simp only [local_derivation_size, hn, ↓reduceIte, rational_place_norm_zero_1 exists_finsupp_finite_place_exponents]
      rw [h_loc_15202, h0] at hlt
      exact lt_irrefl _ hlt
    refine ⟨F, hFa, fun h0 => ?_, by rw [h_loc_15202, stable_subspace_of_commuting_span w F hFa]⟩
    rw [h_loc_15202, stable_subspace_of_commuting_span w F hFa, h0, rational_place_norm_zero_1 exists_finsupp_finite_place_exponents] at hlt
    exact lt_irrefl _ hlt
  have h_exists_153 : ∀ w, 0 < X.local_derivation_bound_1 E Φ v w ∧ (∃ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.parametrization_support_condition E w (f k)) ∧
      der_108 v f ≠ 0 ∧ X.local_derivation_bound_1 E Φ v w = rational_place_norm w (X.z.val (der_108 v f))) ∧
      ∀ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.parametrization_support_condition E w (f k)) → rational_place_norm w (X.z.val (der_108 v f)) ≤
        X.local_derivation_bound_1 E Φ v w := fun w => by
    obtain ⟨hlt, F, hFa, hF0, h_loc_15202⟩ := hlocal w
    refine ⟨hlt, ⟨fun k => F k, fun k => ⟨(F k).2, hFa k⟩, fun h0 => hF0 (by rw [h0, place_val_zero]), h_loc_15202⟩, ?_⟩
    intro f hf
    rw [hvol w]
    refine le_ciSup_of_le (hbdd w) (fun k => ⟨f k, (hf k).1⟩) ?_
    rw [stable_subspace_of_commuting_span w _ fun k => (hf k).2]
  let N : Finset (κ → Φ) := Finset.univ.filter fun F => X.z.val (der_108 v fun k => (F k : X.K)) ≠ 0
  obtain ⟨hfin, hsum, hbound⟩ := w_arith.V.weighted_order_bound.is_surjective_mod_prime.valued_extension_condition_1.finite_family_product_estimate N
    (fun w => X.local_derivation_bound_1 E Φ v w) (fun _ => 1) (fun w => X.local_derivation_bound_1 E Φ v w)
    (fun F w => rational_place_norm w (X.z.val (der_108 v fun k => (F k : X.K))))
    (fun F => 2 * ht (X.z.val (der_108 v fun k => (F k : X.K))))
    (fun w => (one_mul _).symm) (fun _ => one_pos) (fun w => (hlocal w).1)
    (fun w => by
      obtain ⟨-, F, -, hF0, h_loc_15202⟩ := hlocal w
      exact ⟨F, Finset.mem_filter.2 ⟨Finset.mem_univ _, hF0⟩, h_loc_15202⟩)
    (by simp) (by simp)
    (fun F hF => (exists_finsupp_finite_place_exponents.2.2 _ (Finset.mem_filter.1 hF).2).1)
    (fun F hF => (exists_finsupp_finite_place_exponents.2.2 _ (Finset.mem_filter.1 hF).2).2.2)
  refine ⟨h_loc_5613, h_exists_153, hfin, ?_⟩
  have hx : card (κ → Φ) ≤ G^[1] g := by
    rw [Fintype.card_fun, Fintype.card_coe]
    exact hG.pow_le_span_bounded_monomials (i := 0) hΦ.1.1 (h_le_7361.trans hsg)
  have h2 : 2 ≤ G^[5] g := by have := hG.add_le_iterate_succ_of_le_iterate_2 5 g; omega
  have height_bound_prod : card (κ → Φ) * (2 * G^[5] g) ≤ G' g :=
    h_le_5658.le (hG.mat_101 (i := 6) (hG.up hx (by norm_num)) (hG.mat_101 (i := 5) h2 le_rfl)) (by norm_num)
  have h_loc_19600 : ∀ F ∈ N, 2 * ht (X.z.val (der_108 v fun k => (F k : X.K))) ≤ 2 * ((G^[5] g : ℕ) * J) := by
    intro F _
    have := (com_102 _ (h_loc_18172 _ fun k => (F k).2)).2.1
    rw [h_loc_23757] at this
    linarith
  calc |X.compact_chart_density_gluing E Φ v| = |∑ᶠ w, Real.log (X.local_derivation_bound_1 E Φ v w)| := rfl
    _ ≤ ∑ F ∈ N, 2 * ht (X.z.val (der_108 v fun k => (F k : X.K))) := hbound
    _ ≤ ∑ F ∈ N, 2 * ((G^[5] g : ℕ) * J) := Finset.sum_le_sum h_loc_19600
    _ = N.card * (2 * ((G^[5] g : ℕ) * J)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ card (κ → Φ) * (2 * ((G^[5] g : ℕ) * J)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_le_univ N)
    _ = ((card (κ → Φ) * (2 * G^[5] g) : ℕ) : ℝ) * J := by push_cast; ring
    _ ≤ G' g * J := mul_le_mul_of_nonneg_right (by exact_mod_cast height_bound_prod) blo_104

private theorem derivation_change_of_basis {K : Type} [Field K] [CharZero K] {κ κ' : Type} [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ'] (u : κ' → Derivation ℚ K K) (v : κ → Derivation ℚ K K) (e : κ' ≃ κ)
    (C : κ' → κ → K) (hC : ∀ a', ∑ a, C a' a • v a = u a') (f : κ' → K) :
    der_108 u f = (Matrix.of fun a' b' => C a' (e b')).det * der_108 v (f ∘ e.symm) := by
  have hM : (Matrix.of fun a' i => u a' (f i) / f i) =
      (Matrix.of fun a' b' => C a' (e b')) * Matrix.of fun b' i => v (e b') (f i) / f i := by
    ext a' i
    simp only [Matrix.of_apply, Matrix.mul_apply]
    rw [← hC a', w_arith.V.weighted_order_bound.is_surjective_mod_prime.valued_extension_condition_1.finite_derivation_apply, Finset.sum_div]
    refine (Fintype.sum_equiv e _ _ fun b' => ?_).symm
    rw [Derivation.smul_apply, smul_eq_mul]
    ring
  have hN : (Matrix.of fun b' i => v (e b') (f i) / f i).det = der_108 v (f ∘ e.symm) := by
    rw [der_108, ← Matrix.det_submatrix_equiv_self e.symm (Matrix.of fun b' i => v (e b') (f i) / f i)]
    congr 1
    ext a k
    simp
  rw [der_108, hM, Matrix.det_mul, hN]

private theorem valuation_bound_linear_combination (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) (expansion : arithmetic_field_extension_condition) {G G' : ℕ → ℕ}
    (h_le_5658 : Lift G G') (sizes : Pol_100.EquivariantRadialContraction G) (values : ded_100 G) (truncated_coefficient_linear_map : prime_absolute_value_condition_4 G) (X : AnalyticLocalSection)
    (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] (v : κ → Derivation ℚ X.K X.K) (u : κ' → Derivation ℚ X.K X.K) (J : ℝ)
    (hX : X.ArithmeticScaleConditions g (G' g) J) (hΦ : X.PrimePowerFiberScaling g Φ) (wed_100 : X.SeparatedBasisData g v) (hu : X.SeparatedBasisData g u)
    (hlo_136 : Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range v)) :
    X.compact_chart_density_gluing E Φ u ≤ X.compact_chart_density_gluing E Φ v := by
  classical
  obtain ⟨hAv, h_loc_24748, h_loc_12530, -⟩ := local_section_lift_bound exists_finsupp_finite_place_exponents expansion h_le_5658 sizes values truncated_coefficient_linear_map X E Φ g v J hX hΦ wed_100
  obtain ⟨-, h_loc_4062, h_arg_9028, -⟩ := local_section_lift_bound exists_finsupp_finite_place_exponents expansion h_le_5658 sizes values truncated_coefficient_linear_map X E Φ g u J hX hΦ hu
  have hcard : card κ' = card κ := by
    have h := congrArg (fun W : Submodule X.K (Derivation ℚ X.K X.K) => finrank X.K W) hlo_136
    simp only [finrank_span_eq_card hu.2.1, finrank_span_eq_card wed_100.2.1] at h
    exact h
  let e : κ' ≃ κ := Fintype.equivOfCardEq hcard
  have hmem : ∀ a', ∃ c : κ → X.K, ∑ a, c a • v a = u a' := fun a' =>
    (Submodule.mem_span_range_iff_exists_fun X.K).1 (hlo_136 ▸ Submodule.subset_span ⟨a', rfl⟩)
  choose C hC using hmem
  have h_loc_8349 : ∀ a' a, Alg_102 (G g) X.y (C a' a) := fun a' =>
    (truncated_coefficient_linear_map X g κ v hX.1 wed_100).2.2.1 (C a') fun i => by rw [hC a']; exact hu.2.2 a' i
  have hCA : ∀ a' a, C a' a ∈ X.z.A := fun a' a =>
    hX.2.2.2 _ (alg_111 (h_le_5658.le (i := 1) le_rfl (by norm_num)) (h_loc_8349 a' a))
  have h_loc_3858 := two_sided_phase_product_identity X.z (Matrix.of fun a' b' => C a' (e b')) fun a' b' => hCA a' (e b')
  set c : ℚ := X.z.val (Matrix.of fun a' b' => C a' (e b')).det with hc
  have hlocal : ∀ w, X.local_derivation_bound_1 E Φ u w ≤ rational_place_norm w c * X.local_derivation_bound_1 E Φ v w ∧ c ≠ 0 := fun w => by
    obtain ⟨hlt, ⟨f, hf, -, hfv⟩, -⟩ := h_loc_4062 w
    have hfe : ∀ k, (f ∘ e.symm) k ∈ Φ ∧ X.parametrization_support_condition E w ((f ∘ e.symm) k) := fun k => hf (e.symm k)
    have com_102 : X.z.val (der_108 u f) = c * X.z.val (der_108 v (f ∘ e.symm)) := by
      rw [derivation_change_of_basis u v e C hC f, residue_congr_mul X.z h_loc_3858 (hAv _ fun k => (hfe k).1)]
    refine ⟨?_, fun h0 => ?_⟩
    · rw [hfv, com_102, rational_place_norm_mul_1 exists_finsupp_finite_place_exponents]
      exact mul_le_mul_of_nonneg_left ((h_loc_24748 w).2.2 _ hfe) (rational_place_norm_nonnegative exists_finsupp_finite_place_exponents w c)
    · rw [hfv, com_102, h0, zero_mul, rational_place_norm_zero_1 exists_finsupp_finite_place_exponents] at hlt
      exact lt_irrefl _ hlt
  have hc0 : c ≠ 0 := (hlocal none).2
  obtain ⟨h_loc_24439, h_le_7693, -⟩ := exists_finsupp_finite_place_exponents.2.2 c hc0
  have hle : (fun w => Real.log (X.local_derivation_bound_1 E Φ u w)) ≤
      fun w => Real.log (rational_place_norm w c) + Real.log (X.local_derivation_bound_1 E Φ v w) := fun w => by
    dsimp only
    rw [← Real.log_mul (rational_place_norm_pos_of_ne_zero exists_finsupp_finite_place_exponents w hc0).ne' (h_loc_24748 w).1.ne']
    exact Real.log_le_log (h_loc_4062 w).1 (hlocal w).1
  calc X.compact_chart_density_gluing E Φ u = ∑ᶠ w, Real.log (X.local_derivation_bound_1 E Φ u w) := rfl
    _ ≤ ∑ᶠ w, (Real.log (rational_place_norm w c) + Real.log (X.local_derivation_bound_1 E Φ v w)) :=
        finsum_le_finsum h_arg_9028 ((h_loc_24439.union h_loc_12530).subset (Function.support_add _ _)) hle
    _ = ∑ᶠ w, Real.log (rational_place_norm w c) + ∑ᶠ w, Real.log (X.local_derivation_bound_1 E Φ v w) := finsum_add_distrib h_loc_24439 h_loc_12530
    _ = X.compact_chart_density_gluing E Φ v := by rw [h_le_7693, zero_add]; rfl

theorem prime_absolute_value_principle : local_jacobian_bounds_of_derivation_data := by
  intro exists_finsupp_finite_place_exponents expansion G G' h_le_5658 sizes values truncated_coefficient_linear_map X E Φ g κ _ _ v J hX hΦ wed_100
  obtain ⟨-, h1, h2, h3⟩ := local_section_lift_bound exists_finsupp_finite_place_exponents expansion h_le_5658 sizes values truncated_coefficient_linear_map X E Φ g v J hX hΦ wed_100
  refine ⟨h1, h2, h3, fun κ' _ _ v' hv' hlo_136 => le_antisymm ?_ ?_⟩
  · exact valuation_bound_linear_combination exists_finsupp_finite_place_exponents expansion h_le_5658 sizes values truncated_coefficient_linear_map X E Φ g v v' J hX hΦ wed_100 hv' hlo_136
  · exact valuation_bound_linear_combination exists_finsupp_finite_place_exponents expansion h_le_5658 sizes values truncated_coefficient_linear_map X E Φ g v' v J hX hΦ hv' wed_100 hlo_136.symm

end w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime
