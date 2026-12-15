module
public import P.ExistsJointModularModel_M48907

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.MatrixImplicationChain.derivation_place_condition
open Module AbcStatement_1 Filter Matrix w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion w_arith.V.weighted_order_bound.is_surjective_mod_prime

section Algebra
variable {K : Type} [Field K] [CharZero K] {r : ℕ}

def derivation_matrix (v : Fin r → Derivation ℚ K K) (f : Fin r → K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun a k => v a (f k) / f k

def exists_dual_coordinate_expansion (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (a : Fin r) : Derivation ℚ K K :=
  ∑ b, (derivation_matrix v f)⁻¹ a b • v b

theorem derivation_matrix_update_2 (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (a : Fin r) (g : K) :
    derivation_matrix v (Function.update f a g) = (derivation_matrix v f).updateCol a fun b => v b g / g := by
  ext b k
  by_cases h : k = a
  · subst h; simp [derivation_matrix, Matrix.updateCol_apply]
  · simp [derivation_matrix, Matrix.updateCol_apply, Function.update_apply, h]

theorem derivation_aeval_eq_aeval_pderiv (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (a : Fin r) (g : K) :
    exists_dual_coordinate_expansion v f a g = ∑ b, (derivation_matrix v f)⁻¹ a b * v b g := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K))
    (fun b => (derivation_matrix v f)⁻¹ a b • v b) Finset.univ) g
  simpa [exists_dual_coordinate_expansion, Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply] using h

theorem derivation_mul_det_eq_update (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (hf : (derivation_matrix v f).det ≠ 0) (a : Fin r)
    {g : K} (hg : g ≠ 0) :
    exists_dual_coordinate_expansion v f a g * (derivation_matrix v f).det = g * (derivation_matrix v (Function.update f a g)).det := by
  have hc : ((derivation_matrix v f)⁻¹ *ᵥ fun b => v b g / g) a =
      ((derivation_matrix v f).det)⁻¹ * (derivation_matrix v (Function.update f a g)).det := by
    rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, derivation_matrix_update_2]
    simp [Matrix.cramer_apply, Ring.inverse_eq_inv']
  have hs : ∑ b, (derivation_matrix v f)⁻¹ a b * v b g = g * ((derivation_matrix v f)⁻¹ *ᵥ fun b => v b g / g) a := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    field_simp
  rw [derivation_aeval_eq_aeval_pderiv, hs, hc]
  field_simp


theorem iterated_derivation_eq_head_tail (D : Fin r → Derivation ℚ K K) {m : ℕ} (a : Fin (m + 1) → Fin r) (y : K) :
    exists_eventual_affine_exponent (D ∘ a) y = D (a 0) (exists_eventual_affine_exponent (D ∘ Fin.tail a) y) := by
  simp [exists_eventual_affine_exponent, List.ofFn_succ, Function.comp_def, Fin.tail]

theorem empty_derivation_word (D : Fin r → Derivation ℚ K K) (a : Fin 0 → Fin r) (y : K) : exists_eventual_affine_exponent (D ∘ a) y = y := by
  simp [exists_eventual_affine_exponent]

theorem linear_exponent_bound (D : Fin r → Derivation ℚ K K) (φ : K → ℝ) (hφ : ∀ z, 0 ≤ φ z) {e : ℝ} (he : 1 ≤ e)
    {x : K} (hx : φ x ≤ 1) {m : ℕ}
    (exists_square_parameter_configuration : ∀ j < m, ∀ (a : Fin j → Fin r) (b : Fin r),
      φ (D b (exists_eventual_affine_exponent (D ∘ a) x)) ≤ e * max 1 (φ (exists_eventual_affine_exponent (D ∘ a) x)) ^ 2) :
    ∀ j ≤ m, ∀ a : Fin j → Fin r, φ (exists_eventual_affine_exponent (D ∘ a) x) * e ≤ e ^ 2 ^ j := by
  intro j
  induction j with
  | zero =>
    intro _ a
    rw [empty_derivation_word, pow_zero, pow_one]
    exact mul_le_of_le_one_left (by linarith) hx
  | succ j ih =>
    intro hj a
    rw [iterated_derivation_eq_head_tail]
    have h1 := exists_square_parameter_configuration j (by omega) (Fin.tail a) (a 0)
    have h2 := ih (by omega) (Fin.tail a)
    have ht := hφ (exists_eventual_affine_exponent (D ∘ Fin.tail a) x)
    have h3 : e * max 1 (φ (exists_eventual_affine_exponent (D ∘ Fin.tail a) x)) ≤ e ^ 2 ^ j := by
      rw [mul_max_of_nonneg _ _ (by linarith), mul_one]
      exact max_le (le_self_pow₀ he (by positivity)) (by linarith [mul_comm (φ (exists_eventual_affine_exponent (D ∘ Fin.tail a) x)) e])
    calc φ (D (a 0) (exists_eventual_affine_exponent (D ∘ Fin.tail a) x)) * e
        ≤ e * max 1 (φ (exists_eventual_affine_exponent (D ∘ Fin.tail a) x)) ^ 2 * e := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = (e * max 1 (φ (exists_eventual_affine_exponent (D ∘ Fin.tail a) x))) ^ 2 := by ring
      _ ≤ (e ^ 2 ^ j) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by linarith) (le_max_of_le_left zero_le_one)) h3 2
      _ = e ^ 2 ^ (j + 1) := by rw [← pow_mul, pow_succ]

end Algebra

theorem valuation_one_add_eq_one {q : Nat.Primes} (hna : IsNonarchimedean (exists_alg_closed_valuation_extension (some q))) {s : ℚ}
    (hs : exists_alg_closed_valuation_extension (some q) s < 1) : exists_alg_closed_valuation_extension (some q) (1 + s) = 1 := by
  have h := IsNonarchimedean.add_eq_max_of_ne (f := exists_alg_closed_valuation_extension (some q)) (hna := hna)
    (f_neg := fun z => AbsoluteValue.map_neg _ z) (a := 1) (b := s) (by rw [map_one]; exact hs.ne')
  rw [h, map_one]
  exact max_eq_left hs.le

theorem derivative_place_norm_bound {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) (i : ℕ) (w : Option Nat.Primes)
    (Φ' : Finset X.K) (D : Derivation ℚ X.K X.K) (V V' : ℝ) (hV' : 0 ≤ V')
    (hlo_102 : ∀ g ∈ Φ', X.parametrization_support_condition i w g →
      exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (X.ι (D g))) * V ≤ exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (X.ι g)) * V')
    (y : X.K) (hmem : y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ'))
    (h0 : 𝒮.𝔸.val i 0 = 0) (hm1 : 𝒮.𝔸.val i (-1) = -1)
    (hy1 : 𝒮.𝔸.val i (X.ι (1 + y)) = 1 + 𝒮.𝔸.val i (X.ι y))
    (hy2 : 𝒮.𝔸.val i (X.ι (1 + y⁻¹)) = 1 + (𝒮.𝔸.val i (X.ι y))⁻¹)
    (h_loc_18248 : y ≠ 0 → 𝒮.𝔸.val i (X.ι (D y)) = -(𝒮.𝔸.val i (X.ι y)) ^ 2 * 𝒮.𝔸.val i (X.ι (D (1 + y⁻¹)))) :
    exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (X.ι (D y))) * V ≤ max 1 (exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (X.ι y))) ^ 2 * V' := by
  obtain ⟨t, ht⟩ : ∃ t, 𝒮.𝔸.val i (X.ι y) = t := ⟨_, rfl⟩
  rw [ht] at hy1 hy2 h_loc_18248 ⊢
  have hM : 1 ≤ max 1 (exists_alg_closed_valuation_extension w t) := le_max_left _ _
  have h_loc_6215 : exists_alg_closed_valuation_extension w t ≤ max 1 (exists_alg_closed_valuation_extension w t) := le_max_right _ _
  have hM2 : max 1 (exists_alg_closed_valuation_extension w t) ≤ max 1 (exists_alg_closed_valuation_extension w t) ^ 2 := by nlinarith
  by_cases hy : y = 0
  · have hD : D y = 0 := by rw [hy, map_zero]
    rw [hD, map_zero, h0, map_zero, zero_mul]
    exact mul_nonneg (by positivity) hV'
  obtain ⟨hyΦ, h_arg_8297, h2Φ⟩ := hmem hy
  have h_loc_9107 : y = -1 → t = -1 := fun h => by rw [← ht, h, map_neg, map_one, hm1]
  by_cases hw : ∃ q, w = some q ∧ q ∉ 𝒮.E i
  · obtain ⟨q, rfl, hq⟩ := hw
    have hna := exists_finsupp_finite_place_exponents.2.1 q
    have h_loc_22965 : ∀ g, exists_alg_closed_valuation_extension (some q) (𝒮.𝔸.val i (X.ι g)) = 1 → X.parametrization_support_condition i (some q) g := by
      intro g h q' hq' _
      cases hq'
      rw [← exists_finsupp_finite_place_exponents.1]
      exact h
    rcases lt_trichotomy (exists_alg_closed_valuation_extension (some q) t) 1 with hlt | heq | hgt
    · have hne1 : 1 + y ≠ 0 := by
        intro h
        have h' := h_loc_9107 (by linear_combination h)
        rw [h', AbsoluteValue.map_neg, map_one] at hlt
        exact lt_irrefl _ hlt
      have hg : exists_alg_closed_valuation_extension (some q) (𝒮.𝔸.val i (X.ι (1 + y))) = 1 := by
        rw [hy1]; exact valuation_one_add_eq_one hna hlt
      have hk := hlo_102 (1 + y) (h_arg_8297 hne1) (h_loc_22965 _ hg)
      have hD : D (1 + y) = D y := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
      rw [hD, hg, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have hk := hlo_102 y hyΦ (h_loc_22965 _ (by rw [ht]; exact heq))
      rw [ht, heq, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have exc_101 : t ≠ 0 := by
        intro h; rw [h, map_zero] at hgt; linarith
      have hne1 : 1 + y⁻¹ ≠ 0 := by
        intro h
        have hy' : y = -1 := by
          have : y⁻¹ = -1 := by linear_combination h
          rw [← inv_inv y, this, inv_neg, inv_one]
        rw [h_loc_9107 hy', AbsoluteValue.map_neg, map_one] at hgt
        exact lt_irrefl _ hgt
      have hinv : exists_alg_closed_valuation_extension (some q) t⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have hg : exists_alg_closed_valuation_extension (some q) (𝒮.𝔸.val i (X.ι (1 + y⁻¹))) = 1 := by
        rw [hy2]; exact valuation_one_add_eq_one hna hinv
      have hk := hlo_102 (1 + y⁻¹) (h2Φ hne1) (h_loc_22965 _ hg)
      rw [hg, one_mul] at hk
      rw [h_loc_18248 hy, map_mul, AbsoluteValue.map_neg, map_pow, max_eq_right hgt.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
  · have hk := hlo_102 y hyΦ (fun q hq h_loc_22238 => absurd ⟨q, hq, h_loc_22238⟩ hw)
    rw [ht] at hk
    calc _ ≤ exists_alg_closed_valuation_extension w t * V' := hk
      _ ≤ _ := mul_le_mul_of_nonneg_right (h_loc_6215.trans hM2) hV'


theorem _root_.w_arith.V.weighted_order_bound.MatrixImplicationChain.polynomial_degree_bound_holds_3 : polynomial_support_of_lift := by
  intro values exists_finsupp_finite_place_exponents prime_absolute_value_condition_5 𝒮 X Φ S r m v hΦ wed_100
  classical
  obtain ⟨hq, hneg, hinv, -, -, -, -, dif_105⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  let P : Finset (Fin r → X.K) := Fintype.piFinset fun _ => Φ
  let Y : Finset X.K := P.biUnion fun f => (Finset.range m).biUnion fun j =>
    (Finset.univ : Finset (Fin j → Fin r)).biUnion fun a => S.image fun x => exists_eventual_affine_exponent (exists_dual_coordinate_expansion v f ∘ a) x
  let Φ' : Finset X.K := Φ ∪ (Y.biUnion fun y => {y, 1 + y, y⁻¹, 1 + y⁻¹}).filter (· ≠ 0)
  let P' : Finset (Fin r → X.K) := Fintype.piFinset fun _ => Φ'
  have hsub : Φ ⊆ Φ' := Finset.subset_union_left
  have h_ne_zero_309 : ∀ g ∈ Φ', g ≠ 0 := by
    intro g hg
    rcases Finset.mem_union.1 hg with h | h
    · exact hΦ.1 g h
    · exact (Finset.mem_filter.1 h).2
  have h_mem_620 : ∀ y ∈ Y, y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ') := by
    intro y hy hy0
    refine ⟨?_, fun h => ?_, fun h => ?_⟩ <;>
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨y, hy, by simp⟩, by assumption⟩)
  have h_lt_323 : ∀ f ∈ P, ∀ j < m, ∀ (a : Fin j → Fin r), ∀ x ∈ S, exists_eventual_affine_exponent (exists_dual_coordinate_expansion v f ∘ a) x ∈ Y :=
    fun f hf j hj a x hx => Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj,
      Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩⟩⟩
  refine ⟨Φ', fun f => (derivation_matrix v f)⁻¹,
    ⟨h_ne_zero_309, fun k => ⟨hsub (hΦ.2 k).1, hsub (hΦ.2 k).2.1, hsub (hΦ.2 k).2.2⟩⟩, hsub, ?_⟩
  have hvol := (prime_absolute_value_condition_5 𝒮 X Φ (Fin r) v r v hΦ wed_100 wed_100 rfl).1
  have e0 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := by
    filter_upwards [hq 0] with i h
    simpa using h
  have h_loc_11890 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (-1) = -1 := by
    filter_upwards [hq (-1)] with i h
    simpa using h
  have h_mem_1408 : ∀ᶠ i in 𝒮.U, ∀ f ∈ P', 𝒮.𝔸.val i (X.ι (derivation_matrix v f).det) =
      ((Matrix.of fun b a => X.ι (v a (f b) / f b)).map (𝒮.𝔸.val i)).det := by
    rw [Filter.eventually_all_finset]
    intro f _
    have hι : X.ι (derivation_matrix v f).det = (Matrix.of fun b a => X.ι (v a (f b) / f b)).det := by
      rw [RingHom.map_det, ← Matrix.det_transpose]
      congr 1
    rw [hι]
    exact dif_105 (Fin r) _
  have h_mem_2045 : ∀ᶠ i in 𝒮.U, ∀ f ∈ P, ∀ a : Fin r, ∀ g ∈ Φ',
      𝒮.𝔸.val i (X.ι (exists_dual_coordinate_expansion v f a g) * X.ι (derivation_matrix v f).det) =
        𝒮.𝔸.val i (X.ι (exists_dual_coordinate_expansion v f a g)) * 𝒮.𝔸.val i (X.ι (derivation_matrix v f).det) ∧
      𝒮.𝔸.val i (X.ι g * X.ι (derivation_matrix v (Function.update f a g)).det) =
        𝒮.𝔸.val i (X.ι g) * 𝒮.𝔸.val i (X.ι (derivation_matrix v (Function.update f a g)).det) := by
    rw [Filter.eventually_all_finset]
    intro f _
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all_finset]
    intro g _
    exact (𝒮.𝔸.val_mul _ _).and (𝒮.𝔸.val_mul _ _)
  have specialize_coefficients : ∀ᶠ i in 𝒮.U, ∀ y ∈ Y, 𝒮.𝔸.val i (X.ι (1 + y)) = 1 + 𝒮.𝔸.val i (X.ι y) ∧
      𝒮.𝔸.val i (X.ι (1 + y⁻¹)) = 1 + (𝒮.𝔸.val i (X.ι y))⁻¹ := by
    rw [Filter.eventually_all_finset]
    intro y _
    filter_upwards [𝒮.𝔸.val_add 1 (X.ι y), 𝒮.𝔸.val_add 1 (X.ι y)⁻¹, hinv (X.ι y), 𝒮.𝔸.val_one]
      with i h1 h2 h3 h4
    simp only [map_add, map_one, map_inv₀]
    exact ⟨by rw [h1, h4], by rw [h2, h3, h4]⟩
  have lie_derivation_defects : ∀ᶠ i in 𝒮.U, ∀ f ∈ P, ∀ a : Fin r, ∀ y ∈ Y,
      𝒮.𝔸.val i (-(X.ι y) ^ 2 * X.ι (exists_dual_coordinate_expansion v f a (1 + y⁻¹))) =
        -(𝒮.𝔸.val i (X.ι y)) ^ 2 * 𝒮.𝔸.val i (X.ι (exists_dual_coordinate_expansion v f a (1 + y⁻¹))) := by
    rw [Filter.eventually_all_finset]
    intro f _
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all_finset]
    intro y _
    filter_upwards [𝒮.𝔸.val_mul (-(X.ι y) ^ 2) (X.ι (exists_dual_coordinate_expansion v f a (1 + y⁻¹))), hneg ((X.ι y) ^ 2),
      𝒮.𝔸.val_mul (X.ι y) (X.ι y)] with i h1 h2 h3
    rw [h1, h2, sq (X.ι y), h3]
    ring
  filter_upwards [hvol, e0, h_loc_11890, h_mem_1408, h_mem_2045, specialize_coefficients, lie_derivation_defects] with i hvol e0 h_loc_11890 h_mem_1408 h_mem_2045 specialize_coefficients lie_derivation_defects
  intro w
  obtain ⟨V, h_mem_425⟩ : ∃ V, hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X v) i w) = V := ⟨_, rfl⟩
  obtain ⟨V', h_arg_4196⟩ : ∃ V', hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ' (derivation_coordinates X v) i w) = V' := ⟨_, rfl⟩
  have hV : 0 < V := h_mem_425 ▸ hvol.1 w
  have height_bihomogeneous_le : ∀ (Ψ : Finset X.K) (f : Fin r → Ψ), (∀ k, X.parametrization_support_condition i w (f k)) →
      (Matrix.of fun b a => exists_complementary_rank_minor X Ψ (derivation_coordinates X v) i w (f b) a) =
        (Matrix.of fun b a => X.ι (v a (f b) / f b)).map (𝒮.𝔸.val i) := by
    intro Ψ f hf
    ext b a
    simp [exists_complementary_rank_minor, hf b, derivation_coordinates]
  have eva_108 : Nonempty (Fin r → Φ) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X v) i w) = 0 := Real.iSup_of_isEmpty _
    rw [h_mem_425] at h0
    linarith
  obtain ⟨pair_eq_code_of_equality, eq_zero_of_rat_mul_integral⟩ := exists_eq_ciSup_of_finite
    (f := fun f : Fin r → Φ => exists_alg_closed_valuation_extension w (Matrix.of fun b a => exists_complementary_rank_minor X Φ (derivation_coordinates X v) i w (f b) a).det)
  have h_loc_6604 : exists_alg_closed_valuation_extension w (Matrix.of fun b a => exists_complementary_rank_minor X Φ (derivation_coordinates X v) i w (pair_eq_code_of_equality b) a).det = V := by
    rw [← h_mem_425]; exact eq_zero_of_rat_mul_integral
  have h_loc_7116 : ∀ k, X.parametrization_support_condition i w (pair_eq_code_of_equality k) := by
    intro k
    by_contra hk
    have h0 : (Matrix.of fun b a => exists_complementary_rank_minor X Φ (derivation_coordinates X v) i w (pair_eq_code_of_equality b) a).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero k fun a => by simp [exists_complementary_rank_minor, hk]
    rw [h0, map_zero] at h_loc_6604
    linarith
  let fixed_subfield : Fin r → X.K := fun k => pair_eq_code_of_equality k
  have h_mem_2047 : fixed_subfield ∈ P := Fintype.mem_piFinset.2 fun k => (pair_eq_code_of_equality k).2
  have h_mem_1958 : fixed_subfield ∈ P' := Fintype.mem_piFinset.2 fun k => hsub (pair_eq_code_of_equality k).2
  have h_loc_2247 : exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (X.ι (derivation_matrix v fixed_subfield).det)) = V := by
    rw [h_mem_1408 fixed_subfield h_mem_1958, ← h_loc_6604, height_bihomogeneous_le Φ pair_eq_code_of_equality h_loc_7116]
  have h_loc_6136 : (derivation_matrix v fixed_subfield).det ≠ 0 := by
    intro h
    rw [h, map_zero, e0, map_zero] at h_loc_2247
    linarith
  have hle : ∀ f ∈ P', (∀ k, X.parametrization_support_condition i w (f k)) → exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (X.ι (derivation_matrix v f).det)) ≤ V' := by
    intro f hf period_pairing_add_left_1
    have h_inj_122 : ∀ k, f k ∈ Φ' := Fintype.mem_piFinset.1 hf
    let f' : Fin r → Φ' := fun k => ⟨f k, h_inj_122 k⟩
    rw [h_mem_1408 f hf, ← height_bihomogeneous_le Φ' f' period_pairing_add_left_1, ← h_arg_4196]
    exact le_ciSup (f := fun f : Fin r → Φ' => exists_alg_closed_valuation_extension w (Matrix.of fun b a => exists_complementary_rank_minor X Φ' (derivation_coordinates X v) i w (f b) a).det)
      (Set.finite_range _).bddAbove f'
  have h_le_4700 : V ≤ V' := by
    rw [← h_loc_2247]; exact hle fixed_subfield h_mem_1958 h_loc_7116
  refine ⟨fixed_subfield, fun k => ⟨(pair_eq_code_of_equality k).2, h_loc_7116 k⟩, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h_loc_6136), ?_⟩
  intro x hx hx1 a
  have hlo_102 : ∀ b : Fin r, ∀ g ∈ Φ', X.parametrization_support_condition i w g →
      exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (X.ι (exists_dual_coordinate_expansion v fixed_subfield b g))) * V ≤ exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (X.ι g)) * V' := by
    intro b g hg hga
    have local_valuation_transfer_of_variable_family := congrArg (fun z => exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (X.ι z))) (derivation_mul_det_eq_update v fixed_subfield h_loc_6136 b (h_ne_zero_309 g hg))
    simp only [map_mul] at local_valuation_transfer_of_variable_family
    rw [(h_mem_2045 fixed_subfield h_mem_2047 b g hg).1, (h_mem_2045 fixed_subfield h_mem_2047 b g hg).2, map_mul, map_mul, h_loc_2247] at local_valuation_transfer_of_variable_family
    have height_linear_forms_le : Function.update fixed_subfield b g ∈ P' := Fintype.mem_piFinset.2 fun k => by
      by_cases hk : k = b
      · subst hk; simpa using hg
      · simpa [Function.update_apply, hk] using hsub (pair_eq_code_of_equality k).2
    have h_le_4263 : ∀ k, X.parametrization_support_condition i w (Function.update fixed_subfield b g k) := by
      intro k
      by_cases hk : k = b
      · subst hk; simpa using hga
      · simpa [Function.update_apply, hk] using h_loc_7116 k
    rw [local_valuation_transfer_of_variable_family]
    exact mul_le_mul_of_nonneg_left (hle _ height_linear_forms_le h_le_4263) ((exists_alg_closed_valuation_extension w).nonneg _)
  have exists_square_parameter_configuration : ∀ j < m, ∀ (a : Fin j → Fin r) (b : Fin r),
      exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (X.ι (exists_dual_coordinate_expansion v fixed_subfield b (exists_eventual_affine_exponent (exists_dual_coordinate_expansion v fixed_subfield ∘ a) x)))) ≤
        V' / V * max 1 (exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (X.ι (exists_eventual_affine_exponent (exists_dual_coordinate_expansion v fixed_subfield ∘ a) x)))) ^ 2 := by
    intro j hj a b
    have h_loc_7960 := h_lt_323 fixed_subfield h_mem_2047 j hj a x hx
    have h_loc_18248 : exists_eventual_affine_exponent (exists_dual_coordinate_expansion v fixed_subfield ∘ a) x ≠ 0 → 𝒮.𝔸.val i (X.ι (exists_dual_coordinate_expansion v fixed_subfield b (exists_eventual_affine_exponent (exists_dual_coordinate_expansion v fixed_subfield ∘ a) x))) =
        -(𝒮.𝔸.val i (X.ι (exists_eventual_affine_exponent (exists_dual_coordinate_expansion v fixed_subfield ∘ a) x))) ^ 2 *
          𝒮.𝔸.val i (X.ι (exists_dual_coordinate_expansion v fixed_subfield b (1 + (exists_eventual_affine_exponent (exists_dual_coordinate_expansion v fixed_subfield ∘ a) x)⁻¹))) := by
      intro hy0
      have hK : exists_dual_coordinate_expansion v fixed_subfield b (exists_eventual_affine_exponent (exists_dual_coordinate_expansion v fixed_subfield ∘ a) x) = -(exists_eventual_affine_exponent (exists_dual_coordinate_expansion v fixed_subfield ∘ a) x) ^ 2 *
          exists_dual_coordinate_expansion v fixed_subfield b (1 + (exists_eventual_affine_exponent (exists_dual_coordinate_expansion v fixed_subfield ∘ a) x)⁻¹) := by
        rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv, smul_eq_mul]
        field_simp
      rw [hK, map_mul, map_neg, map_pow, lie_derivation_defects fixed_subfield h_mem_2047 b _ h_loc_7960]
    have h := derivative_place_norm_bound X exists_finsupp_finite_place_exponents i w Φ' (exists_dual_coordinate_expansion v fixed_subfield b) V V' (hV.le.trans h_le_4700) (hlo_102 b) _ (h_mem_620 _ h_loc_7960) e0 h_loc_11890
      (specialize_coefficients _ h_loc_7960).1 (specialize_coefficients _ h_loc_7960).2 h_loc_18248
    rw [div_mul_eq_mul_div, le_div_iff₀ hV]
    linarith
  have he : 1 ≤ V' / V := by rw [le_div_iff₀ hV, one_mul]; exact h_le_4700
  have h_loc_3325 : exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (X.ι x)) ≤ 1 := by rw [exists_finsupp_finite_place_exponents.1]; exact hx1
  have hch := linear_exponent_bound (exists_dual_coordinate_expansion v fixed_subfield) (fun z => exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (X.ι z))) (fun z => (exists_alg_closed_valuation_extension w).nonneg _) he
    h_loc_3325 exists_square_parameter_configuration m le_rfl a
  rw [h_mem_425, h_arg_4196, ← exists_finsupp_finite_place_exponents.1]
  change exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (X.ι (exists_eventual_affine_exponent (exists_dual_coordinate_expansion v fixed_subfield ∘ a) x))) * V ^ 2 ^ m ≤ V' ^ 2 ^ m
  have hA := (exists_alg_closed_valuation_extension w).nonneg (𝒮.𝔸.val i (X.ι (exists_eventual_affine_exponent (exists_dual_coordinate_expansion v fixed_subfield ∘ a) x)))
  have h1 : exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (X.ι (exists_eventual_affine_exponent (exists_dual_coordinate_expansion v fixed_subfield ∘ a) x))) ≤ (V' / V) ^ 2 ^ m :=
    le_trans (le_mul_of_one_le_right hA he) hch
  calc exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (X.ι (exists_eventual_affine_exponent (exists_dual_coordinate_expansion v fixed_subfield ∘ a) x))) * V ^ 2 ^ m
      ≤ (V' / V) ^ 2 ^ m * V ^ 2 ^ m := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = V' ^ 2 ^ m := by rw [div_pow, div_mul_cancel₀ _ (by positivity)]

end w_arith.V.weighted_order_bound.MatrixImplicationChain.derivation_place_condition
