module
public import P.LevelLeOfParameterSubset_M89751
public import P.NormalizedGapBasisBound_M43911

@[expose] public section

noncomputable section
namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness
open w_arith.NumberFieldProjectiveHeights w_arith.polynomial_submodule_integrality_condition Real

namespace number_field_valuation_restriction_condition

variable {a : ℕ} {G G' : ℕ → ℕ}

theorem degree_cost_le_iterate (hS : SiegelGeneratorStep a G G') {g j s : ℕ} (hs : G'^[(j + 1) * G' g] g ≤ s) :
    G^[2 * (j + 1) * G g] g ≤ s ∧ G (G g) ≤ s ∧ 2 * (j + 1) * g ≤ s ∧ 1 ≤ G g := by
  have hG := hS.1
  have h1 : G g ≤ G' g := by simpa using hS.le (i := 1) (by norm_num) (le_refl g)
  have h2 : g ≤ G g := by have := hG.lev_100 g; omega
  have hpos : 1 ≤ G g := by have := hG.lev_100 g; omega
  have h3 : 2 * (j + 1) * G g ≤ 99 * ((j + 1) * G' g) :=
    calc 2 * (j + 1) * G g = 2 * ((j + 1) * G g) := by ring
      _ ≤ 99 * ((j + 1) * G' g) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left _ h1)
  have h_loc_9611 : G^[2 * (j + 1) * G g] g ≤ s := (hS.iterate_le_size_add_mul h3 g).trans hs
  refine ⟨h_loc_9611, ?_, ?_, hpos⟩
  · have h4 : G^[2] g ≤ G^[2 * (j + 1) * G g] g :=
      hG.maj_100 (Nat.le_mul_of_pos_right _ hpos |>.trans' (by omega)) le_rfl
    exact h4.trans h_loc_9611
  · exact (Nat.mul_le_mul_left (2 * (j + 1)) h2).trans
      ((Nat.le_add_left _ _).trans ((hG.add_le_iterate_succ_of_le_iterate_2 _ g).trans h_loc_9611))

theorem polynomial_specialization_transfer (hG : SublatticeShiftAndTailConditions a G) {g s : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hT : admissible_pair_indices a P T) (hP : height_index_condition g P T) (hs : G (G g) ≤ s) {F : Type} [Field F] {z : FieldValuedPoint P.K F}
    (hz : point_complexity_bound s (P.x ∘ T) z) : ∃ j, aeval (z.val ∘ P.x) (P.g j) ≠ 0 := by
  obtain ⟨j, hj⟩ := P.proper
  refine ⟨j, ?_⟩
  have hg : g ≤ s := le_trans (by have := hG.lev_100 g; have := hG.lev_100 (G g); omega) hs
  have hx : ∀ b, P.x b ∈ z.A := fun b =>
    hz _ (MonotoneChainCompleteness.local_valuation_condition_7.alg_111 hg (hP.2.2.1 b))
  have hq : Quo_100 g P.x (aeval P.x (P.g j)) :=
    ⟨P.g j, 1, hP.2.2.2 j, ⟨by simp, by simp [MvPolynomial.support_one, Nat.one_le_two_pow]⟩, by simp, by simp⟩
  have hcard : Fintype.card (Fin (P.M + 1)) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    have := hT.2.2
    nlinarith
  have ha : Alg_102 (G g) (P.x ∘ T) (aeval P.x (P.g j)) :=
    (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot g (Fin (P.M + 1)) P.x _ hcard hP.2.2.1 hq
  have h0 : z.val (aeval P.x (P.g j)) ≠ 0 := left_ne_zero_of_mul_eq_one (hG.specialization_bound_of_alg_size hT.1.1 hs hz ha hj)
  rwa [(lifted_basis_number_field_valuation_condition.specialize_mv_polynomial z P.x hx (P.g j)).2] at h0

end number_field_valuation_restriction_condition

open number_field_valuation_restriction_condition in
theorem valuation_restriction_condition_58 : number_field_valuation_restriction_condition := by
  intro hPL hC a G G' hS h_loc_14536 h_ne_zero_1014 g j s N E P T m k r f hT h_le_6850 hD hf eq_zero_of_rat_mul_integral hs F _ _ z hz
  have hG := hS.1
  obtain ⟨h_loc_9611, h_arg_250, hjs, continuous_matrix_eq⟩ := degree_cost_le_iterate hS hs
  have h_le_3485 : G g ≤ s := le_trans (by have := hG.lev_100 (G g); omega) h_arg_250
  obtain ⟨-, hb, -, hN, -⟩ := hPL F
  obtain ⟨j₁, hj₁⟩ : ∃ j₁, j₁ + 1 = 2 * (j + 1) * G g :=
    ⟨_, Nat.sub_add_cancel (Nat.mul_pos (by omega) continuous_matrix_eq : 0 < 2 * (j + 1) * G g)⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  set a1 : Place_1 F → ℝ := fun w => log (⨆ i, w.norm (z.val (f i)))
  set a2 : Place_1 F → ℝ := fun w => log (⨆ b, w.norm (z.val (P.x b)))
  set c : Place_1 F → ℝ := fun w =>
    ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
  set mt : Place_1 F → ℝ := fun w => local_coordinate_height_1 P (z.val ∘ P.x) w
  set B : Place_1 F → ℝ := fun w => log (w.bound N)
  have hloc : ∀ w : Place_1 F, ∃ u, IntegralDifferentialBasis s P T u ∧ a1 w - k * a2 w ≤
      m * (log (w.norm (z.val (P.der_117 u))) - local_height_1 w (z.val ∘ u) + mt w) + (m + 1) * B w +
        c w / ((j₁ : ℝ) + 1) :=
    fun w => h_ne_zero_1014 g j₁ s N E P T m k r f hT h_le_6850 hD hf eq_zero_of_rat_mul_integral (by rw [hj₁]; exact h_loc_9611) F z w hz
  obtain ⟨-, h_loc_1581⟩ := h_loc_14536 g P T m k r f hT h_le_6850 hD
  obtain ⟨hcf, hcs⟩ := h_loc_1581 F z (MonotoneChainCompleteness.local_valuation_condition_7.point_complexity_bound_antitone h_le_3485 hz.tangent_finrank_eq_trdeg_of_adjoin_eq_top)
  have hcs' : ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := hcs
  have harnack_imaginary_part : a1.support.Finite ∧ ∑ᶠ w, a1 w = logHeight (z.val ∘ f) := lifted_basis_valuation_condition_2.finite_support_sum_log_eq_height hPL (z.val ∘ f)
  have polynomial_differentiation : a2.support.Finite ∧ ∑ᶠ w, a2 w = logHeight (z.val ∘ P.x) :=
    lifted_basis_valuation_condition_2.finite_support_sum_log_eq_height hPL (z.val ∘ P.x)
  have h_finite_57 : mt.support.Finite :=
    lifted_basis_valuation_condition_2.finite_support_local_height_1 hC P _ (polynomial_specialization_transfer hG hT h_le_6850.1 h_arg_250 hz.tangent_finrank_eq_trdeg_of_adjoin_eq_top)
  have h_loc_12299 : ∑ᶠ w, mt w = finrank ℚ F * P.projective_height_1 (z.val ∘ P.x) := lifted_basis_valuation_condition_2.sum_local_heights_eq_degree_mul_height hC P _
  have hBf : B.support.Finite := lifted_basis_valuation_condition_2.finite_support_log_bound hPL _
  have hX : 0 ≤ logHeight (z.val ∘ P.x) := by
    refine MonotoneChainCompleteness.local_valuation_condition_7.log_height_nonneg_of_coord_one hPL _ 0 ?_
    show z.val (P.x 0) = 1
    rw [P.x_zero, lifted_basis_number_field_valuation_condition.val_eq_hom_of_mem z (one_mem _)]
    exact map_one z.φ
  have h_le_5243 : 0 ≤ log ((N : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast N.one_le)
  set S := a1.support ∪ a2.support ∪ c.support ∪ mt.support ∪ B.support with hSd
  have h_finite_53 : S.Finite := (((harnack_imaginary_part.1.union polynomial_differentiation.1).union hcf).union h_finite_57).union hBf
  have h_loc_8439 : ∀ w, w ∉ S → a1 w = 0 ∧ a2 w = 0 ∧ c w = 0 ∧ mt w = 0 ∧ B w = 0 := fun w hw => by
    simp only [hSd, Set.mem_union, Function.mem_support, not_or, not_not] at hw
    tauto
  have e1 : ∑ w ∈ h_finite_53.toFinset, a1 w = logHeight (z.val ∘ f) := by
    rw [← lifted_basis_valuation_condition_2.finsum_eq_sum_of_support_subset_3 h_finite_53 fun w hw => (h_loc_8439 w hw).1]
    exact harnack_imaginary_part.2
  have e2 : ∑ w ∈ h_finite_53.toFinset, a2 w = logHeight (z.val ∘ P.x) := by
    rw [← lifted_basis_valuation_condition_2.finsum_eq_sum_of_support_subset_3 h_finite_53 fun w hw => (h_loc_8439 w hw).2.1]
    exact polynomial_differentiation.2
  have spe_100 : ∑ w ∈ h_finite_53.toFinset, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := by
    rw [← lifted_basis_valuation_condition_2.finsum_eq_sum_of_support_subset_3 h_finite_53 fun w hw => (h_loc_8439 w hw).2.2.1]
    exact hcs'
  have finite_prime_condition_of_max_valuation_diff : ∑ w ∈ h_finite_53.toFinset, mt w = finrank ℚ F * P.projective_height_1 (z.val ∘ P.x) := by
    rw [← lifted_basis_valuation_condition_2.finsum_eq_sum_of_support_subset_3 h_finite_53 fun w hw => (h_loc_8439 w hw).2.2.2.1]
    exact h_loc_12299
  have integral_polynomial_hypothesis_of_aux_conditions : ∑ w ∈ h_finite_53.toFinset, B w = 2 * finrank ℚ F * log ((N : ℕ) : ℝ) := by
    rw [← lifted_basis_valuation_condition_2.finsum_eq_sum_of_support_subset_3 h_finite_53 fun w hw => (h_loc_8439 w hw).2.2.2.2]
    exact hN N
  set transform_lift_condition_1 := logHeight (z.val ∘ f)
  set X := logHeight (z.val ∘ P.x)
  set scaled_matrix_product_expansion := P.projective_height_1 (z.val ∘ P.x)
  set d : ℝ := (finrank ℚ F : ℝ)
  have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have blo_104 : (j₁ : ℝ) + 1 = 2 * ((j : ℝ) + 1) * G g := by exact_mod_cast hj₁
  have h_lt_1250 : (0 : ℝ) < G g := by exact_mod_cast continuous_matrix_eq
  have h_loc_23654 : (∑ w ∈ h_finite_53.toFinset, c w) / ((j₁ : ℝ) + 1) ≤ (d + X) / (2 * ((j : ℝ) + 1)) := by
    rw [blo_104, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (∑ w ∈ h_finite_53.toFinset, c w) * (2 * ((j : ℝ) + 1)) ≤ G g * (d + X) * (2 * ((j : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right spe_100 (by positivity)
      _ = (d + X) * (2 * ((j : ℝ) + 1) * G g) := by ring
  have hh : 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) = 1 / ((j : ℝ) + 1) := by
    rw [← add_div, div_eq_div_iff (by positivity) hj0.ne']
    ring
  have h_loc_16529 : 1 / (2 * ((j : ℝ) + 1)) * X + 1 / (2 * ((j : ℝ) + 1)) * X = 1 / ((j : ℝ) + 1) * X := by
    rw [← add_mul, hh]
  have he1 : 1 / (2 * ((j : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    linarith
  have hed : 1 / (2 * ((j : ℝ) + 1)) * d ≤ d := mul_le_of_le_one_left hd.le he1
  have h_loc_23690 : (d + X) / (2 * ((j : ℝ) + 1)) = 1 / (2 * ((j : ℝ) + 1)) * d + 1 / (2 * ((j : ℝ) + 1)) * X := by
    ring
  have h_le_4383 : 0 ≤ d * log ((N : ℕ) : ℝ) := mul_nonneg hd.le h_le_5243
  have heX : 0 ≤ 1 / (2 * ((j : ℝ) + 1)) * X := mul_nonneg (by positivity) hX
  have h_mem_1673 : X / d * d = X := div_mul_cancel₀ X hd.ne'
  rcases Nat.eq_zero_or_pos m with h0 | h_lt_203
  ·
    have hm0 : (m : ℝ) = 0 := by exact_mod_cast h0
    have hsum : ∑ w ∈ h_finite_53.toFinset, (a1 w - k * a2 w) ≤
        ∑ w ∈ h_finite_53.toFinset, (B w + c w / ((j₁ : ℝ) + 1)) :=
      Finset.sum_le_sum fun w _ => by
        obtain ⟨u, -, hw⟩ := hloc w
        simp only [hm0, zero_mul, zero_add, one_mul] at hw
        exact hw
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, e1, e2, integral_polynomial_hypothesis_of_aux_conditions] at hsum
    have key : transform_lift_condition_1 ≤ k * X + 1 / ((j : ℝ) + 1) * X + d + 2 * d * log ((N : ℕ) : ℝ) := by linarith
    rw [div_le_iff₀ hd]
    calc transform_lift_condition_1 ≤ k * X + 1 / ((j : ℝ) + 1) * X + d + 2 * d * log ((N : ℕ) : ℝ) := key
      _ = (k + 1 / ((j : ℝ) + 1)) * (X / d * d) + (2 * log ((N : ℕ) : ℝ) + 1) * d := by rw [h_mem_1673]; ring
      _ = _ := by rw [hm0]; ring
  ·
    have hM1 : (1 : ℝ) ≤ m := by exact_mod_cast h_lt_203
    have hM : (0 : ℝ) < m := by linarith
    set ℓ : Place_1 F → ℝ := fun w => (a1 w - k * a2 w - c w / ((j₁ : ℝ) + 1)) / m - mt w with h_loc_20164
    have h_ne_zero_134 : ∀ w, w ∉ S → ℓ w = 0 := fun w hw => by
      obtain ⟨h1, h2, h3, h4, -⟩ := h_loc_8439 w hw
      simp only [h_loc_20164, h1, h2, h3, h4]
      ring
    have h_loc_2659 : ℓ.support.Finite := h_finite_53.subset fun w hw => by
      by_contra hn
      exact hw (h_ne_zero_134 w hn)
    have hbound : ∀ w : Place_1 F, ∃ u, IntegralDifferentialBasis s P T u ∧
        ℓ w ≤ log (w.norm (z.val (P.der_117 u))) - local_height_1 w (z.val ∘ u) + log (w.bound (N * N)) := by
      intro w
      obtain ⟨u, hu, hw⟩ := hloc w
      refine ⟨u, hu, ?_⟩
      obtain ⟨hB1, weight_le, -⟩ := hb w N N
      have hB0 : 0 ≤ B w := Real.log_nonneg hB1
      have h_loc_20404 : log (w.bound (N * N)) = 2 * B w := by
        rw [weight_le, Real.log_mul (by linarith) (by linarith)]
        ring
      have h_le_1150 : B w * 1 ≤ B w * m := mul_le_mul_of_nonneg_left hM1 hB0
      rw [h_loc_20404]
      simp only [h_loc_20164]
      rw [sub_le_iff_le_add, div_le_iff₀ hM]
      linarith
    have hl := hz.frames (N * N) ℓ h_loc_2659 hbound
    rw [lifted_basis_valuation_condition_2.finsum_eq_sum_of_support_subset_3 h_finite_53 h_ne_zero_134] at hl
    have hsplit : ∑ w ∈ h_finite_53.toFinset, ℓ w =
        (transform_lift_condition_1 - k * X - (∑ w ∈ h_finite_53.toFinset, c w) / ((j₁ : ℝ) + 1)) / m - d * scaled_matrix_product_expansion := by
      rw [← e1, ← e2, ← finite_prime_condition_of_max_valuation_diff]
      simp only [h_loc_20164, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    have hNN : log (((N * N : ℕ+) : ℕ) : ℝ) = 2 * log ((N : ℕ) : ℝ) := by
      have lie_103 : ((N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
      rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul lie_103 lie_103]
      ring
    rw [hsplit, hNN] at hl
    have bracket_quadratic_form_le : transform_lift_condition_1 - k * X - (∑ w ∈ h_finite_53.toFinset, c w) / ((j₁ : ℝ) + 1) ≤
        (d * scaled_matrix_product_expansion + 1 / ((s : ℝ) + 1) * X + E + 2 * d * (2 * log ((N : ℕ) : ℝ))) * m := by
      rw [← div_le_iff₀ hM]
      linarith
    have hb' : (m : ℝ) / ((s : ℝ) + 1) ≤ 1 / (2 * ((j : ℝ) + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : ((2 * (j + 1) * g : ℕ) : ℝ) ≤ s := by exact_mod_cast hjs
      have h2 : (m : ℝ) ≤ g := by exact_mod_cast (by have := h_le_6850.2.1; omega : m ≤ g)
      push_cast at h1
      nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * ((j : ℝ) + 1))]
    have h_le_7290 : (m : ℝ) / ((s : ℝ) + 1) * X ≤ 1 / (2 * ((j : ℝ) + 1)) * X := mul_le_mul_of_nonneg_right hb' hX
    have h_loc_7353 : 1 / ((s : ℝ) + 1) * X * m = (m : ℝ) / ((s : ℝ) + 1) * X := by ring
    have hmN : 0 ≤ (m : ℝ) * (d * log ((N : ℕ) : ℝ)) := mul_nonneg hM.le h_le_4383
    have key : transform_lift_condition_1 ≤ m * scaled_matrix_product_expansion * d + (k + 1 / ((j : ℝ) + 1)) * X + m * E +
        (4 * m + 2) * log ((N : ℕ) : ℝ) * d + d := by
      linarith
    have h_le_3797 : m * E / d * d = m * E := div_mul_cancel₀ _ hd.ne'
    rw [div_le_iff₀ hd]
    calc transform_lift_condition_1 ≤ m * scaled_matrix_product_expansion * d + (k + 1 / ((j : ℝ) + 1)) * X + m * E + (4 * m + 2) * log ((N : ℕ) : ℝ) * d + d := key
      _ = m * scaled_matrix_product_expansion * d + (k + 1 / ((j : ℝ) + 1)) * (X / d * d) + m * E / d * d +
          (4 * m + 2) * log ((N : ℕ) : ℝ) * d + d := by rw [h_mem_1673, h_le_3797]
      _ = _ := by ring

end w_arith.LogarithmicHeights_1
