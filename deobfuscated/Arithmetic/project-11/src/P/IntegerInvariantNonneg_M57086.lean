import P.Kappa3_M54084
import P.FinitePlaceVectorValueNonneg_M11485
import P.IntegralConditionKappa_M05519
import P.NumberFieldIdealConditionHolds_M55077

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField w_arith

namespace AlgebraicIntegerBounds

variable {F : Type} [Field F] [NumberField F]

theorem house_le_of_forall_infinite_place_1 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

theorem infinite_place_le_house (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ _

theorem infinite_place_le_exp (w : InfinitePlace F) (x : 𝓞 F) : w (x : F) ≤ Real.exp (translated_modular_norm.lie_hom_of_commutator x) := by
  unfold translated_modular_norm.lie_hom_of_commutator
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact (infinite_place_le_house w _).trans (le_max_right _ _)

theorem height_le_of_infinite_place_bound (x : 𝓞 F) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp A) : translated_modular_norm.lie_hom_of_commutator x ≤ A := by
  unfold translated_modular_norm.lie_hom_of_commutator
  have hh := house_le_of_forall_infinite_place_1 (x : F) (Real.exp_pos A).le h
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp A) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (Real.one_le_exp hA) hh)
    _ = A := Real.log_exp A

theorem integer_invariant_nonneg (x : 𝓞 F) : 0 ≤ translated_modular_norm.lie_hom_of_commutator x :=
  Real.log_nonneg (le_max_left _ _)

theorem nested_growth_le (w : InfinitePlace F) (x y : F) : w (x + y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_add]
  exact norm_add_le _ _

theorem infinite_place_sub_le_1 (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

omit [NumberField F] in
theorem place_nat_cast_eq_padic_pow (w : InfinitePlace F) (n : ℕ) : w (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField F] in
theorem embedding_im_eq_zero_of_real {w : InfinitePlace F} (hw : w.IsReal) (x : F) :
    (w.embedding x).im = 0 := by
  have h := ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hw)
  have hx : (ComplexEmbedding.conjugate w.embedding) x = w.embedding x := by rw [h]
  rw [ComplexEmbedding.conjugate_coe_eq] at hx
  exact Complex.conj_eq_iff_im.1 hx

theorem not_two_small_linear_values (w : InfinitePlace F) (α α' : F) {m : ℝ} (hm : 0 < m)
    (hmax : m ≤ max (w α) (w α')) {d j₁ j₂ : ℕ} (hlt : j₁ < j₂) (h₁ : j₁ ≤ d)
    (hb₁ : w (α' + j₁ * α) < m / (2 * d + 2)) (hb₂ : w (α' + j₂ * α) < m / (2 * d + 2)) :
    False := by
  set q := m / (2 * (d : ℝ) + 2) with hq
  have has_deriv_at_linear_mul_difference : (0 : ℝ) < 2 * d + 2 := by positivity
  have parabolic_lie_automorphism_iff_real : m = (2 * d + 2) * q := by rw [hq]; field_simp
  have tan_101 : 0 < q := div_pos hm has_deriv_at_linear_mul_difference
  have hdiff : (((j₂ - j₁ : ℕ) : ℝ)) * w α ≤ w (α' + j₂ * α) + w (α' + j₁ * α) := by
    have e : ((j₂ - j₁ : ℕ) : F) * α = (α' + j₂ * α) - (α' + j₁ * α) := by
      rw [Nat.cast_sub hlt.le]; ring
    calc (((j₂ - j₁ : ℕ) : ℝ)) * w α = w (((j₂ - j₁ : ℕ) : F) * α) := by
          rw [map_mul, place_nat_cast_eq_padic_pow]
      _ = w ((α' + j₂ * α) - (α' + j₁ * α)) := by rw [e]
      _ ≤ _ := infinite_place_sub_le_1 w _ _
  have bounded_field_representation_one : (1 : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.sub_ne_zero_of_lt hlt)
  have hα0 : 0 ≤ w α := apply_nonneg w α
  have hαq : w α < 2 * q := by nlinarith
  have h_le_4713 : m ≤ w α' := by
    rcases le_total (w α) (w α') with h | h
    · rwa [max_eq_right h] at hmax
    · rw [max_eq_left h] at hmax
      nlinarith
  have h_loc_16003 : w α' ≤ w (α' + j₁ * α) + j₁ * w α := by
    have e : α' = (α' + j₁ * α) - (j₁ : F) * α := by ring
    calc w α' = w ((α' + j₁ * α) - (j₁ : F) * α) := by rw [← e]
      _ ≤ w (α' + j₁ * α) + w ((j₁ : F) * α) := infinite_place_sub_le_1 w _ _
      _ = w (α' + j₁ * α) + j₁ * w α := by rw [map_mul, place_nat_cast_eq_padic_pow]
  have hj : (j₁ : ℝ) * w α ≤ d * (2 * q) := by
    have : (j₁ : ℝ) ≤ d := by exact_mod_cast h₁
    nlinarith
  nlinarith

theorem exists_subset_shift_of_norm_le (d : ℕ) (hd : Module.finrank ℚ F = d) (α α' : F)
    (hpos : ∀ w : InfinitePlace F, 0 < max (w α) (w α')) :
    ∃ sec_103 : ℕ, sec_103 ≤ d ∧ ∀ w : InfinitePlace F, max (w α) (w α') / (2 * d + 2) ≤ w (α' + sec_103 * α) := by
  classical
  set B : InfinitePlace F → Finset ℕ := fun w => (Finset.range (d + 1)).filter
    (fun j => w (α' + j * α) < max (w α) (w α') / (2 * d + 2)) with hB
  have hB1 : ∀ w, (B w).card ≤ 1 := fun w => Finset.card_le_one.2 (fun j₁ hj₁ j₂ hj₂ => by
    simp only [hB, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    rcases lt_trichotomy j₁ j₂ with h | h | h
    · exact (not_two_small_linear_values w α α' (hpos w) le_rfl h (by omega) hj₁.2 hj₂.2).elim
    · exact h
    · exact (not_two_small_linear_values w α α' (hpos w) le_rfl h (by omega) hj₂.2 hj₁.2).elim)
  have h_loc_2935 : Fintype.card (InfinitePlace F) ≤ d := by
    have hS : ∑ w : InfinitePlace F, w.mult = d := by rw [← hd]; exact InfinitePlace.sum_mult_eq
    calc Fintype.card (InfinitePlace F) = ∑ _w : InfinitePlace F, 1 := by simp
      _ ≤ ∑ w : InfinitePlace F, w.mult := Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
      _ = d := hS
  have hU : (Finset.univ.biUnion B).card < (Finset.range (d + 1)).card := by
    calc (Finset.univ.biUnion B).card ≤ ∑ w, (B w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w : InfinitePlace F, 1 := Finset.sum_le_sum fun w _ => hB1 w
      _ = Fintype.card (InfinitePlace F) := by simp
      _ < (Finset.range (d + 1)).card := by rw [Finset.card_range]; omega
  obtain ⟨sec_103, h_loc_17545, h_lt_414⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  refine ⟨sec_103, by simpa [Nat.lt_succ_iff] using h_loc_17545, fun w => ?_⟩
  by_contra hlt
  push_neg at hlt
  exact h_lt_414 (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨h_loc_17545, hlt⟩⟩)

theorem lower_bound_of_weighted_average (d : ℕ) (hd : Module.finrank ℚ F = d) (L : InfinitePlace F → ℝ) {h u : ℝ}
    (h_le_3400 : h ≤ u) (hsum : (d : ℝ) * h ≤ ∑ w, (w.mult : ℝ) * L w) (hle : ∀ w, L w ≤ u)
    (w : InfinitePlace F) : h - ((d : ℝ) - 1) * (u - h) ≤ L w := by
  classical
  have hS : ∑ w' : InfinitePlace F, (w'.mult : ℝ) = d := by
    rw [← hd]; exact_mod_cast InfinitePlace.sum_mult_eq
  have h1 : ∑ w', (w'.mult : ℝ) * L w' ≤ (w.mult : ℝ) * L w + ((d : ℝ) - w.mult) * u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h2 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * L w' ≤
        ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * u :=
      Finset.sum_le_sum fun w' _ => mul_le_mul_of_nonneg_left (hle w') (by positivity)
    have h3 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * u = ((d : ℝ) - w.mult) * u := by
      rw [← Finset.sum_mul, ← hS, ← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
      ring
    linarith
  have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have key : (w.mult : ℝ) * (h - ((d : ℝ) - 1) * (u - h)) ≤ (w.mult : ℝ) * L w := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hm1) has_matrix_derivative_at_ratio) (sub_nonneg.2 h_le_3400)]
  exact le_of_mul_le_mul_left key (by linarith)

omit [NumberField F] in
theorem infinite_norm_pair (w : InfinitePlace F) (x : Fin 2 → F) : infiniteNorm_1 w x = max (w (x 0)) (w (x 1)) := by
  unfold infiniteNorm_1
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove 0)
      (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove 1)

theorem exists_bounded_principal_multiple (d : ℕ) (hd : Module.finrank ℚ F = d) (ξ₁ ξ₂ : 𝓞 F) (hξ : ξ₁ ≠ 0) :
    ∃ (μ : F) (a a' c₀ c₁ : 𝓞 F) (N : ℕ), μ ≠ 0 ∧ (a : F) = μ * ξ₁ ∧ (a' : F) = μ * ξ₂ ∧
      c₀ * a + c₁ * a' = (N : 𝓞 F) ∧ 1 ≤ N ∧
      Real.log N ≤ (2 * d + 2) * (1 + Real.log |(discr F : ℝ)|) ∧
      0 ≤ affineHeight_1 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) ∧
      (∀ w : InfinitePlace F, max (w (a : F)) (w (a' : F)) ≤
        Real.exp (affineHeight_1 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) + (2 * d + 2) * (1 + Real.log |(discr F
            : ℝ)|))) ∧
      (d : ℝ) * affineHeight_1 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w (a' : F))) := by
  set X : Fin 2 → F := ![(ξ₁ : F), (ξ₂ : F)] with h_loc_21112
  have h_loc_8239 : (ξ₁ : F) ≠ 0 := fun h => hξ (RingOfIntegers.ext (by simpa using h))
  have hX : X ≠ 0 := fun h => h_loc_8239 (by simpa [h_loc_21112] using congrFun h 0)
  obtain ⟨μ, hμ, hint, height_linear_forms_le, hfin⟩ := kappa_integrality 2 d F hd X hX
  have hC : ((kappa36_1 d : ℕ) : ℝ) = 2 * d + 2 := by simp [kappa36_1]
  rw [hC] at height_linear_forms_le hfin
  set s0 := 1 + Real.log |(discr F : ℝ)| with hs0
  let a : 𝓞 F := ⟨μ * X 0, hint 0⟩
  let a' : 𝓞 F := ⟨μ * X 1, hint 1⟩
  have ha : (a : F) = μ * ξ₁ := rfl
  have ha' : (a' : F) = μ * ξ₂ := rfl
  have h_ne_zero_1117 : μ • X ≠ 0 := smul_ne_zero hμ hX
  have hY : (fun i => ((![a, a'] i : 𝓞 F) : F)) = μ • X := by
    funext i; fin_cases i <;> rfl
  have h_mem_1528 : (![a, a'] : Fin 2 → 𝓞 F) ≠ 0 := by
    intro h
    have h0 : a = 0 := by simpa using congrFun h 0
    have h1 : (a : F) = 0 := by rw [h0]; simp
    rw [ha] at h1
    exact mul_ne_zero hμ h_loc_8239 h1
  have height_bound_prod := NumberField.absNorm_mul_finprod_finitePlace_eq_one h_mem_1528
  have hmem : ((Ideal.absNorm (Ideal.span (Set.range ![a, a'])) : ℕ) : 𝓞 F) ∈
      Ideal.span (Set.range ![a, a']) := Ideal.absNorm_mem _
  set N := Ideal.absNorm (Ideal.span (Set.range ![a, a'])) with h_loc_22791
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  set P := ∏ᶠ v : FinitePlace F, finite_place_vector_value v (μ • X) with h_loc_20177
  have h_loc_19951 : (∏ᶠ v : FinitePlace F, ⨆ i, v ((![a, a'] i : 𝓞 F) : F)) = P := by
    rw [h_loc_20177]
    congr 1
    funext v
    unfold finite_place_vector_value
    rw [← hY]
  rw [h_loc_19951] at height_bound_prod
  have hP0 : 0 ≤ P := finprod_nonneg fun v => FinitePlaceCoordinates.finite_place_vector_value_nonneg_1 v _
  have lie_103 : N ≠ 0 := by
    intro h
    rw [h] at height_bound_prod
    simp at height_bound_prod
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 lie_103
  have h_loc_20311 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h_loc_10798 : (N : ℝ) ≤ Real.exp ((2 * d + 2) * s0) := by
    have h1 : (N : ℝ) * Real.exp (-((2 * d + 2) * s0)) ≤ 1 := by
      rw [← height_bound_prod]
      exact mul_le_mul_of_nonneg_left hfin (Nat.cast_nonneg _)
    calc (N : ℝ) = ((N : ℝ) * Real.exp (-((2 * d + 2) * s0))) * Real.exp ((2 * d + 2) * s0) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp ((2 * d + 2) * s0) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp ((2 * d + 2) * s0) := one_mul _
  have h_le_5243 : Real.log N ≤ (2 * d + 2) * s0 := by
    rw [← Real.log_exp ((2 * d + 2) * s0)]
    exact Real.log_le_log (by linarith) h_loc_10798
  have hP1 : P ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right h_loc_20311 hP0]
  have h_lt_117 : 0 < P := lt_of_le_of_ne hP0 (fun h => by rw [← h] at height_bound_prod; simp at height_bound_prod)
  have hrel := (number_field_ideal_condition_holds_1.2.2.1 F 2 (μ • X) h_ne_zero_1117).1
  have log_height_linear_family := (number_field_ideal_condition_holds_1.2.2.1 F 2 X hX).2
  have h_loc_3575 := number_field_ideal_condition_holds_1.1 F 2 X μ hμ
  have h_loc_9470 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have h_loc_18118 : Real.log (relativeLogHeight_1 (μ • X)) = d * affineHeight_1 X := by
    rw [← h_loc_3575]
    unfold affineHeight_1
    rw [hd]
    field_simp
  have hm : ∀ w : InfinitePlace F, infiniteNorm_1 w (μ • X) = max (w (a : F)) (w (a' : F)) := fun w => by
    rw [infinite_norm_pair]
    rfl
  have h_lt_203 : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (a' : F)) := fun w => by
    rw [← hm]
    exact FinitePlaceCoordinates.infinite_norm_pos_1 w _ h_ne_zero_1117
  have h_loc_17567 : relativeLogHeight_1 (μ • X) = (∏ w : InfinitePlace F, (max (w (a : F)) (w (a' : F))) ^
      w.mult) * P := by
    unfold relativeLogHeight_1
    rw [h_loc_20177]
    congr 1
    exact Finset.prod_congr rfl fun w _ => by rw [hm]
  refine ⟨μ, a, a', c 0, c 1, N, hμ, ha, ha', hc, hN1, h_le_5243, log_height_linear_family, fun w => by
      rw [← hm]; exact height_linear_forms_le w, ?_⟩
  have h_lt_151 : 0 < ∏ w : InfinitePlace F, (max (w (a : F)) (w (a' : F))) ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (h_lt_203 w) _
  have hsplit : Real.log (relativeLogHeight_1 (μ • X)) =
      (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w (a' :
          F)))) + Real.log P := by
    rw [h_loc_17567, Real.log_mul h_lt_151.ne' h_lt_117.ne',
      Real.log_prod (fun w _ => (pow_pos (h_lt_203 w) _).ne')]
    congr 1
    exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]
  have h_le_110 : Real.log P ≤ 0 := Real.log_nonpos hP0 hP1
  linarith

end AlgebraicIntegerBounds

set_option maxHeartbeats 1000000 in
open AlgebraicIntegerBounds in
theorem binary_packing_condition_holds : binary_packing_condition := by
  intro d F _ _ hd ξ₁ ξ₂ hξ
  obtain ⟨μ, a, a', c₀, c₁, N, hμ, ha, ha', hc, hN1, h_le_5243, log_height_linear_family, height_linear_forms_le, hsum⟩ :=
    exists_bounded_principal_multiple d hd ξ₁ ξ₂ hξ
  set h := affineHeight_1 (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) with h_arg_10915
  set s0 := 1 + Real.log |(discr F : ℝ)| with hs0
  have h_loc_10447 : 1 ≤ s0 := by
    have := Real.log_nonneg (FinitePlaceCoordinates.one_le_abs_discr_1 (K := F))
    linarith
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hS : number_field_degree_constant F d = 16 * ((d : ℝ) + 1) ^ 2 * s0 := by
    simp only [number_field_degree_constant, kappa3_1]
    push_cast
    ring
  set C : ℝ := 2 * d + 2 with h_loc_13171
  have h_lt_213 : 0 < C := by positivity
  have h_loc_20311 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h_loc_10798 : (N : ℝ) ≤ Real.exp (C * s0) := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < N)]
    exact Real.exp_le_exp.2 h_le_5243
  have h_loc_8239 : (ξ₁ : F) ≠ 0 := fun h => hξ (RingOfIntegers.ext (by simpa using h))
  have h_loc_23136 : (a : F) ≠ 0 := by rw [ha]; exact mul_ne_zero hμ h_loc_8239
  set M : InfinitePlace F → ℝ := fun w => max (w (a : F)) (w (a' : F)) with h_arg_5284
  have h_lt_1269 : ∀ w, 0 < M w := fun w => lt_of_lt_of_le (w.pos_iff.2 h_loc_23136) (le_max_left _ _)
  have h_lt_686 : ∀ w : InfinitePlace F, w (a : F) ≤ M w := fun w => le_max_left _ _
  have h_loc_16176 : ∀ w : InfinitePlace F, w (a' : F) ≤ M w := fun w => le_max_right _ _
  have h_loc_1924 : ∀ w, M w ≤ Real.exp (h + C * s0) := height_linear_forms_le
  have hei_109 : ∀ w, h - ((d : ℝ) - 1) * (C * s0) ≤ Real.log (M w) := by
    intro w
    have hCs : 0 ≤ C * s0 := by positivity
    have key := lower_bound_of_weighted_average d hd (fun w => Real.log (M w)) (u := h + C * s0) (by linarith) hsum
      (fun w => by
        rw [← Real.log_exp (h + C * s0)]
        exact Real.log_le_log (h_lt_1269 w) (h_loc_1924 w)) w
    have e : h + C * s0 - h = C * s0 := by ring
    rw [e] at key
    exact key
  have h_le_6626 : ∀ w, Real.exp (h - ((d : ℝ) - 1) * (C * s0)) ≤ M w := fun w => by
    rw [← Real.exp_log (h_lt_1269 w)]
    exact Real.exp_le_exp.2 (hei_109 w)
  obtain ⟨sec_103, h_loc_15441, hlo_168⟩ := exists_subset_shift_of_norm_le d hd (a : F) (a' : F) h_lt_1269
  set cc : 𝓞 F := a' + (sec_103 : 𝓞 F) * a with h_arg_11961
  have h_loc_4545 : (cc : F) = a' + (sec_103 : F) * a := by rw [h_arg_11961]; push_cast; ring
  have h_loc_196 : ∀ w : InfinitePlace F, M w / C ≤ w (cc : F) := fun w => by rw [h_loc_4545]; exact hlo_168 w
  have h_loc_827 : ∀ w : InfinitePlace F, 0 < w (cc : F) := fun w => lt_of_lt_of_le (div_pos (h_lt_1269
      w) h_lt_213) (h_loc_196 w)
  have h_loc_19383 : (cc : F) ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact w.pos_iff.1 (h_loc_827 w)
  have h_loc_16871 : cc ≠ 0 := fun h => h_loc_19383 (by rw [h]; simp)
  have h_loc_1760 : (sec_103 : ℝ) ≤ d := by exact_mod_cast h_loc_15441
  have h_loc_5910 : ∀ w : InfinitePlace F, w (cc : F) ≤ ((d : ℝ) + 1) * M w := by
    intro w
    rw [h_loc_4545]
    calc w ((a' : F) + sec_103 * a) ≤ w (a' : F) + w ((sec_103 : F) * a) := nested_growth_le w _ _
      _ = w (a' : F) + sec_103 * w (a : F) := by rw [map_mul, place_nat_cast_eq_padic_pow]
      _ ≤ M w + d * M w := by nlinarith [apply_nonneg w (a : F), h_lt_686 w, h_loc_16176 w]
      _ = ((d : ℝ) + 1) * M w := by ring
  obtain ⟨s, t, hst⟩ : ∃ s t : 𝓞 F, s * a + t * cc = (N : 𝓞 F) :=
    ⟨c₀ - c₁ * sec_103, c₁, by rw [← hc, h_arg_11961]; ring⟩
  have h_loc_20755 : (s : F) * a + t * cc = N := by
    have := congrArg (fun x : 𝓞 F => (x : F)) hst
    push_cast at this
    exact this
  obtain ⟨β, h_loc_5392, hβ⟩ := integral_condition_kappa d F hd (fun w => w.embedding ((s : F) / cc))
    (fun w hw => embedding_im_eq_zero_of_real hw _)
  have hK : ((kappa32_1 d : ℕ) : ℝ) = 2 * d * (d + 1) := by simp [kappa32_1]
  rw [hK] at hβ
  set K : ℝ := 2 * d * (d + 1) with h_loc_10744
  obtain ⟨β', hβ'⟩ : ∃ β' : 𝓞 F, (β' : F) = β := ⟨⟨β, h_loc_5392⟩, rfl⟩
  have h_loc_10644 : ∀ w : InfinitePlace F, w ((s : F) / cc - β) ≤ Real.exp (K * s0) := by
    intro w
    rw [← InfinitePlace.norm_embedding_eq, map_sub]
    exact hβ w
  obtain ⟨g, constantH_1⟩ : ∃ g : 𝓞 F, (g : F) = ((s : F) + t * sec_103) * ξ₁ + t * ξ₂ :=
    ⟨(s + t * sec_103) * ξ₁ + t * ξ₂, by push_cast; ring⟩
  have hμg : μ * (g : F) = N := by
    rw [constantH_1]
    rw [h_loc_4545, ha, ha'] at h_loc_20755
    linear_combination h_loc_20755
  have h_loc_22595 : ((s - β' * cc : 𝓞 F) : F) = ((s : F) / cc - β) * cc := by
    rw [show ((s - β' * cc : 𝓞 F) : F) = (s : F) - (β' : F) * cc from rfl, hβ', sub_mul,
      div_mul_cancel₀ _ h_loc_19383]
  have htF : (t : F) = N / cc - (s : F) / cc * a := by
    field_simp
    linear_combination h_loc_20755
  have h_loc_579 : ((t + β' * a : 𝓞 F) : F) = N / cc - ((s : F) / cc - β) * a := by
    rw [show ((t + β' * a : 𝓞 F) : F) = (t : F) + (β' : F) * a from rfl, hβ', htF]
    ring
  have h_loc_19096 : ((d : ℝ) + 1) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  have h_le_5539 : C * s0 ≤ number_field_degree_constant F d := by rw [hS, h_loc_13171]; nlinarith
  have h_le_5505 : C * s0 + d ≤ number_field_degree_constant F d := by rw [hS, h_loc_13171]; nlinarith
  have h_le_567 : K * s0 + d + C * s0 ≤ number_field_degree_constant F d := by rw [hS, h_loc_13171, h_loc_10744]; nlinarith
  have h_le_3806 : (K + C) * s0 + (2 * d + 2) ≤ number_field_degree_constant F d := by rw [hS, h_loc_13171, h_loc_10744]; nlinarith
  have h_loc_24254 : (d : ℝ) * (C * s0) ≤ number_field_degree_constant F d := by rw [hS, h_loc_13171]; nlinarith
  have hS0 : 0 ≤ number_field_degree_constant F d := le_trans (by positivity) h_le_5539
  have hA : 0 ≤ h + number_field_degree_constant F d := by linarith
  have h_loc_23282 : ∀ w : InfinitePlace F, w (cc : F) ≤ Real.exp (h + C * s0 + d) := by
    intro w
    calc w (cc : F) ≤ ((d : ℝ) + 1) * M w := h_loc_5910 w
      _ ≤ Real.exp d * Real.exp (h + C * s0) :=
          mul_le_mul h_loc_19096 (h_loc_1924 w) (h_lt_1269 w).le (Real.exp_pos _).le
      _ = Real.exp (h + C * s0 + d) := by rw [← Real.exp_add]; ring_nf
  have h_loc_15676 : ∀ x ∈ [a, cc, s - β' * cc, t + β' * a], translated_modular_norm.lie_hom_of_commutator x ≤ h + number_field_degree_constant F d := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine height_le_of_infinite_place_bound _ hA fun w => ?_
      exact (h_lt_686 w).trans ((h_loc_1924 w).trans (Real.exp_le_exp.2 (by linarith)))
    · refine height_le_of_infinite_place_bound _ hA fun w => ?_
      exact (h_loc_23282 w).trans (Real.exp_le_exp.2 (by linarith))
    · refine height_le_of_infinite_place_bound _ hA fun w => ?_
      rw [h_loc_22595, map_mul]
      calc w ((s : F) / cc - β) * w (cc : F) ≤ Real.exp (K * s0) * Real.exp (h + C * s0 + d) :=
            mul_le_mul (h_loc_10644 w) (h_loc_23282 w) (apply_nonneg _ _) (Real.exp_pos _).le
        _ = Real.exp (h + (K * s0 + d + C * s0)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (h + number_field_degree_constant F d) := Real.exp_le_exp.2 (by linarith)
    · refine height_le_of_infinite_place_bound _ hA fun w => ?_
      rw [h_loc_579]
      set E := Real.exp (h + (K + C) * s0 + (2 * d + 1)) with hE
      have polynomial_relation_iff : w (((s : F) / cc - β) * a) ≤ E := by
        rw [map_mul]
        calc w ((s : F) / cc - β) * w (a : F) ≤ Real.exp (K * s0) * Real.exp (h + C * s0) :=
              mul_le_mul (h_loc_10644 w) ((h_lt_686 w).trans (h_loc_1924 w)) (apply_nonneg _ _) (Real.exp_pos _).le
          _ = Real.exp (h + (K + C) * s0) := by rw [← Real.exp_add]; ring_nf
          _ ≤ E := Real.exp_le_exp.2 (by linarith)
      have pol_110 : w ((N : F) / cc) ≤ E := by
        rw [map_div₀, place_nat_cast_eq_padic_pow, div_le_iff₀ (h_loc_827 w)]
        have integral_finset : C ≤ Real.exp (2 * d + 1) := by
          have := Real.add_one_le_exp (2 * (d : ℝ) + 1)
          rw [h_loc_13171]; linarith
        have h1 : C * N ≤ E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) :=
          calc C * N ≤ Real.exp (2 * d + 1) * Real.exp (C * s0) :=
                mul_le_mul integral_finset h_loc_10798 (by linarith) (Real.exp_pos _).le
            _ = Real.exp (2 * d + 1 + C * s0) := by rw [← Real.exp_add]
            _ ≤ Real.exp ((h + (K + C) * s0 + (2 * d + 1)) + (h - ((d : ℝ) - 1) * (C * s0))) :=
                Real.exp_le_exp.2 (by rw [h_loc_10744, h_loc_13171]; nlinarith)
            _ = E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) := by rw [hE, ← Real.exp_add]
        have h2 : E * Real.exp (h - ((d : ℝ) - 1) * (C * s0)) ≤ E * (C * w (cc : F)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          have := h_loc_196 w
          rw [div_le_iff₀ h_lt_213] at this
          linarith [h_le_6626 w]
        have h3 : C * N ≤ C * (E * w (cc : F)) := by linarith [h1.trans h2]
        exact le_of_mul_le_mul_left h3 h_lt_213
      calc w ((N : F) / cc - ((s : F) / cc - β) * a) ≤ w ((N : F) / cc) + w (((s : F) / cc - β) *
             a) :=
            infinite_place_sub_le_1 w _ _
        _ ≤ E + E := add_le_add pol_110 polynomial_relation_iff
        _ ≤ Real.exp 1 * E := by
            nlinarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos (h + (K + C) * s0 + (2 * d + 1))]
        _ = Real.exp (h + ((K + C) * s0 + (2 * d + 2))) := by rw [hE, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (h + number_field_degree_constant F d) := Real.exp_le_exp.2 (by linarith)
  have h_le_472 : translated_modular_norm.lie_hom_of_commutator g ≤ max (translated_modular_norm.lie_hom_of_commutator ξ₁) (translated_modular_norm.lie_hom_of_commutator ξ₂) + number_field_degree_constant F d := by
    set L := max (translated_modular_norm.lie_hom_of_commutator ξ₁) (translated_modular_norm.lie_hom_of_commutator ξ₂) with hL
    have h_lt_325 : 0 ≤ L := le_trans (integer_invariant_nonneg ξ₁) (le_max_left _ _)
    refine height_le_of_infinite_place_bound _ (by linarith) fun w => ?_
    have h_lt_1292 : 0 < w μ := w.pos_iff.2 hμ
    have h_loc_24381 : max (w (ξ₁ : F)) (w (ξ₂ : F)) ≤ Real.exp L := max_le
      ((infinite_place_le_exp w ξ₁).trans (Real.exp_le_exp.2 (le_max_left _ _)))
      ((infinite_place_le_exp w ξ₂).trans (Real.exp_le_exp.2 (le_max_right _ _)))
    have h_loc_21970 : M w = w μ * max (w (ξ₁ : F)) (w (ξ₂ : F)) := by
      simp only [h_arg_5284, ha, ha', map_mul]
      exact (mul_max_of_nonneg _ _ h_lt_1292.le).symm
    have h_loc_18451 : w (g : F) * M w ≤ Real.exp (C * s0) * Real.exp L := by
      have e : w (g : F) * M w = N * max (w (ξ₁ : F)) (w (ξ₂ : F)) := by
        rw [h_loc_21970, ← mul_assoc, mul_comm (w (g : F)), ← map_mul, hμg, place_nat_cast_eq_padic_pow]
      rw [e]
      exact mul_le_mul h_loc_10798 h_loc_24381 (le_trans (apply_nonneg _ _) (le_max_left _ _)) (Real.exp_pos _).le
    have h_loc_3483 : Real.exp (-(((d : ℝ) - 1) * (C * s0))) ≤ M w :=
      (Real.exp_le_exp.2 (by linarith)).trans (h_le_6626 w)
    calc w (g : F) = w (g : F) * M w / M w := by field_simp [(h_lt_1269 w).ne']
      _ ≤ Real.exp (C * s0) * Real.exp L / Real.exp (-(((d : ℝ) - 1) * (C * s0))) :=
          div_le_div₀ (by positivity) h_loc_18451 (Real.exp_pos _) h_loc_3483
      _ = Real.exp (L + (d : ℝ) * (C * s0)) := by
          rw [← Real.exp_add, ← Real.exp_sub]; ring_nf
      _ ≤ Real.exp (L + number_field_degree_constant F d) := Real.exp_le_exp.2 (by linarith)
  have h_loc_23435 : (d : ℝ) * h - number_field_degree_constant F d ≤ Real.log |((Algebra.norm ℤ cc : ℤ) : ℝ)| := by
    have h_loc_7345 : ∏ w : InfinitePlace F, w (cc : F) ^ w.mult = |((Algebra.norm ℤ cc : ℤ) : ℝ)| := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
      push_cast
      rfl
    rw [← h_loc_7345, Real.log_prod (fun w _ => (pow_pos (h_loc_827 w) _).ne')]
    simp_rw [Real.log_pow]
    have hlc : ∀ w : InfinitePlace F, Real.log (M w) - Real.log C ≤ Real.log (w (cc : F)) := by
      intro w
      rw [← Real.log_div (h_lt_1269 w).ne' h_lt_213.ne']
      exact Real.log_le_log (div_pos (h_lt_1269 w) h_lt_213) (h_loc_196 w)
    have h_loc_22687 : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
      rw [← hd]; exact_mod_cast InfinitePlace.sum_mult_eq
    have h1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (M w) - Real.log C) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (cc : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hlc w) (by positivity)
    have h2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (M w) - Real.log C) =
        (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w)) - d * Real.log C := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h_loc_22687]
    have h_le_8701 : Real.log C ≤ 2 * d + 1 := by
      have := Real.log_le_sub_one_of_pos h_lt_213
      rw [h_loc_13171] at this ⊢; linarith
    have h3 : (d : ℝ) * Real.log C ≤ number_field_degree_constant F d := by
      rw [hS]
      nlinarith [mul_le_mul_of_nonneg_left h_le_8701 (Nat.cast_nonneg d)]
    have hsum' : (d : ℝ) * h ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w) := hsum
    linarith
  refine ⟨a, cc, g, s - β' * cc, t + β' * a, (N : ℤ), sec_103, h_loc_15441, by exact_mod_cast (by omega : N ≠ 0),
    ?_, ?_, ?_, ?_, h_loc_16871, h_loc_15676, h_le_472, h_loc_23435⟩
  · unfold w_arith.derivation_finset_prod
    have : |((N : ℤ) : ℝ)| = N := by push_cast; exact abs_of_nonneg (Nat.cast_nonneg _)
    rw [this, max_eq_right h_loc_20311]
    linarith
  · apply RingOfIntegers.ext
    have key : ((N : ℕ) : F) * (ξ₁ : F) = (g : F) * (a : F) := by
      rw [ha]
      linear_combination (-(ξ₁ : F)) * hμg
    exact_mod_cast key
  · apply RingOfIntegers.ext
    have key : ((N : ℕ) : F) * ((ξ₂ : F) + sec_103 * ξ₁) = (g : F) * cc := by
      rw [h_loc_4545, ha, ha']
      linear_combination (-((ξ₂ : F) + sec_103 * ξ₁)) * hμg
    exact_mod_cast key
  · rw [Int.cast_natCast, ← hst]
    ring

end ExplicitBounds_1.EffectiveSubspace_1
