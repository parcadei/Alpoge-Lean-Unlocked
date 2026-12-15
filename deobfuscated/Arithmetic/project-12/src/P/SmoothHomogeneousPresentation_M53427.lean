import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical

namespace valuation_extension_condition_holds_8

theorem log_weight_nonpos {γ : Γ} (h0 : γ ≠ 0) (h1 : γ ≤ 1) : eta_100 γ ≤ 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx : x ≤ 1 := WithZero.coe_le_one.mp h1
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have : Multiplicative.toAdd x ≤ 0 := hx
  rcases (Prod.Lex.le_iff).mp this with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem le_one_of_coordinate_signs {γ : Γ} (h0 : γ ≠ 0) (hl : eta_100 γ ≤ 0) (ho : sum_109 γ = 0) : γ ≤ 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  refine WithZero.coe_le_one.mpr ?_
  show Multiplicative.toAdd x ≤ 0
  rcases hl.lt_or_eq with h | h
  · exact (Prod.Lex.le_iff).mpr (Or.inl h)
  · exact (Prod.Lex.le_iff).mpr (Or.inr ⟨h, le_of_eq ho⟩)

theorem exists_direction_positive_order {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData p K F D) {g : F} (hg : S.wei_121 g ≤ 1)
    (hc : ∀ c : K, ¬ S.wei_121 (g - algebraMap K F c) < 1) : ∃ d, 0 < sum_109 (S.w d g) := by
  by_contra eva_108
  simp only [not_exists, not_lt] at eva_108
  have symmetric_shear_conjugation : g ≠ 0 := by
    rintro rfl
    exact hc 0 (by simp)
  have hfin : (Function.support fun d => sum_109 (S.w d g)).Finite := S.fin g
  have szp_100 : ∀ d, sum_109 (S.w d g) = 0 := by
    have hs := S.sum g
    rw [finsum_eq_sum _ hfin] at hs
    have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun d _ => eva_108 d)).mp hs
    intro d
    by_contra h
    exact h (hz d (by simpa using h))
  have hle : ∀ d, S.w d g ≤ 1 := fun d =>
    le_one_of_coordinate_signs ((S.w d).ne_zero_iff.mpr symmetric_shear_conjugation)
      (by rw [S.size]; exact log_weight_nonpos ((S.wei_121).ne_zero_iff.mpr symmetric_shear_conjugation) hg) (szp_100 d)
  obtain ⟨c, hc'⟩ := S.regular g hle
  exact hc c hc'

theorem exists_coordinate_ratio_positive_order {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (u : Fin 4 → F) (hm : TranslatedFrame u S) :
    ∃ i j d, S.wei_121 (u i) = n746359 S.wei_121 u ∧ 0 < sum_109 (S.w d (u j / u i)) := by
  obtain ⟨i, j, hi, hc⟩ := hm
  have small_range_measure_transfer : u i ≠ 0 := by
    intro h
    apply hc 0
    simp [h]
  have hle : S.wei_121 (u j / u i) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((S.wei_121).ne_zero_iff.mpr small_range_measure_transfer)), hi]
    exact Finset.le_sup (f := fun k => S.wei_121 (u k)) (Finset.mem_univ j)
  obtain ⟨d, hd⟩ := exists_direction_positive_order S hle hc
  exact ⟨i, j, d, hi, hd⟩

def four_coordinate_perm : Perm (Fin 4) := swap 0 2 * swap 1 3

theorem quadruple_norm_perm {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (ρ : Perm (Fin 4)) :
    n746359 w (v ∘ ρ) = n746359 w v := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun k _ => Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ (ρ k))
  · refine Finset.sup_le fun k _ => ?_
    have := Finset.le_sup (f := fun k => w ((v ∘ ρ) k)) (Finset.mem_univ (ρ.symm k))
    simpa using this

theorem invariant_under_four_coordinate_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) : o153732 D w (v ∘ four_coordinate_perm) = o153732 D w v := by
  unfold o153732 pp
  rw [quadruple_norm_perm]
  simp [four_coordinate_perm, swap_apply_of_ne_of_ne, max_comm]

theorem separability_of_monic_family {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (I : Set (Fin 4)) (hI : I.Nonempty) (i : Fin 3)
    (hz : o153732 D w (mul_eq_map_inv_of_inv_eq i u) < f670928 D w u)
    (hei_103 : swap 1 i.succ 0 ∈ I ↔ swap 1 i.succ 1 ∈ I)
    (h23 : swap 1 i.succ 2 ∈ I ↔ swap 1 i.succ 3 ∈ I) :
    ∃ σ : Perm (Fin 4), o153732 D w (u ∘ σ) < f670928 D w u ∧
      (I = Set.univ ∨ I = {σ 0, σ 1}) := by
  set τ : Perm (Fin 4) := swap 1 i.succ with hτ
  have h_lt_6 : o153732 D w (u ∘ τ) < f670928 D w u := hz
  have szp_100 : ∀ k, ∃ m, k = τ m := fun k => ⟨τ.symm k, by simp⟩
  obtain ⟨com_109, matrix_comparison_of_local_data⟩ := hI
  by_cases a : τ 0 ∈ I
  · refine ⟨τ, h_lt_6, ?_⟩
    by_cases b : τ 2 ∈ I
    · left
      ext k
      obtain ⟨m, rfl⟩ := szp_100 k
      fin_cases m <;> simp [a, b, hei_103.mp a, h23.mp b]
    · right
      ext k
      obtain ⟨m, rfl⟩ := szp_100 k
      have def_100 : τ 3 ∉ I := fun h => b (h23.mpr h)
      fin_cases m <;> simp [a, b, def_100, hei_103.mp a, τ.injective.eq_iff]
  · have a1 : τ 1 ∉ I := fun h => a (hei_103.mpr h)
    have b : τ 2 ∈ I := by
      obtain ⟨m, rfl⟩ := szp_100 com_109
      fin_cases m
      · exact absurd matrix_comparison_of_local_data a
      · exact absurd matrix_comparison_of_local_data a1
      · exact matrix_comparison_of_local_data
      · exact h23.mpr matrix_comparison_of_local_data
    refine ⟨τ * four_coordinate_perm, ?_, Or.inr ?_⟩
    · have : u ∘ ⇑(τ * four_coordinate_perm) = (u ∘ τ) ∘ four_coordinate_perm := rfl
      rw [this, invariant_under_four_coordinate_perm]
      exact h_lt_6
    · ext k
      obtain ⟨m, rfl⟩ := szp_100 k
      have e0 : (τ * four_coordinate_perm) 0 = τ 2 := by
        show τ (four_coordinate_perm 0) = τ 2
        rw [show four_coordinate_perm 0 = 2 by decide]
      have e1 : (τ * four_coordinate_perm) 1 = τ 3 := by
        show τ (four_coordinate_perm 1) = τ 3
        rw [show four_coordinate_perm 1 = 3 by decide]
      rw [e0, e1]
      fin_cases m <;> simp [a, a1, b, h23.mp b, τ.injective.eq_iff]

def directional_valuation_condition : Prop := box_parametrization_principle fun {_ _} _ _ _ {D} u S _ q => ∀ I, I.Nonempty → Type_sym u S q I →
  TranslatedFrame u S → (∀ d, f670928 D (S.w d) u ≤ f670928 D S.wei_121 u) → exists_transformed_value_lt_threshold D S.wei_121 u

def homogeneous_presentation_condition : Prop := box_parametrization_principle fun {_ _} _ _ _ {D} u S _ q => ∀ I, Type_sym u S q I → TranslatedFrame u S →
  (∀ d, f670928 D (S.w d) u ≤ f670928 D S.wei_121 u) → ∀ i : Fin 3, o153732 D S.wei_121 (mul_eq_map_inv_of_inv_eq i u) < f670928 D S.wei_121 u →
  (swap 1 i.succ 0 ∈ I ↔ swap 1 i.succ 1 ∈ I) ∧
    (swap 1 i.succ 2 ∈ I ↔ swap 1 i.succ 3 ∈ I)

theorem directional_valuation_bound_of_top (h1 : directional_valuation_condition) (h2 : homogeneous_presentation_condition) : monomial_comparison_condition := by
  intro K F _ _ _ _ _ D u hs S q0 q hb eq_zero_of_rat_mul_integral hf I hI hT hM hE
  obtain ⟨i, hi⟩ := h1 K F D u hs S q0 q hb eq_zero_of_rat_mul_integral hf I hI hT hM hE
  obtain ⟨a, b⟩ := h2 K F D u hs S q0 q hb eq_zero_of_rat_mul_integral hf I hT hM hE i hi
  exact separability_of_monic_family D S.wei_121 u I hI i hi a b

def SmoothHomogeneousPresentation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : DirectionalValuationData 2 K F D) (q0 : F → F) (q : S.Dir → F → F) (I : Set (Fin 4)) :
    Prop :=
  Loc ∧ Com_101 D u ∧ (∃ t, FinitelyIndexedField S t) ∧ QuadraticValuationEstimates S.wei_121 S.δ0 q0 ∧ (∀ d, QuadraticValuationEstimates (S.w d) (S.δ d) (q d)) ∧
    Type_sym u S q I ∧ TranslatedFrame u S ∧ ∀ d, f670928 D (S.w d) u ≤ f670928 D S.wei_121 u

theorem pp_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (ρ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (v ∘ ρ) i j = pp D w v (ρ i) (ρ j) := by
  unfold pp
  rw [quadruple_norm_perm]
  rfl

theorem valuation_invariant_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (ρ : Perm (Fin 4)) : f670928 D w (v ∘ ρ) = f670928 D w v := by
  unfold f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pp_comp_perm]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ (ρ c.1, ρ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (v ∘ ρ) c.1 c.2)
      (Finset.mem_univ (ρ.symm c.1, ρ.symm c.2))
    simpa [pp_comp_perm] using this

theorem log_derivative_inv_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) {g : F}
    (hg : g ≠ 0) : exists_integral_adjoint_separator D g⁻¹ = -exists_integral_adjoint_separator D g := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem pp_symmetric {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) : pp D w v i j = pp D w v j i := by
  unfold pp
  congr 1
  by_cases hi : v i = 0
  · simp [hi]
  by_cases hj : v j = 0
  · simp [hj]
  have h : exists_integral_adjoint_separator D (v j / v i) = -exists_integral_adjoint_separator D (v i / v j) := by
    rw [show v j / v i = (v i / v j)⁻¹ by rw [inv_div]]
    exact log_derivative_inv_2 D (div_ne_zero hi hj)
  rw [h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (v j)]

theorem pair_height_swap_first {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) : o153732 D w (v ∘ swap 0 1) = o153732 D w v := by
  unfold o153732
  rw [pp_comp_perm, pp_comp_perm, show (swap 0 1 : Perm (Fin 4)) 0 = 1 by decide,
    show (swap 0 1 : Perm (Fin 4)) 1 = 0 by decide, show (swap 0 1 : Perm (Fin 4)) 2 = 2 by decide,
    show (swap 0 1 : Perm (Fin 4)) 3 = 3 by decide, pp_symmetric D w v 1 0]

theorem product_coordinates_1 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    eta_100 (a * b) = eta_100 a + eta_100 b ∧ sum_109 (a * b) = sum_109 a + sum_109 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add, neg_add]
  exact ⟨trivial, trivial⟩

theorem log_and_order_one : eta_100 (1 : Γ) = 0 ∧ sum_109 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero]
  exact ⟨rfl, rfl⟩

theorem valuation_coordinates_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) :
    eta_100 (a ^ n) = n * eta_100 a ∧ sum_109 (a ^ n) = n * sum_109 a := by
  induction n with
  | zero => simpa using log_and_order_one
  | succ n ih =>
    rw [pow_succ, (product_coordinates_1 (pow_ne_zero n ha) ha).1,
      (product_coordinates_1 (pow_ne_zero n ha) ha).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem lt_of_smaller_log {a b : Γ} (hb : b ≠ 0) (h : eta_100 a < eta_100 b) : a < b := by
  by_cases ha : a = 0
  · rw [ha]
    exact zero_lt_iff.mpr hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem leading_neg_of_lt_one {γ : Γ} (h0 : γ ≠ 0) (h : γ < 1) (ho : sum_109 γ = 0) : eta_100 γ < 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx : Multiplicative.toAdd x < 0 := WithZero.coe_lt_one.mp h
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at ho ⊢
  rcases Prod.Lex.lt_iff.mp hx with h1 | ⟨-, h2⟩
  · exact h1
  · exfalso
    have : (ofLex (Multiplicative.toAdd x)).2 < 0 := h2
    omega

theorem generic_fiber_relations_permute {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : Com_101 D u) (σ : Perm (Fin 4)) :
    Com_101 D (u ∘ σ) where
  eq := by
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ u]
    exact hs.eq
  ne i := hs.ne (σ i)
  off i j h := hs.off (σ i) (σ j) (σ.injective.ne h)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hs.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem translated_frame_comp_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} (h : TranslatedFrame u S)
    (σ : Perm (Fin 4)) : TranslatedFrame (u ∘ σ) S := by
  obtain ⟨i, j, hi, hc⟩ := h
  refine ⟨σ.symm i, σ.symm j, ?_, ?_⟩
  · rw [quadruple_norm_perm]
    simpa using hi
  · simpa using hc

theorem weighted_value_factorization {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (X : F) :
    exists_fixed_tripotent_of_idempotent w v X = w ((∏ i, v i) ^ 2 / v 0) ^ 7 * w X ^ 49 := by
  unfold exists_fixed_tripotent_of_idempotent
  rw [mul_div_right_comm, map_mul, map_pow, mul_pow, ← pow_mul]

theorem product_weight_mono {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    {X Y : F} (h : w X ≤ w Y) : exists_fixed_tripotent_of_idempotent w v X ≤ exists_fixed_tripotent_of_idempotent w v Y := by
  rw [weighted_value_factorization, weighted_value_factorization]
  gcongr

theorem fixed_tripotent_comp_eq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (a b : Perm (Fin 4)) (h : a 0 = b 0) (X : F) : exists_fixed_tripotent_of_idempotent w (u ∘ a) X = exists_fixed_tripotent_of_idempotent w (u ∘ b) X := by
  unfold exists_fixed_tripotent_of_idempotent
  simp only [Function.comp_apply, Equiv.prod_comp, h]

theorem dyadic_generic_fiber_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (h_loc_1176 : valuation_extension_hypothesis) (h_le_634 : number_field_tuple_bound)
    (hs : Com_101 D u) {w : Valuation F Γ} {δ q : F → F} (hw : w 2 < 1) (ha : WeightedFiberEstimate 2 w δ)
    (hf : QuadraticValuationEstimates w δ q) (σ : Perm (Fin 4)) (k : Fin 4) :
    integral_field_realization_norm_of_coords D w δ q (u ∘ σ) k ≤ max (integral_field_realization_norm_of_coords D w δ q u (σ k)) (w 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D w δ u) ∧
      (w 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D w δ u < integral_field_realization_norm_of_coords D w δ q u (σ k) →
        integral_field_realization_norm_of_coords D w δ q (u ∘ σ) k = integral_field_realization_norm_of_coords D w δ q u (σ k)) := by
  obtain ⟨h_le_8729, -⟩ := h_le_634 K F D (u ∘ σ) (generic_fiber_relations_permute hs σ) w δ q hw ha hf
  obtain ⟨h_loc_13632, -⟩ := h_le_634 K F D u hs w δ q hw ha hf
  have h1 : ∃ c : Perm (Fin 4) × F, c.1 0 = k ∧ valuation_constraint D w δ q ((u ∘ σ) ∘ c.1) c.2 := by
    obtain ⟨τ, E, h0, hE⟩ := h_le_8729 k
    exact ⟨(τ, E), h0, hE⟩
  have h2 : ∃ c : Perm (Fin 4) × F, c.1 0 = σ k ∧ valuation_constraint D w δ q (u ∘ c.1) c.2 := by
    obtain ⟨τ, E, h0, hE⟩ := h_loc_13632 (σ k)
    exact ⟨(τ, E), h0, hE⟩
  unfold integral_field_realization_norm_of_coords
  rw [dif_pos h1, dif_pos h2]
  obtain ⟨e1, n1⟩ := h1.choose_spec
  obtain ⟨e2, power_growth_estimate_of_le_pow⟩ := h2.choose_spec
  generalize h1.choose = a at e1 n1 ⊢
  generalize h2.choose = b at e2 power_growth_estimate_of_le_pow ⊢
  obtain ⟨-, hN2⟩ := h_le_634 K F D (u ∘ b.1) (generic_fiber_relations_permute hs b.1) w δ q hw ha hf
  have hρ : (b.1⁻¹ * (σ * a.1) : Perm (Fin 4)) 0 = 0 := by
    rw [Perm.mul_apply, Perm.mul_apply, e1, ← e2]
    simp
  have hcomp : (u ∘ b.1) ∘ ⇑(b.1⁻¹ * (σ * a.1)) = (u ∘ σ) ∘ a.1 := by
    funext x
    simp
  have hd := (hN2 b.2 power_growth_estimate_of_le_pow).2 _ a.2 hρ (by rw [hcomp]; exact n1)
  rw [(h_loc_1176 K F D u hs w δ q hw ha hf).2.1 b.1] at hd
  have hp : exists_fixed_tripotent_of_idempotent w ((u ∘ σ) ∘ a.1) a.2 = exists_fixed_tripotent_of_idempotent w (u ∘ b.1) a.2 :=
    fixed_tripotent_comp_eq w u (σ * a.1) b.1 (by rw [Perm.mul_apply, e1, e2]) a.2
  rw [hp]
  have key : w a.2 = w (b.2 - (b.2 - a.2)) := by rw [sub_sub_cancel]
  constructor
  · rcases le_total (w b.2) (w (b.2 - a.2)) with h | h
    · have : w a.2 ≤ w (b.2 - a.2) := by
        rw [key]
        exact (w.map_sub _ _).trans (max_le h le_rfl)
      exact le_max_of_le_right ((product_weight_mono w _ this).trans hd)
    · have : w a.2 ≤ w b.2 := by
        rw [key]
        exact (w.map_sub _ _).trans (max_le le_rfl h)
      exact le_max_of_le_left (product_weight_mono w _ this)
  · intro hlt
    have hlt' : w (b.2 - a.2) < w b.2 := by
      by_contra hc
      push_neg at hc
      exact absurd (hd.trans_lt hlt) (not_lt.mpr (product_weight_mono w _ hc))
    have hab : w a.2 = w b.2 := by
      rw [key]
      exact w.map_sub_eq_of_lt_left hlt'
    rw [weighted_value_factorization, weighted_value_factorization, hab]

theorem homogeneous_presentation_perm {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I) (σ : Perm (Fin 4)) :
    SmoothHomogeneousPresentation (u ∘ σ) S q0 q (σ ⁻¹' I) := by
  obtain ⟨hL, hs, hb, eq_zero_of_rat_mul_integral, hf, ⟨h_finite_128, hT⟩, hM, hE⟩ := hS
  have h_loc_1176 : valuation_extension_hypothesis := hL.2.1
  have h_loc_21030 : pol_101 := hL.2.2.1
  have h_le_634 : number_field_tuple_bound := hL.2.2.2.1
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (_root_.map_ne_zero _).mpr two_ne_zero
  have hw0 : S.wei_121 2 < 1 := by simpa using S.small
  have h_loc_8549 : eta_100 (S.wei_121 2) < 0 :=
    leading_neg_of_lt_one ((S.wei_121).ne_zero_iff.mpr h2) hw0 (S.sum_compl_eq_zero_1 2)
  have h_loc_1669 : ∀ d, eta_100 (S.w d 2) < 0 := fun d => by rw [S.size]; exact h_loc_8549
  have h_loc_18223 : ∀ d, S.w d 2 < 1 := fun d =>
    lt_of_smaller_log one_ne_zero (by rw [log_and_order_one.1]; exact h_loc_1669 d)
  have finite_criterion_of_specialization : ∀ d, sum_109 (S.w d 2) = 0 := fun d => by
    have := S.const d 2
    rwa [map_ofNat] at this
  have bottom_orthogonal_splitting := h_loc_1176 K F D u hs S.wei_121 S.δ0 q0 hw0 S.mul_vec_projection eq_zero_of_rat_mul_integral
  have analytic_curve_condition_holds : ∀ d, _ := fun d => h_loc_1176 K F D u hs (S.w d) (S.δ d) (q d) (h_loc_18223 d) (S.ap d) (hf d)
  refine ⟨hL, generic_fiber_relations_permute hs σ, hb, eq_zero_of_rat_mul_integral, hf, ⟨?_, ?_⟩, translated_frame_comp_permutation hM σ, ?_⟩
  · intro d
    show sum_109 (arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) (u ∘ σ)) = 0
    rw [(analytic_curve_condition_holds d).2.1 σ]
    exact h_finite_128 d
  · intro k d
    rw [bottom_orthogonal_splitting.2.1 σ]
    have hR : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u ≠ 0 := bottom_orthogonal_splitting.1
    have h_loc_13445 : arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u ≠ 0 := (analytic_curve_condition_holds d).1
    have h_loc_17252 : S.w d 2 ≠ 0 := (S.w d).ne_zero_iff.mpr h2
    have hm := product_coordinates_1 (pow_ne_zero 49 h_loc_17252) h_loc_13445
    have hp := valuation_coordinates_pow h_loc_17252 49
    have hla : eta_100 (S.w d 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) < eta_100 (arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u) := by
      rw [hm.1, hp.1, h_loc_21030 K F D u hs S q0 q hb eq_zero_of_rat_mul_integral hf d]
      have := h_loc_1669 d
      push_cast
      linarith
    have h_mem_925 := lt_of_smaller_log hR hla
    have h_le_4113 : sum_109 (S.w d 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) = 0 := by
      rw [hm.2, hp.2, finite_criterion_of_specialization d]
      have : sum_109 (arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) = 0 := h_finite_128 d
      rw [this]
      ring
    obtain ⟨hle, heq⟩ := dyadic_generic_fiber_bound h_loc_1176 h_le_634 hs (h_loc_18223 d) (S.ap d) (hf d) σ k
    obtain ⟨hI, hnI⟩ := hT (σ k) d
    constructor
    · intro hk
      rw [heq (by rw [hI hk]; exact h_mem_925), hI hk]
    · intro hk
      obtain ⟨Y, h_mem_1528, h_loc_16465, h_lt_234⟩ := hnI hk
      refine ⟨max Y _, ?_, hle.trans (max_le_max h_loc_16465 le_rfl), max_lt h_lt_234 h_mem_925⟩
      rcases max_choice Y (S.w d 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) with h | h <;> rw [h]
      · exact h_mem_1528
      · exact h_le_4113
  · intro d
    rw [valuation_invariant_comp_perm, valuation_invariant_comp_perm]
    exact hE d

theorem order_zero_2 : sum_109 (0 : Γ) = 0 := by
  simp [sum_109]

theorem order_one_7 : sum_109 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem zero_order_mul {a b : Γ} (ha : sum_109 a = 0) (hb : sum_109 b = 0) : sum_109 (a * b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [sum_109]
  rcases eq_or_ne b 0 with rfl | analytic_polynomial_condition_of_special_linear
  · simp [sum_109]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp analytic_polynomial_condition_of_special_linear
  rw [← WithZero.coe_mul]
  simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add] at ha hb ⊢
  linarith

theorem order_inv_eq_zero_2 {a : Γ} (ha : sum_109 a = 0) : sum_109 a⁻¹ = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [sum_109]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  rw [← WithZero.coe_inv]
  simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg] at ha ⊢
  linarith

theorem order_div_zero {a b : Γ} (ha : sum_109 a = 0) (hb : sum_109 b = 0) : sum_109 (a / b) = 0 := by
  rw [div_eq_mul_inv]
  exact zero_order_mul ha (order_inv_eq_zero_2 hb)

theorem zero_order_stable_pow {a : Γ} (ha : sum_109 a = 0) (n : ℕ) : sum_109 (a ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact order_one_7
  | succ n ih => rw [pow_succ]; exact zero_order_mul ih ha

theorem zero_order_max {a b : Γ} (ha : sum_109 a = 0) (hb : sum_109 b = 0) : sum_109 (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem order_min_eq_zero_3 {a b : Γ} (ha : sum_109 a = 0) (hb : sum_109 b = 0) : sum_109 (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem order_sup_of_order_zero {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i, sum_109 (f i) = 0) :
    sum_109 (s.sup f) = 0 := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sup_empty]; exact order_zero_2
  | cons a s _ ih =>
    rw [Finset.sup_cons]
    rcases le_total (f a) (s.sup f) with h | h
    · rw [sup_of_le_right h]; exact ih
    · rw [sup_of_le_left h]; exact hf a

theorem tuple_order_zero {F : Type} [Field F] {w : Valuation F Γ} (h0 : ∀ g, sum_109 (w g) = 0)
    (v : Fin 4 → F) : sum_109 (n746359 w v) = 0 :=
  order_sup_of_order_zero _ _ fun i => h0 (v i)

theorem pair_order_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (h0 : ∀ g, sum_109 (w g) = 0) (v : Fin 4 → F) (i j : Fin 4) :
    sum_109 (pp D w v i j) = 0 := by
  unfold pp
  exact order_div_zero (h0 _) (zero_order_stable_pow (tuple_order_zero h0 v) 2)

theorem wronskian_height_order_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (h0 : ∀ g, sum_109 (w g) = 0) (v : Fin 4 → F) : sum_109 (f670928 D w v) = 0 := by
  unfold f670928
  exact order_sup_of_order_zero _ _ fun c => pair_order_zero D h0 v c.1 c.2

theorem differential_bound_order_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (h0 : ∀ g, sum_109 (w g) = 0) (v : Fin 4 → F) : sum_109 (o153732 D w v) = 0 := by
  unfold o153732
  exact zero_order_max (pair_order_zero D h0 v 0 1) (pair_order_zero D h0 v 2 3)

theorem scaled_height_order_zero {F : Type} [Field F] {w : Valuation F Γ} (h0 : ∀ g, sum_109 (w g) = 0)
    (v : Fin 4 → F) : sum_109 (scaled_from_cols_weight_le w v) = 0 := by
  unfold scaled_from_cols_weight_le
  exact order_div_zero (order_min_eq_zero_3 (zero_order_max (h0 _) (h0 _))
    (zero_order_max (h0 _) (h0 _))) (tuple_order_zero h0 v)

theorem jacobian_order_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, sum_109 (w g) = 0) (v : Fin 4 → F) :
    sum_109 (jacobian_matrix_identity D w δ v) = 0 := by
  unfold jacobian_matrix_identity
  exact order_div_zero (h0 _) (zero_order_stable_pow (tuple_order_zero h0 v) 4)

theorem threshold_order_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, sum_109 (w g) = 0) (v : Fin 4 → F) :
    sum_109 (w_arith.LevelSeven_1.valuation_threshold_1 D w δ v) = 0 := by
  unfold w_arith.LevelSeven_1.valuation_threshold_1
  split_ifs
  · exact zero_order_mul (h0 _) (zero_order_stable_pow (tuple_order_zero h0 v) 3)
  · exact jacobian_order_zero D δ h0 v
  · exact jacobian_order_zero D δ h0 _

theorem product_bound_order_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, sum_109 (w g) = 0)
    (v : Fin 4 → F) : sum_109 (w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ v) = 0 := by
  have e := wronskian_height_order_zero D h0 v
  have n := differential_bound_order_zero D h0 v
  have s := scaled_height_order_zero h0 v
  have j := threshold_order_zero D δ h0 v
  have a := tuple_order_zero h0 v
  unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
  refine zero_order_max (zero_order_max ?_ ?_) (zero_order_max ?_ ?_)
  · exact zero_order_stable_pow (zero_order_mul e n) 7
  · exact zero_order_stable_pow (order_div_zero (zero_order_mul
      (zero_order_stable_pow (order_div_zero (h0 _) a) 7) (zero_order_stable_pow e 2))
      (zero_order_stable_pow s 5)) 7
  · exact zero_order_mul (zero_order_stable_pow (zero_order_mul s e) 6)
      (zero_order_stable_pow j 8)
  · exact zero_order_stable_pow j 14

theorem comparison_bound_order_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, sum_109 (w g) = 0)
    (v : Fin 4 → F) : sum_109 (w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ v) = 0 := by
  unfold w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons
  split_ifs
  · exact product_bound_order_zero D δ h0 _
  · exact zero_order_stable_pow (zero_order_max (wronskian_height_order_zero D h0 v)
      (order_sup_of_order_zero _ _ fun k => jacobian_order_zero D δ h0 _)) 14

theorem weight_le_of_le {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : eta_100 a ≤ eta_100 b := by
  have hb : b ≠ 0 := fun e => ha (le_zero_iff.mp (e ▸ h))
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem value_lt_of_smaller_log {a b : Γ} (hb : b ≠ 0) (h : eta_100 a < eta_100 b) : a < b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_iff.mpr hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr (not_le.mp fun hyx => ?_)
  have hyx' : Multiplicative.toAdd y ≤ Multiplicative.toAdd x := hyx
  rcases (Prod.Lex.le_iff).mp hyx' with h' | ⟨h', _⟩
  · exact absurd h (not_lt.mpr h'.le)
  · exact absurd h (not_lt.mpr h'.le)

theorem eq_of_coordinates_eq_1 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : eta_100 a = eta_100 b)
    (ho : sum_109 a = sum_109 b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  have hxy : x = y :=
    Multiplicative.toAdd.injective (ofLex.injective (Prod.ext hl ho))
  rw [hxy]

theorem directional_two_lt_one_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  by_cases h2 : (2 : F) = 0
  · rw [h2, map_zero]
    exact zero_lt_one
  have h0 : S.wei_121 2 ≠ 0 := (S.wei_121).ne_zero_iff.mpr h2
  have hs : S.wei_121 2 < 1 := S.small
  have exists_dense_bounded_degree_sequence : (1 : Γ) ≠ 0 := one_ne_zero
  have hl : eta_100 (S.wei_121 2) < eta_100 1 := by
    rcases (weight_le_of_le h0 hs.le).lt_or_eq with h | h
    · exact h
    · exact absurd (eq_of_coordinates_eq_1 h0 exists_dense_bounded_degree_sequence h (by rw [S.sum_compl_eq_zero_1, order_one_7])) hs.ne
  apply value_lt_of_smaller_log exists_dense_bounded_degree_sequence
  rw [S.size]
  exact hl

theorem tuple_bound_mono_1 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) {X X' : F}
    (h : w X ≤ w X') : exists_fixed_tripotent_of_idempotent w v X ≤ exists_fixed_tripotent_of_idempotent w v X' := by
  have key : ∀ E : F, exists_fixed_tripotent_of_idempotent w v E = (w (∏ i, v i) ^ 2 * w E ^ 7 / w (v 0)) ^ 7 := by
    intro E
    rw [exists_fixed_tripotent_of_idempotent, map_div₀, map_mul, map_pow, map_pow]
  rw [key, key, div_eq_mul_inv, div_eq_mul_inv]
  exact pow_le_pow_left' (mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _) 7


theorem smooth_presentation_perm {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I) (σ : Perm (Fin 4)) (E : F)
    (hE : valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ σ) E) :
    (σ 0 ∈ I → exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ σ) E = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u) ∧
      (σ 0 ∉ I → exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ σ) E < arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u) := by
  have h_loc_17533 := homogeneous_presentation_perm hS σ
  obtain ⟨hL, hs, hB, hF0, hF, ⟨-, hT⟩, hM, -⟩ := hS
  obtain ⟨-, h_loc_15387, -, h_arg_9993, h_arg_4667, -⟩ := hL
  have h_le_5022 : Com_101 D (u ∘ σ) := h_loc_17533.2.1
  obtain ⟨-, -, d, -, -⟩ := exists_coordinate_ratio_positive_order S u hM
  have hnl := h_arg_9993 K F D u hs (S.w d) (S.δ d) (q d) (directional_two_lt_one_2 S d) (S.ap d) (hF d)
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      valuation_constraint D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := by
    obtain ⟨τ, E', h0, h1⟩ := hnl.1 (σ 0)
    exact ⟨(τ, E'), h0, h1⟩
  have h_loc_21909 : integral_field_realization_norm_of_coords D (S.w d) (S.δ d) (q d) u (σ 0) =
      exists_fixed_tripotent_of_idempotent (S.w d) (u ∘ hex.choose.1) hex.choose.2 := by
    unfold integral_field_realization_norm_of_coords
    exact dite_eq_left_of_eq_true (eq_true hex)
  obtain ⟨hc0, hle_121⟩ := hex.choose_spec
  set c := hex.choose.1 with hc
  set E' := hex.choose.2 with h_arg_9805
  have h_lt_505 : (σ⁻¹ * c) 0 = 0 := by
    simp [Perm.mul_apply, hc0]
  have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * c) = u ∘ c := by
    funext x
    simp
  have h_loc_20630 := h_arg_4667 K F D (u ∘ σ) h_le_5022 S q0 q hB hF0 hF d (σ⁻¹ * c) E E' h_lt_505 hE
    (by rw [hcomp]; exact hle_121)
  have hsy := h_loc_15387 K F D u hs S.wei_121 S.δ0 q0 S.small S.mul_vec_projection hF0
  rw [hsy.2.1 σ] at h_loc_20630
  have hlo_118 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u ≠ 0 := hsy.1
  have h_loc_5951 : sum_109 (arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u) = 0 := comparison_bound_order_zero D S.δ0 S.sum_compl_eq_zero_1 u
  have h_loc_18716 : S.wei_121 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u < arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u :=
    mul_lt_of_lt_one_left (zero_lt_iff.mpr hlo_118) (pow_lt_one₀ zero_le S.small (by norm_num))
  have h_le_8053 := lt_of_le_of_lt h_loc_20630 h_loc_18716
  set y := (∏ i, (u ∘ σ) i) ^ 2 * E' ^ 7 / (u ∘ σ) 0 with hy
  have e1 : (∏ i, (u ∘ c) i) ^ 2 * E' ^ 7 / (u ∘ c) 0 = y := by
    rw [hy, Function.comp_apply, Function.comp_apply, hc0]
    congr 3
    exact (Equiv.prod_comp c u).trans (Equiv.prod_comp σ u).symm
  have h_loc_14963 : integral_field_realization_norm_of_coords D (S.w d) (S.δ d) (q d) u (σ 0) = S.w d (y ^ 7) := by
    rw [h_loc_21909, exists_fixed_tripotent_of_idempotent, e1, map_pow]
  have hy0 : exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ σ) E' = S.wei_121 (y ^ 7) := by
    rw [exists_fixed_tripotent_of_idempotent, map_pow]
  have log_height_le_of_size_bound : eta_100 (S.wei_121 (y ^ 7)) = eta_100 (S.w d (y ^ 7)) := (S.size d _).symm
  have finite_criterion_of_specialization : sum_109 (S.wei_121 (y ^ 7)) = 0 := S.sum_compl_eq_zero_1 _
  have hmax : exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ σ) E ≤ max (exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ σ) E') (exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ σ) (E - E')) := by
    have h : S.wei_121 E ≤ max (S.wei_121 E') (S.wei_121 (E - E')) := by
      calc S.wei_121 E = S.wei_121 (E' + (E - E')) := by rw [add_sub_cancel]
        _ ≤ _ := S.wei_121.map_add _ _
    rcases le_max_iff.mp h with h | h
    · exact le_max_of_le_left (tuple_bound_mono_1 _ _ h)
    · exact le_max_of_le_right (tuple_bound_mono_1 _ _ h)
  constructor
  · intro hk
    have wed_100 : S.w d (y ^ 7) = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
      rw [← h_loc_14963]
      exact (hT (σ 0) d).1 hk
    have eva_108 : S.wei_121 (y ^ 7) ≠ 0 := by
      have h1 : S.w d (y ^ 7) ≠ 0 := by rw [wed_100]; exact hlo_118
      exact (S.wei_121).ne_zero_iff.mpr ((S.w d).ne_zero_iff.mp h1)
    have heq : exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ σ) E' = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
      rw [hy0]
      exact eq_of_coordinates_eq_1 eva_108 hlo_118 (by rw [log_height_le_of_size_bound, wed_100]) (by rw [finite_criterion_of_specialization, h_loc_5951])
    have h_loc_20890 : S.wei_121 (E - E') < S.wei_121 E' := by
      by_contra has_independent_restrictions
      have h2 := tuple_bound_mono_1 S.wei_121 (u ∘ σ) (not_lt.mp has_independent_restrictions)
      rw [heq] at h2
      exact absurd h_le_8053 (not_lt.mpr h2)
    have h_le_923 : S.wei_121 E = S.wei_121 E' := S.wei_121.map_eq_of_sub_lt h_loc_20890
    rw [← heq]
    exact le_antisymm (tuple_bound_mono_1 _ _ h_le_923.le) (tuple_bound_mono_1 _ _ h_le_923.ge)
  · intro hk
    obtain ⟨Y, h_mem_1528, h_loc_12185, h_loc_7534⟩ := (hT (σ 0) d).2 hk
    rw [h_loc_14963] at h_loc_12185
    have h1 : exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ σ) E' < arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
      rw [hy0]
      by_cases hz : S.w d (y ^ 7) = 0
      · have h7 : y ^ 7 = 0 := (S.w d).zero_iff.mp hz
        rw [h7, map_zero]
        exact zero_lt_iff.mpr hlo_118
      · have h_ne_zero_726 : Y ≠ 0 := fun h => hz (le_antisymm (h ▸ h_loc_12185) zero_le)
        have h_loc_2689 : eta_100 Y < eta_100 (arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u) := by
          rcases (weight_le_of_le h_ne_zero_726 h_loc_7534.le).lt_or_eq with h | h
          · exact h
          · exact absurd (eq_of_coordinates_eq_1 h_ne_zero_726 hlo_118 h (by rw [h_mem_1528, h_loc_5951])) h_loc_7534.ne
        apply value_lt_of_smaller_log hlo_118
        rw [log_height_le_of_size_bound]
        exact lt_of_le_of_lt (weight_le_of_le hz h_loc_12185) h_loc_2689
    exact lt_of_le_of_lt hmax (max_lt h1 h_le_8053)


theorem smooth_presentation_coordinate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I) :
    ∀ i j, i ≠ j → S.wei_121 (u i) < n746359 S.wei_121 u → S.wei_121 (u j) = n746359 S.wei_121 u := by
  intro a b hab ha
  obtain ⟨-, hs, -, -, -, -, ⟨i, j, hi, hc⟩, -⟩ := hS
  by_contra analytic_polynomial_condition_of_special_linear
  have hb : S.wei_121 (u b) < n746359 S.wei_121 u :=
    lt_of_le_of_ne (Finset.le_sup (f := fun k => S.wei_121 (u k)) (Finset.mem_univ b)) analytic_polynomial_condition_of_special_linear
  have small_range_measure_transfer : u i ≠ 0 := hs.ne i
  have hpos : 0 < S.wei_121 (u i) := zero_lt_iff.mpr ((S.wei_121).ne_zero_iff.mpr small_range_measure_transfer)
  have small : ∀ x : F, S.wei_121 x < n746359 S.wei_121 u → S.wei_121 (x / u i) < 1 := fun x hx => by
    rw [map_div₀, div_lt_one₀ hpos, hi]
    exact hx
  have hia : i ≠ a := fun h => ha.ne (h ▸ hi)
  have hib : i ≠ b := fun h => hb.ne (h ▸ hi)
  by_cases hji : j = i
  · apply hc 1
    rw [hji, div_self small_range_measure_transfer, map_one, sub_self, map_zero]
    exact zero_lt_one
  by_cases h_ne_28 : j = a
  · apply hc 0
    rw [map_zero, sub_zero, h_ne_28]
    exact small _ ha
  by_cases h_loc_6251 : j = b
  · apply hc 0
    rw [map_zero, sub_zero, h_loc_6251]
    exact small _ hb
  have hu : ∀ a b i j : Fin 4, a ≠ b → i ≠ a → i ≠ b → j ≠ i → j ≠ a → j ≠ b →
      (Finset.univ : Finset (Fin 4)) = {j, i, a, b} := by decide
  have hsum := hs.eq
  rw [hu a b i j hab hia hib hji h_ne_28 h_loc_6251, Finset.sum_insert (by simp [hji, h_ne_28, h_loc_6251]),
    Finset.sum_insert (by simp [hia, hib]), Finset.sum_pair hab] at hsum
  apply hc (-1)
  have e : u j / u i - algebraMap K F (-1) = -(u a + u b) / u i := by
    rw [map_neg, map_one, sub_neg_eq_add, eq_div_iff small_range_measure_transfer, add_mul, div_mul_cancel₀ _ small_range_measure_transfer]
    linear_combination hsum
  rw [e]
  apply small
  rw [Valuation.map_neg]
  exact (S.wei_121).map_add_lt ha hb

theorem weighted_seventh_power_bound {N a b c x y : Γ} (hN : 0 < N) (hb : b ≤ N) (hc : c ≤ N)
    (h : N * x ≤ b * y) : a * c * x ^ 7 ≤ a * b * y ^ 7 := by
  have hxy : x ≤ y := by
    have h2 : N * x ≤ N * y := h.trans (by gcongr)
    exact le_of_mul_le_mul_left h2 hN
  calc a * c * x ^ 7 = a * (c * x) * x ^ 6 := by rw [pow_succ' x 6]; ac_rfl
    _ ≤ a * (N * x) * y ^ 6 := by gcongr
    _ ≤ a * (b * y) * y ^ 6 := by gcongr
    _ = a * b * y ^ 7 := by rw [pow_succ' y 6]; ac_rfl

theorem linear_combination_regroup {F : Type} [Field F] (w : Valuation F Γ) {N : Γ}
    {a a' c c' x x' y y' : F} (hN : 0 < N) (ha : w a ≤ N) (ha' : w a' ≤ N) (hc : w c ≤ N)
    (hc' : w c' ≤ N) (h0 : a + a' + c + c' = 0) (h1 : a * x + a' * x' + c * y + c' * y' = 0)
    (hs : w (a + a') = N) :
    w (a * c * (x - y) ^ 7) ≤ max (w (a * a' * (x - x') ^ 7)) (w (c * c' * (y - y') ^ 7)) := by
  have e : (a + a') * (x - y) = a' * (x - x') + c' * (y - y') := by
    linear_combination h1 - y * h0
  have h2 : N * w (x - y) ≤ max (w a' * w (x - x')) (w c' * w (y - y')) := by
    rw [← hs, ← map_mul, e, ← map_mul, ← map_mul]
    exact w.map_add _ _
  simp only [map_mul, map_pow]
  rcases le_max_iff.mp h2 with h | h
  · exact le_max_of_le_left (weighted_seventh_power_bound hN ha' hc h)
  · rw [mul_comm (w a) (w c)]
    exact le_max_of_le_right (weighted_seventh_power_bound hN hc' ha h)

theorem pair_weight_eq_log_deriv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : Com_101 D u) (i j : Fin 4) :
    pp D w u i j = w (u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) / n746359 w u ^ 2 := by
  have hi := hs.ne i
  have hj := hs.ne j
  have e : exists_integral_adjoint_separator D (u i / u j) = D (u i) / u i - D (u j) / u j := by
    unfold exists_integral_adjoint_separator
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  unfold pp
  rw [e]

theorem differential_height_le_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : Com_101 D u) (h : w (u 0 + u 1) = n746359 w u) :
    f670928 D w u ≤ o153732 D w u := by
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
  have hN : 0 < n746359 w u :=
    (zero_lt_iff.mpr (w.ne_zero_iff.mpr (hs.ne 0))).trans_le (hle 0)
  have h0 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hl : ∀ i, u i * (D (u i) / u i) = D (u i) := fun i => mul_div_cancel₀ _ (hs.ne i)
  have h1 : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h0, map_zero]
  have theta_coordinate_value_pow_four_transform : ∀ a a' c c' : Fin 4, u a + u a' + u c + u c' = 0 →
      D (u a) + D (u a') + D (u c) + D (u c') = 0 → w (u a + u a') = n746359 w u →
      pp D w u a c ≤ max (pp D w u a a') (pp D w u c c') := by
    intro a a' c c' e0 e1 e2
    have k := linear_combination_regroup w (x := D (u a) / u a) (x' := D (u a') / u a')
      (y := D (u c) / u c) (y' := D (u c') / u c') hN (hle a) (hle a') (hle c) (hle c') e0
      (by rw [hl, hl, hl, hl]; exact e1) e2
    rw [pair_weight_eq_log_deriv D u w hs, pair_weight_eq_log_deriv D u w hs, pair_weight_eq_log_deriv D u w hs]
    rcases le_max_iff.mp k with k | k
    · exact le_max_of_le_left (div_le_div_of_nonneg_right k zero_le)
    · exact le_max_of_le_right (div_le_div_of_nonneg_right k zero_le)
  have h' : w (u 1 + u 0) = n746359 w u := by rwa [add_comm]
  have prime_value_eq_inv : pp D w u 0 1 ≤ o153732 D w u := le_max_left _ _
  have h_le_8510 : pp D w u 2 3 ≤ o153732 D w u := le_max_right _ _
  have h_loc_2733 : pp D w u 1 0 ≤ o153732 D w u := pp_symmetric D w u 0 1 ▸ prime_value_eq_inv
  have h_le_8720 : pp D w u 3 2 ≤ o153732 D w u := pp_symmetric D w u 2 3 ▸ h_le_8510
  have h_le_2707 : pp D w u 0 2 ≤ o153732 D w u := (theta_coordinate_value_pow_four_transform 0 1 2 3 h0 h1 h).trans (max_le prime_value_eq_inv h_le_8510)
  have translated_term_eq_add_sub : pp D w u 0 3 ≤ o153732 D w u :=
    (theta_coordinate_value_pow_four_transform 0 1 3 2 (by linear_combination h0) (by linear_combination h1) h).trans
      (max_le prime_value_eq_inv h_le_8720)
  have inf_preserves_matrix_invariants : pp D w u 1 2 ≤ o153732 D w u :=
    (theta_coordinate_value_pow_four_transform 1 0 2 3 (by linear_combination h0) (by linear_combination h1) h').trans
      (max_le h_loc_2733 h_le_8510)
  have h_loc_5370 : pp D w u 1 3 ≤ o153732 D w u :=
    (theta_coordinate_value_pow_four_transform 1 0 3 2 (by linear_combination h0) (by linear_combination h1) h').trans
      (max_le h_loc_2733 h_le_8720)
  have h_le_8051 : pp D w u 2 0 ≤ o153732 D w u := pp_symmetric D w u 0 2 ▸ h_le_2707
  have h_le_1088 : pp D w u 3 0 ≤ o153732 D w u := pp_symmetric D w u 0 3 ▸ translated_term_eq_add_sub
  have h_le_7973 : pp D w u 2 1 ≤ o153732 D w u := pp_symmetric D w u 1 2 ▸ inf_preserves_matrix_invariants
  have h_le_839 : pp D w u 3 1 ≤ o153732 D w u := pp_symmetric D w u 1 3 ▸ h_loc_5370
  have pd : ∀ i, pp D w u i i ≤ o153732 D w u := fun i => by
    rw [pair_weight_eq_log_deriv D u w hs]
    simp
  unfold f670928
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j
  exacts [pd 0, prime_value_eq_inv, h_le_2707, translated_term_eq_add_sub, h_loc_2733, pd 1, inf_preserves_matrix_invariants, h_loc_5370, h_le_8051, h_le_7973, pd 2, h_le_8510, h_le_1088, h_le_839, h_le_8720, pd 3]

theorem tuple_estimate_of_unique_small_entry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : Com_101 D u) (hz : o153732 D w u < f670928 D w u)
    (h1 : ∀ i j, i ≠ j → w (u i) < n746359 w u → w (u j) = n746359 w u) : ∀ i, w (u i) = n746359 w u := by
  intro i
  by_contra mul_vec_mem_kernel
  have hi : w (u i) < n746359 w u :=
    lt_of_le_of_ne (Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)) mul_vec_mem_kernel
  refine hz.not_ge (differential_height_le_bound D u w hs ?_)
  have h0 : u 0 + u 1 = -(u 2 + u 3) := by
    have := hs.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have key : ∀ a b : Fin 4, a ≠ b → w (u a) < n746359 w u → w (u a + u b) = n746359 w u := by
    intro a b hab ha
    have hb := h1 a b hab ha
    rw [← hb] at ha ⊢
    exact w.map_add_eq_of_lt_right ha
  fin_cases i
  · exact key 0 1 (by decide) hi
  · rw [add_comm]
    exact key 1 0 (by decide) hi
  · rw [h0, Valuation.map_neg]
    exact key 2 3 (by decide) hi
  · rw [h0, Valuation.map_neg, add_comm]
    exact key 3 2 (by decide) hi

theorem exists_integral_adjoint_separator_div {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : exists_integral_adjoint_separator D (g / h) = exists_integral_adjoint_separator D g - exists_integral_adjoint_separator D h := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem square_corner_bounds_of_strict_gap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : Com_101 D u) (hz : o153732 D w u < f670928 D w u)
    (hu : ∀ i, w (u i) = n746359 w u) : SquareCornerBounds D w u := by
  have hN : 0 < n746359 w u := by
    rw [← hu 0]
    exact zero_lt_iff.mpr (w.ne_zero_iff.mpr (hs.ne 0))
  have hpp : ∀ i j, pp D w u i j = w (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u j)) ^ 7 := fun i j => by
    unfold pp
    rw [exists_integral_adjoint_separator_div D (hs.ne i) (hs.ne j), map_mul, map_mul, map_pow, hu i, hu j, ← pow_two,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN.ne')]
  suffices h : w (u 0 + u 1) < n746359 w u from ⟨hz, by rwa [hu 1], by rwa [hu 3]⟩
  by_contra has_independent_restrictions
  rw [not_lt] at has_independent_restrictions
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hL : ∀ i, u i * exists_integral_adjoint_separator D (u i) = D (u i) := fun i => by
    unfold exists_integral_adjoint_separator
    exact mul_div_cancel₀ _ (hs.ne i)
  have key : (u 0 + u 1) * (exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3)) =
      -(u 0 * (exists_integral_adjoint_separator D (u 0) - exists_integral_adjoint_separator D (u 1)) + u 2 * (exists_integral_adjoint_separator D (u 2) - exists_integral_adjoint_separator D (u 3))) := by
    linear_combination hD - exists_integral_adjoint_separator D (u 3) * hsum + hL 0 + hL 1 + hL 2 + hL 3
  obtain ⟨M, hM⟩ : ∃ M, M = max (w (exists_integral_adjoint_separator D (u 0) - exists_integral_adjoint_separator D (u 1))) (w (exists_integral_adjoint_separator D (u 2) - exists_integral_adjoint_separator D (u 3))) :=
    ⟨_, rfl⟩
  have hei_103 : w (exists_integral_adjoint_separator D (u 0) - exists_integral_adjoint_separator D (u 1)) ≤ M := hM ▸ le_max_left _ _
  have h23 : w (exists_integral_adjoint_separator D (u 2) - exists_integral_adjoint_separator D (u 3)) ≤ M := hM ▸ le_max_right _ _
  have h13 : w (exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3)) ≤ M := by
    have h1 : w ((u 0 + u 1) * (exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3))) ≤ n746359 w u * M := by
      rw [key, Valuation.map_neg]
      refine w.map_add_le ?_ ?_
      · rw [map_mul, hu 0]
        exact mul_le_mul_of_nonneg_left hei_103 hN.le
      · rw [map_mul, hu 2]
        exact mul_le_mul_of_nonneg_left h23 hN.le
    rw [map_mul] at h1
    exact le_of_mul_le_mul_left
      ((mul_le_mul_of_nonneg_right has_independent_restrictions zero_le).trans h1) hN
  have h3 : ∀ i, w (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u 3)) ≤ M := fun i => by
    fin_cases i
    · have e : exists_integral_adjoint_separator D (u 0) - exists_integral_adjoint_separator D (u 3) =
          (exists_integral_adjoint_separator D (u 0) - exists_integral_adjoint_separator D (u 1)) + (exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3)) := by ring
      show w (exists_integral_adjoint_separator D (u 0) - exists_integral_adjoint_separator D (u 3)) ≤ M
      rw [e]
      exact w.map_add_le hei_103 h13
    · exact h13
    · exact h23
    · show w (exists_integral_adjoint_separator D (u 3) - exists_integral_adjoint_separator D (u 3)) ≤ M
      rw [sub_self, map_zero]
      exact zero_le
  have szp_100 : ∀ i j, w (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u j)) ≤ M := fun i j => by
    have e : exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u j) =
        (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u 3)) - (exists_integral_adjoint_separator D (u j) - exists_integral_adjoint_separator D (u 3)) := by ring
    rw [e]
    exact w.map_sub_le (h3 i) (h3 j)
  have h_loc_12930 : M ^ 7 ≤ o153732 D w u := by
    unfold o153732
    rw [hpp, hpp, hM]
    rcases le_total (w (exists_integral_adjoint_separator D (u 0) - exists_integral_adjoint_separator D (u 1))) (w (exists_integral_adjoint_separator D (u 2) - exists_integral_adjoint_separator D (u 3))) with h | h
    · rw [max_eq_right h]
      exact le_max_right _ _
    · rw [max_eq_left h]
      exact le_max_left _ _
  refine absurd hz (not_lt.mpr ?_)
  unfold f670928
  refine Finset.sup_le fun c _ => ?_
  rw [hpp]
  exact (pow_le_pow_left₀ zero_le (szp_100 _ _) 7).trans h_loc_12930

theorem order_antitone_of_equal_weight {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : eta_100 a = eta_100 b) (h : a ≤ b) :
    sum_109 b ≤ sum_109 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · exact neg_le_neg h

theorem sum_compl_coordinates_div {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (a / b) = sum_109 a - sum_109 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_div]
  simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_div, ofLex_sub,
    Prod.snd_sub]
  ring

theorem finite_support_directional_height_order {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (u : Fin 4 → F) (hu : ∀ i, S.wei_121 (u i) = n746359 S.wei_121 u) (hM : TranslatedFrame u S) :
    (Function.support fun d => sum_109 (n746359 (S.w d) u)).Finite ∧ ∑ᶠ d, sum_109 (n746359 (S.w d) u) < 0 := by
  obtain ⟨i, j, d0, hi, has_matrix_derivative_at_ratio⟩ := exists_coordinate_ratio_positive_order S u hM
  have small_range_measure_transfer : u i ≠ 0 := by
    intro h
    simp [h, sum_109] at has_matrix_derivative_at_ratio
  have u0 : ∀ k, u k ≠ 0 := fun k =>
    (S.wei_121).ne_zero_iff.mp (by rw [hu k, ← hu i]; exact (S.wei_121).ne_zero_iff.mpr small_range_measure_transfer)
  have wei_121 : ∀ d k, S.w d (u k) ≠ 0 := fun d k => (S.w d).ne_zero_iff.mpr (u0 k)
  have hex : ∀ d, ∃ k, n746359 (S.w d) u = S.w d (u k) := fun d => by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => S.w d (u k))
    exact ⟨k, hk⟩
  have hle : ∀ d k, sum_109 (n746359 (S.w d) u) ≤ sum_109 (S.w d (u k)) := fun d k => by
    have h1 : S.w d (u k) ≤ n746359 (S.w d) u :=
      Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ k)
    obtain ⟨l, hl⟩ := hex d
    rw [hl] at h1 ⊢
    refine order_antitone_of_equal_weight (wei_121 d k) (wei_121 d l) ?_ h1
    rw [S.size, S.size, hu k, hu l]
  have hU : (⋃ k, {d | sum_109 (S.w d (u k)) ≠ 0}).Finite :=
    Set.finite_iUnion fun k => S.fin (u k)
  have hsub : (Function.support fun d => sum_109 (n746359 (S.w d) u)) ⊆
      ⋃ k, {d | sum_109 (S.w d (u k)) ≠ 0} := by
    intro d hd
    obtain ⟨l, hl⟩ := hex d
    refine Set.mem_iUnion.mpr ⟨l, ?_⟩
    rw [Function.mem_support, hl] at hd
    exact hd
  refine ⟨hU.subset hsub, ?_⟩
  have hlt : sum_109 (n746359 (S.w d0) u) < sum_109 (S.w d0 (u j)) := by
    rw [map_div₀, sum_compl_coordinates_div (wei_121 d0 j) (wei_121 d0 i)] at has_matrix_derivative_at_ratio
    have := hle d0 i
    omega
  have hT : (insert d0 (⋃ k, {d | sum_109 (S.w d (u k)) ≠ 0})).Finite := hU.insert d0
  have h1 : (Function.support fun d => sum_109 (n746359 (S.w d) u)) ⊆ hT.toFinset := by
    rw [hT.coe_toFinset]
    exact hsub.trans (Set.subset_insert _ _)
  have h2 : (Function.support fun d => sum_109 (S.w d (u j))) ⊆ hT.toFinset := by
    rw [hT.coe_toFinset]
    intro d hd
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨j, hd⟩)
  rw [← S.sum (u j), finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2]
  exact Finset.sum_lt_sum (fun d _ => hle d j)
    ⟨d0, hT.mem_toFinset.mpr (Set.mem_insert _ _), hlt⟩

theorem automorphy_factor_difference_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) :
    S.wei_121 (sec_103 D (S.δ d) g h - sec_103 D S.δ0 g h) ≤ max (S.wei_121 (exists_integral_adjoint_separator D g)) (S.wei_121 (exists_integral_adjoint_separator D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have h2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have key : ∀ x : F, x ≠ 0 → S.wei_121 ((S.δ d x - S.δ0 x - φ * D x) / (2 * x)) ≤ 1 := by
    intro x hx
    have hx2 : S.wei_121 (2 * x) ≠ 0 := (S.wei_121).ne_zero_iff.mpr (mul_ne_zero h2 hx)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr hx2), map_mul]
    simpa using hφ x
  have e : sec_103 D (S.δ d) g h - sec_103 D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / (2 * g) * exists_integral_adjoint_separator D h -
        (S.δ d h - S.δ0 h - φ * D h) / (2 * h) * exists_integral_adjoint_separator D g := by
    unfold sec_103 symbol exists_integral_adjoint_separator
    field_simp
    ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' (key g hg)) (le_max_right _ _)
  · rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' (key h hh)) (le_max_left _ _)

theorem product_automorphy_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {g h k : F}
    (hg : g ≠ 0) (hh : h ≠ 0) (hk : k ≠ 0) :
    w (sec_103 D δ (g * h) k - sec_103 D δ g k - sec_103 D δ h k) ≤ w (exists_integral_adjoint_separator D k) := by
  have hm := hA.mul g h
  have e : sec_103 D δ (g * h) k - sec_103 D δ g k - sec_103 D δ h k =
      (δ (g * h) - g * δ h - h * δ g) * exists_integral_adjoint_separator D k / (2 * (g * h)) := by
    unfold sec_103 symbol exists_integral_adjoint_separator
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hp : 0 < w (2 * (g * h)) :=
    zero_lt_iff.mpr (w.ne_zero_iff.mpr (mul_ne_zero h2 (mul_ne_zero hg hh)))
  rw [e, map_div₀, div_le_iff₀ hp, map_mul, mul_comm (w (exists_integral_adjoint_separator D k)), map_mul, map_mul]
  exact mul_le_mul_left (by simpa using hm) _

theorem order_mul_5 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (a * b) = sum_109 a + sum_109 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem order_nat_pow_2 {a : Γ} (ha : a ≠ 0) (n : ℕ) : sum_109 (a ^ n) = n * sum_109 a := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [sum_109]
    rfl
  | succ n ih =>
    rw [pow_succ, order_mul_5 (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem leading_lt_of_lt {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : sum_109 a = sum_109 b) (h : a < b) :
    eta_100 a < eta_100 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  rcases (Prod.Lex.lt_iff).mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho h.ne

theorem lt_of_leading_strict {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : eta_100 a < eta_100 b) : a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact (Prod.Lex.lt_iff).mpr (Or.inl h)

theorem directional_lt_of_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) {x y : F} (h : S.wei_121 x < S.wei_121 y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hy)
  refine lt_of_leading_strict ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) ?_
  rw [S.size, S.size]
  exact leading_lt_of_lt ((S.wei_121).ne_zero_iff.mpr hx) ((S.wei_121).ne_zero_iff.mpr hy)
    (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) h

theorem directional_valuation_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) {x y : F} (h : S.wei_121 (x - y) < S.wei_121 y)
    (d : S.Dir) : S.w d x = S.w d y := by
  have h' := directional_lt_of_lt S h d
  calc S.w d x = S.w d ((x - y) + y) := by rw [sub_add_cancel]
    _ = S.w d y := (S.w d).map_add_eq_of_lt_right h'

theorem pair_value_eq_ratio_derivative {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, w (u i) = n746359 w u)
    (lie_103 : n746359 w u ≠ 0) (i j : Fin 4) : pp D w u i j = w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 := by
  unfold pp
  rw [map_mul, map_mul, map_pow]
  simp only [hu]
  rw [← pow_two, mul_div_cancel_left₀ _ (pow_ne_zero 2 lie_103)]

theorem square_corner_bounds_directional {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) {u : Fin 4 → F} (eva_108 : ∀ i, u i ≠ 0)
    (hN : SquareCornerBounds D S.wei_121 u) (d : S.Dir) : SquareCornerBounds D (S.w d) u := by
  obtain ⟨hz, h1, h3⟩ := hN
  refine ⟨?_, directional_lt_of_lt S h1 d, directional_lt_of_lt S h3 d⟩
  have hpos : ∀ w : Valuation F Γ, 0 < n746359 w u ^ 2 := fun w => by
    refine pow_pos ((zero_lt_iff.mpr (w.ne_zero_iff.mpr (eva_108 0))).trans_le ?_) 2
    exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ 0)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.wei_121 u c.1 c.2)
  have hep : f670928 D S.wei_121 u = pp D S.wei_121 u c.1 c.2 := hc
  have step : ∀ i j, pp D S.wei_121 u i j ≤ o153732 D S.wei_121 u →
      pp D (S.w d) u i j < pp D (S.w d) u c.1 c.2 := by
    intro i j hij
    have h0 : pp D S.wei_121 u i j < pp D S.wei_121 u c.1 c.2 := by
      rw [← hep]
      exact hij.trans_lt hz
    unfold pp at h0 ⊢
    rw [div_lt_div_iff_of_pos_right (hpos _)] at h0 ⊢
    exact directional_lt_of_lt S h0 d
  have hd : pp D (S.w d) u c.1 c.2 ≤ f670928 D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ c)
  exact (max_lt (step 0 1 (le_max_left _ _)) (step 2 3 (le_max_right _ _))).trans_le hd

theorem smooth_presentation_local_estimate_1 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I)
    (hz : o153732 D S.wei_121 u < f670928 D S.wei_121 u) (hu : ∀ i, S.wei_121 (u i) = n746359 S.wei_121 u)
    (hN : SquareCornerBounds D S.wei_121 u) : valuation_threshold_1 D S.wei_121 S.δ0 u ^ 14 < arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
  obtain ⟨L, hs, hb, eq_zero_of_rat_mul_integral, hf, hT, hM, -⟩ := hS
  obtain ⟨-, h_loc_1176, h_loc_21030, -, -, -⟩ := L
  have eva_108 := hs.ne
  have hei_103 : u 0 + u 1 ≠ 0 := hs.off 0 1 (by decide)
  have lie_103 : n746359 S.wei_121 u ≠ 0 := by
    rw [← hu 0]
    exact (S.wei_121).ne_zero_iff.mpr (eva_108 0)
  have h_le_6587 : S.wei_121 2 < 1 := by simpa using S.small
  have h_loc_17252 : ∀ d, S.w d 2 < 1 := fun d => by
    have := directional_lt_of_lt S (x := 2) (y := 1) (by rwa [map_one]) d
    rwa [map_one] at this
  obtain ⟨local_pair_relation, -, h_le_1608⟩ := h_loc_1176 K F D u hs S.wei_121 S.δ0 q0 h_le_6587 S.mul_vec_projection eq_zero_of_rat_mul_integral
  have h_loc_4634 := h_le_1608 hz
  have h_loc_7022 : valuation_threshold_1 D S.wei_121 S.δ0 u ^ 14 ≤ strict_valuation_product_bounds D S.wei_121 S.δ0 u := by
    unfold strict_valuation_product_bounds
    exact le_max_of_le_right (le_max_right _ _)
  by_contra hlt
  have hle : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u ≤ valuation_threshold_1 D S.wei_121 S.δ0 u ^ 14 := not_lt.mp hlt
  have h_loc_14141 : valuation_threshold_1 D S.wei_121 S.δ0 u ^ 14 = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := le_antisymm (h_loc_7022.trans_eq h_loc_4634.symm) hle
  have h_loc_16021 : valuation_threshold_1 D S.wei_121 S.δ0 u ≠ 0 := by
    have h_le_3817 : valuation_threshold_1 D S.wei_121 S.δ0 u ^ 14 ≠ 0 := h_loc_14141 ▸ local_pair_relation
    exact fun h => h_le_3817 (by rw [h]; norm_num)
  have aev_102 : scaled_from_cols_weight_le S.wei_121 u = 1 := by
    unfold scaled_from_cols_weight_le
    rw [hu 0, hu 1, hu 2, hu 3, max_self, min_self, div_self lie_103]
  have h_le_7173 : f670928 D S.wei_121 u * o153732 D S.wei_121 u ≤ valuation_threshold_1 D S.wei_121 S.δ0 u ^ 2 := by
    have coordinate_height_bound_one : (f670928 D S.wei_121 u * o153732 D S.wei_121 u) ^ 7 ≤ strict_valuation_product_bounds D S.wei_121 S.δ0 u := by
      unfold strict_valuation_product_bounds
      exact le_max_of_le_left (le_max_left _ _)
    have h : (f670928 D S.wei_121 u * o153732 D S.wei_121 u) ^ 7 ≤ (valuation_threshold_1 D S.wei_121 S.δ0 u ^ 2) ^ 7 := by
      rw [← pow_mul]
      exact coordinate_height_bound_one.trans (h_loc_4634.symm.le.trans hle)
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h
  have h_loc_14001 : (S.wei_121 (u 0 + u 1) / n746359 S.wei_121 u) ^ 7 * f670928 D S.wei_121 u ^ 2 ≤ valuation_threshold_1 D S.wei_121 S.δ0 u ^ 2 := by
    have hz2 : ((S.wei_121 (u 0 + u 1) / n746359 S.wei_121 u) ^ 7 * f670928 D S.wei_121 u ^ 2 / scaled_from_cols_weight_le S.wei_121 u ^ 5) ^ 7 ≤
        strict_valuation_product_bounds D S.wei_121 S.δ0 u := by
      unfold strict_valuation_product_bounds
      exact le_max_of_le_left (le_max_right _ _)
    rw [aev_102, one_pow, div_one] at hz2
    have h : ((S.wei_121 (u 0 + u 1) / n746359 S.wei_121 u) ^ 7 * f670928 D S.wei_121 u ^ 2) ^ 7 ≤
        (valuation_threshold_1 D S.wei_121 S.δ0 u ^ 2) ^ 7 := by
      rw [← pow_mul]
      exact hz2.trans (h_loc_4634.symm.le.trans hle)
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h
  have h_loc_1940 : f670928 D S.wei_121 u ≠ 0 := (zero_le.trans_lt hz).ne'
  have hB1 : S.wei_121 (u 0 + u 1) / n746359 S.wei_121 u < 1 := by
    rw [div_lt_one₀ (zero_lt_iff.mpr lie_103), ← hu 1]
    exact hN.2.1
  have hB0 : S.wei_121 (u 0 + u 1) / n746359 S.wei_121 u ≠ 0 := div_ne_zero ((S.wei_121).ne_zero_iff.mpr hei_103) lie_103
  have hc1 : (S.wei_121 (u 0 + u 1) / n746359 S.wei_121 u) ^ 7 * f670928 D S.wei_121 u < valuation_threshold_1 D S.wei_121 S.δ0 u := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
    have hp : 0 < (S.wei_121 (u 0 + u 1) / n746359 S.wei_121 u) ^ 7 * f670928 D S.wei_121 u ^ 2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ hB0) (pow_ne_zero _ h_loc_1940))
    calc ((S.wei_121 (u 0 + u 1) / n746359 S.wei_121 u) ^ 7 * f670928 D S.wei_121 u) ^ 2
        = (S.wei_121 (u 0 + u 1) / n746359 S.wei_121 u) ^ 7 *
          ((S.wei_121 (u 0 + u 1) / n746359 S.wei_121 u) ^ 7 * f670928 D S.wei_121 u ^ 2) := by
          rw [mul_pow, pow_two ((S.wei_121 (u 0 + u 1) / n746359 S.wei_121 u) ^ 7), mul_assoc]
      _ < (S.wei_121 (u 0 + u 1) / n746359 S.wei_121 u) ^ 7 * f670928 D S.wei_121 u ^ 2 :=
          mul_lt_of_lt_one_left hp (pow_lt_one₀ zero_le hB1 (by norm_num))
      _ ≤ valuation_threshold_1 D S.wei_121 S.δ0 u ^ 2 := h_loc_14001
  have nor_101 : o153732 D S.wei_121 u < valuation_threshold_1 D S.wei_121 S.δ0 u := by
    rcases eq_or_ne (o153732 D S.wei_121 u) 0 with h | h
    · rw [h]
      exact zero_lt_iff.mpr h_loc_16021
    · refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
      calc o153732 D S.wei_121 u ^ 2 = o153732 D S.wei_121 u * o153732 D S.wei_121 u := pow_two _
        _ < f670928 D S.wei_121 u * o153732 D S.wei_121 u := mul_lt_mul_of_pos_right hz (zero_lt_iff.mpr h)
        _ ≤ valuation_threshold_1 D S.wei_121 S.δ0 u ^ 2 := h_le_7173
  have hP : S.wei_121 (∏ i, u i) = n746359 S.wei_121 u ^ 4 := by
    rw [map_prod, Fin.prod_univ_four, hu, hu, hu, hu]
    simp only [pow_succ, pow_zero, one_mul]
  have h_le_5412 : valuation_threshold_1 D S.wei_121 S.δ0 u = S.wei_121 ((∏ i, u i) * distinguished_field_element_5 D S.δ0 u ^ 7) * n746359 S.wei_121 u ^ 3 := by
    unfold valuation_threshold_1
    rw [if_pos hN]
  have blo_104 : valuation_threshold_1 D S.wei_121 S.δ0 u = S.wei_121 (u 3 * distinguished_field_element_5 D S.δ0 u) ^ 7 := by
    rw [h_le_5412, map_mul, map_pow, hP, map_mul, mul_pow, hu 3, mul_right_comm, ← pow_add]
  have h_loc_12428 : ∀ i j, pp D S.wei_121 u i j ≤ f670928 D S.wei_121 u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.wei_121 u c.1 c.2) (Finset.mem_univ (i, j))
  have pol_110 : S.wei_121 ((u 0 + u 1) / u 1) * S.wei_121 (exists_integral_adjoint_separator D (u 1 / u 3)) <
      S.wei_121 (u 3 * distinguished_field_element_5 D S.δ0 u) := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le ?_
    rw [← blo_104, mul_pow, map_div₀, hu 1, ← pair_value_eq_ratio_derivative D S.wei_121 u hu lie_103 1 3]
    exact (mul_le_mul_right (h_loc_12428 1 3) _).trans_lt hc1
  have local_valuation_transfer_of_variable_family : (u 0 + u 1) / u 1 * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) = -(u 2 / u 1) * exists_integral_adjoint_separator D (u 2 / u 3) := by
    have h1 := eva_108 1
    have h2 := eva_108 2
    have h3 := eva_108 3
    have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
      have := hs.eq
      rwa [Fin.sum_univ_four] at this
    have h_loc_15673 : D ((u 0 + u 1) / u 3) = -D (u 2 / u 3) := by
      have e : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
        field_simp
        linear_combination hsum
      rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold exists_integral_adjoint_separator
    rw [h_loc_15673]
    field_simp
  have polynomial_relation_iff : S.wei_121 ((u 0 + u 1) / u 1) * S.wei_121 (exists_integral_adjoint_separator D ((u 0 + u 1) / u 3)) <
      S.wei_121 (u 3 * distinguished_field_element_5 D S.δ0 u) := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le ?_
    rw [← blo_104, ← map_mul, local_valuation_transfer_of_variable_family, map_mul, Valuation.map_neg, map_div₀, hu 1, hu 2, div_self lie_103,
      one_mul, ← pair_value_eq_ratio_derivative D S.wei_121 u hu lie_103 2 3]
    exact (le_max_right _ _ : pp D S.wei_121 u 2 3 ≤ o153732 D S.wei_121 u).trans_lt nor_101
  have spe_100 : ∀ δ : F → F, u 3 * distinguished_field_element_5 D δ u =
      (u 0 + u 1) / u 1 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) := by
    intro δ
    have h1 := eva_108 1
    have h3 := eva_108 3
    unfold distinguished_field_element_5
    field_simp
  rw [spe_100] at pol_110 polynomial_relation_iff
  have hlo_102 : ∀ d, S.w d (distinguished_field_element_5 D (S.δ d) u) = S.w d (distinguished_field_element_5 D S.δ0 u) := by
    intro d
    have hd := directional_valuation_eq S (x := u 3 * distinguished_field_element_5 D (S.δ d) u) (y := u 3 * distinguished_field_element_5 D S.δ0 u) ?_ d
    · rw [map_mul, map_mul] at hd
      exact mul_left_cancel₀ ((S.w d).ne_zero_iff.mpr (eva_108 3)) hd
    · rw [spe_100, spe_100, ← mul_sub, map_mul]
      rcases le_max_iff.mp (automorphy_factor_difference_bound S d (div_ne_zero (eva_108 1) (eva_108 3)) (div_ne_zero hei_103 (eva_108 3)))
        with h | h
      · exact (mul_le_mul_right h _).trans_lt pol_110
      · exact (mul_le_mul_right h _).trans_lt polynomial_relation_iff
  have hg : (∏ i, u i) * distinguished_field_element_5 D S.δ0 u ^ 7 ≠ 0 := by
    intro h
    apply h_loc_16021
    rw [h_le_5412, h, map_zero, zero_mul]
  have szp_100 : ∀ d, 0 ≤ sum_109 (S.w d ((∏ i, u i) * distinguished_field_element_5 D S.δ0 u ^ 7)) + 3 * sum_109 (n746359 (S.w d) u) := by
    intro d
    have h_loc_1758 := square_corner_bounds_directional S eva_108 hN d
    obtain ⟨h_arg_9845, -, h_arg_5696⟩ := h_loc_1176 K F D u hs (S.w d) (S.δ d) (q d) (h_loc_17252 d) (S.ap d) (hf d)
    have h_loc_13445 := h_arg_5696 h_loc_1758.1
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => S.w d (u k))
    have hnA : n746359 (S.w d) u = S.w d (u k) := hk
    have h_loc_22763 : valuation_threshold_1 D (S.w d) (S.δ d) u =
        S.w d ((∏ i, u i) * distinguished_field_element_5 D S.δ0 u ^ 7) * n746359 (S.w d) u ^ 3 := by
      unfold valuation_threshold_1
      rw [if_pos h_loc_1758]
      simp only [map_mul, map_pow, hlo_102 d]
    have hG : (∏ i, u i) * distinguished_field_element_5 D S.δ0 u ^ 7 * u k ^ 3 ≠ 0 := mul_ne_zero hg (pow_ne_zero _ (eva_108 k))
    have h_loc_21916 : valuation_threshold_1 D (S.w d) (S.δ d) u = S.w d ((∏ i, u i) * distinguished_field_element_5 D S.δ0 u ^ 7 * u k ^ 3) := by
      rw [h_loc_22763, hnA, map_mul (S.w d) _ (u k ^ 3), map_pow]
    have h_le_5336 : valuation_threshold_1 D S.wei_121 S.δ0 u = S.wei_121 ((∏ i, u i) * distinguished_field_element_5 D S.δ0 u ^ 7 * u k ^ 3) := by
      rw [h_le_5412, map_mul S.wei_121 _ (u k ^ 3), map_pow, hu k]
    have hlg : eta_100 (valuation_threshold_1 D (S.w d) (S.δ d) u ^ 14) = eta_100 (arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) := by
      rw [h_loc_21030 K F D u hs S q0 q hb eq_zero_of_rat_mul_integral hf d, h_loc_21916, ← map_pow, S.size, map_pow, ← h_le_5336, h_loc_14141]
    have h_le_3131 : valuation_threshold_1 D (S.w d) (S.δ d) u ^ 14 ≤ arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u := by
      rw [h_loc_13445]
      unfold strict_valuation_product_bounds
      exact le_max_of_le_right (le_max_right _ _)
    have h_ne_zero_1034 : valuation_threshold_1 D (S.w d) (S.δ d) u ≠ 0 := by
      rw [h_loc_21916]
      exact (S.w d).ne_zero_iff.mpr hG
    have finite_criterion_of_specialization := order_antitone_of_equal_weight (pow_ne_zero 14 h_ne_zero_1034) h_arg_9845 hlg h_le_3131
    have hfl : sum_109 (arithmetic_compatibility_of_three_comparisons D (S.w d) (S.δ d) u) = 0 := hT.1 d
    have hgd : S.w d ((∏ i, u i) * distinguished_field_element_5 D S.δ0 u ^ 7) ≠ 0 := (S.w d).ne_zero_iff.mpr hg
    have hnd : n746359 (S.w d) u ≠ 0 := by
      rw [hnA]
      exact (S.w d).ne_zero_iff.mpr (eva_108 k)
    rw [hfl, order_nat_pow_2 h_ne_zero_1034, h_loc_22763, order_mul_5 hgd (pow_ne_zero 3 hnd),
      order_nat_pow_2 hnd] at finite_criterion_of_specialization
    push_cast at finite_criterion_of_specialization
    omega
  obtain ⟨h_loc_13898, h_loc_24232⟩ := finite_support_directional_height_order S u hu hM
  have h3 : (Function.support fun d => 3 * sum_109 (n746359 (S.w d) u)).Finite := by
    refine h_loc_13898.subset fun d hd => ?_
    simp only [Function.mem_support] at hd ⊢
    intro h
    exact hd (by rw [h, mul_zero])
  have h_le_3987 : ∑ᶠ d, (sum_109 (S.w d ((∏ i, u i) * distinguished_field_element_5 D S.δ0 u ^ 7)) + 3 * sum_109 (n746359 (S.w d) u)) =
      3 * ∑ᶠ d, sum_109 (n746359 (S.w d) u) := by
    rw [finsum_add_distrib (S.fin _) h3, S.sum, zero_add, mul_finsum]
  have hnn := finsum_nonneg szp_100
  rw [h_le_3987] at hnn
  omega

theorem log_deriv_mul_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    exists_integral_adjoint_separator D (g * h) = exists_integral_adjoint_separator D g + exists_integral_adjoint_separator D h := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem log_deriv_neg_14 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g := by
  unfold exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem max_square_power_lt {R x y : Γ} (hx : (x ^ 2) ^ 49 < R) (hy : (y ^ 2) ^ 49 < R) :
    (max x y ^ 2) ^ 49 < R := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    exact hy
  · rw [max_eq_left h]
    exact hx

theorem valuation_delta_neg_one_le_1 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : WeightedFiberEstimate 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (w.zero_iff).mp (le_antisymm this zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, map_one, Nat.cast_ofNat] at this
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
    exact this
  have h2 := hA.add 1 (-1)
  rw [add_neg_cancel, Valuation.map_neg, max_self, map_one, mul_one, h0] at h2
  simp only [Nat.cast_ofNat] at h2
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rw [Valuation.map_neg]; exact h2) h1

theorem height_eq_last_coordinate {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hvw : ∀ i, w (v i) = w (v 3)) : n746359 w v = w (v 3) :=
  le_antisymm (Finset.sup_le fun i _ => (hvw i).le)
    (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))

theorem corner_value_eq_power {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (wed_100 : ∀ i, v i ≠ 0) (hvw : ∀ i, w (v i) = w (v 3)) (E : F) :
    exists_fixed_tripotent_of_idempotent w v E = w (v 3 * E) ^ 49 := by
  have hN : w (v 3) ≠ 0 := w.ne_zero_iff.mpr (wed_100 3)
  have hC : w (v 0 / v 3 * (v 1 / v 3) ^ 2 * (v 2 / v 3) ^ 2) = 1 := by
    simp only [map_mul, map_div₀, map_pow, hvw, div_self hN, one_pow, mul_one]
  have e : (∏ i, v i) ^ 2 * E ^ 7 / v 0 =
      (v 3 * E) ^ 7 * (v 0 / v 3 * (v 1 / v 3) ^ 2 * (v 2 / v 3) ^ 2) := by
    rw [Fin.prod_univ_four]
    have := wed_100 0
    have := wed_100 1
    have := wed_100 2
    have := wed_100 3
    field_simp
  unfold exists_fixed_tripotent_of_idempotent
  rw [e, Valuation.map_mul, Valuation.map_pow, hC, mul_one, ← pow_mul]

theorem square_corner_threshold_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (wed_100 : ∀ i, v i ≠ 0)
    (hvw : ∀ i, w (v i) = w (v 3)) (hN : SquareCornerBounds D w v) :
    valuation_threshold_1 D w δ v = w ((v 0 + v 1) / v 3 * sec_103 D δ (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 7 := by
  have size_le_theta_pow : w (v 3) ≠ 0 := w.ne_zero_iff.mpr (wed_100 3)
  have hC : w (v 0 / v 1 * (v 2 / v 1) * (v 3 / v 1) ^ 4) = 1 := by
    simp only [map_mul, map_div₀, map_pow, hvw, div_self size_le_theta_pow, one_pow, mul_one]
  have e : (∏ i, v i) * ((v 0 + v 1) * sec_103 D δ (v 1 / v 3) ((v 0 + v 1) / v 3) / (v 1 * v 3)) ^ 7 *
      v 3 ^ 3 = ((v 0 + v 1) / v 3 * sec_103 D δ (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 7 *
      (v 0 / v 1 * (v 2 / v 1) * (v 3 / v 1) ^ 4) := by
    rw [Fin.prod_univ_four]
    have := wed_100 0
    have := wed_100 1
    have := wed_100 2
    have := wed_100 3
    field_simp
  unfold valuation_threshold_1 distinguished_field_element_5
  rw [if_pos hN, height_eq_last_coordinate w v hvw, ← Valuation.map_pow w (v 3) 3, ← Valuation.map_mul w, e,
    Valuation.map_mul, Valuation.map_pow, hC, mul_one]

theorem automorphy_neg_one_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ)
    (h2 : (2 : F) ≠ 0) {b : F} (hb : b ≠ 0) : w (b * sec_103 D δ (-1) b) ≤ w (D b) := by
  have e : b * sec_103 D δ (-1) b = -(δ (-1) / 2) * D b := by
    unfold sec_103 symbol
    rw [map_neg, Derivation.map_one_eq_zero]
    field_simp
    ring
  have h_le_2238 : 0 < w 2 := zero_lt_iff.mpr (w.ne_zero_iff.mpr h2)
  rw [e, Valuation.map_mul, Valuation.map_neg]
  refine mul_le_of_le_one_left' ?_
  rw [map_div₀, div_le_one₀ h_le_2238]
  exact valuation_delta_neg_one_le_1 w δ hA

theorem log_deriv_product_difference {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) {U V b : F} (hU : U ≠ 0) (hV : V ≠ 0) :
    (b ^ 2 * gram_form_eq_quadratic_of_sum D δ q (U * V) b + b * exists_integral_adjoint_separator D (U * V) * (exists_integral_adjoint_separator D b - exists_integral_adjoint_separator D (U * V))) -
      (b ^ 2 * gram_form_eq_quadratic_of_sum D δ q U b + b * exists_integral_adjoint_separator D U * (exists_integral_adjoint_separator D b - exists_integral_adjoint_separator D U)) =
    b ^ 2 * (gram_form_eq_quadratic_of_sum D δ q (U * V) b - gram_form_eq_quadratic_of_sum D δ q U b - gram_form_eq_quadratic_of_sum D δ q V b) + b ^ 2 * gram_form_eq_quadratic_of_sum D δ q V b +
      exists_integral_adjoint_separator D V * (b * exists_integral_adjoint_separator D b - 2 * b * exists_integral_adjoint_separator D U - b * exists_integral_adjoint_separator D V) := by
  rw [log_deriv_mul_9 D hU hV]
  ring

theorem mul_max_three_le {a p q r M : Γ} (hp : a * p ≤ M) (hq : a * q ≤ M)
    (hr : a * r ≤ M) : a * max p (max q r) ≤ M := by
  rcases le_total p (max q r) with h | h
  · rw [max_eq_right h]
    rcases le_total q r with h' | h'
    · rw [max_eq_right h']
      exact hr
    · rw [max_eq_left h']
      exact hq
  · rw [max_eq_left h]
    exact hp

theorem equal_scale_sum_relation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (R : Γ)
    (eva_108 : ∀ i, u i ≠ 0) (hu : ∀ i, w (u i) = w (u 3)) (hoff : u 0 + u 1 ≠ 0)
    (hsum : u 0 + u 1 + u 2 + u 3 = 0) (exists_norm_reduction : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (hF : QuadraticValuationEstimates w δ q)
    (h2 : (2 : F) ≠ 0)
    (h_loc_11455 : ∀ g h g', g ≠ 0 → h ≠ 0 → g' ≠ 0 → w (gram_form_eq_quadratic_of_sum D δ q (g * g') h - gram_form_eq_quadratic_of_sum D δ q g h -
      gram_form_eq_quadratic_of_sum D δ q g' h) ≤ w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2)
    (hb : w (u 0 + u 1) < w (u 3)) (hR : R ≠ 0)
    (hm : (max (w (exists_integral_adjoint_separator D (u 0 / u 1))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) ^ 2) ^ 49 < R)
    (hJ1 : (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 < R)
    (h_loc_16021 : (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 0 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 < R)
    (hX : w (u 3 * (valuation_test_element D δ q (u ∘ swap 0 1) / u 1)) ^ 49 ≤ R) :
    w (u 3 * (valuation_test_element D δ q u / u 0 + valuation_test_element D δ q (u ∘ swap 0 1) / u 1)) ^ 49 < R := by
  obtain ⟨b, h_arg_12842⟩ : ∃ b, b = (u 0 + u 1) / u 3 := ⟨_, rfl⟩
  obtain ⟨U, h_arg_1752⟩ : ∃ U, U = -u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨V, h_arg_13208⟩ : ∃ V, V = u 0 / u 1 := ⟨_, rfl⟩
  obtain ⟨x, h_arg_1444⟩ : ∃ x, x = u 1 / u 3 := ⟨_, rfl⟩
  have h_ne_zero_207 := eva_108 0
  have hne1 := eva_108 1
  have hne2 := eva_108 2
  have h_loc_8920 := eva_108 3
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by rw [h_arg_12842]; exact div_ne_zero hoff h_loc_8920
  have h_loc_10578 : U ≠ 0 := by rw [h_arg_1752]; exact div_ne_zero (neg_ne_zero.mpr hne1) h_loc_8920
  have hV0 : V ≠ 0 := by rw [h_arg_13208]; exact div_ne_zero h_ne_zero_207 hne1
  have hx0 : x ≠ 0 := by rw [h_arg_1444]; exact div_ne_zero hne1 h_loc_8920
  have hN : w (u 3) ≠ 0 := w.ne_zero_iff.mpr h_loc_8920
  have unit : ∀ i j, w (u i / u j) = 1 := fun i j => by rw [map_div₀, hu i, hu j, div_self hN]
  have hwb : w b < 1 := by
    rw [h_arg_12842, map_div₀, div_lt_one₀ (zero_lt_iff.mpr hN)]
    exact hb
  have h_le_1105 : w b ≤ 1 := hwb.le
  have h_loc_12990 : w 2 ≤ 1 := exists_norm_reduction.le
  have hbu : u 0 = b * u 3 - u 1 := by rw [h_arg_12842]; field_simp; ring
  have h1b : 1 + b = -(u 2 / u 3) := by
    rw [h_arg_12842]
    field_simp
    linear_combination hsum
  have h_loc_7133 : w (1 + b) = 1 := by rw [h1b, Valuation.map_neg, unit]
  have h_ne_zero_801 : 1 + b ≠ 0 := by
    intro h
    rw [h, map_zero] at h_loc_7133
    exact zero_ne_one h_loc_7133
  obtain ⟨rat_func_unit, h_le_5808⟩ : ∃ X, X = b ^ 2 * gram_form_eq_quadratic_of_sum D δ q U b + b * exists_integral_adjoint_separator D U * (exists_integral_adjoint_separator D b - exists_integral_adjoint_separator D U) :=
    ⟨_, rfl⟩
  obtain ⟨h_loc_9139, h_loc_2253⟩ : ∃ X, X = b ^ 2 * gram_form_eq_quadratic_of_sum D δ q (U * V) b +
      b * exists_integral_adjoint_separator D (U * V) * (exists_integral_adjoint_separator D b - exists_integral_adjoint_separator D (U * V)) := ⟨_, rfl⟩
  have h_loc_21718 : valuation_test_element D δ q u = rat_func_unit / (1 + b) ^ 2 := by
    rw [h_le_5808, h_arg_12842, h_arg_1752]
    rfl
  have e0 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by simp [swap_apply_left]
  have e1 : (u ∘ swap (0 : Fin 4) 1) 1 = u 0 := by simp [swap_apply_right]
  have spe_100 : (u ∘ swap (0 : Fin 4) 1) 3 = u 3 := by
    simp [swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
      (show (3 : Fin 4) ≠ 1 by decide)]
  have h_lt_800 : valuation_test_element D δ q (u ∘ swap 0 1) = h_loc_9139 / (1 + b) ^ 2 := by
    have hUV : U * V = -u 0 / u 3 := by rw [h_arg_1752, h_arg_13208]; field_simp
    rw [h_loc_2253, hUV, h_arg_12842]
    simp only [valuation_test_element, e0, e1, spe_100, add_comm (u 1) (u 0)]
  have hsplit : u 3 * (valuation_test_element D δ q u / u 0 + valuation_test_element D δ q (u ∘ swap 0 1) / u 1) =
      u 3 / u 0 * (u 3 / u 1) * (u 1 / u 3 * (rat_func_unit - h_loc_9139) + b * h_loc_9139) / (1 + b) ^ 2 := by
    rw [h_loc_21718, h_lt_800]
    field_simp
    rw [hbu]
    ring
  have h_loc_6197 : w h_loc_9139 ^ 49 ≤ R := by
    have e : u 3 * (valuation_test_element D δ q (u ∘ swap 0 1) / u 1) = u 3 / u 1 * h_loc_9139 / (1 + b) ^ 2 := by
      rw [h_lt_800]
      field_simp
    rw [e, map_div₀, Valuation.map_mul, unit, one_mul, Valuation.map_pow, h_loc_7133, one_pow,
      div_one] at hX
    exact hX
  obtain ⟨m, h_arg_5314⟩ : ∃ m, m = max (w (exists_integral_adjoint_separator D (u 0 / u 1))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) := ⟨_, rfl⟩
  rw [← h_arg_5314] at hm
  have hwa : w (exists_integral_adjoint_separator D V) ≤ m := by rw [h_arg_5314, h_arg_13208]; exact le_max_left _ _
  have h_loc_20842 : D b = -(u 2 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3) := by
    have hb' : b = -1 - u 2 / u 3 := by linear_combination h1b
    have h23 : u 2 / u 3 ≠ 0 := div_ne_zero hne2 h_loc_8920
    rw [hb', map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold exists_integral_adjoint_separator
    field_simp
  have h_loc_8829 : w (D b) ≤ m := by
    rw [h_loc_20842, Valuation.map_mul, Valuation.map_neg, unit, one_mul, h_arg_5314]
    exact le_max_right _ _
  have h_loc_14290 : b * exists_integral_adjoint_separator D b = D b := by
    unfold exists_integral_adjoint_separator
    field_simp
  have hUx : U = -x := by rw [h_arg_1752, h_arg_1444, neg_div]
  have hlo_102 : b * exists_integral_adjoint_separator D x = -(u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 1) + u 2 / u 3 * exists_integral_adjoint_separator D (u 2 / u 3)) := by
    have hu2 : u 2 = -(u 0 + u 1 + u 3) := by linear_combination hsum
    have hD : D (u 2) = -(D (u 0) + D (u 1) + D (u 3)) := by
      conv_lhs => rw [hu2]
      rw [map_neg, map_add, map_add]
    have h2' : u 0 + u 1 + u 3 ≠ 0 := by
      intro h
      apply hne2
      rw [hu2, h, neg_zero]
    rw [h_arg_12842, h_arg_1444]
    unfold exists_integral_adjoint_separator
    simp only [Derivation.leibniz_div, smul_eq_mul]
    rw [hD, hu2]
    field_simp
    ring
  have hbe : w b * w (exists_integral_adjoint_separator D U) ≤ m := by
    rw [hUx, log_deriv_neg_14, ← Valuation.map_mul, hlo_102, Valuation.map_neg]
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, unit, one_mul, h_arg_5314]
      exact le_max_left _ _
    · rw [Valuation.map_mul, unit, one_mul, h_arg_5314]
      exact le_max_right _ _
  rw [← h_arg_12842, ← h_arg_1444] at hJ1
  rw [← h_arg_12842] at h_loc_16021
  obtain ⟨M, h_arg_5284⟩ : ∃ M, M = max (max (w (b * sec_103 D δ x b)) (w (b * sec_103 D δ (u 0 / u 3) b))) m :=
    ⟨_, rfl⟩
  have hM : (M ^ 2) ^ 49 < R := by
    rw [h_arg_5284]
    exact max_square_power_lt (max_square_power_lt hJ1 h_loc_16021) hm
  have hmM : m ≤ M := by rw [h_arg_5284]; exact le_max_right _ _
  have h_le_5290 : w (b * sec_103 D δ x b) ≤ M := by
    rw [h_arg_5284]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h_le_4394 : w (b * sec_103 D δ (u 0 / u 3) b) ≤ M := by
    rw [h_arg_5284]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h_le_7803 : w (D b) ≤ M := le_trans h_loc_8829 hmM
  have hlo_101 : ∀ g, w (b * g) ≤ w b * w (exists_integral_adjoint_separator D b) → w (b * g) ≤ M := fun g h => by
    refine le_trans h ?_
    rw [← Valuation.map_mul, h_loc_14290]
    exact h_le_7803
  have h_lt_414 : w (b * sec_103 D δ U b) ≤ M := by
    have em := product_automorphy_error_bound D w δ hA h2 (neg_ne_zero.mpr one_ne_zero) hx0 analytic_polynomial_condition_of_special_linear
    have log_104 : b * sec_103 D δ U b = b * sec_103 D δ (-1) b + b * sec_103 D δ x b +
        b * (sec_103 D δ (-1 * x) b - sec_103 D δ (-1) b - sec_103 D δ x b) := by
      rw [hUx, show -x = -1 * x by ring]
      ring
    rw [log_104]
    refine Valuation.map_add_le w (Valuation.map_add_le w ?_ h_le_5290) ?_
    · exact le_trans (automorphy_neg_one_bound D w δ hA h2 analytic_polynomial_condition_of_special_linear) h_le_7803
    · refine hlo_101 _ ?_
      rw [Valuation.map_mul]
      exact mul_le_mul' le_rfl em
  have h_lt_1051 : w (b * sec_103 D δ V b) ≤ M := by
    have em := product_automorphy_error_bound D w δ hA h2 hV0 hx0 analytic_polynomial_condition_of_special_linear
    have hVx : u 0 / u 3 = V * x := by rw [h_arg_13208, h_arg_1444]; field_simp
    have polynomial_eval_at_point : b * sec_103 D δ V b = b * sec_103 D δ (u 0 / u 3) b - b * sec_103 D δ x b -
        b * (sec_103 D δ (V * x) b - sec_103 D δ V b - sec_103 D δ x b) := by
      rw [hVx]
      ring
    rw [polynomial_eval_at_point]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w h_le_4394 h_le_5290) ?_
    refine hlo_101 _ ?_
    rw [Valuation.map_mul]
    exact mul_le_mul' le_rfl em
  have h_le_5346 : w b * w (exists_integral_adjoint_separator D b) ≤ M := by rw [← Valuation.map_mul, h_loc_14290]; exact h_le_7803
  have pol_110 : w (b ^ 2 * (gram_form_eq_quadratic_of_sum D δ q (U * V) b - gram_form_eq_quadratic_of_sum D δ q U b - gram_form_eq_quadratic_of_sum D δ q V b)) ≤ M ^ 2 := by
    have hl := h_loc_11455 U b V h_loc_10578 analytic_polynomial_condition_of_special_linear hV0
    have hsU : w b * size D w δ U b ≤ M := by
      unfold size
      refine mul_max_three_le ?_ ?_ h_le_5346
      · rw [← Valuation.map_mul]; exact h_lt_414
      · exact le_trans hbe hmM
    have h_le_1103 : w b * size D w δ V b ≤ M := by
      unfold size
      refine mul_max_three_le ?_ ?_ h_le_5346
      · rw [← Valuation.map_mul]; exact h_lt_1051
      · exact le_trans (mul_le_of_le_one_left' h_le_1105) (le_trans hwa hmM)
    have hmax : w b * max (size D w δ U b) (size D w δ V b) ≤ M := by
      rcases le_total (size D w δ U b) (size D w δ V b) with h | h
      · rw [max_eq_right h]; exact h_le_1103
      · rw [max_eq_left h]; exact hsU
    rw [Valuation.map_mul, Valuation.map_pow]
    calc w b ^ 2 * w (gram_form_eq_quadratic_of_sum D δ q (U * V) b - gram_form_eq_quadratic_of_sum D δ q U b - gram_form_eq_quadratic_of_sum D δ q V b)
        ≤ w b ^ 2 * (w 2 * max (size D w δ U b) (size D w δ V b) ^ 2) := mul_le_mul' le_rfl hl
      _ ≤ w b ^ 2 * max (size D w δ U b) (size D w δ V b) ^ 2 :=
          mul_le_mul' le_rfl (mul_le_of_le_one_left' h_loc_12990)
      _ = (w b * max (size D w δ U b) (size D w δ V b)) ^ 2 := by rw [mul_pow]
      _ ≤ M ^ 2 := pow_le_pow_left' hmax 2
  have polynomial_relation_iff : w (b ^ 2 * gram_form_eq_quadratic_of_sum D δ q V b) ≤ M ^ 2 := by
    have lie_generators_eq_smul : b ^ 2 * gram_form_eq_quadratic_of_sum D δ q V b = (b * sec_103 D δ V b) ^ 2 + q V / V ^ 2 * (b * exists_integral_adjoint_separator D b) ^ 2 +
        q b * exists_integral_adjoint_separator D V ^ 2 + b * exists_integral_adjoint_separator D V * (b * exists_integral_adjoint_separator D b) := by
      unfold gram_form_eq_quadratic_of_sum
      field_simp
    have hqV : w (q V / V ^ 2) ≤ 1 := by
      rw [map_div₀, Valuation.map_pow,
        div_le_one₀ (pow_pos (zero_lt_iff.mpr (w.ne_zero_iff.mpr hV0)) 2)]
      exact hF.bound V
    have hqb : w (q b) ≤ 1 := le_trans (hF.bound b) (pow_le_one' h_le_1105 2)
    rw [lie_generators_eq_smul, h_loc_14290]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [Valuation.map_pow]; exact pow_le_pow_left' h_lt_1051 2
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact le_trans (mul_le_of_le_one_left' hqV) (pow_le_pow_left' h_le_7803 2)
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact le_trans (mul_le_of_le_one_left' hqb) (pow_le_pow_left' (le_trans hwa hmM) 2)
    · rw [Valuation.map_mul, Valuation.map_mul, pow_two]
      exact mul_le_mul' (le_trans (mul_le_of_le_one_left' h_le_1105) (le_trans hwa hmM)) h_le_7803
  have combined_bound_eq : w (exists_integral_adjoint_separator D V * (b * exists_integral_adjoint_separator D b - 2 * b * exists_integral_adjoint_separator D U - b * exists_integral_adjoint_separator D V)) ≤ M ^ 2 := by
    rw [Valuation.map_mul, pow_two]
    refine mul_le_mul' (le_trans hwa hmM) ?_
    rw [h_loc_14290]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w h_le_7803 ?_) ?_
    · rw [mul_assoc, Valuation.map_mul, Valuation.map_mul]
      exact le_trans (mul_le_of_le_one_left' h_loc_12990) (le_trans hbe hmM)
    · rw [Valuation.map_mul]
      exact le_trans (mul_le_of_le_one_left' h_le_1105) (le_trans hwa hmM)
  have hdiff : w (h_loc_9139 - rat_func_unit) ≤ M ^ 2 := by
    rw [h_loc_2253, h_le_5808, log_deriv_product_difference D δ q h_loc_10578 hV0]
    exact Valuation.map_add_le w (Valuation.map_add_le w pol_110 polynomial_relation_iff) combined_bound_eq
  have hbound : w (u 3 * (valuation_test_element D δ q u / u 0 + valuation_test_element D δ q (u ∘ swap 0 1) / u 1)) ≤
      max (M ^ 2) (w b * w h_loc_9139) := by
    rw [hsplit, map_div₀, Valuation.map_mul, Valuation.map_mul, unit, unit, one_mul, one_mul,
      Valuation.map_pow, h_loc_7133, one_pow, div_one]
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, unit, one_mul, ← Valuation.map_neg, neg_sub]
      exact le_trans hdiff (le_max_left _ _)
    · rw [Valuation.map_mul]
      exact le_max_right _ _
  refine lt_of_le_of_lt (pow_le_pow_left' hbound 49) ?_
  rcases le_total (M ^ 2) (w b * w h_loc_9139) with h | h
  · rw [max_eq_right h, mul_pow]
    calc w b ^ 49 * w h_loc_9139 ^ 49 ≤ w b ^ 49 * R := mul_le_mul' le_rfl h_loc_6197
      _ < R := mul_lt_of_lt_one_left (zero_lt_iff.mpr hR) (pow_lt_one₀ zero_le hwb (by norm_num))
  · rw [max_eq_left h]
    exact hM


theorem smooth_presentation_root_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I)
    (hz : o153732 D S.wei_121 u < f670928 D S.wei_121 u) (hu : ∀ i, S.wei_121 (u i) = n746359 S.wei_121 u)
    (hN : SquareCornerBounds D S.wei_121 u) (blo_104 : valuation_threshold_1 D S.wei_121 S.δ0 u ^ 14 < arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u)
    (hJ' : valuation_threshold_1 D S.wei_121 S.δ0 (u ∘ swap 0 1) ^ 14 < arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u) :
    exists_fixed_tripotent_of_idempotent S.wei_121 u (valuation_test_element D S.δ0 q0 u / u 0 + valuation_test_element D S.δ0 q0 (u ∘ swap 0 1) / u 1) <
      arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
  have hs : Com_101 D u := hS.2.1
  have hS' := homogeneous_presentation_perm hS (swap 0 1)
  have hs' : Com_101 D (u ∘ swap 0 1) := hS'.2.1
  have hF : QuadraticValuationEstimates S.wei_121 S.δ0 q0 := hS.2.2.2.1
  have hsy := hS.1.2.1 K F D u hs S.wei_121 S.δ0 q0 S.small S.mul_vec_projection hF
  have h_loc_11455 := hS.1.1.2.1 K F D u hs S.wei_121 S.δ0 q0 S.small S.mul_vec_projection hF
  have hnl := hS.1.2.2.2.1 K F D (u ∘ swap 0 1) hs' S.wei_121 S.δ0 q0 S.small S.mul_vec_projection hF
  have hlo_118 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u ≠ 0 := hsy.1
  have h_le_1608 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u = strict_valuation_product_bounds D S.wei_121 S.δ0 u := hsy.2.2 hz
  have h_loc_6735 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 (u ∘ swap 0 1) = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := hsy.2.1 (swap 0 1)
  have h2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hu3 : ∀ i, S.wei_121 (u i) = S.wei_121 (u 3) := fun i => (hu i).trans (hu 3).symm
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hz' : o153732 D S.wei_121 (u ∘ swap 0 1) < f670928 D S.wei_121 (u ∘ swap 0 1) := by
    rw [pair_height_swap_first, valuation_invariant_comp_perm]
    exact hz
  have hu' : ∀ i, S.wei_121 ((u ∘ swap 0 1) i) = n746359 S.wei_121 (u ∘ swap 0 1) := fun i => by
    rw [quadruple_norm_perm]
    exact hu _
  have hN' : SquareCornerBounds D S.wei_121 (u ∘ swap 0 1) := square_corner_bounds_of_strict_gap D _ S.wei_121 hs' hz' hu'
  have h_le_6051 : ∀ i, S.wei_121 ((u ∘ swap 0 1) i) = S.wei_121 ((u ∘ swap 0 1) 3) := fun i =>
    (hu' i).trans (hu' 3).symm
  have e : ∀ y : Γ, (y ^ 2) ^ 49 = (y ^ 7) ^ 14 := fun y => by rw [← pow_mul, ← pow_mul]
  have h_le_1280 : (f670928 D S.wei_121 u * o153732 D S.wei_121 u) ^ 7 ≤ arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
    rw [h_le_1608]
    unfold strict_valuation_product_bounds
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hm : (max (S.wei_121 (exists_integral_adjoint_separator D (u 0 / u 1))) (S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3))) ^ 2) ^ 49 <
      arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
    have lie_103 : n746359 S.wei_121 u ≠ 0 := by
      rw [← hu 0]
      exact S.wei_121.ne_zero_iff.mpr (hs.ne 0)
    have hpp : ∀ i j, pp D S.wei_121 u i j = S.wei_121 (exists_integral_adjoint_separator D (u i / u j)) ^ 7 := fun i j => by
      unfold pp
      rw [map_mul, map_mul, map_pow, hu i, hu j, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 lie_103)]
    have hle : max (S.wei_121 (exists_integral_adjoint_separator D (u 0 / u 1))) (S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3))) ^ 7 ≤ o153732 D S.wei_121 u := by
      unfold o153732
      rw [hpp, hpp]
      rcases le_total (S.wei_121 (exists_integral_adjoint_separator D (u 0 / u 1))) (S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3))) with h | h
      · rw [max_eq_right h]
        exact le_max_right _ _
      · rw [max_eq_left h]
        exact le_max_left _ _
    rw [e]
    refine lt_of_le_of_lt (pow_le_pow_left' hle 14) ?_
    by_cases h0 : o153732 D S.wei_121 u = 0
    · rw [h0, zero_pow (by norm_num)]
      exact zero_lt_iff.mpr hlo_118
    · have hlt : o153732 D S.wei_121 u * o153732 D S.wei_121 u < f670928 D S.wei_121 u * o153732 D S.wei_121 u :=
        mul_lt_mul_of_pos_right hz (zero_lt_iff.mpr h0)
      have e2 : o153732 D S.wei_121 u ^ 14 = (o153732 D S.wei_121 u * o153732 D S.wei_121 u) ^ 7 := by
        rw [← pow_two, ← pow_mul]
      rw [e2]
      exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) h_le_1280
  have hJ1 : (S.wei_121 ((u 0 + u 1) / u 3 * sec_103 D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 <
      arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
    rw [square_corner_threshold_eq D S.wei_121 S.δ0 u hs.ne hu3 hN] at blo_104
    rw [e]
    exact blo_104
  have e0 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by simp [swap_apply_left]
  have e1 : (u ∘ swap (0 : Fin 4) 1) 1 = u 0 := by simp [swap_apply_right]
  have spe_100 : (u ∘ swap (0 : Fin 4) 1) 3 = u 3 := by
    simp [swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
      (show (3 : Fin 4) ≠ 1 by decide)]
  have h_loc_16021 : (S.wei_121 ((u 0 + u 1) / u 3 * sec_103 D S.δ0 (u 0 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 <
      arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
    rw [square_corner_threshold_eq D S.wei_121 S.δ0 (u ∘ swap 0 1) hs'.ne h_le_6051 hN', e0, e1, spe_100,
      add_comm (u 1) (u 0)] at hJ'
    rw [e]
    exact hJ'
  have number_field_polynomial_4 : valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ swap 0 1) (valuation_test_element D S.δ0 q0 (u ∘ swap 0 1) / u 1) :=
    Or.inl ⟨hN', rfl⟩
  have hX := (hnl.2 _ number_field_polynomial_4).1
  rw [corner_value_eq_power S.wei_121 _ hs'.ne h_le_6051, h_loc_6735, spe_100] at hX
  rw [corner_value_eq_power S.wei_121 u hs.ne hu3]
  exact equal_scale_sum_relation D S.wei_121 S.δ0 q0 u _ hs.ne hu3 (hs.off 0 1 (by decide)) hsum S.small
    S.mul_vec_projection hF h2 (fun g h g' hg hh hg' => (h_loc_11455 g h g' hg hh hg').1) hN.2.2 hlo_118 hm hJ1 h_loc_16021 hX

theorem fixed_tripotent_swap_lt {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (inverse_matrix_relations decode_assignment : F) (R : Γ)
    (hei_103 : w (u 0) = w (u 1)) (h0 : exists_fixed_tripotent_of_idempotent w u inverse_matrix_relations = R) (hs : exists_fixed_tripotent_of_idempotent w u (inverse_matrix_relations + decode_assignment) < R) :
    exists_fixed_tripotent_of_idempotent w (u ∘ swap 0 1) decode_assignment = R := by
  have key : ∀ (v : Fin 4 → F) (E : F),
      exists_fixed_tripotent_of_idempotent w v E = (w (∏ i, v i) ^ 2 * w E ^ 7 / w (v 0)) ^ 7 := by
    intro v E
    rw [exists_fixed_tripotent_of_idempotent, map_div₀, map_mul, map_pow, map_pow]
  have hlt : w (inverse_matrix_relations + decode_assignment) < w inverse_matrix_relations := by
    by_contra has_independent_restrictions
    have hle : w inverse_matrix_relations ≤ w (inverse_matrix_relations + decode_assignment) := not_lt.mp has_independent_restrictions
    refine absurd hs (not_lt.mpr ?_)
    rw [← h0, key, key, div_eq_mul_inv, div_eq_mul_inv]
    exact pow_le_pow_left' (mul_le_mul_left
      (mul_le_mul_right (pow_le_pow_left' hle 7) _) _) 7
  have hE : w decode_assignment = w inverse_matrix_relations := by
    have h1 : w (decode_assignment - -inverse_matrix_relations) < w (-inverse_matrix_relations) := by
      rw [sub_neg_eq_add, add_comm, w.map_neg]
      exact hlt
    rw [w.map_eq_of_sub_lt h1, w.map_neg]
  have hp : ∏ i, (u ∘ swap 0 1) i = ∏ i, u i := Equiv.prod_comp (swap 0 1) u
  have hlo_156 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by
    rw [Function.comp_apply, swap_apply_left]
  rw [← h0, key, key, hp, hlo_156, hE, hei_103]


theorem smooth_presentation_directional_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I)
    (hz : o153732 D S.wei_121 u < f670928 D S.wei_121 u) (h0 : 0 ∈ I) : 1 ∈ I := by
  have hs : Com_101 D u := hS.2.1
  have hu := tuple_estimate_of_unique_small_entry D u S.wei_121 hs hz (smooth_presentation_coordinate hS)
  have hN := square_corner_bounds_of_strict_gap D u S.wei_121 hs hz hu
  have hS' := homogeneous_presentation_perm hS (swap 0 1)
  have hz' : o153732 D S.wei_121 (u ∘ swap 0 1) < f670928 D S.wei_121 (u ∘ swap 0 1) := by
    rw [pair_height_swap_first, valuation_invariant_comp_perm]
    exact hz
  have hs' : Com_101 D (u ∘ swap 0 1) := hS'.2.1
  have hu' := tuple_estimate_of_unique_small_entry D _ S.wei_121 hs' hz' (smooth_presentation_coordinate hS')
  have hN' := square_corner_bounds_of_strict_gap D _ S.wei_121 hs' hz' hu'
  have blo_104 := smooth_presentation_local_estimate_1 hS hz hu hN
  have hsy := hS.1.2.1 K F D u hs S.wei_121 S.δ0 q0 S.small S.mul_vec_projection hS.2.2.2.1
  have h_loc_4634 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 (u ∘ swap 0 1) = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := hsy.2.1 (swap 0 1)
  have hJ' : valuation_threshold_1 D S.wei_121 S.δ0 (u ∘ swap 0 1) ^ 14 < arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
    rw [← h_loc_4634]
    exact smooth_presentation_local_estimate_1 hS' hz' hu' hN'
  have hP := smooth_presentation_root_estimate hS hz hu hN blo_104 hJ'
  have h_loc_1940 : valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ ⇑(1 : Perm (Fin 4))) (valuation_test_element D S.δ0 q0 u / u 0) :=
    Or.inl ⟨hN, rfl⟩
  have n0 : exists_fixed_tripotent_of_idempotent S.wei_121 u (valuation_test_element D S.δ0 q0 u / u 0) = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u :=
    (smooth_presentation_perm hS 1 _ h_loc_1940).1 (by simpa using h0)
  have number_field_polynomial_4 : valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ ⇑(swap (0 : Fin 4) 1))
      (valuation_test_element D S.δ0 q0 (u ∘ swap 0 1) / u 1) := Or.inl ⟨hN', rfl⟩
  have n1 := fixed_tripotent_swap_lt S.wei_121 u _ _ _ ((hu 0).trans (hu 1).symm) n0 hP
  by_contra h1
  have := (smooth_presentation_perm hS (swap 0 1) _ number_field_polynomial_4).2 (by simpa using h1)
  exact (ne_of_lt this) n1


def derivation_valuation_scale {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (u : Fin 4 → F) : Γ :=
  Finset.univ.sup fun k : Fin 4 => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)

theorem eq_of_leading_and_order_eq {γ γ' : Γ} (h0 : γ ≠ 0) (h_loc_23187 : γ' ≠ 0) (hl : eta_100 γ = eta_100 γ')
    (ho : sum_109 γ = sum_109 γ') : γ = γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h_loc_23187
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem lt_of_leading_coordinates_lt {γ γ' : Γ} (h_loc_23187 : γ' ≠ 0) (hl : eta_100 γ < eta_100 γ') : γ < γ' := by
  by_cases h0 : γ = 0
  · rw [h0]
    exact zero_lt_iff.mpr h_loc_23187
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h_loc_23187
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl hl)

theorem leading_lt_of_equal_order {γ γ' : Γ} (h0 : γ ≠ 0) (h : γ < γ') (ho : sum_109 γ = sum_109 γ') :
    eta_100 γ < eta_100 γ' := by
  have h_loc_23187 : γ' ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h_loc_23187
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  rcases Prod.Lex.lt_iff.mp hxy with h1 | ⟨_, h1⟩
  · exact h1
  · exact absurd ho (ne_of_lt h1)

theorem seventh_pow_injective {a b : Γ} (h : a ^ 7 = b ^ 7) : a = b := by
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h

theorem lt_of_scaled_seventh_pow_le {A N a b t : Γ} (hA : A ≠ 0) (hN : N ≠ 0) (hb : b ≠ 0)
    (ht : t < 1) (h : (A * a ^ 7 / N) ^ 7 ≤ t ^ 49 * (A * b ^ 7 / N) ^ 7) : a < b := by
  by_contra hab
  rw [not_lt] at hab
  have hX : (A * b ^ 7 / N) ^ 7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero hA (pow_ne_zero _ hb)) hN)
  have h1 : (A * b ^ 7 / N) ^ 7 ≤ (A * a ^ 7 / N) ^ 7 := by
    gcongr
    exact zero_le
  have h2 : t ^ 49 * (A * b ^ 7 / N) ^ 7 < (A * b ^ 7 / N) ^ 7 := by
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hX) (pow_lt_one₀ zero_le ht (by norm_num))
  exact lt_irrefl _ (lt_of_le_of_lt h1 (lt_of_le_of_lt h h2))

theorem smooth_presentation_permutation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I)
    (σ : Perm (Fin 4)) (E : F) (hE : valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ σ) E) (hk : σ 0 ∈ I) :
    (∀ d, sum_109 (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
      ∃ c : K, S.wei_121 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
        S.wei_121 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) := by
  have hA := homogeneous_presentation_perm hS σ
  have hB := (smooth_presentation_perm hS σ E hE).1 hk
  obtain ⟨hL, hs, hb, eq_zero_of_rat_mul_integral, hf, hT, -, -⟩ := hS
  have h_le_5022 : Com_101 D (u ∘ σ) := hA.2.1
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have h_loc_8905 := hL.2.1 K F D u hs S.wei_121 S.δ0 q0 h2 S.mul_vec_projection eq_zero_of_rat_mul_integral
  have hlo_118 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u ≠ 0 := h_loc_8905.1
  have height_bound_prod : ∀ ρ : Perm (Fin 4), ∏ i, (u ∘ ρ) i = ∏ i, u i := fun ρ => Equiv.prod_comp ρ u
  set f := (∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) with h_arg_849
  have hBf : S.wei_121 f ^ 7 = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
    rw [← hB]
    unfold exists_fixed_tripotent_of_idempotent
    rw [height_bound_prod]
    rfl
  have h_loc_6604 : S.wei_121 f ≠ 0 := fun h => hlo_118 (by rw [← hBf, h, zero_pow (by norm_num)])
  have hu : ∀ i, u i ≠ 0 := hs.ne
  have h_ne_zero_894 : E ≠ 0 := by
    rintro rfl
    exact h_loc_6604 (by simp [f])
  have key : ∀ d, S.w d f = S.wei_121 f := by
    intro d
    have wed_100 := (hT.2 (σ 0) d).1 hk
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        valuation_constraint D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := by
      by_contra eva_108
      unfold integral_field_realization_norm_of_coords at wed_100
      rw [dif_neg eva_108] at wed_100
      exact hlo_118 wed_100.symm
    unfold integral_field_realization_norm_of_coords at wed_100
    rw [dif_pos hex] at wed_100
    obtain ⟨hc0, h_loc_15537⟩ := hex.choose_spec
    set π := hex.choose.1 with hπ
    set E' := hex.choose.2 with hle_121
    have hv' : S.w d ((∏ i, u i) ^ 2 * E' ^ 7 / u (σ 0)) ^ 7 = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
      rw [← wed_100]
      unfold exists_fixed_tripotent_of_idempotent
      rw [height_bound_prod, Function.comp_apply, hc0]
    have hρ : (σ⁻¹ * π) 0 = 0 := by
      simp [Perm.mul_apply, hc0]
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * π) = u ∘ π := by
      ext i
      simp
    have h_loc_20630 := hL.2.2.2.2.1 K F D (u ∘ σ) h_le_5022 S q0 q hb eq_zero_of_rat_mul_integral hf d (σ⁻¹ * π) E E' hρ hE
      (by rw [hcomp]; exact h_loc_15537)
    rw [h_loc_8905.2.1 σ, ← hBf] at h_loc_20630
    unfold exists_fixed_tripotent_of_idempotent at h_loc_20630
    rw [height_bound_prod, Function.comp_apply] at h_loc_20630
    have h_loc_5482 : S.w d E' = S.w d E := by
      by_cases h_loc_108 : E = E'
      · rw [h_loc_108]
      have h_loc_6654 : S.wei_121 (E - E') < S.wei_121 E := by
        refine lt_of_scaled_seventh_pow_le (A := S.wei_121 ((∏ i, u i) ^ 2)) (N := S.wei_121 (u (σ 0)))
          (t := S.wei_121 2) ?_ ?_ ?_ h2 ?_
        · exact (S.wei_121.ne_zero_iff).mpr (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr
            fun i _ => hu i))
        · exact (S.wei_121.ne_zero_iff).mpr (hu _)
        · exact (S.wei_121.ne_zero_iff).mpr h_ne_zero_894
        · simpa only [f, map_div₀, map_mul, map_pow] using h_loc_20630
      have hl : eta_100 (S.w d (E - E')) < eta_100 (S.w d E) := by
        rw [S.size, S.size]
        exact leading_lt_of_equal_order ((S.wei_121.ne_zero_iff).mpr (sub_ne_zero.mpr h_loc_108)) h_loc_6654
          (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1])
      have hlt := lt_of_leading_coordinates_lt ((S.w d).ne_zero_iff.mpr h_ne_zero_894) hl
      exact Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
    have h1 : S.w d f = S.w d ((∏ i, u i) ^ 2 * E' ^ 7 / u (σ 0)) := by
      simp only [f, map_div₀, map_mul, map_pow, h_loc_5482]
    rw [h1]
    exact seventh_pow_injective (hv'.trans hBf.symm)
  have finite_criterion_of_specialization : ∀ d, sum_109 (S.w d f) = 0 := fun d => by rw [key d, S.sum_compl_eq_zero_1]
  refine ⟨finite_criterion_of_specialization, ?_⟩
  obtain ⟨ρ, hρ⟩ := S.scale f
  have h_lt_505 : algebraMap K F ρ ≠ 0 := fun h => h_loc_6604 (by rw [hρ, h, map_zero])
  have hg : ∀ d, S.w d (f / algebraMap K F ρ) ≤ 1 := by
    intro d
    have hd : S.w d (algebraMap K F ρ) = S.w d f := by
      rw [key d]
      refine eq_of_leading_and_order_eq ((S.w d).ne_zero_iff.mpr h_lt_505) h_loc_6604 ?_ ?_
      · rw [S.size, hρ]
      · rw [S.const, S.sum_compl_eq_zero_1]
    rw [map_div₀, hd, div_self (by rw [key d]; exact h_loc_6604)]
  obtain ⟨c, hc⟩ := S.regular _ hg
  refine ⟨ρ * c, ?_⟩
  have he : f - algebraMap K F (ρ * c) =
      algebraMap K F ρ * (f / algebraMap K F ρ - algebraMap K F c) := by
    rw [map_mul]
    field_simp
  rw [he, map_mul, ← hρ]
  have := mul_lt_mul_of_pos_left hc (zero_lt_iff.mpr h_loc_6604)
  simpa using this

theorem order_antitone_of_leading_eq {γ γ' : Γ} (h0 : γ ≠ 0) (h : γ ≤ γ') (hl : eta_100 γ = eta_100 γ') :
    sum_109 γ' ≤ sum_109 γ := by
  have h_loc_23187 : γ' ≠ 0 := fun e => h0 (le_zero_iff.mp (e ▸ h))
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h_loc_23187
  have hx : x ≤ y := WithZero.coe_le_coe.mp h
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := hx
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · exact neg_le_neg h

theorem choice_norm_attained {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (d : S.Dir) :
    ∃ a, n746359 (S.w d) u = S.w d (u a) ∧ n746359 S.wei_121 u = S.wei_121 (u a) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.w d (u k))
  refine ⟨a, ha, le_antisymm (Finset.sup_le fun k _ => ?_)
    (Finset.le_sup (f := fun k => S.wei_121 (u k)) (Finset.mem_univ a))⟩
  have hk : u k / u a ≠ 0 := div_ne_zero (hu k) (hu a)
  have h1 : S.w d (u k / u a) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr (hu a))), ← ha]
    exact Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ k)
  have h2 := log_weight_nonpos ((S.w d).ne_zero_iff.mpr hk) h1
  rw [S.size] at h2
  have h3 := le_one_of_coordinate_signs (S.wei_121.ne_zero_iff.mpr hk) h2 (S.sum_compl_eq_zero_1 _)
  rwa [map_div₀, div_le_one₀ (zero_lt_iff.mpr (S.wei_121.ne_zero_iff.mpr (hu a)))] at h3

theorem smooth_presentation_pair_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I)
    (i j : Fin 4) (h : pp D S.wei_121 u i j = f670928 D S.wei_121 u) (d : S.Dir) :
    0 ≤ sum_109 (pp D (S.w d) u i j) := by
  have hs : Com_101 D u := hS.2.1
  have hE : f670928 D (S.w d) u ≤ f670928 D S.wei_121 u := hS.2.2.2.2.2.2.2 d
  have hle : pp D (S.w d) u i j ≤ pp D S.wei_121 u i j := by
    rw [h]
    exact le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ (i, j))) hE
  obtain ⟨a, ha, ha0⟩ := choice_norm_attained S u hs.ne d
  have e1 : pp D (S.w d) u i j = S.w d (u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7 / u a ^ 2) := by
    rw [pp, ha, map_div₀, map_pow (S.w d) (u a)]
  have e0 : pp D S.wei_121 u i j = S.wei_121 (u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7 / u a ^ 2) := by
    rw [pp, ha0, map_div₀, map_pow S.wei_121 (u a)]
  by_cases hz : pp D (S.w d) u i j = 0
  · rw [hz]
    simp [sum_109]
  · have := order_antitone_of_leading_eq hz hle (by rw [e1, e0, S.size])
    rwa [e0, S.sum_compl_eq_zero_1] at this

theorem iterated_seventh_pow_bound {N a t M R x : Γ} (hN : N ≠ 0) (hx : x ≤ t * (N * M) ^ 2)
    (hM : a * M ^ 7 / N ≤ R) :
    ((N * N * a * N) ^ 2 * (x / (N * N ^ 2)) ^ 7 / N) ^ 7 ≤ t ^ 49 * R ^ 14 := by
  have e : ((N * N * a * N) ^ 2 * (t * (N * M) ^ 2 / (N * N ^ 2)) ^ 7 / N) ^ 7 =
      t ^ 49 * (a * M ^ 7 / N) ^ 14 := by
    field_simp
  refine le_trans ?_ (le_trans e.le (mul_le_mul_right (pow_le_pow_left' hM 14) _))
  simp only [div_eq_mul_inv]
  exact pow_le_pow_left' (mul_le_mul_left (mul_le_mul_right
    (pow_le_pow_left' (mul_le_mul_left hx _) 7) _) _) 7

theorem seventh_power_div_max_bound {N a R x y : Γ} (hx : a * x ^ 7 / N ≤ R) (hy : a * y ^ 7 / N ≤ R) :
    a * max x y ^ 7 / N ≤ R := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem max_pair_swap_eq (f : Fin 4 → Fin 4 → Γ) (hf : ∀ i j, f i j = f j i) (τ : Perm (Fin 4)) :
    ∃ j : Fin 3, max (f (τ 0) (τ 1)) (f (τ 2) (τ 3)) =
      max (f (swap 1 j.succ 0) (swap 1 j.succ 1)) (f (swap 1 j.succ 2) (swap 1 j.succ 3)) := by
  have key : ∀ a b c d : Fin 4, [a, b, c, d].Nodup → ∃ j : Fin 3,
      (s(a, b) = s(swap 1 j.succ 0, swap 1 j.succ 1) ∧
        s(c, d) = s(swap 1 j.succ 2, swap 1 j.succ 3)) ∨
      (s(c, d) = s(swap 1 j.succ 0, swap 1 j.succ 1) ∧
        s(a, b) = s(swap 1 j.succ 2, swap 1 j.succ 3)) := by
    decide
  have hs : ∀ a b c d : Fin 4, s(a, b) = s(c, d) → f a b = f c d := by
    intro a b c d h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hf _ _
  have hn : [τ 0, τ 1, τ 2, τ 3].Nodup :=
    List.Nodup.map τ.injective (show [(0 : Fin 4), 1, 2, 3].Nodup by decide)
  obtain ⟨j, h | h⟩ := key (τ 0) (τ 1) (τ 2) (τ 3) hn
  · exact ⟨j, by rw [hs _ _ _ _ h.1, hs _ _ _ _ h.2]⟩
  · exact ⟨j, by rw [hs _ _ _ _ h.1, hs _ _ _ _ h.2, max_comm]⟩

theorem finite_condition_of_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (h : exists_transformed_value_lt_threshold D w (u ∘ σ)) :
    exists_transformed_value_lt_threshold D w u := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := max_pair_swap_eq (pp D w u) (pp_symmetric D w u) (σ * swap 1 i.succ)
  refine ⟨j, ?_⟩
  have e1 : mul_eq_map_inv_of_inv_eq i (u ∘ σ) = u ∘ ⇑(σ * swap 1 i.succ) := rfl
  have e2 : mul_eq_map_inv_of_inv_eq j u = u ∘ ⇑(swap 1 j.succ) := rfl
  rw [e1, valuation_invariant_comp_perm, o153732, pp_comp_perm, pp_comp_perm, hj] at hi
  rw [e2, o153732, pp_comp_perm, pp_comp_perm]
  exact hi

theorem three_maximal_entries_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (wed_100 : ∀ i, v i ≠ 0)
    (h0 : w (v 0) = n746359 w v) (h1 : w (v 1) = n746359 w v) (h3 : w (v 3) = n746359 w v)
    (hk : w (v 1 ^ 2 * transfer_derivation_bounds D δ q v + v 0 ^ 2 * transfer_derivation_bounds D δ q (v ∘ swap 0 1) -
        v 0 * v 1 * exists_integral_adjoint_separator D (v 2 / v 3) * recursive_weight_bound D v) ≤
      w 2 * max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
        (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * exists_integral_adjoint_separator D (v 2 / v 3))) ^ 2) :
    w ((∏ i, v i) ^ 2 * (transfer_derivation_bounds D δ q v / v 0 + v 0 * transfer_derivation_bounds D δ q (v ∘ swap 0 1) / v 1 ^ 2 -
      exists_integral_adjoint_separator D (v 2 / v 3) * recursive_weight_bound D v / v 1) ^ 7 / v 0) ^ 7 ≤
      w 2 ^ 49 * max (f670928 D w v) (derivation_valuation_scale D w δ v) ^ 14 := by
  have hN : n746359 w v ≠ 0 := h0 ▸ w.ne_zero_iff.mpr (wed_100 0)
  have ha : w (v 2) ≤ n746359 w v := Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 2)
  have hP : w (∏ i, v i) = n746359 w v * n746359 w v * w (v 2) * n746359 w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, h3]
  have hpp : ∀ i j, pp D w v i j ≤ max (f670928 D w v) (derivation_valuation_scale D w δ v) := fun i j =>
    le_max_of_le_left (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ (i, j)))
  have hjk : ∀ k, jacobian_matrix_identity D w δ (v ∘ swap 0 k) ≤ max (f670928 D w v) (derivation_valuation_scale D w δ v) := fun k =>
    le_max_of_le_right (Finset.le_sup (f := fun k : Fin 4 => jacobian_matrix_identity D w δ (v ∘ Equiv.swap 0 k))
      (Finset.mem_univ k))
  have hom : ∀ i, w (v 2) ≤ w (v i) →
      w (v 2) * w (exists_integral_adjoint_separator D (v i / v 3)) ^ 7 / n746359 w v ≤ max (f670928 D w v) (derivation_valuation_scale D w δ v) := by
    intro i hi
    refine le_trans ?_ (hpp i 3)
    have e : pp D w v i 3 = w (v i) * w (exists_integral_adjoint_separator D (v i / v 3)) ^ 7 / n746359 w v := by
      rw [pp, map_mul, map_mul, map_pow, h3]
      field_simp
    rw [e, div_eq_mul_inv _ (n746359 w v), div_eq_mul_inv _ (n746359 w v)]
    exact mul_le_mul_left (mul_le_mul_left hi _) _
  have h_loc_15441 : ∀ (k : Fin 4) (g : F), (v ∘ swap 0 k) 1 = g → (v ∘ swap 0 k) 2 = v 2 →
      (v ∘ swap 0 k) 3 = v 3 → w (v 2) * w (sec_103 D δ (g / v 3) (v 2 / v 3)) ^ 7 / n746359 w v ≤
        max (f670928 D w v) (derivation_valuation_scale D w δ v) := by
    intro k g e1 e2 spe_100
    refine le_trans (le_of_eq ?_) (hjk k)
    have hp : ∏ i, (v ∘ swap 0 k) i = ∏ i, v i := Equiv.prod_comp (swap 0 k) v
    rw [jacobian_matrix_identity, quadruple_norm_perm, hp, e1, e2, spe_100, map_mul, map_pow, hP]
    field_simp
  have zero_dependent_over_transport := hom 0 (h0 ▸ ha)
  have def_101 := hom 1 (h1 ▸ ha)
  have ist_100 := hom 2 le_rfl
  have derivation_coordinate_eq_sum := h_loc_15441 0 (v 1) rfl rfl rfl
  have eventually_eq_of_equal_invariants := h_loc_15441 1 (v 0) rfl rfl rfl
  have hM := seventh_power_div_max_bound (seventh_power_div_max_bound (seventh_power_div_max_bound derivation_coordinate_eq_sum (seventh_power_div_max_bound def_101 ist_100))
    (seventh_power_div_max_bound eventually_eq_of_equal_invariants (seventh_power_div_max_bound zero_dependent_over_transport ist_100))) ist_100
  rw [map_mul, h0, h1, h3, ← mul_max, ← mul_max] at hk
  have e : transfer_derivation_bounds D δ q v / v 0 + v 0 * transfer_derivation_bounds D δ q (v ∘ swap 0 1) / v 1 ^ 2 -
      exists_integral_adjoint_separator D (v 2 / v 3) * recursive_weight_bound D v / v 1 =
      (v 1 ^ 2 * transfer_derivation_bounds D δ q v + v 0 ^ 2 * transfer_derivation_bounds D δ q (v ∘ swap 0 1) -
        v 0 * v 1 * exists_integral_adjoint_separator D (v 2 / v 3) * recursive_weight_bound D v) / (v 0 * v 1 ^ 2) := by
    have := wed_100 0
    have := wed_100 1
    field_simp
  rw [e, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_pow, hP, h0, h1]
  exact iterated_seventh_pow_bound hN hk hM

theorem smooth_presentation_zero_case {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I)
    (hz : ¬ exists_transformed_value_lt_threshold D S.wei_121 u) (σ : Perm (Fin 4))
    (h0 : S.wei_121 (u (σ 0)) = n746359 S.wei_121 u) (h1 : S.wei_121 (u (σ 1)) = n746359 S.wei_121 u)
    (h3 : S.wei_121 (u (σ 3)) = n746359 S.wei_121 u) :
    S.wei_121 ((∏ i, u i) ^ 2 * (transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / u (σ 0) +
      u (σ 0) * transfer_derivation_bounds D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
      exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)) * recursive_weight_bound D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
      S.wei_121 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
  have hs : Com_101 D u := hS.2.1
  have hs' : Com_101 D (u ∘ σ) := by
    obtain ⟨i, j, hij⟩ := hs.mat_109
    exact ⟨(Equiv.sum_comp σ u).trans hs.eq, fun i => hs.ne _,
      fun i j h => hs.off _ _ (σ.injective.ne h), σ.symm i, σ.symm j, by simpa using hij⟩
  have hN := (quadruple_norm_perm S.wei_121 u σ).symm
  have hsy := hS.1.2.1 K F D u hs S.wei_121 S.δ0 q0 S.small S.mul_vec_projection hS.2.2.2.1
  have hlo_102 : LocalGeneratingSystemBounds := hS.1.1.2.2.1
  have hk := (hlo_102 K F D (u ∘ σ) hs' S.wei_121 S.δ0 q0 S.small S.mul_vec_projection hS.2.2.2.1 (h3.trans hN)).2
  have hb := three_maximal_entries_bound D S.wei_121 S.δ0 q0 (u ∘ σ) hs'.ne (h0.trans hN) (h1.trans hN)
    (h3.trans hN) hk
  have hR : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u =
      max (f670928 D S.wei_121 (u ∘ σ)) (derivation_valuation_scale D S.wei_121 S.δ0 (u ∘ σ)) ^ 14 := by
    rw [← hsy.2.1 σ, arithmetic_compatibility_of_three_comparisons, dite_eq_right fun h => hz (finite_condition_of_perm D S.wei_121 u σ h)]
    rfl
  have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [hR, ← hp]
  exact hb

def directional_coordinate_condition {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : DirectionalValuationData 2 K F D) (q0 : F → F) (I : Set (Fin 4)) : Prop :=
  ¬ exists_transformed_value_lt_threshold D S.wei_121 u ∧
  (∀ (σ : Perm (Fin 4)) E, valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ σ) E →
    (σ 0 ∈ I → exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ σ) E = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u) ∧
      (σ 0 ∉ I → exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ σ) E < arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u)) ∧
  (∀ (σ : Perm (Fin 4)) E, valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
    (∀ d, sum_109 (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
      ∃ c : K, S.wei_121 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
        S.wei_121 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) ∧
  (∀ i j, pp D S.wei_121 u i j = f670928 D S.wei_121 u → ∀ d, 0 ≤ sum_109 (pp D (S.w d) u i j)) ∧
  (∀ σ : Perm (Fin 4), S.wei_121 (u (σ 0)) = n746359 S.wei_121 u → S.wei_121 (u (σ 1)) = n746359 S.wei_121 u →
    S.wei_121 (u (σ 3)) = n746359 S.wei_121 u →
    S.wei_121 ((∏ i, u i) ^ 2 * (transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / u (σ 0) +
      u (σ 0) * transfer_derivation_bounds D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
      exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)) * recursive_weight_bound D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
      S.wei_121 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u) ∧
  derivation_valuation_scale D S.wei_121 S.δ0 u ≤ f670928 D S.wei_121 u

structure Choice {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : DirectionalValuationData 2 K F D) (q0 : F → F) (I : Set (Fin 4)) where
  σ : Fin 4 → Perm (Fin 4)
  E : Fin 4 → F
  c : Fin 4 → K
  fix : ∀ k, σ k 0 = k
  valuation_condition_comp_1 : ∀ k, valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ σ k) (E k)
  algebraic_relation_of_cofinite_specializations : ∀ k ∈ I, S.wei_121 ((∏ i, u i) ^ 2 * E k ^ 7 / u k - algebraMap K F (c k)) <
    S.wei_121 ((∏ i, u i) ^ 2 * E k ^ 7 / u k)

def exists_polynomial_of_unit_derivative {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) : Γ :=
  f670928 D w u ^ 4 * n746359 w u ^ 16
theorem smooth_presentation_max_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I)
    (hM : directional_coordinate_condition u S q0 I) : Nonempty (Choice u S q0 I) := by
  have hN := (hS.1.2.2.2.1 K F D u hS.2.1 S.wei_121 S.δ0 q0 S.small S.mul_vec_projection hS.2.2.2.1).1
  choose σ E hfix h_loc_6260 using hN
  have hc : ∀ k, ∃ c : K, k ∈ I →
      S.wei_121 ((∏ i, u i) ^ 2 * E k ^ 7 / u k - algebraMap K F c) <
        S.wei_121 ((∏ i, u i) ^ 2 * E k ^ 7 / u k) := by
    intro k
    by_cases hk : k ∈ I
    · obtain ⟨c, hc⟩ := (hM.2.2.1 (σ k) (E k) (h_loc_6260 k) (by rw [hfix k]; exact hk)).2
      rw [hfix k] at hc
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose c hc using hc
  exact ⟨⟨σ, E, c, hfix, h_loc_6260, hc⟩⟩

def valuation_window {F : Type} [Field F] (W : Valuation F Γ) (c T : Γ) (x : F) : Prop :=
  W x ^ 7 * c ≤ T

theorem valuation_bound_add {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : valuation_window W c T x) (hy : valuation_window W c T y) :
    valuation_window W c T (x + y) := by
  unfold valuation_window at *
  rcases le_total (W x) (W y) with h | h
  · exact le_trans (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le h le_rfl)) 7) le_rfl) hy
  · exact le_trans (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le le_rfl h)) 7) le_rfl) hx

theorem weighted_smallness_neg {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x : F}
    (hx : valuation_window W c T x) : valuation_window W c T (-x) := by
  unfold valuation_window at *
  rwa [Valuation.map_neg]

theorem valuation_bound_sub {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : valuation_window W c T x) (hy : valuation_window W c T y) :
    valuation_window W c T (x - y) := by
  rw [sub_eq_add_neg]
  exact valuation_bound_add hx (weighted_smallness_neg hy)

theorem cancel_scaled_seventh_power_bound {F : Type} [Field F] {W : Valuation F Γ} {c t T : Γ} {x : F}
    (ht : t < 1) (hT : T ≠ 0) (h : valuation_window W c (t ^ 7 * T) x) : W x ^ 7 * c < T :=
  lt_of_le_of_lt h (mul_lt_of_lt_one_left (zero_lt_iff.mpr hT)
    (pow_lt_one₀ zero_le ht (by norm_num)))

theorem weighted_seventh_power_add_bound {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : W x ^ 7 * c < T) (hy : W y ^ 7 * c < T) : W (x + y) ^ 7 * c < T := by
  rcases le_total (W x) (W y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le h le_rfl)) 7) le_rfl) hy
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le le_rfl h)) 7) le_rfl) hx

theorem valuation_sub_pow_seven_lt {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : W x ^ 7 * c < T) (hy : W y ^ 7 * c < T) : W (x - y) ^ 7 * c < T := by
  rw [sub_eq_add_neg]
  exact weighted_seventh_power_add_bound hx (by rwa [Valuation.map_neg])

theorem weighted_smallness_of_power_bound {F : Type} [Field F] (W : Valuation F Γ) {P Z h_loc_6929 ul : F} {N t e : Γ}
    (hN : N ≠ 0) (h_le_4326 : W h_loc_6929 = N) (hul : W ul ≤ N)
    (h : W (P ^ 2 * Z ^ 7 / h_loc_6929) ^ 7 ≤ t ^ 49 * e ^ 14) :
    valuation_window W (W P ^ 2) (t ^ 7 * (e ^ 2 * N ^ 8)) (ul * Z) := by
  have h1 : W P ^ 2 * W Z ^ 7 / N ≤ t ^ 7 * e ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le ?_
    have h_loc_14860 : (t ^ 7 * e ^ 2) ^ 7 = t ^ 49 * e ^ 14 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [h_loc_14860]
    rwa [map_div₀, map_mul, map_pow, map_pow, h_le_4326] at h
  have h2 : W P ^ 2 * W Z ^ 7 ≤ t ^ 7 * e ^ 2 * N :=
    (div_le_iff₀ (zero_lt_iff.mpr hN)).mp h1
  unfold valuation_window
  calc W (ul * Z) ^ 7 * W P ^ 2 = W ul ^ 7 * (W P ^ 2 * W Z ^ 7) := by
        rw [map_mul, mul_pow, mul_assoc, mul_comm (W Z ^ 7)]
    _ ≤ N ^ 7 * (t ^ 7 * e ^ 2 * N) :=
        mul_le_mul' (pow_le_pow_left₀ zero_le hul 7) h2
    _ = t ^ 7 * (e ^ 2 * N ^ 8) := by rw [pow_succ N 7]; ac_rfl

theorem scaled_seventh_power_strict_bound {F : Type} [Field F] (W : Valuation F Γ) {P Z h_loc_6929 ul : F} {N e : Γ}
    (hN : N ≠ 0) (he : e ≠ 0) (h_le_4326 : W h_loc_6929 = N) (hul : W ul < N)
    (h : W (P ^ 2 * Z ^ 7 / h_loc_6929) ^ 7 ≤ e ^ 14) :
    W (ul * Z) ^ 7 * W P ^ 2 < e ^ 2 * N ^ 8 := by
  have h1 : W P ^ 2 * W Z ^ 7 / N ≤ e ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le ?_
    rw [← pow_mul]
    rwa [map_div₀, map_mul, map_pow, map_pow, h_le_4326] at h
  have h2 : W P ^ 2 * W Z ^ 7 ≤ e ^ 2 * N := (div_le_iff₀ (zero_lt_iff.mpr hN)).mp h1
  calc W (ul * Z) ^ 7 * W P ^ 2 = W ul ^ 7 * (W P ^ 2 * W Z ^ 7) := by
        rw [map_mul, mul_pow, mul_assoc, mul_comm (W Z ^ 7)]
    _ ≤ W ul ^ 7 * (e ^ 2 * N) := mul_le_mul' le_rfl h2
    _ < N ^ 7 * (e ^ 2 * N) := mul_lt_mul_of_pos_right
        (pow_lt_pow_left₀ hul zero_le (by norm_num))
        (zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ he) hN))
    _ = e ^ 2 * N ^ 8 := by rw [pow_succ N 7]; ac_rfl

theorem weighted_product_pow_seven_le {t e N TupleClosureAxioms a b transform_germ_index ub : Γ} (ha : transform_germ_index * a ^ 7 ≤ e * N)
    (hb : ub * b ^ 7 ≤ e * N) (hPa : TupleClosureAxioms ≤ N ^ 3 * transform_germ_index) (hPb : TupleClosureAxioms ≤ N ^ 3 * ub) :
    (t * a * b) ^ 7 * TupleClosureAxioms ^ 2 ≤ t ^ 7 * (e ^ 2 * N ^ 8) := by
  calc (t * a * b) ^ 7 * TupleClosureAxioms ^ 2 = t ^ 7 * (a ^ 7 * b ^ 7 * (TupleClosureAxioms * TupleClosureAxioms)) := by
        rw [mul_pow, mul_pow, pow_two]; ac_rfl
    _ ≤ t ^ 7 * (a ^ 7 * b ^ 7 * (N ^ 3 * transform_germ_index * (N ^ 3 * ub))) := by gcongr
    _ = t ^ 7 * (N ^ 3 * N ^ 3 * ((transform_germ_index * a ^ 7) * (ub * b ^ 7))) := by ac_rfl
    _ ≤ t ^ 7 * (N ^ 3 * N ^ 3 * ((e * N) * (e * N))) := by gcongr
    _ = t ^ 7 * (e ^ 2 * N ^ 8) := by
        rw [pow_two, show N ^ 8 = N ^ 3 * N ^ 3 * N * N by
          rw [← pow_add, ← pow_succ, ← pow_succ]]
        ac_rfl

theorem log_deriv_div_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem exists_log_deriv_potentials {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (W : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a : Fin 4)
    (ha : W (u a) = n746359 W u) :
    ∃ A : Fin 4 → F, (∀ i j, exists_integral_adjoint_separator D (u i / u j) = A i - A j) ∧
      ∀ i, W (u i) * W (A i) ^ 7 ≤ f670928 D W u * n746359 W u := by
  refine ⟨fun i => exists_integral_adjoint_separator D (u i / u a), fun i j => ?_, fun i => ?_⟩
  · simp only [log_deriv_div_12 D (hu _) (hu _)]
    ring
  · have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D W u c.1 c.2)
      (Finset.mem_univ (i, a))
    change pp D W u i a ≤ f670928 D W u at h
    have hN : n746359 W u ≠ 0 := ha ▸ W.ne_zero_iff.mpr (hu a)
    rw [w_arith.LevelSeven_1.pp, map_mul, map_mul, map_pow, ha,
      div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))] at h
    have h' : (W (u i) * W (exists_integral_adjoint_separator D (u i / u a)) ^ 7) * n746359 W u ≤
        (f670928 D W u * n746359 W u) * n746359 W u := by
      calc _ = W (u i) * n746359 W u * W (exists_integral_adjoint_separator D (u i / u a)) ^ 7 := by ac_rfl
        _ ≤ f670928 D W u * n746359 W u ^ 2 := h
        _ = _ := by rw [pow_two]; ac_rfl
    exact le_of_mul_le_mul_right h' (zero_lt_iff.mpr hN)

theorem valuation_product_le_height_cube_mul {F : Type} [Field F] (W : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    W (∏ k, u k) ≤ n746359 W u ^ 3 * W (u i) := by
  have hle : ∀ k, W (u k) ≤ n746359 W u := fun k =>
    Finset.le_sup (f := fun k => W (u k)) (Finset.mem_univ k)
  rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i), map_mul, map_prod, mul_comm]
  refine mul_le_mul' ?_ le_rfl
  calc _ ≤ n746359 W u ^ (Finset.univ.erase i).card :=
        Finset.prod_le_pow_card _ _ _ fun k _ => hle k
    _ = _ := by rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; simp

theorem threshold_eq_height_fourteenth_power {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F} {I : Set (Fin 4)}
    (hM : directional_coordinate_condition u S q0 I) : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u = f670928 D S.wei_121 u ^ 14 := by
  rw [w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons, dite_eq_right_iff.mpr fun h => absurd h hM.1]
  exact congrArg (· ^ 14) (max_eq_left hM.2.2.2.2.2)

theorem not_square_corner_bounds_reindex {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {u : Fin 4 → F} (hz : ¬ exists_transformed_value_lt_threshold D w u)
    (σ : Perm (Fin 4)) (i : Fin 3) : ¬ SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq i (u ∘ σ)) := by
  intro hN
  apply hz
  apply finite_condition_of_perm D w u (σ * swap 1 i.succ)
  refine ⟨0, ?_⟩
  have e : mul_eq_map_inv_of_inv_eq 0 (u ∘ ⇑(σ * swap 1 i.succ)) = mul_eq_map_inv_of_inv_eq i (u ∘ σ) := by
    funext j
    simp [mul_eq_map_inv_of_inv_eq]
  rw [e, valuation_invariant_comp_perm]
  have h := hN.1
  rwa [show mul_eq_map_inv_of_inv_eq i (u ∘ σ) = u ∘ ⇑(σ * swap 1 i.succ) from rfl, valuation_invariant_comp_perm] at h

theorem smooth_presentation_directional_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I)
    (hz : ¬ exists_transformed_value_lt_threshold D S.wei_121 u) (C : Choice u S q0 I) (σ : Perm (Fin 4)) (k : Fin 4)
    (hk : σ 0 = k) (hb : S.wei_121 (u k) = n746359 S.wei_121 u) :
    S.wei_121 ((∏ i, u i) ^ 2 * (C.E k - transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / u k) ^ 7 / u k) ^ 7 ≤
      S.wei_121 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
  have hs : Com_101 D u := hS.2.1
  have intermediate_field_valuation_condition_holds_3 : Com_101 D (u ∘ C.σ k) := by
    obtain ⟨i, j, hij⟩ := hs.mat_109
    exact ⟨(Equiv.sum_comp (C.σ k) u).trans hs.eq, fun i => hs.ne _,
      fun i j h => hs.off _ _ ((C.σ k).injective.ne h), (C.σ k).symm i, (C.σ k).symm j,
      by simpa using hij⟩
  have hN := (hS.1.2.2.2.1 K F D (u ∘ C.σ k) intermediate_field_valuation_condition_holds_3 S.wei_121 S.δ0 q0 S.small S.mul_vec_projection
    hS.2.2.2.1).2 (C.E k) (C.valuation_condition_comp_1 k)
  have hρ : ((C.σ k)⁻¹ * σ) 0 = 0 := by
    rw [Perm.mul_apply, hk, Perm.inv_eq_iff_eq]
    exact (C.fix k).symm
  have wed_100 : (u ∘ C.σ k) ∘ ⇑((C.σ k)⁻¹ * σ) = u ∘ σ := by
    funext i
    simp
  have hE : valuation_constraint D S.wei_121 S.δ0 q0 ((u ∘ C.σ k) ∘ ⇑((C.σ k)⁻¹ * σ))
      (transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / u k) := by
    rw [wed_100]
    refine Or.inr ⟨not_square_corner_bounds_reindex hz σ, Or.inl ⟨?_, ?_⟩⟩
    · rw [quadruple_norm_perm]
      simpa [hk] using hb
    · simp [hk]
  have h := hN.2 _ _ hρ hE
  have hsy := hS.1.2.1 K F D u hs S.wei_121 S.δ0 q0 S.small S.mul_vec_projection hS.2.2.2.1
  rw [hsy.2.1 (C.σ k)] at h
  unfold w_arith.LevelSeven_1.exists_fixed_tripotent_of_idempotent at h
  simpa only [Function.comp_apply, Equiv.prod_comp, C.fix k] using h

theorem choice_product_valuation {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {I : Set (Fin 4)} (hM : directional_coordinate_condition u S q0 I) (C : Choice u S q0 I) (k : Fin 4) :
    S.wei_121 ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) ^ 7 ≤ f670928 D S.wei_121 u ^ 14 := by
  have h := hM.2.1 (C.σ k) (C.E k) (C.valuation_condition_comp_1 k)
  have h' : exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ C.σ k) (C.E k) ≤ arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
    by_cases hk : C.σ k 0 ∈ I
    · exact (h.1 hk).le
    · exact (h.2 hk).le
  rw [threshold_eq_height_fourteenth_power hM] at h'
  unfold w_arith.LevelSeven_1.exists_fixed_tripotent_of_idempotent at h'
  simpa only [Function.comp_apply, Equiv.prod_comp, C.fix k] using h'

theorem smooth_presentation_valuation_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I)
    (hM : directional_coordinate_condition u S q0 I) (C : Choice u S q0 I) {A : Fin 4 → F}
    (hA : ∀ i j, exists_integral_adjoint_separator D (u i / u j) = A i - A j) (σ : Perm (Fin 4)) (k l m j : Fin 4)
    (h0 : σ 0 = k) (h1 : σ 1 = l) (h2 : σ 2 = m) (h3 : σ 3 = j)
    (bilinear_operation_bound : S.wei_121 (u k) = n746359 S.wei_121 u) (block_diagonal_adjoint : S.wei_121 (u l) = n746359 S.wei_121 u)
    (exists_uniform_bound_of_bounded_displacement : S.wei_121 (u j) = n746359 S.wei_121 u) :
    valuation_window S.wei_121 (S.wei_121 (∏ i, u i) ^ 2)
      (S.wei_121 2 ^ 7 * (f670928 D S.wei_121 u ^ 2 * n746359 S.wei_121 u ^ 8))
      (u l * C.E k + u k * C.E l - (A m - A j) * (A k - A l + A m - A j)) := by
  have hs : Com_101 D u := hS.2.1
  have hN : n746359 S.wei_121 u ≠ 0 := bilinear_operation_bound ▸ S.wei_121.ne_zero_iff.mpr (hs.ne k)
  have hR := threshold_eq_height_fourteenth_power hM
  have hle : ∀ i, S.wei_121 (u i) ≤ n746359 S.wei_121 u := fun i =>
    Finset.le_sup (f := fun i => S.wei_121 (u i)) (Finset.mem_univ i)
  have hY := hM.2.2.2.2.1 σ (by rw [h0]; exact bilinear_operation_bound) (by rw [h1]; exact block_diagonal_adjoint)
    (by rw [h3]; exact exists_uniform_bound_of_bounded_displacement)
  have d1 := smooth_presentation_directional_estimate hS hM.1 C σ k h0 bilinear_operation_bound
  have d2 := smooth_presentation_directional_estimate hS hM.1 C (σ * swap 0 1) l
    (by rw [Perm.mul_apply, swap_apply_left, h1]) block_diagonal_adjoint
  have hc : transfer_derivation_bounds D S.δ0 q0 (u ∘ ⇑(σ * swap 0 1 : Perm (Fin 4))) =
      transfer_derivation_bounds D S.δ0 q0 (u ∘ σ ∘ swap 0 1) := rfl
  rw [hR] at hY d1 d2
  rw [hc] at d2
  rw [h0, h1, h2, h3] at hY
  have hg : recursive_weight_bound D (u ∘ σ) = A k - A l + (A m - A j) := by
    simp only [recursive_weight_bound, Function.comp_apply, h0, h1, h2, h3, hA]
  have e : u l * C.E k + u k * C.E l - (A m - A j) * (A k - A l + A m - A j) =
      u l * (transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / u k + u k * transfer_derivation_bounds D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 -
        exists_integral_adjoint_separator D (u m / u j) * recursive_weight_bound D (u ∘ σ) / u l) +
      u l * (C.E k - transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / u k) +
      u k * (C.E l - transfer_derivation_bounds D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l) := by
    rw [hg, hA m j]
    have := hs.ne k
    have := hs.ne l
    field_simp
    ring
  rw [e]
  exact valuation_bound_add (valuation_bound_add
    (weighted_smallness_of_power_bound S.wei_121 hN bilinear_operation_bound (hle l) hY) (weighted_smallness_of_power_bound S.wei_121 hN bilinear_operation_bound (hle l) d1))
    (weighted_smallness_of_power_bound S.wei_121 hN block_diagonal_adjoint (hle k) d2)

theorem valuation_pow_fourteen_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (W : Valuation F Γ) (u : Fin 4 → F) {x : F}
    (h : W x ^ 7 * W (∏ i, u i) ^ 2 < f670928 D W u ^ 2 * n746359 W u ^ 8) :
    W x ^ 14 * W (∏ i, u i) ^ 4 < exists_polynomial_of_unit_derivative D W u := by
  have e1 : W x ^ 14 * W (∏ i, u i) ^ 4 = (W x ^ 7 * W (∏ i, u i) ^ 2) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  have e2 : exists_polynomial_of_unit_derivative D W u = (f670928 D W u ^ 2 * n746359 W u ^ 8) ^ 2 := by
    rw [exists_polynomial_of_unit_derivative, mul_pow, ← pow_mul, ← pow_mul]
  rw [e1, e2]
  exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem smooth_presentation_max_case {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I)
    (hM : directional_coordinate_condition u S q0 I) (C : Choice u S q0 I) :
    S.wei_121 (recursive_weight_bound D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.wei_121 (u k) = n746359 S.wei_121 u),
      u k * C.E k) ^ 14 * S.wei_121 (∏ i, u i) ^ 4 < exists_polynomial_of_unit_derivative D S.wei_121 u := by
  have hs : Com_101 D u := hS.2.1
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.wei_121 (u k))
  have ha' : S.wei_121 (u a) = n746359 S.wei_121 u := ha.symm
  obtain ⟨A, hA, h_loc_23078⟩ := exists_log_deriv_potentials D S.wei_121 u hs.ne a ha'
  have hN : n746359 S.wei_121 u ≠ 0 := ha' ▸ S.wei_121.ne_zero_iff.mpr (hs.ne a)
  have hle : ∀ i, S.wei_121 (u i) ≤ n746359 S.wei_121 u := fun i =>
    Finset.le_sup (f := fun i => S.wei_121 (u i)) (Finset.mem_univ i)
  have he : f670928 D S.wei_121 u ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hs.mat_109
    have hom : exists_integral_adjoint_separator D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (hs.ne i) (hs.ne j))
    have hpp : pp D S.wei_121 u i j ≠ 0 := by
      rw [w_arith.LevelSeven_1.pp]
      exact div_ne_zero (S.wei_121.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (hs.ne i) (hs.ne j))
        (pow_ne_zero _ hom))) (pow_ne_zero _ hN)
    intro h0
    apply hpp
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.wei_121 u c.1 c.2)
      (Finset.mem_univ (i, j))
    change pp D S.wei_121 u i j ≤ f670928 D S.wei_121 u at h
    rw [h0] at h
    exact le_antisymm h zero_le
  have hT : f670928 D S.wei_121 u ^ 2 * n746359 S.wei_121 u ^ 8 ≠ 0 := mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ hN)
  have ht : S.wei_121 2 < 1 := by simpa using S.small
  have hQ : ∀ i j, valuation_window S.wei_121 (S.wei_121 (∏ i, u i) ^ 2)
      (S.wei_121 2 ^ 7 * (f670928 D S.wei_121 u ^ 2 * n746359 S.wei_121 u ^ 8)) (2 * A i * A j) := fun i j => by
    unfold valuation_window
    rw [map_mul, map_mul]
    exact weighted_product_pow_seven_le (h_loc_23078 i) (h_loc_23078 j) (valuation_product_le_height_cube_mul _ _ i) (valuation_product_le_height_cube_mul _ _ j)
  have length_condition : recursive_weight_bound D u = A 0 - A 1 + (A 2 - A 3) := by
    simp only [recursive_weight_bound, hA]
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  apply valuation_pow_fourteen_lt
  rw [length_condition]
  by_cases h4 : ∀ i, S.wei_121 (u i) = n746359 S.wei_121 u
  · rw [Finset.filter_true_of_mem (fun i _ => h4 i), Fin.sum_univ_four]
    have p1 := smooth_presentation_valuation_bound hS hM C hA 1 0 1 2 3 rfl rfl rfl rfl (h4 0) (h4 1) (h4 3)
    have p2 := smooth_presentation_valuation_bound hS hM C hA (swap 1 2) 0 2 1 3 (by decide) (by decide)
      (by decide) (by decide) (h4 0) (h4 2) (h4 3)
    have projection_eq_of_bracket_eq_zero := smooth_presentation_valuation_bound hS hM C hA (swap 1 3 * swap 2 3) 0 3 1 2 (by decide)
      (by decide) (by decide) (by decide) (h4 0) (h4 3) (h4 2)
    have transpose_mul_form_eq_form_mul := smooth_presentation_valuation_bound hS hM C hA (swap 0 1 * swap 1 2) 1 2 0 3 (by decide)
      (by decide) (by decide) (by decide) (h4 1) (h4 2) (h4 3)
    have closed_pair_orbit_bound := smooth_presentation_valuation_bound hS hM C hA (swap 0 1 * swap 1 3 * swap 2 3) 1 3 0 2
      (by decide) (by decide) (by decide) (by decide) (h4 1) (h4 3) (h4 2)
    have mul_vec_mem := smooth_presentation_valuation_bound hS hM C hA (swap 0 2 * swap 1 3) 2 3 0 1 (by decide)
      (by decide) (by decide) (by decide) (h4 2) (h4 3) (h4 1)
    have key : (A 0 - A 1 + (A 2 - A 3)) ^ 2 +
        (u 0 * C.E 0 + u 1 * C.E 1 + u 2 * C.E 2 + u 3 * C.E 3) =
        (-(2 * A 0 * A 0) - 2 * A 0 * A 1 - 2 * A 0 * A 1 + 2 * A 0 * A 2 + 2 * A 0 * A 2
         + 2 * A 0 * A 3 + 2 * A 0 * A 3 - 2 * A 1 * A 1 + 2 * A 1 * A 2 + 2 * A 1 * A 2
         + 2 * A 1 * A 3 + 2 * A 1 * A 3 - 2 * A 2 * A 2 - 2 * A 2 * A 3 - 2 * A 2 * A 3
         - 2 * A 3 * A 3) - (
        (u 1 * C.E 0 + u 0 * C.E 1
          - (A 2 - A 3) * (A 0 - A 1 + A 2 - A 3)) +
        (u 2 * C.E 0 + u 0 * C.E 2
          - (A 1 - A 3) * (A 0 - A 2 + A 1 - A 3)) +
        (u 3 * C.E 0 + u 0 * C.E 3
          - (A 1 - A 2) * (A 0 - A 3 + A 1 - A 2)) +
        (u 2 * C.E 1 + u 1 * C.E 2
          - (A 0 - A 3) * (A 1 - A 2 + A 0 - A 3)) +
        (u 3 * C.E 1 + u 1 * C.E 3
          - (A 0 - A 2) * (A 1 - A 3 + A 0 - A 2)) +
        (u 3 * C.E 2 + u 2 * C.E 3
          - (A 0 - A 1) * (A 2 - A 3 + A 0 - A 1))) := by
      linear_combination (C.E 0 + C.E 1 + C.E 2 + C.E 3) * hsum
    rw [key]
    refine cancel_scaled_seventh_power_bound ht hT ?_
    repeat' (with_reducible (first
      | exact hQ _ _
      | assumption
      | apply valuation_bound_add
      | apply valuation_bound_sub
      | apply weighted_smallness_neg))
  · push Not at h4
    obtain ⟨m, hm⟩ := h4
    have hm' : S.wei_121 (u m) < n746359 S.wei_121 u := lt_of_le_of_ne (hle m) hm
    set ρ : Perm (Fin 4) := swap 3 m with h_loc_19799
    have h_le_5372 : ρ 3 = m := swap_apply_left 3 m
    have exi_138 : ∀ i, i ≠ 3 → S.wei_121 (u (ρ i)) = n746359 S.wei_121 u := fun i hi =>
      smooth_presentation_coordinate hS m (ρ i) (fun h => hi (ρ.injective (h ▸ h_le_5372).symm)) hm'
    have exi_122 := exi_138 0 (by decide)
    have evr_100 := exi_138 1 (by decide)
    have blm_100 := exi_138 2 (by decide)
    have thr_100 : S.wei_121 (u (ρ 3)) < n746359 S.wei_121 u := h_le_5372 ▸ hm'
    have hf : ∑ k ∈ Finset.univ.filter (fun k => S.wei_121 (u k) = n746359 S.wei_121 u), u k * C.E k =
        u (ρ 0) * C.E (ρ 0) + u (ρ 1) * C.E (ρ 1) + u (ρ 2) * C.E (ρ 2) := by
      rw [Finset.sum_filter, ← Equiv.sum_comp ρ, Fin.sum_univ_four]
      simp only [exi_122, evr_100, blm_100, ite_true, thr_100.ne, ite_false, add_zero]
    rw [hf]
    have hsr : u (ρ 0) + u (ρ 1) + u (ρ 2) + u (ρ 3) = 0 := by
      have := Equiv.sum_comp ρ u
      rw [hs.eq] at this
      simpa only [Fin.sum_univ_four] using this
    have hG : A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2 + A 3 ^ 2 =
        A (ρ 0) ^ 2 + A (ρ 1) ^ 2 + A (ρ 2) ^ 2 + A (ρ 3) ^ 2 := by
      have := Equiv.sum_comp ρ (fun i => A i ^ 2)
      simp only [Fin.sum_univ_four] at this
      exact this.symm
    have p1 := smooth_presentation_valuation_bound hS hM C hA (ρ * swap 2 3) (ρ 0) (ρ 1) (ρ 3) (ρ 2)
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 0 = 0))
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 1 = 1))
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 3 = 2))
      exi_122 evr_100 blm_100
    have p2 := smooth_presentation_valuation_bound hS hM C hA (ρ * (swap 1 2 * swap 2 3)) (ρ 0) (ρ 2) (ρ 3)
      (ρ 1)
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 0 = 0))
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 1 = 2))
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 3 = 1))
      exi_122 blm_100 evr_100
    have projection_eq_of_bracket_eq_zero := smooth_presentation_valuation_bound hS hM C hA (ρ * (swap 0 1 * swap 1 2 * swap 2 3)) (ρ 1)
      (ρ 2) (ρ 3) (ρ 0)
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 0 = 1))
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 1 = 2))
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 3 = 0))
      evr_100 blm_100 exi_122
    have key : (A 0 - A 1 + (A 2 - A 3)) ^ 2 +
        (u (ρ 0) * C.E (ρ 0) + u (ρ 1) * C.E (ρ 1) + u (ρ 2) * C.E (ρ 2)) =
        ((-(2 * A 0 * A 1) + 2 * A 0 * A 2 - 2 * A 0 * A 3 - 2 * A 1 * A 2 + 2 * A 1 * A 3
          - 2 * A 2 * A 3) +
        (2 * A (ρ 0) * A (ρ 1) - 2 * A (ρ 1) * A (ρ 2) + 2 * A (ρ 1) * A (ρ 3)
          + 2 * A (ρ 2) * A (ρ 3)
         + 2 * A (ρ 2) * A (ρ 3) - 2 * A (ρ 3) * A (ρ 3)) - (
        (u (ρ 1) * C.E (ρ 0) + u (ρ 0) * C.E (ρ 1)
          - (A (ρ 3) - A (ρ 2)) * (A (ρ 0) - A (ρ 1) + A (ρ 3) - A (ρ 2))) +
        (u (ρ 2) * C.E (ρ 0) + u (ρ 0) * C.E (ρ 2)
          - (A (ρ 3) - A (ρ 1)) * (A (ρ 0) - A (ρ 2) + A (ρ 3) - A (ρ 1))) +
        (u (ρ 2) * C.E (ρ 1) + u (ρ 1) * C.E (ρ 2)
          - (A (ρ 3) - A (ρ 0)) * (A (ρ 1) - A (ρ 2) + A (ρ 3) - A (ρ 0))))) -
        (u (ρ 3) * C.E (ρ 0) + u (ρ 3) * C.E (ρ 1) + u (ρ 3) * C.E (ρ 2)) := by
      linear_combination hG + (C.E (ρ 0) + C.E (ρ 1) + C.E (ρ 2)) * hsr
    rw [key]
    refine valuation_sub_pow_seven_lt (cancel_scaled_seventh_power_bound ht hT ?_) ?_
    · repeat' (with_reducible (first
        | exact hQ _ _
        | assumption
        | apply valuation_bound_add
        | apply valuation_bound_sub
        | apply weighted_smallness_neg))
    · exact weighted_seventh_power_add_bound (weighted_seventh_power_add_bound
        (scaled_seventh_power_strict_bound S.wei_121 hN he exi_122 thr_100 (choice_product_valuation hM C _))
        (scaled_seventh_power_strict_bound S.wei_121 hN he evr_100 thr_100 (choice_product_valuation hM C _)))
        (scaled_seventh_power_strict_bound S.wei_121 hN he blm_100 thr_100 (choice_product_valuation hM C _))

theorem real_coordinate_mul_2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a * b) = eta_100 a + eta_100 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem order_product_2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (a * b) = sum_109 a + sum_109 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

theorem log_nat_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : eta_100 (a ^ n) = n * eta_100 a := by
  induction n with
  | zero =>
    simp [eta_100]
    rfl
  | succ n ih =>
    rw [pow_succ, real_coordinate_mul_2 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem order_pow_13 {a : Γ} (ha : a ≠ 0) (n : ℕ) : sum_109 (a ^ n) = n * sum_109 a := by
  induction n with
  | zero =>
    simp [sum_109]
    rfl
  | succ n ih =>
    rw [pow_succ, order_product_2 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem level_div {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a / b) = eta_100 a - eta_100 b := by
  have h := real_coordinate_mul_2 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem log_value_mono_2 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : eta_100 a ≤ eta_100 b := by
  have hb : b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem weight_strict_comparison {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : sum_109 a = sum_109 b) (h : a < b) :
    eta_100 a < eta_100 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  rcases (Prod.Lex.lt_iff).mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho (ne_of_lt h)

theorem strict_order_of_log_lt {a b : Γ} (hb : b ≠ 0) (h : eta_100 a < eta_100 b) : a < b := by
  rcases lt_or_ge a b with h' | h'
  · exact h'
  · exact absurd (log_value_mono_2 hb h') (not_le.mpr h)

theorem directional_eq_of_sub_lt_1 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) {x y : F} (h : S.wei_121 (x - y) < S.wei_121 x)
    (d : S.Dir) : S.w d x = S.w d y := by
  by_cases hxy : x - y = 0
  · rw [sub_eq_zero.mp hxy]
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
  have hl := weight_strict_comparison ((S.wei_121).ne_zero_iff.mpr hxy) ((S.wei_121).ne_zero_iff.mpr hx)
    (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) h
  rw [← S.size d, ← S.size d] at hl
  have hlt : S.w d (x - y) < S.w d x := by
    rcases lt_or_ge (S.w d (x - y)) (S.w d x) with h' | h'
    · exact h'
    · exact absurd (log_value_mono_2 ((S.w d).ne_zero_iff.mpr hx) h') (not_le.mpr hl)
  have e : y = x - (x - y) := by ring
  rw [e, Valuation.map_sub_eq_of_lt_left _ hlt]

theorem fin_four_pair_cases_1 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    c ≠ d →
      ((((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ ((c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2))) ∨
        (((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) ∧ ((c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0)))) ∨
      ((((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧ ((c = 1 ∧ d = 3) ∨ (c = 3 ∧ d = 1))) ∨
        (((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) ∧ ((c = 0 ∧ d = 2) ∨ (c = 2 ∧ d = 0)))) ∨
      ((((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) ∧ ((c = 2 ∧ d = 1) ∨ (c = 1 ∧ d = 2))) ∨
        (((a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) ∧ ((c = 0 ∧ d = 3) ∨ (c = 3 ∧ d = 0)))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

theorem exists_fin_four_ne_three_1 (k l m : Fin 4) : ∃ n : Fin 4, n ≠ k ∧ n ≠ l ∧ n ≠ m := by
  have h : (({k, l, m} : Finset (Fin 4))ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl]
    have := Finset.card_le_three (a := k) (b := l) (c := m)
    simp only [Fintype.card_fin]
    omega
  obtain ⟨n, hn⟩ := h
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  exact ⟨n, hn⟩

theorem exists_perm_with_three_images_1 (k l m : Fin 4) (exists_compatible_local_transform : k ≠ l) (global_bound_of_local_estimates_1 : k ≠ m) (hlm : l ≠ m) :
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ σ 3 = m := by
  obtain ⟨n, hnk, hnl, hnm⟩ := exists_fin_four_ne_three_1 k l m
  have hf : Function.Injective (![k, l, n, m] : Fin 4 → Fin 4) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hf), rfl, rfl, rfl⟩

theorem exists_pairing_of_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) :
    ∃ i : Fin 3, o153732 D w (u ∘ τ) = o153732 D w (mul_eq_map_inv_of_inv_eq i u) := by
  have t0 : mul_eq_map_inv_of_inv_eq 0 u = u := by
    funext x
    simp [mul_eq_map_inv_of_inv_eq]
  have t1 : ∀ j, mul_eq_map_inv_of_inv_eq 1 u j = u ((swap (1 : Fin 4) 2) j) := fun j => rfl
  have t2 : ∀ j, mul_eq_map_inv_of_inv_eq 2 u j = u ((swap (1 : Fin 4) 3) j) := fun j => rfl
  have e : ∀ v : Fin 4 → F, o153732 D w v = max (pp D w v 0 1) (pp D w v 2 3) := fun v => rfl
  have hτ : ∀ i j, i ≠ j → τ i ≠ τ j := fun i j h e => h (τ.injective e)
  have h := fin_four_pair_cases_1 (τ 0) (τ 1) (τ 2) (τ 3) (hτ 0 1 (by decide)) (hτ 0 2 (by decide))
    (hτ 0 3 (by decide)) (hτ 1 2 (by decide)) (hτ 1 3 (by decide)) (hτ 2 3 (by decide))
  have s1 : (swap (1 : Fin 4) 2) 0 = 0 ∧ (swap (1 : Fin 4) 2) 1 = 2 ∧ (swap (1 : Fin 4) 2) 2 = 1 ∧
      (swap (1 : Fin 4) 2) 3 = 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [swap_apply_def]
  have s2 : (swap (1 : Fin 4) 3) 0 = 0 ∧ (swap (1 : Fin 4) 3) 1 = 3 ∧ (swap (1 : Fin 4) 3) 2 = 2 ∧
      (swap (1 : Fin 4) 3) 3 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [swap_apply_def]
  have valuation_bound_polynomial_eval : ∀ v : Fin 4 → F, ∀ a b c d : Fin 4, ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      pp D w v a b = pp D w v c d := by
    rintro v a b c d (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pp_symmetric D w v _ _
  have n1 : o153732 D w (mul_eq_map_inv_of_inv_eq 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    rw [e, show mul_eq_map_inv_of_inv_eq 1 u = u ∘ swap (1 : Fin 4) 2 from rfl, pp_comp_perm, pp_comp_perm, s1.1, s1.2.1,
      s1.2.2.1, s1.2.2.2]
  have power_growth_estimate_of_le_pow : o153732 D w (mul_eq_map_inv_of_inv_eq 2 u) = max (pp D w u 0 3) (pp D w u 2 1) := by
    rw [e, show mul_eq_map_inv_of_inv_eq 2 u = u ∘ swap (1 : Fin 4) 3 from rfl, pp_comp_perm, pp_comp_perm, s2.1, s2.2.1,
      s2.2.2.1, s2.2.2.2]
  have n0 : o153732 D w (mul_eq_map_inv_of_inv_eq 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    rw [t0]
    rfl
  have mul_le_small_rpow : o153732 D w (u ∘ τ) = max (pp D w u (τ 0) (τ 1)) (pp D w u (τ 2) (τ 3)) := by
    rw [e, pp_comp_perm, pp_comp_perm]
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact ⟨0, by rw [mul_le_small_rpow, n0, valuation_bound_polynomial_eval u _ _ _ _ h1, valuation_bound_polynomial_eval u _ _ _ _ h2]⟩
  · exact ⟨0, by rw [mul_le_small_rpow, n0, valuation_bound_polynomial_eval u _ _ _ _ h1, valuation_bound_polynomial_eval u _ _ _ _ h2, max_comm]⟩
  · exact ⟨1, by rw [mul_le_small_rpow, n1, valuation_bound_polynomial_eval u _ _ _ _ h1, valuation_bound_polynomial_eval u _ _ _ _ h2]⟩
  · exact ⟨1, by rw [mul_le_small_rpow, n1, valuation_bound_polynomial_eval u _ _ _ _ h1, valuation_bound_polynomial_eval u _ _ _ _ h2, max_comm]⟩
  · exact ⟨2, by rw [mul_le_small_rpow, power_growth_estimate_of_le_pow, valuation_bound_polynomial_eval u _ _ _ _ h1, valuation_bound_polynomial_eval u _ _ _ _ h2]⟩
  · exact ⟨2, by rw [mul_le_small_rpow, power_growth_estimate_of_le_pow, valuation_bound_polynomial_eval u _ _ _ _ h1, valuation_bound_polynomial_eval u _ _ _ _ h2, max_comm]⟩

theorem not_square_corner_after_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ exists_transformed_value_lt_threshold D w u)
    (τ : Perm (Fin 4)) : ¬ SquareCornerBounds D w (u ∘ τ) := by
  rintro ⟨h, -⟩
  obtain ⟨i, hi⟩ := exists_pairing_of_perm D w u τ
  rw [hi, valuation_invariant_comp_perm] at h
  exact hz ⟨i, h⟩

theorem transformed_square_corner_bounds_fail {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ exists_transformed_value_lt_threshold D w u)
    (τ : Perm (Fin 4)) (i : Fin 3) : ¬ SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq i (u ∘ τ)) :=
  not_square_corner_after_perm D w u hz (τ * swap 1 i.succ)

theorem directional_product_estimate {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) {x y z t P o g e N : F}
    (hP : P = x * y * z * t) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (ht : t ≠ 0) (he : e ≠ 0)
    (hN : N ≠ 0) (hom : S.wei_121 (x * y * o ^ 7) ≤ S.wei_121 e * S.wei_121 N ^ 2)
    (hg : S.wei_121 g ^ 28 * S.wei_121 P ^ 4 < S.wei_121 e ^ 4 * S.wei_121 N ^ 16) (h_le_7404 : S.wei_121 z = S.wei_121 N) :
    S.wei_121 (P ^ 2 * (o * g / z) ^ 7 / t) < S.wei_121 (e ^ 2) := by
  have hpos : 0 < S.wei_121 (e ^ 2) := zero_lt_iff.mpr ((S.wei_121).ne_zero_iff.mpr (pow_ne_zero _ he))
  by_cases ho : o = 0
  · simpa [ho] using hpos
  by_cases hg0 : g = 0
  · simpa [hg0] using hpos
  have hP0 : P ≠ 0 := by
    rw [hP]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hz) ht
  have differential_lie_comparison_sigma : S.wei_121 x ≠ 0 := (S.wei_121).ne_zero_iff.mpr hx
  have coordinate_exponent_2 : S.wei_121 y ≠ 0 := (S.wei_121).ne_zero_iff.mpr hy
  have wz : S.wei_121 z ≠ 0 := (S.wei_121).ne_zero_iff.mpr hz
  have wt : S.wei_121 t ≠ 0 := (S.wei_121).ne_zero_iff.mpr ht
  have theta_valuation_criterion : S.wei_121 e ≠ 0 := (S.wei_121).ne_zero_iff.mpr he
  have h_loc_12717 : S.wei_121 N ≠ 0 := (S.wei_121).ne_zero_iff.mpr hN
  have wo : S.wei_121 o ≠ 0 := (S.wei_121).ne_zero_iff.mpr ho
  have max_le_norm_shift_add : S.wei_121 g ≠ 0 := (S.wei_121).ne_zero_iff.mpr hg0
  have auxiliary_coordinate_polynomial : S.wei_121 P ≠ 0 := (S.wei_121).ne_zero_iff.mpr hP0
  have h1 := log_value_mono_2 (by simp [differential_lie_comparison_sigma, coordinate_exponent_2, wo]) hom
  have h2 := weight_strict_comparison (by simp [max_le_norm_shift_add, auxiliary_coordinate_polynomial]) (by simp [theta_valuation_criterion, h_loc_12717])
    (by rw [← map_pow, ← map_pow, ← map_mul, ← map_pow, ← map_pow, ← map_mul, S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) hg
  have h3 : eta_100 (S.wei_121 P) = eta_100 (S.wei_121 x) + eta_100 (S.wei_121 y) + eta_100 (S.wei_121 z) + eta_100 (S.wei_121 t) := by
    rw [hP, map_mul, map_mul, map_mul, real_coordinate_mul_2 (by simp [differential_lie_comparison_sigma, coordinate_exponent_2, wz]) wt,
      real_coordinate_mul_2 (by simp [differential_lie_comparison_sigma, coordinate_exponent_2]) wz, real_coordinate_mul_2 differential_lie_comparison_sigma coordinate_exponent_2]
  apply strict_order_of_log_lt (by simp [theta_valuation_criterion])
  simp only [map_mul, map_div₀, map_pow] at h1 ⊢
  rw [h_le_7404] at h3 ⊢
  simp (disch := simp [*]) only [real_coordinate_mul_2, log_nat_pow, level_div]
    at h1 h2 h3 ⊢
  push_cast at h1 h2 h3 ⊢
  linarith

theorem exists_norm_maximizer {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) {u : Fin 4 → F} (hs : Com_101 D u) :
    ∃ e : F, e ≠ 0 ∧ f670928 D S.wei_121 u = S.wei_121 e ∧ ∃ a, n746359 S.wei_121 u = S.wei_121 (u a) := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.wei_121 (u k))
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D S.wei_121 u c.1 c.2)
  have hna : n746359 S.wei_121 u = S.wei_121 (u a) := ha
  have hep : f670928 D S.wei_121 u = S.wei_121 (u c.1 * u c.2 * exists_integral_adjoint_separator D (u c.1 / u c.2) ^ 7 / u a ^ 2) := by
    have e1 : f670928 D S.wei_121 u = pp D S.wei_121 u c.1 c.2 := hc
    rw [e1, pp, hna, map_div₀, map_pow]
  refine ⟨_, ?_, hep, a, hna⟩
  intro h0
  obtain ⟨i, j, hij⟩ := hs.mat_109
  have hle : pp D S.wei_121 u i j ≤ f670928 D S.wei_121 u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.wei_121 u c.1 c.2) (Finset.mem_univ (i, j))
  rw [hep, h0, map_zero, le_zero_iff, pp, div_eq_zero_iff] at hle
  have hq : u i / u j ≠ 0 := div_ne_zero (hs.ne i) (hs.ne j)
  rcases hle with h | h
  · rw [(S.wei_121).zero_iff] at h
    simp [exists_integral_adjoint_separator, hs.ne, hij, hq] at h
  · rw [hna, pow_eq_zero_iff (by norm_num), (S.wei_121).zero_iff] at h
    exact hs.ne a h

theorem ratio_log_derivative_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b : Fin 4) :
    w (u a * u b * exists_integral_adjoint_separator D (u a / u b) ^ 7) ≤ f670928 D w u * n746359 w u ^ 2 := by
  have hle : pp D w u a b ≤ f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (a, b))
  have hN : 0 < n746359 w u ^ 2 := by
    refine pow_pos (lt_of_lt_of_le (zero_lt_iff.mpr (w.ne_zero_iff.mpr (hu a))) ?_) 2
    exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ a)
  rw [pp, div_le_iff₀ hN] at hle
  exact hle

theorem integral_adjoint_separator_div {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem permuted_log_deriv_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (σ : Perm (Fin 4)) :
    recursive_weight_bound D (u ∘ σ) = recursive_weight_bound D u + 2 * exists_integral_adjoint_separator D (u (σ 0) / u 0) + 2 * exists_integral_adjoint_separator D (u (σ 2) / u 2) := by
  have hsum : ∑ i, exists_integral_adjoint_separator D (u (σ i)) = ∑ i, exists_integral_adjoint_separator D (u i) := Equiv.sum_comp σ (fun i => exists_integral_adjoint_separator D (u i))
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
  simp only [recursive_weight_bound, Function.comp_apply]
  rw [integral_adjoint_separator_div D (hu _) (hu _), integral_adjoint_separator_div D (hu _) (hu _),
    integral_adjoint_separator_div D (hu _) (hu _), integral_adjoint_separator_div D (hu _) (hu _),
    integral_adjoint_separator_div D (hu _) (hu _), integral_adjoint_separator_div D (hu _) (hu _)]
  linear_combination (-1 : F) * hsum

theorem four_factor_normalization {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) {a b c d o e N P : F}
    (hP : P = a * b * c * d) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hN : N ≠ 0) (hom : S.wei_121 (a * b * o ^ 7) ≤ S.wei_121 e * S.wei_121 N ^ 2) (hle_103 : S.wei_121 c ≤ S.wei_121 N)
    (h_le_4383 : S.wei_121 d ≤ S.wei_121 N) (h2 : S.wei_121 2 < 1) :
    S.wei_121 (2 * o) ^ 28 * S.wei_121 P ^ 4 < S.wei_121 (e ^ 4 * N ^ 16) := by
  have hpos : 0 < S.wei_121 (e ^ 4 * N ^ 16) :=
    zero_lt_iff.mpr ((S.wei_121).ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ hN)))
  by_cases ho : 2 * o = 0
  · rw [ho, map_zero, zero_pow (by norm_num), zero_mul]
    exact hpos
  have h_le_6587 : (2 : F) ≠ 0 := left_ne_zero_of_mul ho
  have ho' : o ≠ 0 := right_ne_zero_of_mul ho
  have hP0 : P ≠ 0 := by
    rw [hP]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd
  have weight_add : S.wei_121 a ≠ 0 := (S.wei_121).ne_zero_iff.mpr ha
  have exists_diagonalizing_matrix : S.wei_121 b ≠ 0 := (S.wei_121).ne_zero_iff.mpr hb
  have exists_bounded_analytic_order : S.wei_121 c ≠ 0 := (S.wei_121).ne_zero_iff.mpr hc
  have wd : S.wei_121 d ≠ 0 := (S.wei_121).ne_zero_iff.mpr hd
  have theta_valuation_criterion : S.wei_121 e ≠ 0 := (S.wei_121).ne_zero_iff.mpr he
  have h_loc_12717 : S.wei_121 N ≠ 0 := (S.wei_121).ne_zero_iff.mpr hN
  have wo : S.wei_121 o ≠ 0 := (S.wei_121).ne_zero_iff.mpr ho'
  have twm_100 : S.wei_121 2 ≠ 0 := (S.wei_121).ne_zero_iff.mpr h_le_6587
  have auxiliary_coordinate_polynomial : S.wei_121 P ≠ 0 := (S.wei_121).ne_zero_iff.mpr hP0
  have h1 := log_value_mono_2 (by simp [weight_add, exists_diagonalizing_matrix, wo]) hom
  have hc1 := log_value_mono_2 exists_bounded_analytic_order hle_103
  have exists_normalized_moment_derivative := log_value_mono_2 wd h_le_4383
  have h21 : eta_100 (S.wei_121 2) < 0 := by
    have := weight_strict_comparison twm_100 one_ne_zero (by rw [S.sum_compl_eq_zero_1, ← map_one S.wei_121, S.sum_compl_eq_zero_1]) h2
    have l1 : eta_100 (1 : Γ) = 0 := by
      simp [eta_100]
      rfl
    rwa [l1] at this
  have h3 : eta_100 (S.wei_121 P) = eta_100 (S.wei_121 a) + eta_100 (S.wei_121 b) + eta_100 (S.wei_121 c) + eta_100 (S.wei_121 d) := by
    rw [hP, map_mul, map_mul, map_mul, real_coordinate_mul_2 (by simp [weight_add, exists_diagonalizing_matrix, exists_bounded_analytic_order]) wd,
      real_coordinate_mul_2 (by simp [weight_add, exists_diagonalizing_matrix]) exists_bounded_analytic_order, real_coordinate_mul_2 weight_add exists_diagonalizing_matrix]
  apply strict_order_of_log_lt (by simp [theta_valuation_criterion, h_loc_12717])
  simp only [map_mul, map_pow] at h1 ⊢
  simp (disch := simp [*]) only [real_coordinate_mul_2, log_nat_pow] at h1 ⊢
  push_cast at h1 ⊢
  nlinarith

theorem weighted_power_bound_add {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {c s : Γ}
    (hx : w x ^ 28 * c < s) (hy : w y ^ 28 * c < s) : w (x + y) ^ 28 * c < s := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left' h 28) le_rfl) hx
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left' h 28) le_rfl) hy

theorem height_power_le_comparison_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hz : ¬ exists_transformed_value_lt_threshold D w u) :
    f670928 D w u ^ 14 ≤ arithmetic_compatibility_of_three_comparisons D w δ u := by
  unfold arithmetic_compatibility_of_three_comparisons
  simp only [hz, ↓reduceDIte]
  exact pow_le_pow_left' (le_max_left _ _) 14

theorem smooth_presentation_generic_case {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I)
    (hg : S.wei_121 (recursive_weight_bound D u) ^ 28 * S.wei_121 (∏ i, u i) ^ 4 < exists_polynomial_of_unit_derivative D S.wei_121 u ∨ recursive_weight_bound D u = 0)
    (σ : Perm (Fin 4)) : S.wei_121 (recursive_weight_bound D (u ∘ σ)) ^ 28 * S.wei_121 (∏ i, u i) ^ 4 < exists_polynomial_of_unit_derivative D S.wei_121 u := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨e, he, hep, a, hna⟩ := exists_norm_maximizer S hs
  have h_loc_63 : exists_polynomial_of_unit_derivative D S.wei_121 u = S.wei_121 (e ^ 4 * u a ^ 16) := by
    rw [exists_polynomial_of_unit_derivative, hep, hna, map_mul, map_pow, map_pow]
  have hpos : 0 < S.wei_121 (e ^ 4 * u a ^ 16) :=
    zero_lt_iff.mpr ((S.wei_121).ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ (hu a))))
  have h2 : S.wei_121 (2 : F) < 1 := by simpa using S.small
  have le : ∀ k, S.wei_121 (u k) ≤ S.wei_121 (u a) := fun k =>
    hna ▸ Finset.le_sup (f := fun k => S.wei_121 (u k)) (Finset.mem_univ k)
  have two : ∀ b c : Fin 4,
      S.wei_121 (2 * exists_integral_adjoint_separator D (u b / u c)) ^ 28 * S.wei_121 (∏ i, u i) ^ 4 < exists_polynomial_of_unit_derivative D S.wei_121 u := by
    intro b c
    rw [h_loc_63]
    by_cases hbc : b = c
    · subst hbc
      rw [div_self (hu b)]
      have : exists_integral_adjoint_separator D (1 : F) = 0 := by simp [exists_integral_adjoint_separator]
      rw [this, mul_zero, map_zero, zero_pow (by norm_num), zero_mul]
      exact hpos
    obtain ⟨m, hmb, parabolic_automorphism_and_mul_inv, -⟩ := exists_fin_four_ne_three_1 b c b
    obtain ⟨τ, h0, h1, -⟩ := exists_perm_with_three_images_1 b c m hbc (Ne.symm hmb) (Ne.symm parabolic_automorphism_and_mul_inv)
    have hP : ∏ i, u i = u b * u c * u (τ 2) * u (τ 3) := by
      rw [← Equiv.prod_comp τ u, Fin.prod_univ_four, h0, h1]
    have hom := ratio_log_derivative_power_bound D S.wei_121 u hu b c
    rw [hep, hna] at hom
    exact four_factor_normalization S hP (hu _) (hu _) (hu _) (hu _) he (hu a) hom (le _) (le _) h2
  rw [permuted_log_deriv_identity D u hu σ]
  refine weighted_power_bound_add S.wei_121 (weighted_power_bound_add S.wei_121 ?_ (two _ _)) (two _ _)
  rcases hg with hg | hg
  · exact hg
  · rw [hg, map_zero, zero_pow (by norm_num), zero_mul, h_loc_63]
    exact hpos

theorem smooth_presentation_height_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I) (hM : directional_coordinate_condition u S q0 I)
    (eval2_smul_of_is_homogeneous : ∀ σ : Perm (Fin 4),
      S.wei_121 (recursive_weight_bound D (u ∘ σ)) ^ 28 * S.wei_121 (∏ i, u i) ^ 4 < exists_polynomial_of_unit_derivative D S.wei_121 u)
    {k l : Fin 4} (hk : k ∈ I) (h_loc_21313 : S.wei_121 (u k) = n746359 S.wei_121 u) (h_ne_zero_180 : S.wei_121 (u l) = n746359 S.wei_121 u)
    (exists_compatible_local_transform : k ≠ l) : l ∈ I ∧ ∀ d, sum_109 (S.w d (u k / u l)) = 0 := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨hz, hB, hR, -, hK, -⟩ := hM
  obtain ⟨e, he, hep, a, hna⟩ := exists_norm_maximizer S hs
  have le : ∀ j, S.wei_121 (u j) ≤ n746359 S.wei_121 u := fun j =>
    Finset.le_sup (f := fun k => S.wei_121 (u k)) (Finset.mem_univ j)
  obtain ⟨m, uniform_intermediate_valuation_condition_1, hml, hmN⟩ : ∃ m, m ≠ k ∧ m ≠ l ∧ S.wei_121 (u m) = n746359 S.wei_121 u := by
    obtain ⟨a, hak, dependent_of_height_axioms, -⟩ := exists_fin_four_ne_three_1 k l k
    obtain ⟨b, h_loc_1268, hbl, hba⟩ := exists_fin_four_ne_three_1 k l a
    by_cases ha : S.wei_121 (u a) = n746359 S.wei_121 u
    · exact ⟨a, hak, dependent_of_height_axioms, ha⟩
    · exact ⟨b, h_loc_1268, hbl, smooth_presentation_coordinate hS a b (Ne.symm hba) (lt_of_le_of_ne (le a) ha)⟩
  obtain ⟨σ, h0, h1, h3⟩ := exists_perm_with_three_images_1 k l m exists_compatible_local_transform (Ne.symm uniform_intermediate_valuation_condition_1) (Ne.symm hml)
  set σ' : Perm (Fin 4) := σ * swap 0 1 with hσ'
  have etale_comp_2 : u ∘ ⇑σ' = u ∘ σ ∘ swap 0 1 := by
    rw [hσ', Perm.coe_mul]
  have h_loc_23187 : σ' 0 = l := by
    rw [hσ', Perm.mul_apply, swap_apply_left, h1]
  set P := ∏ i, u i with h_loc_20177
  have h_loc_9292 : ∀ τ : Perm (Fin 4), ∏ i, (u ∘ τ) i = P := fun τ => Equiv.prod_comp τ u
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  set valuation_tuple_relation := transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / u k with h_irred_35
  set BoundedLieFiltration := transfer_derivation_bounds D S.δ0 q0 (u ∘ ⇑σ') / u l with h_finite_128
  have h_loc_21420 : valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ σ) valuation_tuple_relation := Or.inr ⟨transformed_square_corner_bounds_fail D S.wei_121 u hz σ,
    Or.inl ⟨by rw [Function.comp_apply, h0, quadruple_norm_perm, h_loc_21313], by rw [h_irred_35, Function.comp_apply, h0]⟩⟩
  have exists_polynomial_separating_point : valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ ⇑σ') BoundedLieFiltration :=
    Or.inr ⟨transformed_square_corner_bounds_fail D S.wei_121 u hz _,
      Or.inl ⟨by rw [Function.comp_apply, h_loc_23187, quadruple_norm_perm, h_ne_zero_180],
        by rw [h_finite_128, Function.comp_apply, h_loc_23187]⟩⟩
  set c := S.wei_121 (P ^ 2 / u k) with hc
  have hΦ : ∀ x : F, S.wei_121 (P ^ 2 * x ^ 7 / u k) = S.wei_121 x ^ 7 * c := by
    intro x
    rw [hc, ← map_pow, ← map_mul]
    congr 1
    ring
  have h_loc_11348 : (S.wei_121 valuation_tuple_relation ^ 7 * c) ^ 7 = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
    have := (hB σ valuation_tuple_relation h_loc_21420).1 (by rw [h0]; exact hk)
    rw [exists_fixed_tripotent_of_idempotent, h_loc_9292, Function.comp_apply, h0, hΦ] at this
    exact this
  have h_loc_4634 := height_power_le_comparison_bound D S.wei_121 S.δ0 u hz
  have h_loc_21076 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u ≠ 0 := by
    intro h0
    rw [h0, le_zero_iff, hep, ← map_pow, (S.wei_121).zero_iff] at h_loc_4634
    exact he (pow_eq_zero_iff (by norm_num) |>.mp h_loc_4634)
  have h_loc_3329 := hK σ (by rw [h0, h_loc_21313]) (by rw [h1, h_ne_zero_180]) (by rw [h3, hmN])
  rw [h0, h1, h3] at h_loc_3329
  set Y := exists_integral_adjoint_separator D (u (σ 2) / u m) * recursive_weight_bound D (u ∘ σ) / u l with hY
  set X := transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / u k + u k * transfer_derivation_bounds D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 - Y
    with hX
  have h_le_6741 : (S.wei_121 X ^ 7 * c) ^ 7 < arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
    rw [← hΦ]
    refine lt_of_le_of_lt h_loc_3329 ?_
    have h2 : S.wei_121 (2 : F) < 1 := by simpa using S.small
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr h_loc_21076)
      (pow_lt_one₀ zero_le h2 (by norm_num))
  have h_le_854 : (S.wei_121 Y ^ 7 * c) ^ 7 < arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
    rw [← hΦ]
    have hPx : P = u (σ 2) * u m * u l * u k := by
      rw [← h_loc_9292 σ, Fin.prod_univ_four]
      simp only [Function.comp_apply, h0, h1, h3]
      ring
    have hom := ratio_log_derivative_power_bound D S.wei_121 u hu (σ 2) m
    rw [hep, hna] at hom
    have hg := eval2_smul_of_is_homogeneous σ
    rw [exists_polynomial_of_unit_derivative, hep, hna] at hg
    have hb := directional_product_estimate S (o := exists_integral_adjoint_separator D (u (σ 2) / u m)) (g := recursive_weight_bound D (u ∘ σ)) hPx
      (hu _) (hu _) (hu _) (hu _) he (hu a) hom hg (by rw [h_ne_zero_180, hna])
    refine lt_of_lt_of_le (pow_lt_pow_left₀ hb zero_le (by norm_num)) ?_
    rw [map_pow, ← pow_mul, ← hep]
    exact h_loc_4634
  have int_109 : valuation_tuple_relation + u k / u l * BoundedLieFiltration = X + Y := by
    rw [hX, h_irred_35, h_finite_128, etale_comp_2]
    field_simp
    ring
  have hmono : ∀ x y : F, S.wei_121 x ≤ S.wei_121 y → (S.wei_121 x ^ 7 * c) ^ 7 ≤ (S.wei_121 y ^ 7 * c) ^ 7 :=
    fun x y h => pow_le_pow_left' (mul_le_mul' (pow_le_pow_left' h 7) le_rfl) 7
  have h_le_452 : (S.wei_121 (valuation_tuple_relation + u k / u l * BoundedLieFiltration) ^ 7 * c) ^ 7 < arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
    rw [int_109]
    rcases le_max_iff.mp ((S.wei_121).map_add X Y) with h | h
    · exact lt_of_le_of_lt (hmono _ _ h) h_le_6741
    · exact lt_of_le_of_lt (hmono _ _ h) h_le_854
  have hlt : S.wei_121 (valuation_tuple_relation + u k / u l * BoundedLieFiltration) < S.wei_121 valuation_tuple_relation := by
    by_contra has_independent_restrictions
    rw [not_lt] at has_independent_restrictions
    exact absurd (lt_of_le_of_lt (hmono _ _ has_independent_restrictions) h_le_452) (by rw [h_loc_11348]; exact lt_irrefl _)
  have h_ne_zero_48 : valuation_tuple_relation ≠ 0 := by
    intro h
    rw [h, map_zero, zero_pow (by norm_num), zero_mul, zero_pow (by norm_num)] at h_loc_11348
    exact h_loc_21076 h_loc_11348.symm
  have hr1 : S.wei_121 (u k / u l) = 1 := by
    rw [map_div₀, h_loc_21313, h_ne_zero_180, div_self]
    rw [← h_loc_21313]
    exact (S.wei_121).ne_zero_iff.mpr (hu k)
  have h_loc_19963 : S.wei_121 (u k / u l * BoundedLieFiltration) = S.wei_121 valuation_tuple_relation := by
    have e1 : u k / u l * BoundedLieFiltration = (valuation_tuple_relation + u k / u l * BoundedLieFiltration) - valuation_tuple_relation := by ring
    rw [e1, Valuation.map_sub_eq_of_lt_right _ hlt]
  have h_loc_25085 : S.wei_121 BoundedLieFiltration = S.wei_121 valuation_tuple_relation := by
    rw [← h_loc_19963, map_mul, hr1, one_mul]
  have h_loc_11349 : l ∈ I := by
    by_contra hl
    have := (hB _ BoundedLieFiltration exists_polynomial_separating_point).2 (by rw [h_loc_23187]; exact hl)
    rw [exists_fixed_tripotent_of_idempotent, h_loc_9292, Function.comp_apply, h_loc_23187] at this
    have e2 : S.wei_121 (P ^ 2 * BoundedLieFiltration ^ 7 / u l) = S.wei_121 BoundedLieFiltration ^ 7 * c := by
      rw [← hΦ, map_div₀, map_div₀, h_ne_zero_180, h_loc_21313]
    rw [e2, h_loc_25085, h_loc_11348] at this
    exact lt_irrefl _ this
  refine ⟨h_loc_11349, fun d => ?_⟩
  have h_loc_20642 := ((hR σ valuation_tuple_relation h_loc_21420 (by rw [h0]; exact hk)).1 d)
  have uniformizer_exponent_characterization := ((hR _ BoundedLieFiltration exists_polynomial_separating_point (by rw [h_loc_23187]; exact h_loc_11349)).1 d)
  rw [h0] at h_loc_20642
  rw [h_loc_23187] at uniformizer_exponent_characterization
  have trace_bound_of_entry_bounds : S.w d valuation_tuple_relation = S.w d (-(u k / u l * BoundedLieFiltration)) := by
    refine directional_eq_of_sub_lt_1 S ?_ d
    rw [sub_neg_eq_add]
    exact hlt
  have h_ne_zero_930 : BoundedLieFiltration ≠ 0 := by
    intro h
    rw [h, map_zero] at h_loc_25085
    exact h_ne_zero_48 ((S.wei_121).zero_iff.mp h_loc_25085.symm)
  have hr0 : u k / u l ≠ 0 := div_ne_zero (hu k) (hu l)
  have spe_100 : S.w d (P ^ 2 * valuation_tuple_relation ^ 7 / u k) =
      S.w d (u k / u l) ^ 6 * S.w d (P ^ 2 * BoundedLieFiltration ^ 7 / u l) := by
    have finite_prime_condition_of_max_valuation_diff : S.w d (P ^ 2 * valuation_tuple_relation ^ 7 / u k) = S.w d (P ^ 2 * (-(u k / u l * BoundedLieFiltration)) ^ 7 / u k) := by
      rw [map_div₀, map_mul, map_pow (S.w d) valuation_tuple_relation, trace_bound_of_entry_bounds, ← map_pow, ← map_mul, ← map_div₀]
    have integral_polynomial_hypothesis_of_aux_conditions : P ^ 2 * (-(u k / u l * BoundedLieFiltration)) ^ 7 / u k =
        -((u k / u l) ^ 6 * (P ^ 2 * BoundedLieFiltration ^ 7 / u l)) := by
      field_simp
    rw [finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, Valuation.map_neg, map_mul, map_pow]
  have hQ : S.w d (P ^ 2 * BoundedLieFiltration ^ 7 / u l) ≠ 0 :=
    (S.w d).ne_zero_iff.mpr (div_ne_zero (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ h_ne_zero_930))
      (hu l))
  have hrd : S.w d (u k / u l) ≠ 0 := (S.w d).ne_zero_iff.mpr hr0
  rw [spe_100, order_product_2 (pow_ne_zero _ hrd) hQ, order_pow_13 hrd, uniformizer_exponent_characterization] at h_loc_20642
  push_cast at h_loc_20642
  linarith

theorem smooth_presentation_max_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I) (hM : directional_coordinate_condition u S q0 I)
    (C : Choice u S q0 I)
    (eval2_smul_of_is_homogeneous : ∀ σ : Perm (Fin 4),
      S.wei_121 (recursive_weight_bound D (u ∘ σ)) ^ 28 * S.wei_121 (∏ i, u i) ^ 4 < exists_polynomial_of_unit_derivative D S.wei_121 u)
    {m : Fin 4} (hm : m ∈ I) (hmN : S.wei_121 (u m) < n746359 S.wei_121 u) : False := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨hz, hB, -, -, -, -⟩ := hM
  obtain ⟨e, he, hep, a, hna⟩ := exists_norm_maximizer S hs
  set σ := C.σ m with hσ
  have h0 : σ 0 = m := C.fix m
  have hE : valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ σ) (C.E m) := C.valuation_condition_comp_1 m
  have h_loc_6260 := (hB σ (C.E m) hE).1 (by rw [h0]; exact hm)
  set P := ∏ i, u i with h_loc_20177
  have h_loc_9292 : ∀ τ : Perm (Fin 4), ∏ i, (u ∘ τ) i = P := fun τ => Equiv.prod_comp τ u
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have h_loc_4634 := height_power_le_comparison_bound D S.wei_121 S.δ0 u hz
  have h_loc_21076 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u ≠ 0 := by
    intro h0
    rw [h0, le_zero_iff, hep, ← map_pow, (S.wei_121).zero_iff] at h_loc_4634
    exact he (pow_eq_zero_iff (by norm_num) |>.mp h_loc_4634)
  rcases hE with ⟨h_loc_19040, -⟩ | ⟨-, ⟨h_loc_15676, -⟩ | ⟨-, h2, h3, h_loc_5482⟩⟩
  · exact not_square_corner_after_perm D S.wei_121 u hz σ h_loc_19040
  · rw [Function.comp_apply, h0, quadruple_norm_perm] at h_loc_15676
    exact absurd h_loc_15676 (ne_of_lt hmN)
  simp only [Function.comp_apply, quadruple_norm_perm, h0] at h2 h3 h_loc_5482
  have hne_100 : σ 1 ≠ m := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
  have h1 : S.wei_121 (u (σ 1)) = n746359 S.wei_121 u := smooth_presentation_coordinate hS m (σ 1) (Ne.symm hne_100) hmN
  set σ' : Perm (Fin 4) := σ * swap 0 2 with hσ'
  have etale_comp_2 : u ∘ ⇑σ' = u ∘ σ ∘ swap 0 2 := by
    rw [hσ', Perm.coe_mul]
  have h_loc_23187 : σ' 0 = σ 2 := by
    rw [hσ', Perm.mul_apply, swap_apply_left]
  set E' := transfer_derivation_bounds D S.δ0 q0 (u ∘ ⇑σ') / u (σ 2) with hle_121
  have is' : valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ ⇑σ') E' := Or.inr ⟨transformed_square_corner_bounds_fail D S.wei_121 u hz σ',
    Or.inl ⟨by rw [Function.comp_apply, h_loc_23187, quadruple_norm_perm, h2], by rw [hle_121, Function.comp_apply, h_loc_23187]⟩⟩
  have h_loc_12229 : exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ ⇑σ') E' ≤ arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
    by_cases hI' : σ' 0 ∈ I
    · exact le_of_eq ((hB σ' E' is').1 hI')
    · exact le_of_lt ((hB σ' E' is').2 hI')
  rw [exists_fixed_tripotent_of_idempotent, h_loc_9292, Function.comp_apply, h_loc_23187] at h_loc_12229
  rw [exists_fixed_tripotent_of_idempotent, h_loc_9292, Function.comp_apply, h0] at h_loc_6260
  set c := S.wei_121 (P ^ 2 / u m) with hc
  have hΦ : ∀ x : F, S.wei_121 (P ^ 2 * x ^ 7 / u m) = S.wei_121 x ^ 7 * c := by
    intro x
    rw [hc, ← map_pow, ← map_mul]
    congr 1
    ring
  have hmono : ∀ x y : F, S.wei_121 x ≤ S.wei_121 y → (S.wei_121 x ^ 7 * c) ^ 7 ≤ (S.wei_121 y ^ 7 * c) ^ 7 :=
    fun x y h => pow_le_pow_left' (mul_le_mul' (pow_le_pow_left' h 7) le_rfl) 7
  have hu2 : u (σ 2) ≠ 0 := hu _
  have hum : u m ≠ 0 := hu m
  set T1 := u m / u (σ 2) * E' with pol_110
  set adjoint_translation_formula := exists_integral_adjoint_separator D (u (σ 1) / u (σ 3)) * recursive_weight_bound D (u ∘ σ) / u (σ 2) with polynomial_relation_iff
  have h_le_4120 : C.E m = T1 + adjoint_translation_formula := by
    have h_loc_1333 : (u ∘ ⇑σ) ∘ ⇑(swap (0 : Fin 4) 2) = u ∘ ⇑σ' := by
      rw [hσ', Perm.coe_mul]
      rfl
    rw [h_loc_5482, pol_110, polynomial_relation_iff, hle_121, h_loc_1333]
    field_simp
  have hr : S.wei_121 (u m / u (σ 2)) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((S.wei_121).ne_zero_iff.mpr (hu _))), h2]
    exact hmN
  have h_loc_16522 : (S.wei_121 T1 ^ 7 * c) ^ 7 < arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
    rw [← hΦ]
    have e1 : P ^ 2 * T1 ^ 7 / u m = (u m / u (σ 2)) ^ 6 * (P ^ 2 * E' ^ 7 / u (σ 2)) := by
      rw [pol_110]
      field_simp
    rw [e1, map_mul, mul_pow, map_pow, ← pow_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl h_loc_12229) ?_
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr h_loc_21076) (pow_lt_one₀ zero_le hr (by norm_num))
  have h_lt_1111 : (S.wei_121 adjoint_translation_formula ^ 7 * c) ^ 7 < arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
    rw [← hΦ]
    have hPx : P = u (σ 1) * u (σ 3) * u (σ 2) * u m := by
      rw [← h_loc_9292 σ, Fin.prod_univ_four]
      simp only [Function.comp_apply, h0]
      ring
    have hom := ratio_log_derivative_power_bound D S.wei_121 u hu (σ 1) (σ 3)
    rw [hep, hna] at hom
    have hg := eval2_smul_of_is_homogeneous σ
    rw [exists_polynomial_of_unit_derivative, hep, hna] at hg
    have hb := directional_product_estimate S (o := exists_integral_adjoint_separator D (u (σ 1) / u (σ 3))) (g := recursive_weight_bound D (u ∘ σ)) hPx
      (hu _) (hu _) (hu _) (hu _) he (hu a) hom hg (by rw [h2, hna])
    refine lt_of_lt_of_le (pow_lt_pow_left₀ hb zero_le (by norm_num)) ?_
    rw [map_pow, ← pow_mul, ← hep]
    exact h_loc_4634
  have h_loc_3752 : (S.wei_121 (C.E m) ^ 7 * c) ^ 7 < arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
    rw [h_le_4120]
    rcases le_max_iff.mp ((S.wei_121).map_add T1 adjoint_translation_formula) with h | h
    · exact lt_of_le_of_lt (hmono _ _ h) h_loc_16522
    · exact lt_of_le_of_lt (hmono _ _ h) h_lt_1111
  rw [hΦ] at h_loc_6260
  rw [h_loc_6260] at h_loc_3752
  exact lt_irrefl _ h_loc_3752

theorem smooth_presentation_index_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I)
    (hI : I.Nonempty) (hM : directional_coordinate_condition u S q0 I) (C : Choice u S q0 I)
    (hg : S.wei_121 (recursive_weight_bound D u) ^ 28 * S.wei_121 (∏ i, u i) ^ 4 < exists_polynomial_of_unit_derivative D S.wei_121 u ∨ recursive_weight_bound D u = 0) :
    False := by
  have hu := hS.2.1.ne
  have eval2_smul_of_is_homogeneous := smooth_presentation_generic_case hS hg
  have le : ∀ j, S.wei_121 (u j) ≤ n746359 S.wei_121 u := fun j =>
    Finset.le_sup (f := fun k => S.wei_121 (u k)) (Finset.mem_univ j)
  by_cases hA : ∃ k ∈ I, S.wei_121 (u k) = n746359 S.wei_121 u
  · obtain ⟨com_109, matrix_comparison_of_local_data, h_arg_14804⟩ := hA
    have allI : ∀ l, S.wei_121 (u l) = n746359 S.wei_121 u → l ∈ I := fun l hl => by
      by_cases h : com_109 = l
      · exact h ▸ matrix_comparison_of_local_data
      · exact (smooth_presentation_height_estimate hS hM eval2_smul_of_is_homogeneous matrix_comparison_of_local_data h_arg_14804 hl h).1
    obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
    have hpos : 0 < S.wei_121 (u i) := zero_lt_iff.mpr ((S.wei_121).ne_zero_iff.mpr (hu i))
    by_cases hji : j = i
    · apply hc 1
      rw [hji, div_self (hu i), map_one, sub_self, map_zero]
      exact zero_lt_one
    by_cases hj : S.wei_121 (u j) = n746359 S.wei_121 u
    · have hr := (smooth_presentation_height_estimate hS hM eval2_smul_of_is_homogeneous (allI j hj) hj hi hji).2
      have h1 : S.wei_121 (u j / u i) = 1 := by
        rw [map_div₀, hj, ← hi, div_self hpos.ne']
      have eva_108 : u j / u i ≠ 0 := div_ne_zero (hu j) (hu i)
      have hl : ∀ d, eta_100 (S.w d (u j / u i)) ≤ 0 := fun d => by
        rw [S.size, h1]
        simp [eta_100]
        rfl
      obtain ⟨c, hc'⟩ := S.regular (u j / u i) fun d =>
        le_one_of_coordinate_signs ((S.w d).ne_zero_iff.mpr eva_108) (hl d) (hr d)
      exact hc c hc'
    · apply hc 0
      rw [map_zero, sub_zero, map_div₀, div_lt_one₀ hpos, hi]
      exact lt_of_le_of_ne (le j) hj
  · push Not at hA
    obtain ⟨m, hm⟩ := hI
    exact smooth_presentation_max_comparison hS hM C eval2_smul_of_is_homogeneous hm (lt_of_le_of_ne (le m) (hA m hm))

theorem weight_le_of_value_le {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : eta_100 a ≤ eta_100 b := by
  have hb : b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem order_antitone_of_level_eq {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) (hl : eta_100 b ≤ eta_100 a) : sum_109 b ≤ sum_109 a := by
  have hb : b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd h (not_lt.mpr hl)
  · exact neg_le_neg h

theorem sum_compl_coordinates_mul_2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (a * b) = sum_109 a + sum_109 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

theorem eq_smul_of_finsum_zero {ι : Type} (f g : ι → ℤ) (m : ℤ) (hf : {d | f d ≠ 0}.Finite)
    (hg : {d | g d ≠ 0}.Finite) (sf : ∑ᶠ d, f d = 0) (sg : ∑ᶠ d, g d = 0)
    (h : ∀ d, f d ≤ m * g d) (d : ι) : f d = m * g d := by
  set s : Finset ι := insert d (hf.toFinset ∪ hg.toFinset) with hs
  rw [finsum_eq_sum_of_support_subset f (s := s) (fun e he => by
    have : f e ≠ 0 := he
    simp [hs, this])] at sf
  rw [finsum_eq_sum_of_support_subset g (s := s) (fun e he => by
    have : g e ≠ 0 := he
    simp [hs, this])] at sg
  have hz : ∑ e ∈ s, (f e - m * g e) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sf, sg]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonpos (fun e _ => sub_nonpos.mpr (h e))).mp hz d
    (Finset.mem_insert_self _ _)
  exact sub_eq_zero.mp this

theorem directional_height_order {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) {i : Fin 4}
    (hi : S.wei_121 (u i) = n746359 S.wei_121 u) (d : S.Dir) : sum_109 (n746359 (S.w d) u) ≤ sum_109 (S.w d (u i)) := by
  refine order_antitone_of_level_eq ((S.w d).ne_zero_iff.mpr (hu i))
    (Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ i)) ?_
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.w d (u k))
  have hk' : n746359 (S.w d) u = S.w d (u k) := hk
  rw [hk', S.size, S.size, hi]
  exact weight_le_of_value_le (S.wei_121.ne_zero_iff.mpr (hu k))
    (Finset.le_sup (f := fun k => S.wei_121 (u k)) (Finset.mem_univ k))

theorem smooth_presentation_element_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I)
    {x : F} (_hx : x ≠ 0) (m : ℕ) (hm : 0 < m) :
    ∃ d, (m : ℤ) * sum_109 (n746359 (S.w d) u) < sum_109 (S.w d x) := by
  have hu : ∀ k, u k ≠ 0 := hS.2.1.ne
  obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
  have hpos : 0 < S.wei_121 (u i) := zero_lt_iff.mpr (S.wei_121.ne_zero_iff.mpr (hu i))
  have hji : S.wei_121 (u j) ≤ n746359 S.wei_121 u :=
    Finset.le_sup (f := fun k => S.wei_121 (u k)) (Finset.mem_univ j)
  have hle : S.wei_121 (u j / u i) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hpos, hi]
    exact hji
  have hj : S.wei_121 (u j) = n746359 S.wei_121 u := by
    refine le_antisymm hji ?_
    have h0 := hc 0
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ hpos, not_lt, hi] at h0
    exact h0
  obtain ⟨d, hd⟩ := exists_direction_positive_order S hle hc
  by_contra eva_108
  simp only [not_exists, not_lt] at eva_108
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have key : ∀ k, S.wei_121 (u k) = n746359 S.wei_121 u → sum_109 (S.w d x) = m * sum_109 (S.w d (u k)) := fun k hk =>
    eq_smul_of_finsum_zero (fun e => sum_109 (S.w e x)) (fun e => sum_109 (S.w e (u k))) m (S.fin x)
      (S.fin (u k)) (S.sum x) (S.sum (u k))
      (fun e => (eva_108 e).trans (mul_le_mul_of_nonneg_left (directional_height_order S u hu hk e) hm'.le)) d
  have hij : sum_109 (S.w d (u i)) = sum_109 (S.w d (u j)) :=
    mul_left_cancel₀ hm'.ne' ((key i hi).symm.trans (key j hj))
  have hmul := sum_compl_coordinates_mul_2 ((S.w d).ne_zero_iff.mpr (div_ne_zero (hu j) (hu i)))
    ((S.w d).ne_zero_iff.mpr (hu i))
  rw [← map_mul, div_mul_cancel₀ _ (hu i)] at hmul
  omega

theorem lt_of_level_lt_1 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : eta_100 a < eta_100 b) : a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem lt_of_order_gt_1 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : eta_100 a = eta_100 b)
    (h : sum_109 b < sum_109 a) : a < b :=
  lt_of_not_ge fun hba => (order_antitone_of_equal_weight hb ha hl.symm hba).not_gt h

theorem level_lt_of_lt {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : sum_109 a = sum_109 b)
    (h : a < b) : eta_100 a < eta_100 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  rcases Prod.Lex.lt_iff.mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho (ne_of_lt h)

theorem directional_valuation_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) {x y : F} (h : S.wei_121 x < S.wei_121 y) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact absurd h (not_lt.mpr zero_le)
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hy)
  refine lt_of_level_lt_1 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) ?_
  rw [S.size, S.size]
  exact level_lt_of_lt (S.wei_121.ne_zero_iff.mpr hx) (S.wei_121.ne_zero_iff.mpr hy)
    (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) h

theorem order_power {a : Γ} (ha : a ≠ 0) (n : ℕ) : sum_109 (a ^ n) = n * sum_109 a := by
  induction n with
  | zero =>
    have h := sum_compl_coordinates_mul_2 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at h
    simp only [pow_zero, CharP.cast_eq_zero, zero_mul]
    omega
  | succ n ih =>
    rw [pow_succ, sum_compl_coordinates_mul_2 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem pow_seven_injective {a b : Γ} (h : a ^ 7 = b ^ 7) : a = b :=
  le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h.le)
    ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h.ge)

theorem eq_of_mul_eq_sq {x y e : Γ} (hx : x ≤ e) (hy : y ≤ e) (h : x * y = e ^ 2) :
    x = e := by
  by_contra eva_108
  have hlt : x < e := lt_of_le_of_ne hx eva_108
  rcases eq_or_ne y 0 with h0 | h0
  · rw [h0, mul_zero] at h
    have he : e = 0 := (pow_eq_zero_iff (by norm_num)).mp h.symm
    rw [he] at hx eva_108
    exact eva_108 (le_antisymm hx zero_le)
  · have h1 := (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr h0)).trans_le (mul_le_mul_right hy e)
    rw [h, sq] at h1
    exact lt_irrefl _ h1

theorem valuation_prod_le_pair_mul_sq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    {i j : Fin 4} (hij : i ≠ j) : w (∏ k, u k) ≤ w (u i) * w (u j) * n746359 w u ^ 2 := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) u hj, map_mul, map_mul, map_prod,
    ← mul_assoc]
  refine mul_le_mul_right ?_ _
  have hc : ((Finset.univ.erase i).erase j).card = 2 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  rw [← hc]
  exact Finset.prod_le_pow_card _ _ _ fun k _ =>
    Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ k)

theorem exists_complementary_indices : ∀ k l : Fin 4, k ≠ l →
    ∃ a b, k ≠ a ∧ k ≠ b ∧ l ≠ a ∧ l ≠ b ∧ a ≠ b := by
  decide

theorem exists_perm_of_four_distinct {k l a b : Fin 4} (h1 : k ≠ l) (h2 : k ≠ a) (h3 : k ≠ b)
    (h4 : l ≠ a) (h5 : l ≠ b) (abv_100 : a ≠ b) :
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ σ 2 = a ∧ σ 3 = b := by
  have hinj : Function.Injective ![k, l, a, b] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl, rfl⟩

theorem perm_excludes_square_corner {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {u : Fin 4 → F} (hz : ¬ exists_transformed_value_lt_threshold D w u)
    (ρ : Perm (Fin 4)) : ¬ SquareCornerBounds D w (u ∘ ρ) := by
  intro h
  refine hz (finite_condition_of_perm D w u ρ ⟨0, ?_⟩)
  have e : mul_eq_map_inv_of_inv_eq 0 (u ∘ ρ) = u ∘ ρ := by
    funext x
    simp [mul_eq_map_inv_of_inv_eq]
  rw [e]
  exact h.1

theorem derivative_height_ne_zero_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (w : Valuation F Γ) {u : Fin 4 → F} (hs : Com_101 D u) :
    f670928 D w u ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hs.mat_109
  have hN : n746359 w u ≠ 0 := by
    intro h
    have hle : w (u i) ≤ n746359 w u := Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
    rw [h] at hle
    exact (w.ne_zero_iff.mpr (hs.ne i)) (le_antisymm hle zero_le)
  have hq : u i / u j ≠ 0 := div_ne_zero (hs.ne i) (hs.ne j)
  have ho : exists_integral_adjoint_separator D (u i / u j) ≠ 0 := div_ne_zero hij hq
  have hp : pp D w u i j ≠ 0 := by
    rw [pp]
    refine div_ne_zero ?_ (pow_ne_zero _ hN)
    exact w.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (hs.ne i) (hs.ne j)) (pow_ne_zero _ ho))
  have hle : pp D w u i j ≤ f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  intro h
  rw [h] at hle
  exact hp (le_antisymm hle zero_le)

theorem smooth_presentation_max_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I)
    (hM : directional_coordinate_condition u S q0 I) (C : Choice u S q0 I)
    (hg : ¬ S.wei_121 (recursive_weight_bound D u) ^ 28 * S.wei_121 (∏ i, u i) ^ 4 < exists_polynomial_of_unit_derivative D S.wei_121 u)
    (hsq : S.wei_121 (recursive_weight_bound D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.wei_121 (u k) = n746359 S.wei_121 u),
      u k * C.E k) ^ 14 * S.wei_121 (∏ i, u i) ^ 4 < exists_polynomial_of_unit_derivative D S.wei_121 u)
    (d : S.Dir) (hd : 4 * sum_109 (n746359 (S.w d) u) < sum_109 (S.w d ((∏ i, u i) * recursive_weight_bound D u ^ 7))) :
    ∀ k ∈ I, S.wei_121 (u k) = n746359 S.wei_121 u → sum_109 (S.w d (u k)) = sum_109 (n746359 (S.w d) u) := by
  intro k hk h_loc_21313
  by_contra eva_108
  have hs : Com_101 D u := hS.2.1
  have hu : ∀ i, u i ≠ 0 := hs.ne
  obtain ⟨hz, hB, hR, hP, hK, blo_104⟩ := hM
  have lie_103 : n746359 S.wei_121 u ≠ 0 := by rw [← h_loc_21313]; exact S.wei_121.ne_zero_iff.mpr (hu k)
  have h_lt_359 : 0 < n746359 S.wei_121 u := zero_lt_iff.mpr lie_103
  have he0 : f670928 D S.wei_121 u ≠ 0 := derivative_height_ne_zero_1 S.wei_121 hs
  have hP0 : (∏ i, u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have h_lt_933 : S.wei_121 2 < 1 := by
    have := S.small
    simpa using this
  have h_loc_4634 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u = f670928 D S.wei_121 u ^ 14 := by
    rw [arithmetic_compatibility_of_three_comparisons, dite_eq_right hz]
    exact congrArg (· ^ 14) (max_eq_left blo_104)
  have h_ne_zero_669 : recursive_weight_bound D u ≠ 0 := by
    intro h0
    apply hg
    rw [h0, map_zero, zero_pow (by norm_num), zero_mul, exists_polynomial_of_unit_derivative]
    exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ lie_103))
  have h_le_4488 : f670928 D S.wei_121 u * n746359 S.wei_121 u ^ 4 ≤ S.wei_121 ((∏ i, u i) * recursive_weight_bound D u ^ 7) := by
    have h := not_lt.mp hg
    rw [exists_polynomial_of_unit_derivative] at h
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
    rw [map_mul, map_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm (S.wei_121 (∏ i, u i) ^ 4)]
    exact h
  have h_le_2568 : S.wei_121 ((∏ i, u i) * recursive_weight_bound D u ^ 7) ≤ f670928 D S.wei_121 u * n746359 S.wei_121 u ^ 4 := by
    by_contra hgt
    rw [not_le] at hgt
    have h_loc_5629 : ∀ k' ∈ Finset.univ.filter (fun k => S.wei_121 (u k) = n746359 S.wei_121 u),
        S.wei_121 (u k' * C.E k') < S.wei_121 (recursive_weight_bound D u ^ 2) := by
      intro k' hk'
      rw [Finset.mem_filter] at hk'
      have h_loc_6260 : exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ C.σ k') (C.E k') ≤ arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
        by_cases h : C.σ k' 0 ∈ I
        · exact ((hB _ _ (C.valuation_condition_comp_1 k')).1 h).le
        · exact ((hB _ _ (C.valuation_condition_comp_1 k')).2 h).le
      simp only [exists_fixed_tripotent_of_idempotent, Function.comp_apply, C.fix, Equiv.prod_comp] at h_loc_6260
      rw [h_loc_4634] at h_loc_6260
      have int_109 : S.wei_121 ((∏ i, u i) ^ 2 * C.E k' ^ 7 / u k') ≤ f670928 D S.wei_121 u ^ 2 := by
        refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp ?_
        rw [← pow_mul]
        exact h_loc_6260
      have e1 : (u k' * C.E k') ^ 7 * (∏ i, u i) ^ 2 =
          u k' ^ 8 * ((∏ i, u i) ^ 2 * C.E k' ^ 7 / u k') := by
        field_simp [hu k']
      have e2 : ((∏ i, u i) * recursive_weight_bound D u ^ 7) ^ 2 = (recursive_weight_bound D u ^ 2) ^ 7 * (∏ i, u i) ^ 2 := by ring
      have h1 : S.wei_121 ((u k' * C.E k') ^ 7 * (∏ i, u i) ^ 2) <
          S.wei_121 ((recursive_weight_bound D u ^ 2) ^ 7 * (∏ i, u i) ^ 2) := by
        rw [e1, ← e2, map_mul, map_pow S.wei_121 (u k') 8, map_pow S.wei_121 _ 2, hk'.2]
        calc n746359 S.wei_121 u ^ 8 * S.wei_121 ((∏ i, u i) ^ 2 * C.E k' ^ 7 / u k')
            ≤ n746359 S.wei_121 u ^ 8 * f670928 D S.wei_121 u ^ 2 := mul_le_mul_right int_109 _
          _ = (f670928 D S.wei_121 u * n746359 S.wei_121 u ^ 4) ^ 2 := by
            rw [mul_pow, ← pow_mul]
            exact mul_comm _ _
          _ < _ := pow_lt_pow_left₀ hgt zero_le (by norm_num)
      rw [map_mul, map_mul] at h1
      have h2 := lt_of_mul_lt_mul_right' h1
      rw [map_pow S.wei_121 (u k' * C.E k') 7, map_pow S.wei_121 (recursive_weight_bound D u ^ 2) 7] at h2
      exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h2
    have hsum := S.wei_121.map_sum_lt (S.wei_121.ne_zero_iff.mpr (pow_ne_zero 2 h_ne_zero_669)) h_loc_5629
    have log_height_add_le_of_finrank_le := S.wei_121.map_add_eq_of_lt_left hsum
    rw [log_height_add_le_of_finrank_le, map_pow S.wei_121 (recursive_weight_bound D u) 2, ← pow_mul] at hsq
    exact hg hsq
  have hom : ∀ i j, S.wei_121 (exists_integral_adjoint_separator D (u i / u j)) ≤ S.wei_121 (recursive_weight_bound D u) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [div_self (hu i)]
      simp [exists_integral_adjoint_separator]
    by_contra hlt
    rw [not_le] at hlt
    have hpp : pp D S.wei_121 u i j ≤ f670928 D S.wei_121 u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.wei_121 u c.1 c.2) (Finset.mem_univ (i, j))
    rw [pp, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 lie_103))] at hpp
    have hle_118 := valuation_prod_le_pair_mul_sq S.wei_121 u hij
    have hc : S.wei_121 (u i) * S.wei_121 (u j) * n746359 S.wei_121 u ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (S.wei_121.ne_zero_iff.mpr (hu i)) (S.wei_121.ne_zero_iff.mpr (hu j)))
        (pow_ne_zero 2 lie_103)
    have key : S.wei_121 (u i) * S.wei_121 (u j) * n746359 S.wei_121 u ^ 2 * S.wei_121 (exists_integral_adjoint_separator D (u i / u j)) ^ 7 <
        S.wei_121 (u i) * S.wei_121 (u j) * n746359 S.wei_121 u ^ 2 * S.wei_121 (exists_integral_adjoint_separator D (u i / u j)) ^ 7 := by
      calc _ = S.wei_121 (u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7) * n746359 S.wei_121 u ^ 2 := by
              rw [map_mul, map_mul, map_pow]
              ac_rfl
        _ ≤ f670928 D S.wei_121 u * n746359 S.wei_121 u ^ 2 * n746359 S.wei_121 u ^ 2 := mul_le_mul_left hpp _
        _ = f670928 D S.wei_121 u * n746359 S.wei_121 u ^ 4 := by
              rw [mul_assoc, ← pow_add]
        _ ≤ S.wei_121 ((∏ i, u i) * recursive_weight_bound D u ^ 7) := h_le_4488
        _ = S.wei_121 (∏ i, u i) * S.wei_121 (recursive_weight_bound D u) ^ 7 := by rw [map_mul, map_pow]
        _ ≤ S.wei_121 (u i) * S.wei_121 (u j) * n746359 S.wei_121 u ^ 2 * S.wei_121 (recursive_weight_bound D u) ^ 7 :=
              mul_le_mul_left hle_118 _
        _ < _ := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt zero_le (by norm_num))
              (zero_lt_iff.mpr hc)
    exact lt_irrefl _ key
  obtain ⟨l, h_diff_61, hlo_200⟩ := choice_norm_attained S u hu d
  have hlt : sum_109 (S.w d (u l)) < sum_109 (S.w d (u k)) := by
    rw [← h_diff_61]
    exact lt_of_le_of_ne (directional_height_order S u hu h_loc_21313 d) (Ne.symm eva_108)
  have exists_compatible_local_transform : k ≠ l := by
    rintro rfl
    exact lt_irrefl _ hlt
  obtain ⟨a, b, hka, residue_matrix_finset_property, hla, hlb, hab, h_le_3292⟩ : ∃ a b, k ≠ a ∧ k ≠ b ∧ l ≠ a ∧ l ≠ b ∧
      a ≠ b ∧ S.wei_121 (u b) = n746359 S.wei_121 u := by
    obtain ⟨a', b', h1, h2, h3, h4, h5⟩ := exists_complementary_indices k l exists_compatible_local_transform
    by_cases h : S.wei_121 (u a') = n746359 S.wei_121 u
    · exact ⟨b', a', h2, h1, h4, h3, Ne.symm h5, h⟩
    · exact ⟨a', b', h1, h2, h3, h4, h5, smooth_presentation_coordinate hS a' b' h5
        (lt_of_le_of_ne (Finset.le_sup (f := fun k => S.wei_121 (u k)) (Finset.mem_univ a')) h)⟩
  obtain ⟨σ, h0, h1, h2, h3⟩ := exists_perm_of_four_distinct exists_compatible_local_transform hka residue_matrix_finset_property hla hlb hab
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), τ = σ * swap (0 : Fin 4) 1 := ⟨_, rfl⟩
  have h_loc_17818 : τ 0 = l := by rw [hτ, Perm.mul_apply, swap_apply_left, h1]
  have hA : valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ σ) (transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / u k) := by
    refine Or.inr ⟨fun i => perm_excludes_square_corner hz (σ * swap 1 i.succ), Or.inl ⟨?_, ?_⟩⟩
    · rw [Function.comp_apply, h0, quadruple_norm_perm]
      exact h_loc_21313
    · rw [Function.comp_apply, h0]
  have hB' : valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ ⇑τ)
      (transfer_derivation_bounds D S.δ0 q0 (u ∘ ⇑τ) / u l) := by
    refine Or.inr ⟨fun i => perm_excludes_square_corner hz (τ * swap 1 i.succ),
      Or.inl ⟨?_, ?_⟩⟩
    · rw [Function.comp_apply, h_loc_17818, quadruple_norm_perm]
      exact hlo_200.symm
    · rw [Function.comp_apply, h_loc_17818]
  have h_loc_2148 := (hB σ _ hA).1 (by rw [h0]; exact hk)
  simp only [exists_fixed_tripotent_of_idempotent, Function.comp_apply, h0, Equiv.prod_comp] at h_loc_2148
  rw [h_loc_4634] at h_loc_2148
  have map_zeta_ratio : S.wei_121 ((∏ i, u i) ^ 2 * (transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / u k) ^ 7 / u k) =
      f670928 D S.wei_121 u ^ 2 := by
    refine pow_seven_injective ?_
    rw [h_loc_2148, ← pow_mul]
  have h_loc_22004 : sum_109 (S.w d ((∏ i, u i) ^ 2 * (transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / u k) ^ 7 / u k)) = 0 := by
    have := (hR σ _ hA (by rw [h0]; exact hk)).1 d
    simpa only [h0] using this
  have h_loc_20751 : exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ ⇑τ) (transfer_derivation_bounds D S.δ0 q0 (u ∘ ⇑τ) / u l) ≤
      arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
    by_cases h : τ 0 ∈ I
    · exact ((hB _ _ hB').1 h).le
    · exact ((hB _ _ hB').2 h).le
  simp only [exists_fixed_tripotent_of_idempotent, Function.comp_apply, h_loc_17818, Equiv.prod_comp] at h_loc_20751
  rw [h_loc_4634] at h_loc_20751
  have hZ2 : S.wei_121 ((∏ i, u i) ^ 2 * (transfer_derivation_bounds D S.δ0 q0 (u ∘ ⇑τ) / u l) ^ 7 / u l) ≤
      f670928 D S.wei_121 u ^ 2 := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp ?_
    rw [← pow_mul]
    exact h_loc_20751
  have h_loc_2380 : S.wei_121 ((∏ i, u i) ^ 2 * (transfer_derivation_bounds D S.δ0 q0 (u ∘ ⇑τ) / u l) ^ 7 / u l) =
      f670928 D S.wei_121 u ^ 2 → l ∈ I := by
    intro heq
    by_contra h_loc_11349
    have := (hB _ _ hB').2 (by rw [h_loc_17818]; exact h_loc_11349)
    simp only [exists_fixed_tripotent_of_idempotent, Function.comp_apply, h_loc_17818, Equiv.prod_comp] at this
    rw [heq, h_loc_4634, ← pow_mul] at this
    exact lt_irrefl _ this
  have h_mem_2288 : l ∈ I →
      sum_109 (S.w d ((∏ i, u i) ^ 2 * (transfer_derivation_bounds D S.δ0 q0 (u ∘ ⇑τ) / u l) ^ 7 / u l)) = 0 := by
    intro h_loc_11349
    have := (hR _ _ hB' (by rw [h_loc_17818]; exact h_loc_11349)).1 d
    simpa only [h_loc_17818] using this
  have h_loc_3329 := hK σ (by rw [h0]; exact h_loc_21313) (by rw [h1]; exact hlo_200.symm) (by rw [h3]; exact h_le_3292)
  have eB : transfer_derivation_bounds D S.δ0 q0 (u ∘ ⇑σ ∘ ⇑(swap (0 : Fin 4) 1)) =
      transfer_derivation_bounds D S.δ0 q0 (u ∘ ⇑τ) := by rw [hτ]; rfl
  rw [h0, h1, h2, h3, h_loc_4634, eB] at h_loc_3329
  have h_le_4326 := hu k
  have hul := hu l
  have hua := hu a
  have valuation_polynomial_data := hu b
  set P := ∏ i, u i with h_loc_20177
  set f1 := transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) with hf1
  set f2 := transfer_derivation_bounds D S.δ0 q0 (u ∘ ⇑τ) with hf2
  set γ := recursive_weight_bound D u with h_arg_3359
  set h_loc_3605 := recursive_weight_bound D (u ∘ σ) with h_arg_8727
  set O := exists_integral_adjoint_separator D (u a / u b) with h_arg_12537
  have h_le_8419 : S.wei_121 (P ^ 2 * (f1 / u k + u k * f2 / u l ^ 2 - O * h_loc_3605 / u l) ^ 7 / u k) ≤
      S.wei_121 2 ^ 7 * f670928 D S.wei_121 u ^ 2 := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp ?_
    rw [mul_pow, ← pow_mul, ← pow_mul]
    exact h_loc_3329
  have h_loc_801 : S.wei_121 (P ^ 2 * (f1 / u k + u k * f2 / u l ^ 2 - O * h_loc_3605 / u l) ^ 7 / u k) <
      S.wei_121 (P ^ 2 * (f1 / u k) ^ 7 / u k) := by
    rw [map_zeta_ratio]
    exact h_le_8419.trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 he0))
      (pow_lt_one₀ zero_le h_lt_933 (by norm_num)))
  simp only [mul_div_right_comm _ _ (u k)] at h_loc_801
  rw [map_mul, map_mul] at h_loc_801
  have hX := lt_of_mul_lt_mul_left' h_loc_801
  rw [map_pow S.wei_121 _ 7, map_pow S.wei_121 _ 7] at hX
  replace hX := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hX
  have h_mem_1528 : S.wei_121 (u l * (f1 / u k + u k * f2 / u l ^ 2 - O * h_loc_3605 / u l)) <
      S.wei_121 (u l * (f1 / u k)) := by
    rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left hX (zero_lt_iff.mpr (S.wei_121.ne_zero_iff.mpr hul))
  have h_le_8416 := directional_valuation_lt S d h_mem_1528
  have eT : u l * (f1 / u k) = u l * (f1 / u k + u k * f2 / u l ^ 2 - O * h_loc_3605 / u l) +
      -(u k * (f2 / u l)) + O * h_loc_3605 := by
    field_simp
    ring
  have h_loc_4255 : exists_integral_adjoint_separator D (u k) + exists_integral_adjoint_separator D (u l) + exists_integral_adjoint_separator D (u a) + exists_integral_adjoint_separator D (u b) =
      exists_integral_adjoint_separator D (u 0) + exists_integral_adjoint_separator D (u 1) + exists_integral_adjoint_separator D (u 2) + exists_integral_adjoint_separator D (u 3) := by
    have := Equiv.sum_comp σ (fun i => exists_integral_adjoint_separator D (u i))
    rw [Fin.sum_univ_four, Fin.sum_univ_four, h0, h1, h2, h3] at this
    exact this
  have hγs : h_loc_3605 - γ = 2 * (exists_integral_adjoint_separator D (u k / u 0) + exists_integral_adjoint_separator D (u a / u 2)) := by
    rw [h_arg_8727, h_arg_3359]
    simp only [recursive_weight_bound, Function.comp_apply, h0, h1, h2, h3]
    rw [exists_integral_adjoint_separator_div D h_le_4326 hul, exists_integral_adjoint_separator_div D hua valuation_polynomial_data,
      exists_integral_adjoint_separator_div D (hu 0) (hu 1), exists_integral_adjoint_separator_div D (hu 2) (hu 3),
      exists_integral_adjoint_separator_div D h_le_4326 (hu 0), exists_integral_adjoint_separator_div D hua (hu 2)]
    linear_combination (-1 : F) * h_loc_4255
  have h_le_6031 : S.w d h_loc_3605 = S.w d γ := by
    have h_loc_23187 : S.wei_121 (h_loc_3605 - γ) < S.wei_121 γ := by
      rw [hγs, map_mul]
      calc S.wei_121 2 * S.wei_121 (exists_integral_adjoint_separator D (u k / u 0) + exists_integral_adjoint_separator D (u a / u 2)) ≤ S.wei_121 2 * S.wei_121 γ :=
            mul_le_mul_right (S.wei_121.map_add_le (hom k 0) (hom a 2)) _
        _ < S.wei_121 γ := mul_lt_of_lt_one_left (zero_lt_iff.mpr (S.wei_121.ne_zero_iff.mpr h_ne_zero_669)) h_lt_933
    exact (S.w d).map_eq_of_sub_lt (directional_valuation_lt S d h_loc_23187)
  have h_loc_5525 : P = u k * u l * u a * u b := by
    rw [h_loc_20177, ← Equiv.prod_comp σ u, Fin.prod_univ_four, h0, h1, h2, h3]
  have h_loc_25174 : (u l * (f1 / u k)) ^ 7 * (P ^ 2 / (u k * u l ^ 7)) =
      P ^ 2 * (f1 / u k) ^ 7 / u k := by
    field_simp
  have h_loc_2465 : (u k * (f2 / u l)) ^ 7 * (P ^ 2 / (u k * u l ^ 7)) =
      (u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l) := by
    field_simp
  have h_loc_22317 : (O * γ) ^ 7 * (P ^ 2 / (u k * u l ^ 7)) =
      u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4) := by
    rw [h_loc_5525]
    field_simp
  have hZne : P ^ 2 * (f1 / u k) ^ 7 / u k ≠ 0 := by
    intro h_loc_23187
    rw [h_loc_23187, map_zero] at map_zeta_ratio
    exact pow_ne_zero 2 he0 map_zeta_ratio.symm
  have dimension_eq_1 : S.wei_121 (P * γ ^ 7 / u l ^ 4) ≤ f670928 D S.wei_121 u := by
    rw [map_div₀, map_pow, ← hlo_200, div_le_iff₀ (pow_pos h_lt_359 4)]
    exact h_le_2568
  have h_loc_7329 : S.wei_121 (u a * u b * O ^ 7 / u l ^ 2) = pp D S.wei_121 u a b := by
    rw [pp, hlo_200, map_div₀, map_pow S.wei_121 (u l) 2]
  have h_loc_22999 : S.w d (u a * u b * O ^ 7 / u l ^ 2) = pp D (S.w d) u a b := by
    rw [pp, h_diff_61, map_div₀, map_pow (S.w d) (u l) 2]
  have h_le_3318 : pp D S.wei_121 u a b ≤ f670928 D S.wei_121 u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.wei_121 u c.1 c.2) (Finset.mem_univ (a, b))
  have h_ne_zero_368 : S.wei_121 (u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4)) ≤ f670928 D S.wei_121 u ^ 2 := by
    rw [map_mul, h_loc_7329, sq]
    exact mul_le_mul' h_le_3318 dimension_eq_1
  have hQ : S.w d (u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4)) <
      S.w d (P ^ 2 * (f1 / u k) ^ 7 / u k) := by
    rcases lt_or_eq_of_le h_ne_zero_368 with hlt' | heq
    · rw [← map_zeta_ratio] at hlt'
      exact directional_valuation_lt S d hlt'
    · have h_ne_zero_983 : u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4) ≠ 0 := by
        intro h_loc_23187
        rw [h_loc_23187, map_zero] at heq
        exact pow_ne_zero 2 he0 heq.symm
      obtain ⟨h_arg_13226, h_arg_13068⟩ := mul_ne_zero_iff.mp h_ne_zero_983
      have h_loc_13436 : pp D S.wei_121 u a b = f670928 D S.wei_121 u := by
        rw [map_mul, h_loc_7329] at heq
        exact eq_of_mul_eq_sq h_le_3318 dimension_eq_1 heq
      have hpd := hP a b h_loc_13436 d
      have h_le_6047 : P * γ ^ 7 ≠ 0 := mul_ne_zero hP0 (pow_ne_zero 7 h_ne_zero_669)
      have h_loc_19494 : sum_109 (S.w d (P * γ ^ 7 / u l ^ 4)) =
          sum_109 (S.w d (P * γ ^ 7)) - 4 * sum_109 (S.w d (u l)) := by
        rw [map_div₀, sum_compl_coordinates_div ((S.w d).ne_zero_iff.mpr h_le_6047)
          ((S.w d).ne_zero_iff.mpr (pow_ne_zero 4 hul)), map_pow,
          order_power ((S.w d).ne_zero_iff.mpr hul)]
        omega
      have h_lt_29 : 0 < sum_109 (S.w d (u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4))) := by
        rw [map_mul, sum_compl_coordinates_mul_2 ((S.w d).ne_zero_iff.mpr h_arg_13226)
          ((S.w d).ne_zero_iff.mpr h_arg_13068), h_loc_22999, h_loc_19494]
        rw [h_diff_61] at hd
        omega
      refine lt_of_order_gt_1 ((S.w d).ne_zero_iff.mpr h_ne_zero_983)
        ((S.w d).ne_zero_iff.mpr hZne) ?_ (by rw [h_loc_22004]; exact h_lt_29)
      rw [S.size, S.size, heq, map_zeta_ratio]
  have combined_bound_eq : S.w d (O * h_loc_3605) < S.w d (u l * (f1 / u k)) := by
    have h7 : S.w d (O * h_loc_3605) ^ 7 * S.w d (P ^ 2 / (u k * u l ^ 7)) <
        S.w d (u l * (f1 / u k)) ^ 7 * S.w d (P ^ 2 / (u k * u l ^ 7)) := by
      have spe_100 : S.w d (O * h_loc_3605) = S.w d (O * γ) := by rw [map_mul, map_mul, h_le_6031]
      rw [spe_100, ← map_pow, ← map_pow, ← map_mul, ← map_mul, h_loc_22317, h_loc_25174]
      exact hQ
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp (lt_of_mul_lt_mul_right' h7)
  have polynomial_relation_iff : S.w d (u l * (f1 / u k)) ≤ S.w d (u k * (f2 / u l)) := by
    by_contra hc
    rw [not_le] at hc
    have h3 := (S.w d).map_add_lt ((S.w d).map_add_lt h_le_8416
      (by rw [Valuation.map_neg]; exact hc)) combined_bound_eq
    rw [← eT] at h3
    exact lt_irrefl _ h3
  have h_loc_999 : S.w d (P ^ 2 * (f1 / u k) ^ 7 / u k) ≤
      S.w d ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l)) := by
    rw [← h_loc_25174, ← h_loc_2465, map_mul, map_mul, map_pow, map_pow]
    exact mul_le_mul_left (pow_le_pow_left₀ zero_le polynomial_relation_iff 7) _
  have h_ne_zero_699 : S.wei_121 ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l)) =
      S.wei_121 (P ^ 2 * (f2 / u l) ^ 7 / u l) := by
    rw [map_mul, map_pow S.wei_121 (u k / u l) 6, map_div₀ S.wei_121 (u k) (u l), h_loc_21313, ← hlo_200,
      div_self lie_103, one_pow, one_mul]
  have h_le_4213 : S.wei_121 ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l)) ≤ f670928 D S.wei_121 u ^ 2 := by
    rw [h_ne_zero_699]
    exact hZ2
  rcases lt_or_eq_of_le h_le_4213 with hlt' | heq
  · rw [← map_zeta_ratio] at hlt'
    exact absurd h_loc_999 (not_le.mpr (directional_valuation_lt S d hlt'))
  · have h_loc_9520 : S.wei_121 (P ^ 2 * (f2 / u l) ^ 7 / u l) = f670928 D S.wei_121 u ^ 2 := by
      rw [← h_ne_zero_699]
      exact heq
    have h_loc_11349 := h_loc_2380 h_loc_9520
    have h_ne_zero_155 : P ^ 2 * (f2 / u l) ^ 7 / u l ≠ 0 := by
      intro h_loc_23187
      rw [h_loc_23187, map_zero] at h_loc_9520
      exact pow_ne_zero 2 he0 h_loc_9520.symm
    have h_ne_zero_857 : u k / u l ≠ 0 := div_ne_zero h_le_4326 hul
    have h_loc_8593 : (u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 6 h_ne_zero_857) h_ne_zero_155
    have h_lt_853 : 0 < sum_109 (S.w d ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l))) := by
      rw [map_mul, sum_compl_coordinates_mul_2 ((S.w d).ne_zero_iff.mpr (pow_ne_zero 6 h_ne_zero_857))
        ((S.w d).ne_zero_iff.mpr h_ne_zero_155), h_mem_2288 h_loc_11349, map_pow,
        order_power ((S.w d).ne_zero_iff.mpr h_ne_zero_857), map_div₀,
        sum_compl_coordinates_div ((S.w d).ne_zero_iff.mpr h_le_4326) ((S.w d).ne_zero_iff.mpr hul)]
      omega
    exact absurd h_loc_999 (not_le.mpr (lt_of_order_gt_1 ((S.w d).ne_zero_iff.mpr h_loc_8593)
      ((S.w d).ne_zero_iff.mpr hZne) (by rw [S.size, S.size, heq, map_zeta_ratio])
      (by rw [h_loc_22004]; exact h_lt_853)))

theorem lex_lt_iff_1 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ eta_100 a < eta_100 b ∨ (eta_100 a = eta_100 b ∧ sum_109 b < sum_109 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe,
    neg_lt_neg_iff]
  exact Prod.Lex.lt_iff

theorem eq_of_coordinates_eq_2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : eta_100 a = eta_100 b)
    (ho : sum_109 a = sum_109 b) : a = b := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · rcases (lex_lt_iff_1 ha hb).mp h with h | h
    · exact absurd hl (ne_of_lt h)
    · omega
  · rcases (lex_lt_iff_1 hb ha).mp h with h | h
    · exact absurd hl.symm (ne_of_lt h)
    · omega

theorem log_value_mul_1 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a * b) = eta_100 a + eta_100 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem identity_coordinates_zero : eta_100 (1 : Γ) = 0 ∧ sum_109 (1 : Γ) = 0 := by
  have e : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [e]
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_one]
  exact ⟨rfl, by simp [ofLex_zero]⟩

theorem ratio_coordinate_div {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : eta_100 (a / b) = eta_100 a - eta_100 b := by
  have h := log_value_mul_1 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem level_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : eta_100 (a ^ n) = n * eta_100 a := by
  induction n with
  | zero => simp [identity_coordinates_zero.1]
  | succ n ih =>
    rw [pow_succ, log_value_mul_1 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem order_pow_of_ne_zero_1 {a : Γ} (ha : a ≠ 0) (n : ℕ) : sum_109 (a ^ n) = n * sum_109 a := by
  induction n with
  | zero => simp [identity_coordinates_zero.2]
  | succ n ih =>
    rw [pow_succ, sum_compl_coordinates_mul_2 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

def integer_value_scale (m : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem integer_scale_coordinates (m : ℤ) :
    integer_value_scale m ≠ 0 ∧ eta_100 (integer_value_scale m) = 0 ∧ sum_109 (integer_value_scale m) = m := by
  refine ⟨WithZero.coe_ne_zero, ?_, ?_⟩ <;>
    simp [integer_value_scale, eta_100, sum_109]

theorem integer_value_scale_strict_anti {m m' : ℤ} (h : m < m') : integer_value_scale m' < integer_value_scale m := by
  obtain ⟨a0, a1, a2⟩ := integer_scale_coordinates m
  obtain ⟨exi_122, evr_100, blm_100⟩ := integer_scale_coordinates m'
  exact (lex_lt_iff_1 exi_122 a0).mpr (Or.inr ⟨by rw [a1, evr_100], by rw [a2, blm_100]; exact h⟩)

theorem integer_value_scale_zero : integer_value_scale 0 = 1 := by
  obtain ⟨a0, a1, a2⟩ := integer_scale_coordinates 0
  exact eq_of_coordinates_eq_2 a0 one_ne_zero (by rw [a1, identity_coordinates_zero.1])
    (by rw [a2, identity_coordinates_zero.2])

theorem integer_value_scale_pow (m : ℤ) (n : ℕ) :
    integer_value_scale m ^ n = integer_value_scale (n * m) := by
  obtain ⟨a0, a1, a2⟩ := integer_scale_coordinates m
  obtain ⟨exi_122, evr_100, blm_100⟩ := integer_scale_coordinates (n * m)
  exact eq_of_coordinates_eq_2 (pow_ne_zero _ a0) exi_122
    (by rw [level_pow a0, a1, evr_100, mul_zero])
    (by rw [order_pow_of_ne_zero_1 a0, a2, blm_100])

theorem le_integer_value_scale_of_order {a : Γ} (ha : a ≠ 0) (hl : eta_100 a = 0) {m : ℤ} (ho : m ≤ sum_109 a) :
    a ≤ integer_value_scale m := by
  obtain ⟨exi_122, evr_100, blm_100⟩ := integer_scale_coordinates m
  rcases ho.lt_or_eq with h | h
  · exact le_of_lt ((lex_lt_iff_1 ha exi_122).mpr (Or.inr ⟨by rw [hl, evr_100], by rw [blm_100]; exact h⟩))
  · exact le_of_eq (eq_of_coordinates_eq_2 ha exi_122 (by rw [hl, evr_100]) (by rw [blm_100, h]))

def is_admissible_value (a : Γ) : Prop := a = 0 ∨ eta_100 a < 0

theorem is_admissible_value.admissible_lt_integer_scale {a : Γ} (h : is_admissible_value a) (m : ℤ) :
    a < integer_value_scale m := by
  obtain ⟨exi_122, evr_100, -⟩ := integer_scale_coordinates m
  rcases h with h | h
  · rw [h]
    exact zero_lt_iff.mpr exi_122
  · by_cases ha : a = 0
    · rw [ha]
      exact zero_lt_iff.mpr exi_122
    · exact (lex_lt_iff_1 ha exi_122).mpr (Or.inl (by rw [evr_100]; exact h))

theorem is_admissible_value.admissible_of_le {a b : Γ} (h : is_admissible_value b) (hab : a ≤ b) :
    is_admissible_value a := by
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  rcases h with h | h
  · exact absurd (le_antisymm (h ▸ hab) zero_le) ha
  · exact lt_of_le_of_lt (weight_le_of_value_le ha hab) h

theorem is_admissible_value.is_admissible_value_max {a b : Γ} (ha : is_admissible_value a)
    (hb : is_admissible_value b) :
    is_admissible_value (max a b) := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem is_admissible_value.lt_one_of_admissible {a : Γ} (h : is_admissible_value a) : a < 1 := by
  have := h.admissible_lt_integer_scale 0
  rwa [integer_value_scale_zero] at this

theorem is_admissible_value.is_admissible_value_mul_le_one {a b : Γ} (ha : is_admissible_value a) (hb : b ≤ 1) :
    is_admissible_value (a * b) :=
  ha.admissible_of_le (mul_le_of_le_one_right' hb)

theorem is_admissible_value.admissible_pow_1 {a : Γ} (ha : is_admissible_value a) {n : ℕ}
    (hn : n ≠ 0) :
    is_admissible_value (a ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ]
  exact (ha.is_admissible_value_mul_le_one (pow_le_one' ha.lt_one_of_admissible.le k)).admissible_of_le
    (le_of_eq (mul_comm _ _))

theorem admissible_directional_ratio {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (d : S.Dir) {x y : F} (hy : y ≠ 0)
    (h : S.wei_121 x < S.wei_121 y) : is_admissible_value (S.w d (x / y)) := by
  by_cases hx : x = 0
  · left
    simp [hx]
  right
  have hxy : x / y ≠ 0 := div_ne_zero hx hy
  rw [S.size]
  have h1 : S.wei_121 (x / y) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.wei_121.ne_zero_iff.mpr hy))]
    exact h
  rcases (lex_lt_iff_1 (S.wei_121.ne_zero_iff.mpr hxy) one_ne_zero).mp h1 with h | h
  · rwa [identity_coordinates_zero.1] at h
  · rw [S.sum_compl_eq_zero_1, identity_coordinates_zero.2] at h
    exact absurd h.2 (lt_irrefl 0)

theorem admissible_directional_constant {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (d : S.Dir) (c : K)
    (h : S.w d (algebraMap K F c) < 1) : is_admissible_value (S.w d (algebraMap K F c)) := by
  by_cases hc : S.w d (algebraMap K F c) = 0
  · exact Or.inl hc
  right
  rcases (lex_lt_iff_1 hc one_ne_zero).mp h with h | h
  · rwa [identity_coordinates_zero.1] at h
  · rw [S.const, identity_coordinates_zero.2] at h
    exact absurd h.2 (lt_irrefl 0)

theorem lt_of_seventh_pow_mul_lt {a b c : Γ} (_hc : c ≠ 0) (h : a ^ 7 * c < b ^ 7 * c) : a < b := by
  have h1 : a ^ 7 < b ^ 7 := by
    by_contra h2
    exact absurd h (not_lt.mpr (mul_le_mul_of_nonneg_right (not_lt.mp h2) zero_le))
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h1

theorem le_of_seventh_pow_mul_le {a b c : Γ} (hc : c ≠ 0) (h : a ^ 7 * c ≤ b ^ 7 * c) : a ≤ b := by
  by_contra h1
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (not_le.mp h1) zero_le
    (by norm_num)) (zero_lt_iff.mpr hc)))

theorem smooth_presentation_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I) (hM : directional_coordinate_condition u S q0 I) :
    arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u = f670928 D S.wei_121 u ^ 14 ∧ f670928 D S.wei_121 u ≠ 0 := by
  have hs : Com_101 D u := hS.2.1
  have hsy := hS.1.2.1 K F D u hs S.wei_121 S.δ0 q0 S.small S.mul_vec_projection hS.2.2.2.1
  have e : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u = f670928 D S.wei_121 u ^ 14 := by
    rw [arithmetic_compatibility_of_three_comparisons, dif_neg hM.1]
    show max (f670928 D S.wei_121 u) (derivation_valuation_scale D S.wei_121 S.δ0 u) ^ 14 = _
    rw [max_eq_left hM.2.2.2.2.2]
  refine ⟨e, fun h0 => hsy.1 ?_⟩
  rw [e, h0, zero_pow (by norm_num)]

theorem smooth_presentation_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I) (hM : directional_coordinate_condition u S q0 I)
    (C : Choice u S q0 I) (k : Fin 4) :
    (k ∈ I → S.wei_121 ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) = f670928 D S.wei_121 u ^ 2) ∧
      (k ∉ I → S.wei_121 ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) < f670928 D S.wei_121 u ^ 2) := by
  have hB := hM.2.1 (C.σ k) (C.E k) (C.valuation_condition_comp_1 k)
  have hp : ∏ i, (u ∘ C.σ k) i = ∏ i, u i := Equiv.prod_comp (C.σ k) u
  have e : exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ C.σ k) (C.E k) = S.wei_121 ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) ^ 7 := by
    rw [exists_fixed_tripotent_of_idempotent, hp]
    simp [C.fix k]
  have e2 : f670928 D S.wei_121 u ^ 14 = (f670928 D S.wei_121 u ^ 2) ^ 7 := by rw [← pow_mul]
  rw [e, (smooth_presentation_bound hS hM).1, e2] at hB
  rw [C.fix k] at hB
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp (hB.1 hk)
  · exact lt_of_pow_lt_pow_left₀ 7 zero_le (hB.2 hk)

theorem smooth_presentation_max_reduction {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I) (hM : directional_coordinate_condition u S q0 I)
    (C : Choice u S q0 I)
    (hg : ¬ S.wei_121 (recursive_weight_bound D u) ^ 28 * S.wei_121 (∏ i, u i) ^ 4 < exists_polynomial_of_unit_derivative D S.wei_121 u)
    (hsq : S.wei_121 (recursive_weight_bound D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.wei_121 (u k) = n746359 S.wei_121 u),
      u k * C.E k) ^ 14 * S.wei_121 (∏ i, u i) ^ 4 < exists_polynomial_of_unit_derivative D S.wei_121 u) :
    ∃ com_109 ∈ I, S.wei_121 (u com_109) = n746359 S.wei_121 u ∧
      S.wei_121 (recursive_weight_bound D u ^ 2) = S.wei_121 (u com_109 * C.E com_109) ∧
      S.wei_121 (recursive_weight_bound D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.wei_121 (u k) = n746359 S.wei_121 u),
        u k * C.E k) < S.wei_121 (u com_109 * C.E com_109) ∧
      (∀ k, S.wei_121 (u k) = n746359 S.wei_121 u → k ∉ I → S.wei_121 (u k * C.E k) < S.wei_121 (u com_109 * C.E com_109)) ∧
      (∀ k ∈ I, S.wei_121 (u k) = n746359 S.wei_121 u → S.wei_121 (u k * C.E k) = S.wei_121 (u com_109 * C.E com_109)) ∧
      S.wei_121 (u com_109 * C.E com_109) ^ 7 * S.wei_121 (∏ i, u i) ^ 2 = n746359 S.wei_121 u ^ 8 * f670928 D S.wei_121 u ^ 2 := by
  have hs : Com_101 D u := hS.2.1
  set P := ∏ i, u i with hP
  set N := n746359 S.wei_121 u with hN
  set e := f670928 D S.wei_121 u with he
  set L := Finset.univ.filter (fun k => S.wei_121 (u k) = N) with hL
  set err := recursive_weight_bound D u ^ 2 + ∑ k ∈ L, u k * C.E k with hlo_101
  have hP0 : S.wei_121 P ≠ 0 := S.wei_121.ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hs.ne i)
  have hP2 : S.wei_121 P ^ 2 ≠ 0 := pow_ne_zero _ hP0
  have lie_103 : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (S.wei_121.ne_zero_iff.mpr (hs.ne 0)))
    (Finset.le_sup (f := fun k => S.wei_121 (u k)) (Finset.mem_univ 0)))
  have h_loc_9611 : ∀ k, S.wei_121 (u k) = N → S.wei_121 (u k * C.E k) ^ 7 * S.wei_121 P ^ 2 =
      N ^ 8 * S.wei_121 (P ^ 2 * C.E k ^ 7 / u k) := by
    intro k hk
    have e1 : (u k * C.E k) ^ 7 * P ^ 2 = u k ^ 8 * (P ^ 2 * C.E k ^ 7 / u k) := by
      have := hs.ne k
      field_simp
    rw [← map_pow, ← map_pow, ← map_mul, e1, map_mul, map_pow, hk]
  have hX := smooth_presentation_estimate hS hM C
  have aev_102 : exists_polynomial_of_unit_derivative D S.wei_121 u = (N ^ 8 * e ^ 2) ^ 2 := by
    show e ^ 4 * N ^ 16 = (N ^ 8 * e ^ 2) ^ 2
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm]
  have h_loc_12056 : S.wei_121 err ^ 7 * S.wei_121 P ^ 2 < N ^ 8 * e ^ 2 := by
    have h := hsq
    rw [aev_102] at h
    have spe_100 : S.wei_121 err ^ 14 * S.wei_121 P ^ 4 = (S.wei_121 err ^ 7 * S.wei_121 P ^ 2) ^ 2 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [spe_100] at h
    exact lt_of_pow_lt_pow_left₀ 2 zero_le h
  have length_condition : N ^ 8 * e ^ 2 ≤ S.wei_121 (recursive_weight_bound D u ^ 2) ^ 7 * S.wei_121 P ^ 2 := by
    by_contra h
    apply hg
    rw [aev_102]
    have spe_100 : S.wei_121 (recursive_weight_bound D u) ^ 28 * S.wei_121 P ^ 4 = (S.wei_121 (recursive_weight_bound D u ^ 2) ^ 7 * S.wei_121 P ^ 2) ^ 2 := by
      rw [map_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [spe_100]
    exact pow_lt_pow_left₀ (not_le.mp h) zero_le (by norm_num)
  have h_loc_6234 : ∀ k ∈ I, S.wei_121 (u k) = N → S.wei_121 (u k * C.E k) ^ 7 * S.wei_121 P ^ 2 = N ^ 8 * e ^ 2 :=
    fun k hk hk' => by rw [h_loc_9611 k hk', (hX k).1 hk]
  have h_loc_3806 : ∀ k, S.wei_121 (u k) = N → k ∉ I →
      S.wei_121 (u k * C.E k) ^ 7 * S.wei_121 P ^ 2 < N ^ 8 * e ^ 2 := fun k hk' hk => by
    rw [h_loc_9611 k hk']
    exact mul_lt_mul_of_pos_left ((hX k).2 hk) (zero_lt_iff.mpr (pow_ne_zero _ lie_103))
  have finite_prime_condition_of_max_valuation_diff : recursive_weight_bound D u ^ 2 = err - ∑ k ∈ L, u k * C.E k := by rw [hlo_101]; ring
  have hex : ∃ com_109 ∈ I, S.wei_121 (u com_109) = N := by
    by_contra hno
    push Not at hno
    have hlt : ∀ k ∈ L, S.wei_121 (u k * C.E k) < S.wei_121 (recursive_weight_bound D u ^ 2) := by
      intro k hk
      have hk' : S.wei_121 (u k) = N := (Finset.mem_filter.mp hk).2
      exact lt_of_seventh_pow_mul_lt hP2 (lt_of_lt_of_le (h_loc_3806 k hk' fun h => hno k h hk') length_condition)
    have h_lt_179 : S.wei_121 err < S.wei_121 (recursive_weight_bound D u ^ 2) :=
      lt_of_seventh_pow_mul_lt hP2 (lt_of_lt_of_le h_loc_12056 length_condition)
    have hsum : S.wei_121 (∑ k ∈ L, u k * C.E k) < S.wei_121 (recursive_weight_bound D u ^ 2) :=
      Valuation.map_sum_lt _ (ne_of_gt (lt_of_le_of_lt zero_le h_lt_179)) hlt
    have h5 := S.wei_121.map_sub err (∑ k ∈ L, u k * C.E k)
    rw [← finite_prime_condition_of_max_valuation_diff] at h5
    exact absurd (lt_of_le_of_lt h5 (max_lt h_lt_179 hsum)) (lt_irrefl _)
  obtain ⟨com_109, h_arg_10797, matrix_comparison_of_local_data⟩ := hex
  have hA := h_loc_6234 com_109 h_arg_10797 matrix_comparison_of_local_data
  have hAI : ∀ k ∈ I, S.wei_121 (u k) = N → S.wei_121 (u k * C.E k) = S.wei_121 (u com_109 * C.E com_109) :=
    fun k hk hk' => le_antisymm (le_of_seventh_pow_mul_le hP2 (by rw [h_loc_6234 k hk hk', hA]))
      (le_of_seventh_pow_mul_le hP2 (by rw [h_loc_6234 k hk hk', hA]))
  have hAn : ∀ k, S.wei_121 (u k) = N → k ∉ I → S.wei_121 (u k * C.E k) < S.wei_121 (u com_109 * C.E com_109) :=
    fun k hk' hk => lt_of_seventh_pow_mul_lt hP2 (by rw [hA]; exact h_loc_3806 k hk' hk)
  have h_lt_261 : S.wei_121 err < S.wei_121 (u com_109 * C.E com_109) :=
    lt_of_seventh_pow_mul_lt hP2 (by rw [hA]; exact h_loc_12056)
  refine ⟨com_109, h_arg_10797, matrix_comparison_of_local_data, le_antisymm ?_ (le_of_seventh_pow_mul_le hP2 (by rw [hA]; exact length_condition)),
    h_lt_261, hAn, hAI, hA⟩
  rw [finite_prime_condition_of_max_valuation_diff]
  refine S.wei_121.map_sub_le h_lt_261.le (Valuation.map_sum_le _ fun k hk => ?_)
  have hk' : S.wei_121 (u k) = N := (Finset.mem_filter.mp hk).2
  by_cases h_mem_1724 : k ∈ I
  · exact (hAI k h_mem_1724 hk').le
  · exact (hAn k hk' h_mem_1724).le

theorem not_square_corner_of_finite_valuation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ exists_transformed_value_lt_threshold D w u) (ρ : Perm (Fin 4)) :
    ¬ SquareCornerBounds D w (u ∘ ρ) := by
  intro h
  apply hz
  apply finite_condition_of_perm D w u ρ
  refine ⟨0, ?_⟩
  have e : mul_eq_map_inv_of_inv_eq 0 (u ∘ ρ) = u ∘ ρ := by
    funext x
    simp [mul_eq_map_inv_of_inv_eq]
  rw [e]
  exact h.1

theorem valuation_constraint_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hz : ¬ exists_transformed_value_lt_threshold D w u) (ρ : Perm (Fin 4))
    (h0 : w (u (ρ 0)) = n746359 w u) (E : F) :
    valuation_constraint D w δ q (u ∘ ρ) E ↔ E = transfer_derivation_bounds D δ q (u ∘ ρ) / u (ρ 0) := by
  have hN : ∀ i : Fin 3, ¬ SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq i (u ∘ ρ)) := fun i =>
    not_square_corner_of_finite_valuation D w u hz (ρ * swap 1 i.succ)
  have h_loc_23187 : w ((u ∘ ρ) 0) = n746359 w (u ∘ ρ) := by rw [quadruple_norm_perm]; exact h0
  constructor
  · rintro (⟨hn, -⟩ | ⟨-, ⟨-, hE⟩ | ⟨hlt, -⟩⟩)
    · exact absurd hn (not_square_corner_of_finite_valuation D w u hz ρ)
    · exact hE
    · exact absurd h_loc_23187 (ne_of_lt hlt)
  · intro hE
    exact Or.inr ⟨hN, Or.inl ⟨h_loc_23187, hE⟩⟩

theorem generic_relations_comp_perm_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : Com_101 D u) (σ : Perm (Fin 4)) : Com_101 D (u ∘ σ) := by
  obtain ⟨i, j, hij⟩ := hs.mat_109
  exact ⟨(Equiv.sum_comp σ u).trans hs.eq, fun i => hs.ne _,
    fun i j h => hs.off _ _ (σ.injective.ne h), σ.symm i, σ.symm j, by simpa using hij⟩

theorem smooth_presentation_uniform_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I) (hM : directional_coordinate_condition u S q0 I)
    (ρ ρ' : Perm (Fin 4)) (hρ : ρ' 0 = ρ 0) (h0 : S.wei_121 (u (ρ 0)) = n746359 S.wei_121 u) :
    S.wei_121 ((∏ i, u i) ^ 2 * (transfer_derivation_bounds D S.δ0 q0 (u ∘ ρ) / u (ρ 0) -
      transfer_derivation_bounds D S.δ0 q0 (u ∘ ρ') / u (ρ 0)) ^ 7 / u (ρ 0)) ^ 7 ≤
      S.wei_121 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u := by
  have hs : Com_101 D u := hS.2.1
  have intermediate_field_valuation_condition_holds_3 := generic_relations_comp_perm_2 hs ρ
  have h_loc_4797 := hS.1.2.2.2.1 K F D (u ∘ ρ) intermediate_field_valuation_condition_holds_3 S.wei_121 S.δ0 q0 S.small S.mul_vec_projection hS.2.2.2.1
  have hsy := hS.1.2.1 K F D u hs S.wei_121 S.δ0 q0 S.small S.mul_vec_projection hS.2.2.2.1
  have hE := (valuation_constraint_perm D S.wei_121 S.δ0 q0 u hM.1 ρ h0 _).mpr rfl
  have h_loc_23187 : S.wei_121 (u (ρ' 0)) = n746359 S.wei_121 u := by rw [hρ]; exact h0
  have hle_121 := (valuation_constraint_perm D S.wei_121 S.δ0 q0 u hM.1 ρ' h_loc_23187 _).mpr rfl
  have e : (u ∘ ρ) ∘ ⇑(ρ⁻¹ * ρ') = u ∘ ρ' := by
    funext x
    simp
  have hτ : (ρ⁻¹ * ρ') 0 = 0 := by
    simp [Perm.mul_apply, hρ]
  have h2 := (h_loc_4797.2 _ hE).2 (ρ⁻¹ * ρ') _ hτ (by rw [e]; exact hle_121)
  rw [hsy.2.1 ρ, hρ] at h2
  have hp : ∏ i, (u ∘ ρ) i = ∏ i, u i := Equiv.prod_comp ρ u
  rw [exists_fixed_tripotent_of_idempotent, hp] at h2
  exact h2

theorem smooth_presentation_pair_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I) {k l : Fin 4} (exists_compatible_local_transform : k ≠ l) :
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ S.wei_121 (u (σ 3)) = n746359 S.wei_121 u := by
  have key : ∀ k l : Fin 4, k ≠ l →
      (swap 0 k * swap 1 (swap 0 k l)) 0 = k ∧ (swap 0 k * swap 1 (swap 0 k l)) 1 = l := by
    decide
  obtain ⟨a0, a1⟩ := key k l exists_compatible_local_transform
  set σ := swap 0 k * swap 1 (swap 0 k l)
  by_cases h3 : S.wei_121 (u (σ 3)) = n746359 S.wei_121 u
  · exact ⟨σ, a0, a1, h3⟩
  · have s0 : (swap (2 : Fin 4) 3) 0 = 0 := by decide
    have s1 : (swap (2 : Fin 4) 3) 1 = 1 := by decide
    have exi_122 : (σ * swap (2 : Fin 4) 3) 0 = k := by rw [Perm.mul_apply, s0]; exact a0
    have evr_100 : (σ * swap (2 : Fin 4) 3) 1 = l := by rw [Perm.mul_apply, s1]; exact a1
    refine ⟨σ * swap 2 3, exi_122, evr_100, ?_⟩
    have hlt : S.wei_121 (u (σ 3)) < n746359 S.wei_121 u :=
      lt_of_le_of_ne (Finset.le_sup (f := fun k => S.wei_121 (u k)) (Finset.mem_univ _)) h3
    have := smooth_presentation_coordinate hS (σ 3) (σ 2) (σ.injective.ne (by decide)) hlt
    simpa using this

theorem log_deriv_perm_sum {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (σ : Perm (Fin 4)) :
    recursive_weight_bound D (u ∘ σ) = recursive_weight_bound D u + 2 * (exists_integral_adjoint_separator D (u (σ 0) / u 0) + exists_integral_adjoint_separator D (u (σ 2) / u 2)) := by
  have hsum : ∑ m, exists_integral_adjoint_separator D (u (σ m)) = ∑ m, exists_integral_adjoint_separator D (u m) := Equiv.sum_comp σ (fun m => exists_integral_adjoint_separator D (u m))
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
  simp only [recursive_weight_bound, Function.comp_apply]
  rw [exists_integral_adjoint_separator_div D (hu (σ 0)) (hu (σ 1)), exists_integral_adjoint_separator_div D (hu (σ 2)) (hu (σ 3)),
    exists_integral_adjoint_separator_div D (hu 0) (hu 1), exists_integral_adjoint_separator_div D (hu 2) (hu 3),
    exists_integral_adjoint_separator_div D (hu (σ 0)) (hu 0), exists_integral_adjoint_separator_div D (hu (σ 2)) (hu 2)]
  linear_combination (-1 : F) * hsum

theorem smooth_presentation_perm_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I) (σ : Perm (Fin 4))
    (h0 : S.wei_121 (u (σ 0)) = n746359 S.wei_121 u) (h1 : S.wei_121 (u (σ 1)) = n746359 S.wei_121 u) {a b : Fin 4}
    (hab : a ≠ b) : S.wei_121 (u (σ 2)) * S.wei_121 (u (σ 3)) ≤ S.wei_121 (u a) * S.wei_121 (u b) := by
  have hle : ∀ m, S.wei_121 (u m) ≤ n746359 S.wei_121 u := fun m =>
    Finset.le_sup (f := fun k => S.wei_121 (u k)) (Finset.mem_univ m)
  have key : ∀ a b : Fin 4, a ≠ b → S.wei_121 (u b) < n746359 S.wei_121 u →
      S.wei_121 (u (σ 2)) * S.wei_121 (u (σ 3)) ≤ S.wei_121 (u a) * S.wei_121 (u b) := by
    intro a b hab hb
    have ha : S.wei_121 (u a) = n746359 S.wei_121 u := smooth_presentation_coordinate hS b a (Ne.symm hab) hb
    obtain ⟨m, rfl⟩ : ∃ m, σ m = b := ⟨σ.symm b, by simp⟩
    have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
    rcases hm with rfl | rfl | rfl | rfl
    · exact absurd h0 (ne_of_lt hb)
    · exact absurd h1 (ne_of_lt hb)
    · have h3 : S.wei_121 (u (σ 3)) = n746359 S.wei_121 u :=
        smooth_presentation_coordinate hS (σ 2) (σ 3) (σ.injective.ne (by decide)) hb
      rw [h3, ha, mul_comm]
    · have h2 : S.wei_121 (u (σ 2)) = n746359 S.wei_121 u :=
        smooth_presentation_coordinate hS (σ 3) (σ 2) (σ.injective.ne (by decide)) hb
      rw [h2, ha]
  by_cases hb : S.wei_121 (u b) = n746359 S.wei_121 u
  · by_cases ha : S.wei_121 (u a) = n746359 S.wei_121 u
    · rw [ha, hb]
      exact mul_le_mul' (hle _) (hle _)
    · have := key b a (Ne.symm hab) (lt_of_le_of_ne (hle a) ha)
      rwa [mul_comm (S.wei_121 (u b))] at this
  · exact key a b hab (lt_of_le_of_ne (hle b) hb)

theorem valuation_seventh_product_eq {F : Type} [Field F] (w : Valuation F Γ) {P x y z : F} (hy : y ≠ 0)
    {N : Γ} (h_le_2894 : w y = N) (h_le_7404 : w z = N) :
    w (z * x) ^ 7 * w P ^ 2 = N ^ 8 * w (P ^ 2 * x ^ 7 / y) := by
  have e : (z * x) ^ 7 * P ^ 2 = z ^ 7 * y * (P ^ 2 * x ^ 7 / y) := by
    field_simp
  rw [← map_pow, ← map_pow, ← map_mul, e, map_mul, map_mul, map_pow, h_le_2894, h_le_7404, ← pow_succ]

theorem le_of_pow_seven_le {a t e : Γ} (h : a ^ 7 ≤ t ^ 49 * e ^ 14) : a ≤ t ^ 7 * e ^ 2 := by
  have h2 : t ^ 49 * e ^ 14 = (t ^ 7 * e ^ 2) ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [h2] at h
  exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h

theorem valuation_add_seventh_pow_mul_le {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {c B : Γ}
    (hx : w x ^ 7 * c ≤ B) (hy : w y ^ 7 * c ≤ B) : w (x + y) ^ 7 * c ≤ B := by
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le (w.map_add x y) 7)
    zero_le) ?_
  rcases le_total (w x) (w y) with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem smooth_presentation_reindex {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I) (σ : Perm (Fin 4))
    (h0 : S.wei_121 (u (σ 0)) = n746359 S.wei_121 u) (h1 : S.wei_121 (u (σ 1)) = n746359 S.wei_121 u) (a b : Fin 4) :
    S.wei_121 (exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)) * exists_integral_adjoint_separator D (u a / u b)) ^ 7 * S.wei_121 (∏ m, u m) ^ 2 ≤
      n746359 S.wei_121 u ^ 8 * f670928 D S.wei_121 u ^ 2 := by
  have hs : Com_101 D u := hS.2.1
  have hu := hs.ne
  by_cases hab : a = b
  · subst hab
    rw [div_self (hu a)]
    simp [exists_integral_adjoint_separator]
  set N := n746359 S.wei_121 u
  set e := f670928 D S.wei_121 u
  have lie_103 : N ≠ 0 := by
    rw [← h0]
    exact S.wei_121.ne_zero_iff.mpr (hu _)
  have hpp : ∀ i j, S.wei_121 (u i) * S.wei_121 (u j) * S.wei_121 (exists_integral_adjoint_separator D (u i / u j)) ^ 7 ≤ e * N ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.wei_121 u c.1 c.2)
      (Finset.mem_univ (i, j))
    change pp D S.wei_121 u i j ≤ e at h
    rw [pp, map_mul, map_mul, map_pow, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ lie_103))] at h
    exact h
  have hP : S.wei_121 (∏ m, u m) = N * N * (S.wei_121 (u (σ 2)) * S.wei_121 (u (σ 3))) := by
    rw [← Equiv.prod_comp σ u, Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, mul_assoc]
  have hq := smooth_presentation_perm_bound hS σ h0 h1 hab
  set a1 := S.wei_121 (u (σ 2)) * S.wei_121 (u (σ 3))
  set a2 := S.wei_121 (u a) * S.wei_121 (u b)
  have hA1 : a1 * S.wei_121 (exists_integral_adjoint_separator D (u (σ 2) / u (σ 3))) ^ 7 ≤ e * N ^ 2 := hpp (σ 2) (σ 3)
  have hA2 : a2 * S.wei_121 (exists_integral_adjoint_separator D (u a / u b)) ^ 7 ≤ e * N ^ 2 := hpp a b
  have e1 : S.wei_121 (exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)) * exists_integral_adjoint_separator D (u a / u b)) ^ 7 * S.wei_121 (∏ m, u m) ^ 2 =
      (a1 * S.wei_121 (exists_integral_adjoint_separator D (u (σ 2) / u (σ 3))) ^ 7) * (a1 * S.wei_121 (exists_integral_adjoint_separator D (u a / u b)) ^ 7) *
        (N ^ 2 * N ^ 2) := by
    rw [map_mul, mul_pow, hP]
    simp only [pow_two]
    ac_rfl
  rw [e1]
  calc (a1 * S.wei_121 (exists_integral_adjoint_separator D (u (σ 2) / u (σ 3))) ^ 7) * (a1 * S.wei_121 (exists_integral_adjoint_separator D (u a / u b)) ^ 7) *
        (N ^ 2 * N ^ 2) ≤ (a1 * S.wei_121 (exists_integral_adjoint_separator D (u (σ 2) / u (σ 3))) ^ 7) *
        (a2 * S.wei_121 (exists_integral_adjoint_separator D (u a / u b)) ^ 7) * (N ^ 2 * N ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hq zero_le) zero_le) zero_le
    _ ≤ (e * N ^ 2) * (e * N ^ 2) * (N ^ 2 * N ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul' hA1 hA2) zero_le
    _ = N ^ 8 * e ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl

theorem smooth_presentation_max_consequence {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I) (hM : directional_coordinate_condition u S q0 I)
    (C : Choice u S q0 I) {k l : Fin 4} (exists_compatible_local_transform : k ≠ l) (hk : S.wei_121 (u k) = n746359 S.wei_121 u)
    (hl : S.wei_121 (u l) = n746359 S.wei_121 u) :
    ∃ i j : Fin 4, (∏ m, u m) = u k * u l * u i * u j ∧
      (pp D S.wei_121 u i j = f670928 D S.wei_121 u → ∀ d, 0 ≤ sum_109 (pp D (S.w d) u i j)) ∧
      S.wei_121 (u l * C.E k + u k * C.E l - exists_integral_adjoint_separator D (u i / u j) * recursive_weight_bound D u) ^ 7 *
        S.wei_121 (∏ m, u m) ^ 2 ≤ S.wei_121 2 ^ 7 * (n746359 S.wei_121 u ^ 8 * f670928 D S.wei_121 u ^ 2) := by
  have hs : Com_101 D u := hS.2.1
  have hu := hs.ne
  obtain ⟨σ, h0, h1, h3⟩ := smooth_presentation_pair_bound hS exists_compatible_local_transform
  have hR := (smooth_presentation_bound hS hM).1
  have h_loc_23187 : S.wei_121 (u (σ 0)) = n746359 S.wei_121 u := by rw [h0]; exact hk
  have h_loc_21736 : S.wei_121 (u (σ 1)) = n746359 S.wei_121 u := by rw [h1]; exact hl
  refine ⟨σ 2, σ 3, ?_, hM.2.2.2.1 _ _, ?_⟩
  · rw [← Equiv.prod_comp σ u, Fin.prod_univ_four, h0, h1]
  set N := n746359 S.wei_121 u
  set e := f670928 D S.wei_121 u
  set P := ∏ m, u m
  have h_loc_8860 : C.E k = transfer_derivation_bounds D S.δ0 q0 (u ∘ C.σ k) / u k := by
    have := (valuation_constraint_perm D S.wei_121 S.δ0 q0 u hM.1 (C.σ k) (by rw [C.fix k]; exact hk)
      _).mp (C.valuation_condition_comp_1 k)
    rwa [C.fix k] at this
  have h_loc_1938 : C.E l = transfer_derivation_bounds D S.δ0 q0 (u ∘ C.σ l) / u l := by
    have := (valuation_constraint_perm D S.wei_121 S.δ0 q0 u hM.1 (C.σ l) (by rw [C.fix l]; exact hl)
      _).mp (C.valuation_condition_comp_1 l)
    rwa [C.fix l] at this
  have ack_lower_bounds := smooth_presentation_uniform_estimate hS hM (C.σ k) σ (by rw [h0, C.fix k])
    (by rw [C.fix k]; exact hk)
  rw [C.fix k, ← h_loc_8860, hR] at ack_lower_bounds
  have al := smooth_presentation_uniform_estimate hS hM (C.σ l) (σ * swap 0 1) (by simp [h1, C.fix l])
    (by rw [C.fix l]; exact hl)
  have scaled_pairing_coeff_square_bound : transfer_derivation_bounds D S.δ0 q0 (u ∘ ⇑(σ * swap (0 : Fin 4) 1)) = transfer_derivation_bounds D S.δ0 q0 (u ∘ σ ∘ swap 0 1) := rfl
  rw [C.fix l, ← h_loc_1938, hR, scaled_pairing_coeff_square_bound] at al
  have hK : S.wei_121 (P ^ 2 * (transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / u k +
          u k * transfer_derivation_bounds D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 -
          exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)) * recursive_weight_bound D (u ∘ σ) / u l) ^ 7 / u k) ^ 7 ≤
        S.wei_121 2 ^ 49 * e ^ 14 := by
    have := hM.2.2.2.2.1 σ h_loc_23187 h_loc_21736 h3
    rwa [h0, h1, hR] at this
  have fin : ∀ {x y z : F}, y ≠ 0 → S.wei_121 y = N → S.wei_121 z = N →
      S.wei_121 (P ^ 2 * x ^ 7 / y) ^ 7 ≤ S.wei_121 2 ^ 49 * e ^ 14 →
      S.wei_121 (z * x) ^ 7 * S.wei_121 P ^ 2 ≤ S.wei_121 2 ^ 7 * (N ^ 8 * e ^ 2) := by
    intro x y z hy h_le_2894 h_le_7404 h
    rw [valuation_seventh_product_eq S.wei_121 hy h_le_2894 h_le_7404, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_of_pow_seven_le h) zero_le
  have evr_100 := fin (hu k) hk hl hK
  have blm_100 := fin (hu k) hk hl ack_lower_bounds
  have def_100 := fin (hu l) hl hk al
  have two : ∀ a b : Fin 4, S.wei_121 (2 * (exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)) * exists_integral_adjoint_separator D (u a / u b))) ^ 7 *
      S.wei_121 P ^ 2 ≤ S.wei_121 2 ^ 7 * (N ^ 8 * e ^ 2) := by
    intro a b
    rw [map_mul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (smooth_presentation_reindex hS σ h_loc_23187 h_loc_21736 a b) zero_le
  have par_102 := valuation_add_seventh_pow_mul_le S.wei_121 (two (σ 0) 0) (two (σ 2) 2)
  have ident : u l * C.E k + u k * C.E l - exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)) * recursive_weight_bound D u =
      u l * (transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / u k +
          u k * transfer_derivation_bounds D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 -
          exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)) * recursive_weight_bound D (u ∘ σ) / u l) +
        u l * (C.E k - transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / u k) +
        u k * (C.E l - transfer_derivation_bounds D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l) +
        (2 * (exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)) * exists_integral_adjoint_separator D (u (σ 0) / u 0)) +
          2 * (exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)) * exists_integral_adjoint_separator D (u (σ 2) / u 2))) := by
    rw [log_deriv_perm_sum D u hu σ]
    have := hu k
    have := hu l
    field_simp
    ring
  rw [ident]
  exact valuation_add_seventh_pow_mul_le S.wei_121
    (valuation_add_seventh_pow_mul_le S.wei_121 (valuation_add_seventh_pow_mul_le S.wei_121 evr_100 blm_100) def_100) par_102

theorem valuation_add_seventh_pow_le {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {B : Γ}
    (hx : w x ^ 7 ≤ B) (hy : w y ^ 7 ≤ B) : w (x + y) ^ 7 ≤ B := by
  refine le_trans (pow_le_pow_left₀ zero_le (w.map_add x y) 7) ?_
  rcases le_total (w x) (w y) with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem valuation_sub_seventh_pow_le {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {B : Γ}
    (hx : w x ^ 7 ≤ B) (hy : w y ^ 7 ≤ B) : w (x - y) ^ 7 ≤ B := by
  rw [sub_eq_add_neg]
  exact valuation_add_seventh_pow_le w hx (by rwa [Valuation.map_neg])

theorem valuation_sum_pow_seven_le {F ι : Type} [Field F] (w : Valuation F Γ) (s : Finset ι) (f : ι → F)
    {B : Γ} (h : ∀ i ∈ s, w (f i) ^ 7 ≤ B) : w (∑ i ∈ s, f i) ^ 7 ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact valuation_add_seventh_pow_le w (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem admissible_valuation_sum {F ι : Type} [Field F] (w : Valuation F Γ) (s : Finset ι)
    (f : ι → F) (h : ∀ i ∈ s, is_admissible_value (w (f i))) :
    is_admissible_value (w (∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [is_admissible_value]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((h a (Finset.mem_insert_self a s)).is_admissible_value_max
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).admissible_of_le (w.map_add _ _)

theorem admissible_value_add {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hx : is_admissible_value (w x)) (hy : is_admissible_value (w y)) :
    is_admissible_value (w (x + y)) := (hx.is_admissible_value_max hy).admissible_of_le (w.map_add _ _)

theorem is_admissible_value_sub {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hx : is_admissible_value (w x)) (hy : is_admissible_value (w y)) :
    is_admissible_value (w (x - y)) := (hx.is_admissible_value_max hy).admissible_of_le (w.map_sub _ _)

theorem valuation_nat_cast_le_one_10 {F : Type} [Field F] (w : Valuation F Γ) (m : ℕ) : w (m : F) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    exact w.map_add_le ih (by rw [map_one])

theorem directional_unit_power_estimate {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (d : S.Dir) (h2 : is_admissible_value (S.w d 2))
    {a y h_le_8259 : F} {c : K} {n : ℤ} (hn : 0 < n) (ha : S.w d a = 1)
    (hc : S.w d (algebraMap K F c) = 1) (hδ : is_admissible_value (S.w d h_le_8259))
    (hy : y ^ 7 = a * (algebraMap K F c + h_le_8259))
    (hay : S.w d (a + y) ^ 7 ≤ integer_value_scale n) :
    ∃ (κ : K) (η g r : F), a * y = algebraMap K F κ + η ^ 8 * g + r ∧ S.w d g ≤ 1 ∧
      S.w d η ^ 14 ≤ integer_value_scale n ∧ is_admissible_value (S.w d r) := by
  set v := S.w d
  set C := algebraMap K F c with hC
  have analytic_geometry : C ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact zero_ne_one hc
  have h_lt_605 : integer_value_scale n < 1 := by
    rw [← integer_value_scale_zero]
    exact integer_value_scale_strict_anti hn
  have hv1 : v (C + h_le_8259) = 1 := by
    rw [add_comm, v.map_add_eq_of_lt_right (by rw [hc]; exact hδ.lt_one_of_admissible), hc]
  have hy1 : v y = 1 := by
    have h7 : v y ^ 7 = 1 ^ 7 := by rw [← map_pow, hy, map_mul, ha, hv1, one_pow, one_mul]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h7
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy1
    exact zero_ne_one hy1
  have eval_zero_combination_eq_sq : y ^ 6 + C = (C * (a + y) + a * h_le_8259) / y := by
    field_simp
    linear_combination hy
  have abv_100 : v (y ^ 6 + C) ^ 7 ≤ integer_value_scale n := by
    rw [eval_zero_combination_eq_sq, map_div₀, hy1, div_one]
    refine valuation_add_seventh_pow_le v ?_ ?_
    · rw [map_mul, hc, one_mul]
      exact hay
    · rw [map_mul, ha, one_mul]
      exact (hδ.admissible_pow_1 (by norm_num)).admissible_lt_integer_scale n |>.le
  obtain ⟨c', hc'⟩ := S.value d y (le_of_eq hy1)
  set cc := algebraMap K F c' with hcc
  set η := y - cc with hη
  have h_le_3447 : v η < 1 := hc'
  have h_loc_17496 : v cc = 1 := by
    have : v (cc - y) < v y := by rw [v.map_sub_swap, hy1]; exact h_le_3447
    rw [v.map_eq_of_sub_lt this, hy1]
  have h_loc_23282 : v cc ≤ 1 := le_of_eq h_loc_17496
  have h_le_7144 : v η ≤ 1 := le_of_lt h_le_3447
  have hyc : y = cc + η := by rw [hη]; ring
  have hQ : ∀ (m : ℕ) (i j : ℕ), v ((m : F) * cc ^ i * η ^ j) ≤ 1 := by
    intro m i j
    rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_le_one' (mul_le_one' (valuation_nat_cast_le_one_10 v m) (pow_le_one' h_loc_23282 i))
      (pow_le_one' h_le_7144 j)
  set T := cc ^ 4 * η ^ 2 + (cc ^ 2 * η ^ 4 + η ^ 6) with hT
  set Q := ((3 : ℕ) : F) * cc ^ 5 * η ^ 1 + ((7 : ℕ) : F) * cc ^ 4 * η ^ 2 +
    ((10 : ℕ) : F) * cc ^ 3 * η ^ 3 + ((7 : ℕ) : F) * cc ^ 2 * η ^ 4 +
    ((3 : ℕ) : F) * cc ^ 1 * η ^ 5 with h_loc_22225
  have h_loc_3705 : v Q ≤ 1 := by
    refine v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le ?_ ?_) ?_) ?_) ?_ <;>
      exact hQ _ _ _
  have h_loc_18137 : y ^ 6 + C = (cc ^ 6 + C) + T + 2 * Q := by
    rw [hyc, hT, h_loc_22225]
    push_cast
    ring
  have polynomial_relation_iff : v T = v η ^ 2 := by
    by_cases hlt_103 : η = 0
    · rw [hT, hlt_103]
      simp
    have hpos : 0 < v η := zero_lt_iff.mpr (v.ne_zero_iff.mpr hlt_103)
    have hlt : v (cc ^ 2 * η ^ 4 + η ^ 6) < v (cc ^ 4 * η ^ 2) := by
      rw [map_mul, map_pow, map_pow, h_loc_17496, one_pow, one_mul]
      have h_le_453 : v (cc ^ 2 * η ^ 4 + η ^ 6) ≤ v η ^ 4 :=
        v.map_add_le (by rw [map_mul, map_pow, map_pow, h_loc_17496, one_pow, one_mul])
          (by rw [map_pow]; exact pow_le_pow_right_of_le_one' h_le_7144 (by norm_num))
      exact lt_of_le_of_lt h_le_453 (pow_lt_pow_right_of_lt_one₀ hpos h_le_3447 (by norm_num))
    rw [hT, v.map_add_eq_of_lt_left hlt, map_mul, map_pow, map_pow, h_loc_17496, one_pow, one_mul]
  have h_le_2327 : is_admissible_value (v (2 * Q)) := by
    rw [map_mul]
    exact h2.is_admissible_value_mul_le_one h_loc_3705
  have val_151 : is_admissible_value (v (algebraMap K F (c' ^ 6 + c))) := by
    apply admissible_directional_constant S d
    have e1 : algebraMap K F (c' ^ 6 + c) = (y ^ 6 + C) - T - 2 * Q := by
      rw [h_loc_18137, map_add, map_pow]
      ring
    rw [e1]
    refine lt_of_le_of_lt (v.map_sub _ _) (max_lt (lt_of_le_of_lt (v.map_sub _ _)
      (max_lt ?_ ?_)) h_le_2327.lt_one_of_admissible)
    · exact lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [one_pow]; exact lt_of_le_of_lt abv_100 h_lt_605)
    · rw [polynomial_relation_iff]
      exact pow_lt_one₀ zero_le h_le_3447 (by norm_num)
  have h_le_304 : v η ^ 14 ≤ integer_value_scale n := by
    have e1 : T = (y ^ 6 + C) - algebraMap K F (c' ^ 6 + c) - 2 * Q := by
      rw [h_loc_18137, map_add, map_pow]
      ring
    have : v T ^ 7 ≤ integer_value_scale n := by
      rw [e1]
      exact valuation_sub_seventh_pow_le v (valuation_sub_seventh_pow_le v abv_100
        ((val_151.admissible_pow_1 (by norm_num)).admissible_lt_integer_scale n).le)
        ((h_le_2327.admissible_pow_1 (by norm_num)).admissible_lt_integer_scale n).le
    rw [polynomial_relation_iff, ← pow_mul] at this
    exact this
  set ComplexMatrix_1 := ((4 : ℕ) : F) * cc ^ 7 * η ^ 1 + ((14 : ℕ) : F) * cc ^ 6 * η ^ 2 +
    ((28 : ℕ) : F) * cc ^ 5 * η ^ 3 + ((35 : ℕ) : F) * cc ^ 4 * η ^ 4 +
    ((28 : ℕ) : F) * cc ^ 3 * η ^ 5 + ((14 : ℕ) : F) * cc ^ 2 * η ^ 6 +
    ((4 : ℕ) : F) * cc ^ 1 * η ^ 7 with h_arg_7717
  have h_le_2574 : v ComplexMatrix_1 ≤ 1 := by
    refine v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le
      (v.map_add_le ?_ ?_) ?_) ?_) ?_) ?_) ?_ <;> exact hQ _ _ _
  refine ⟨c' ^ 8 / c, η, C⁻¹, (2 * ComplexMatrix_1 - a * h_le_8259 * y) / C, ?_, ?_, h_le_304, ?_⟩
  · have differential_control_of_integrality : y ^ 8 = cc ^ 8 + η ^ 8 + 2 * ComplexMatrix_1 := by
      rw [hyc, h_arg_7717]
      push_cast
      ring
    have h_loc_1041 : a * y = (y ^ 8 - a * h_le_8259 * y) / C := by
      rw [eq_div_iff analytic_geometry]
      linear_combination (-y) * hy
    rw [map_div₀, map_pow, h_loc_1041, differential_control_of_integrality]
    ring
  · rw [map_inv₀, hc, inv_one]
  · rw [map_div₀, hc, div_one]
    refine is_admissible_value_sub v (by rw [map_mul]; exact h2.is_admissible_value_mul_le_one h_le_2574) ?_
    rw [map_mul, map_mul, ha, hy1, one_mul, mul_one]
    exact hδ

theorem directional_height_order_bound {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (d : S.Dir)
    {k : Fin 4} (hk : S.wei_121 (u k) = n746359 S.wei_121 u) (ho : sum_109 (S.w d (u k)) = sum_109 (n746359 (S.w d) u)) :
    S.w d (u k) = n746359 (S.w d) u := by
  obtain ⟨a, ha, ha0⟩ := choice_norm_attained S u hu d
  rw [ha] at ho ⊢
  refine eq_of_coordinates_eq_2 ((S.w d).ne_zero_iff.mpr (hu k)) ((S.w d).ne_zero_iff.mpr (hu a))
    ?_ ho
  rw [S.size, S.size, hk, ha0]

theorem directional_constant_eq_one_1 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (d : S.Dir) (c : K)
    (h : S.wei_121 (algebraMap K F c) = 1) : S.w d (algebraMap K F c) = 1 := by
  have h0 : algebraMap K F c ≠ 0 := by
    intro h'
    rw [h', map_zero] at h
    exact zero_ne_one h
  refine eq_of_coordinates_eq_2 ((S.w d).ne_zero_iff.mpr h0) one_ne_zero ?_ ?_
  · rw [S.size, h]
  · rw [S.const, identity_coordinates_zero.2]

theorem directional_quartic_scale_bound {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (d : S.Dir) {G U X : F} {e N : Γ} {n : ℤ}
    (he : e ≠ 0) (hN : N ≠ 0) (hG : S.wei_121 G = e * N ^ 4) (hU : S.wei_121 U = N) (hX : S.wei_121 X = e ^ 2)
    (h_loc_19712 : sum_109 (S.w d G) = 4 * sum_109 (S.w d U) + n) (h_mem_1673 : sum_109 (S.w d X) = 0) :
    S.w d (G ^ 2 / (U ^ 8 * X)) = integer_value_scale (2 * n) := by
  have hne_106 : G ≠ 0 := fun h => by
    rw [h, map_zero] at hG
    exact mul_ne_zero he (pow_ne_zero _ hN) hG.symm
  have h_loc_10578 : U ≠ 0 := fun h => by rw [h, map_zero] at hU; exact hN hU.symm
  have h_loc_24386 : X ≠ 0 := fun h => by rw [h, map_zero] at hX; exact pow_ne_zero _ he hX.symm
  have int_109 : G ^ 2 / (U ^ 8 * X) ≠ 0 := div_ne_zero (pow_ne_zero _ hne_106)
    (mul_ne_zero (pow_ne_zero _ h_loc_10578) h_loc_24386)
  obtain ⟨t0, t1, t2⟩ := integer_scale_coordinates (2 * n)
  have h_loc_16476 : S.wei_121 (G ^ 2 / (U ^ 8 * X)) = 1 := by
    rw [map_div₀, map_mul, map_pow, map_pow, hG, hU, hX,
      div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ hN) (pow_ne_zero _ he)), mul_pow, ← pow_mul,
      mul_comm]
  have wed_100 : ∀ x : F, x ≠ 0 → S.w d x ≠ 0 := fun x hx => (S.w d).ne_zero_iff.mpr hx
  refine eq_of_coordinates_eq_2 (wed_100 _ int_109) t0 ?_ ?_
  · rw [S.size, h_loc_16476, identity_coordinates_zero.1, t1]
  · rw [t2, map_div₀, sum_compl_coordinates_div (wed_100 _ (pow_ne_zero _ hne_106))
      (wed_100 _ (mul_ne_zero (pow_ne_zero _ h_loc_10578) h_loc_24386)), map_mul,
      sum_compl_coordinates_mul_2 (wed_100 _ (pow_ne_zero _ h_loc_10578)) (wed_100 _ h_loc_24386), map_pow, map_pow,
      order_pow_of_ne_zero_1 (wed_100 _ hne_106), order_pow_of_ne_zero_1 (wed_100 _ h_loc_10578), h_loc_19712, h_mem_1673]
    push_cast
    ring

theorem directional_order_bound {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (d : S.Dir) {Y H B X : F} {e : Γ} {n : ℤ}
    (he : e ≠ 0) (hY : S.wei_121 Y ≤ e) (h_le_8416 : S.wei_121 Y = e → 0 ≤ sum_109 (S.w d Y)) (hH : S.wei_121 H = e)
    (h_loc_20960 : sum_109 (S.w d H) = n) (hB : S.wei_121 B = 1) (h_le_2249 : S.w d B = 1) (hX : S.wei_121 X = e ^ 2)
    (h_mem_1673 : sum_109 (S.w d X) = 0) : S.w d (Y * H * B / X) ≤ integer_value_scale n := by
  by_cases h_mem_1528 : Y = 0
  · rw [h_mem_1528, zero_mul, zero_mul, zero_div, map_zero]
    exact zero_le
  have h_ne_zero_173 : H ≠ 0 := fun h => by rw [h, map_zero] at hH; exact he hH.symm
  have hB0 : B ≠ 0 := fun h => by rw [h, map_zero] at hB; exact zero_ne_one hB
  have h_loc_24386 : X ≠ 0 := fun h => by rw [h, map_zero] at hX; exact pow_ne_zero _ he hX.symm
  have wed_100 : ∀ x : F, x ≠ 0 → S.w d x ≠ 0 := fun x hx => (S.w d).ne_zero_iff.mpr hx
  have int_109 : Y * H * B / X ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero h_mem_1528 h_ne_zero_173) hB0) h_loc_24386
  have h_loc_16476 : S.wei_121 (Y * H * B / X) = S.wei_121 Y * e / e ^ 2 := by
    rw [map_div₀, map_mul, map_mul, hH, hB, hX, mul_one]
  have hle : S.wei_121 (Y * H * B / X) ≤ 1 := by
    rw [h_loc_16476, div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ he)), pow_two]
    exact mul_le_mul_of_nonneg_right hY zero_le
  rcases hle.lt_or_eq with hlt | heq
  · have := admissible_directional_ratio S d one_ne_zero (x := Y * H * B / X) (by rwa [map_one])
    rw [div_one] at this
    exact (this.admissible_lt_integer_scale n).le
  · have h_diff_28 : S.wei_121 Y = e := by
      rw [h_loc_16476, div_eq_one_iff_eq (pow_ne_zero _ he), pow_two] at heq
      exact mul_right_cancel₀ he heq
    refine le_integer_value_scale_of_order (wed_100 _ int_109) (by rw [S.size, heq, identity_coordinates_zero.1]) ?_
    rw [map_div₀, sum_compl_coordinates_div (wed_100 _ (mul_ne_zero (mul_ne_zero h_mem_1528 h_ne_zero_173) hB0)) (wed_100 _ h_loc_24386),
      map_mul, map_mul, sum_compl_coordinates_mul_2 (mul_ne_zero (wed_100 _ h_mem_1528) (wed_100 _ h_ne_zero_173)) (wed_100 _ hB0),
      sum_compl_coordinates_mul_2 (wed_100 _ h_mem_1528) (wed_100 _ h_ne_zero_173), h_le_2249, identity_coordinates_zero.2, h_loc_20960, h_mem_1673]
    have := h_le_8416 h_diff_28
    omega

theorem normalized_seventh_power_identity {F : Type} [Field F] (ul h_loc_6929 HasComplexityBound AdicFiberLiftingHypotheses P cl arithmetic_analytic_parametrization_base_change : F) (h1 : ul ≠ 0)
    (h2 : h_loc_6929 ≠ 0) (h4 : AdicFiberLiftingHypotheses ≠ 0) (h5 : P ≠ 0) (h7 : arithmetic_analytic_parametrization_base_change ≠ 0) :
    (HasComplexityBound / AdicFiberLiftingHypotheses) ^ 7 = ul / h_loc_6929 * (cl / arithmetic_analytic_parametrization_base_change + ((P ^ 2 * HasComplexityBound ^ 7 / ul - cl) * arithmetic_analytic_parametrization_base_change -
      (P ^ 2 * AdicFiberLiftingHypotheses ^ 7 / h_loc_6929 - arithmetic_analytic_parametrization_base_change) * cl) / ((P ^ 2 * AdicFiberLiftingHypotheses ^ 7 / h_loc_6929) * arithmetic_analytic_parametrization_base_change)) := by
  field_simp
  ring

theorem smooth_presentation_max_product_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I) (hM : directional_coordinate_condition u S q0 I)
    (C : Choice u S q0 I) (d : S.Dir) {com_109 l : Fin 4} (h_arg_10797 : com_109 ∈ I)
    (matrix_comparison_of_local_data : S.wei_121 (u com_109) = n746359 S.wei_121 u) (h_loc_11349 : l ∈ I) (h_ne_zero_180 : S.wei_121 (u l) = n746359 S.wei_121 u) (exists_compatible_local_transform : com_109 ≠ l)
    (h_loc_9611 : S.wei_121 (u com_109 * C.E com_109) ^ 7 * S.wei_121 (∏ i, u i) ^ 2 = n746359 S.wei_121 u ^ 8 * f670928 D S.wei_121 u ^ 2)
    (hne_106 : S.wei_121 ((∏ i, u i) * recursive_weight_bound D u ^ 7) = f670928 D S.wei_121 u * n746359 S.wei_121 u ^ 4)
    (pairwise_disjoint_1 : S.w d (u com_109) = n746359 (S.w d) u) {n : ℤ} (hn : 0 < n)
    (hnd : sum_109 (S.w d ((∏ i, u i) * recursive_weight_bound D u ^ 7)) = 4 * sum_109 (n746359 (S.w d) u) + n)
    (h_arg_12505 : S.w d (u l) = n746359 (S.w d) u) :
    ∃ (κ : K) (η g r : F), u l * C.E l / (u com_109 * C.E com_109) = algebraMap K F κ + η ^ 8 * g + r ∧
      S.w d g ≤ 1 ∧ S.w d η ^ 14 ≤ integer_value_scale n ∧ is_admissible_value (S.w d r) := by
  have hs : Com_101 D u := hS.2.1
  have hu := hs.ne
  obtain ⟨hR, he0⟩ := smooth_presentation_bound hS hM
  have hX := smooth_presentation_estimate hS hM C
  set P := ∏ i, u i with h_loc_20177
  set N := n746359 S.wei_121 u with h_loc_22791
  set e := f670928 D S.wei_121 u with h_arg_11472
  set Non_101 := n746359 (S.w d) u with h_arg_12857
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have lie_103 : N ≠ 0 := by rw [← matrix_comparison_of_local_data]; exact S.wei_121.ne_zero_iff.mpr (hu com_109)
  have h_ne_zero_101 : Non_101 ≠ 0 := by rw [← pairwise_disjoint_1]; exact (S.w d).ne_zero_iff.mpr (hu com_109)
  have h_loc_1940 : ∀ k ∈ I, C.E k ≠ 0 := by
    intro k hk h
    have := (hX k).1 hk
    rw [h, zero_pow (by norm_num), mul_zero, zero_div, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  have h_loc_3096 : ∀ k ∈ I, P ^ 2 * C.E k ^ 7 / u k ≠ 0 := fun k hk =>
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ (h_loc_1940 k hk))) (hu k)
  set A := u com_109 * C.E com_109 with h_arg_14139
  have h_ne_zero_861 : A ≠ 0 := mul_ne_zero (hu com_109) (h_loc_1940 com_109 h_arg_10797)
  have h_lt_62 : S.wei_121 A ≠ 0 := S.wei_121.ne_zero_iff.mpr h_ne_zero_861
  have h_mem_1673 : ∀ k ∈ I, sum_109 (S.w d (P ^ 2 * C.E k ^ 7 / u k)) = 0 := fun k hk => by
    have := (hM.2.2.1 (C.σ k) (C.E k) (C.valuation_condition_comp_1 k) (by rw [C.fix k]; exact hk)).1 d
    rwa [C.fix k] at this
  have h_le_3708 : recursive_weight_bound D u ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num), mul_zero, map_zero] at hne_106
    exact mul_ne_zero he0 (pow_ne_zero _ lie_103) hne_106.symm
  have h2s : S.wei_121 (2 : F) < 1 := by
    have := S.small
    simpa using this
  have h2 : is_admissible_value (S.w d 2) := by
    have := admissible_directional_ratio S d one_ne_zero (x := (2 : F)) (by rwa [map_one])
    rwa [div_one] at this
  obtain ⟨i, j, height_bound_prod, hpp, hb⟩ := smooth_presentation_max_consequence hS hM C exists_compatible_local_transform matrix_comparison_of_local_data h_ne_zero_180
  set B := u l * C.E com_109 + u com_109 * C.E l with h_arg_4920
  have h_loc_874 : S.wei_121 (B - exists_integral_adjoint_separator D (u i / u j) * recursive_weight_bound D u) < S.wei_121 A := by
    have h1 : S.wei_121 (B - exists_integral_adjoint_separator D (u i / u j) * recursive_weight_bound D u) ^ 7 * S.wei_121 P ^ 2 ≤
        (S.wei_121 2 * S.wei_121 A) ^ 7 * S.wei_121 P ^ 2 := by
      rw [mul_pow, mul_assoc, h_loc_9611]
      exact hb
    exact lt_of_le_of_lt (le_of_seventh_pow_mul_le (pow_ne_zero _ (S.wei_121.ne_zero_iff.mpr hP0)) h1)
      (mul_lt_of_lt_one_left (zero_lt_iff.mpr h_lt_62) h2s)
  have t1 := admissible_directional_ratio S d h_ne_zero_861 h_loc_874
  have hom : S.w d (exists_integral_adjoint_separator D (u i / u j) * recursive_weight_bound D u / A) ^ 7 ≤ integer_value_scale n := by
    have upper_half_plane_twist : (exists_integral_adjoint_separator D (u i / u j) * recursive_weight_bound D u / A) ^ 7 =
        (u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7 / u com_109 ^ 2) * (P * recursive_weight_bound D u ^ 7 / u com_109 ^ 4) *
          (u l / u com_109) / (P ^ 2 * C.E com_109 ^ 7 / u com_109) := by
      rw [h_arg_14139, h_loc_20177, height_bound_prod]
      have := hu i
      have := hu j
      have := hu l
      have := hu com_109
      have := h_loc_1940 com_109 h_arg_10797
      field_simp
    rw [← map_pow, upper_half_plane_twist]
    refine directional_order_bound S d he0 ?_ ?_ ?_ ?_ ?_ ?_ ((hX com_109).1 h_arg_10797) (h_mem_1673 com_109 h_arg_10797)
    · have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.wei_121 u c.1 c.2)
        (Finset.mem_univ (i, j))
      change pp D S.wei_121 u i j ≤ e at h
      rw [pp] at h
      rw [map_div₀, map_pow, matrix_comparison_of_local_data]
      exact h
    · intro h
      have h' : pp D S.wei_121 u i j = e := by
        rw [pp]
        rw [map_div₀, map_pow, matrix_comparison_of_local_data] at h
        exact h
      have := hpp h' d
      rw [pp] at this
      rw [map_div₀, map_pow, pairwise_disjoint_1]
      exact this
    · rw [map_div₀, map_pow, hne_106, matrix_comparison_of_local_data, mul_div_cancel_right₀ _ (pow_ne_zero _ lie_103)]
    · rw [map_div₀, map_pow (S.w d) (u com_109), sum_compl_coordinates_div ((S.w d).ne_zero_iff.mpr (mul_ne_zero hP0
        (pow_ne_zero _ h_le_3708))) (pow_ne_zero _ ((S.w d).ne_zero_iff.mpr (hu com_109))),
        order_pow_of_ne_zero_1 ((S.w d).ne_zero_iff.mpr (hu com_109)), hnd, pairwise_disjoint_1]
      push_cast
      ring
    · rw [map_div₀, h_ne_zero_180, matrix_comparison_of_local_data, div_self lie_103]
    · rw [map_div₀, h_arg_12505, pairwise_disjoint_1, div_self h_ne_zero_101]
  have hBA : S.w d (B / A) ^ 7 ≤ integer_value_scale n := by
    have e1 : B / A = (B - exists_integral_adjoint_separator D (u i / u j) * recursive_weight_bound D u) / A + exists_integral_adjoint_separator D (u i / u j) * recursive_weight_bound D u / A := by
      ring
    rw [e1]
    exact valuation_add_seventh_pow_le _ ((t1.admissible_pow_1 (by norm_num)).admissible_lt_integer_scale n).le hom
  have h_loc_8932 : ∀ k ∈ I, S.wei_121 (algebraMap K F (C.c k)) = e ^ 2 := fun k hk => by
    rw [← (hX k).1 hk]
    refine S.wei_121.map_eq_of_sub_lt ?_
    rw [S.wei_121.map_sub_swap]
    exact C.algebraic_relation_of_cofinite_specializations k hk
  have hc1 : S.wei_121 (algebraMap K F (C.c l / C.c com_109)) = 1 := by
    rw [map_div₀, map_div₀, h_loc_8932 l h_loc_11349, h_loc_8932 com_109 h_arg_10797, div_self (pow_ne_zero _ he0)]
  have hcd := directional_constant_eq_one_1 S d _ hc1
  have hc0 : ∀ k ∈ I, algebraMap K F (C.c k) ≠ 0 := fun k hk h => by
    have := h_loc_8932 k hk
    rw [h, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  set normalization_eq := P ^ 2 * C.E l ^ 7 / u l with h_arg_11595
  set h_loc_24608 := P ^ 2 * C.E com_109 ^ 7 / u com_109 with h_arg_3218
  set cl := algebraMap K F (C.c l)
  set arithmetic_analytic_parametrization_base_change := algebraMap K F (C.c com_109)
  have hδ : is_admissible_value (S.w d (((normalization_eq - cl) * arithmetic_analytic_parametrization_base_change - (h_loc_24608 - arithmetic_analytic_parametrization_base_change) * cl) / (h_loc_24608 * arithmetic_analytic_parametrization_base_change))) := by
    refine admissible_directional_ratio S d (mul_ne_zero (h_loc_3096 com_109 h_arg_10797) (hc0 com_109 h_arg_10797)) ?_
    rw [map_mul, (hX com_109).1 h_arg_10797, h_loc_8932 com_109 h_arg_10797]
    refine lt_of_le_of_lt (S.wei_121.map_sub _ _) (max_lt ?_ ?_)
    · rw [map_mul, h_loc_8932 com_109 h_arg_10797]
      refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.mpr (pow_ne_zero _ he0))
      rw [← (hX l).1 h_loc_11349]
      exact C.algebraic_relation_of_cofinite_specializations l h_loc_11349
    · rw [map_mul, h_loc_8932 l h_loc_11349]
      refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.mpr (pow_ne_zero _ he0))
      rw [← (hX com_109).1 h_arg_10797]
      exact C.algebraic_relation_of_cofinite_specializations com_109 h_arg_10797
  have h_loc_15338 := h_loc_3096 l h_loc_11349
  have h_loc_22187 := h_loc_3096 com_109 h_arg_10797
  have h_lt_482 := hc0 l h_loc_11349
  have h_loc_1789 := hc0 com_109 h_arg_10797
  have h_loc_17080 := h_loc_1940 l h_loc_11349
  have h_le_4520 := h_loc_1940 com_109 h_arg_10797
  have hul := hu l
  have h_le_4326 := hu com_109
  obtain ⟨κ, η, g, r, hr, hg1, hη, trace_bound_of_entry_bounds⟩ := directional_unit_power_estimate S d h2 (a := u l / u com_109)
    (y := C.E l / C.E com_109) (h_le_8259 := ((normalization_eq - cl) * arithmetic_analytic_parametrization_base_change - (h_loc_24608 - arithmetic_analytic_parametrization_base_change) * cl) / (h_loc_24608 * arithmetic_analytic_parametrization_base_change))
    (c := C.c l / C.c com_109) hn (by rw [map_div₀, h_arg_12505, pairwise_disjoint_1, div_self h_ne_zero_101]) hcd hδ
    (by
      rw [map_div₀]
      exact normalized_seventh_power_identity _ _ _ _ _ _ _ hul h_le_4326 h_le_4520 hP0 h_loc_1789)
    (by
      have e1 : u l / u com_109 + C.E l / C.E com_109 = B / A := by
        rw [h_arg_4920, h_arg_14139]
        field_simp
      rw [e1]
      exact hBA)
  refine ⟨κ, η, g, r, ?_, hg1, hη, trace_bound_of_entry_bounds⟩
  rw [← hr, h_arg_14139]
  field_simp

theorem quotient_sq_pow_seven {F : Type} [Field F] (g U E P : F) (hU : U ≠ 0) (hE : E ≠ 0)
    (hP : P ≠ 0) : (g ^ 2 / (U * E)) ^ 7 = (P * g ^ 7) ^ 2 / (U ^ 8 * (P ^ 2 * E ^ 7 / U)) := by
  field_simp

theorem smooth_presentation_max_power_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I)
    (hM : directional_coordinate_condition u S q0 I) (C : Choice u S q0 I)
    (hg : ¬ S.wei_121 (recursive_weight_bound D u) ^ 28 * S.wei_121 (∏ i, u i) ^ 4 < exists_polynomial_of_unit_derivative D S.wei_121 u)
    (hsq : S.wei_121 (recursive_weight_bound D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.wei_121 (u k) = n746359 S.wei_121 u),
      u k * C.E k) ^ 14 * S.wei_121 (∏ i, u i) ^ 4 < exists_polynomial_of_unit_derivative D S.wei_121 u)
    (d : S.Dir) (hd : 4 * sum_109 (n746359 (S.w d) u) < sum_109 (S.w d ((∏ i, u i) * recursive_weight_bound D u ^ 7)))
    (hat : ∀ k ∈ I, S.wei_121 (u k) = n746359 S.wei_121 u → sum_109 (S.w d (u k)) = sum_109 (n746359 (S.w d) u)) :
    False := by
  have hs : Com_101 D u := hS.2.1
  have hu := hs.ne
  obtain ⟨com_109, h_arg_10797, matrix_comparison_of_local_data, hgA, h_lt_261, hAn, -, h_loc_9611⟩ := smooth_presentation_max_reduction hS hM C hg hsq
  obtain ⟨-, he0⟩ := smooth_presentation_bound hS hM
  have hX := smooth_presentation_estimate hS hM C
  set P := ∏ i, u i with h_loc_20177
  set N := n746359 S.wei_121 u with h_loc_22791
  set e := f670928 D S.wei_121 u with h_arg_11472
  set Non_101 := n746359 (S.w d) u with h_arg_12857
  set L := Finset.univ.filter (fun k => S.wei_121 (u k) = N) with h_loc_21268
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have lie_103 : N ≠ 0 := by rw [← matrix_comparison_of_local_data]; exact S.wei_121.ne_zero_iff.mpr (hu com_109)
  have h_loc_1940 : C.E com_109 ≠ 0 := by
    intro h
    have := (hX com_109).1 h_arg_10797
    rw [h, zero_pow (by norm_num), mul_zero, zero_div, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  set A := u com_109 * C.E com_109 with h_arg_14139
  have h_ne_zero_861 : A ≠ 0 := mul_ne_zero (hu com_109) h_loc_1940
  have hne_106 : S.wei_121 (P * recursive_weight_bound D u ^ 7) = e * N ^ 4 := by
    have h1 : S.wei_121 (recursive_weight_bound D u) ^ 14 * S.wei_121 P ^ 2 = N ^ 8 * e ^ 2 := by
      rw [← h_loc_9611, ← hgA, map_pow, ← pow_mul]
    have h2 : S.wei_121 (P * recursive_weight_bound D u ^ 7) ^ 2 = (e * N ^ 4) ^ 2 := by
      rw [map_mul, map_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        show (7 : ℕ) * 2 = 14 from rfl, show (4 : ℕ) * 2 = 8 from rfl, mul_comm (S.wei_121 P ^ 2), h1,
        mul_comm]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h2
  have pairwise_disjoint_1 : S.w d (u com_109) = Non_101 := directional_height_order_bound S u hu d matrix_comparison_of_local_data (hat com_109 h_arg_10797 matrix_comparison_of_local_data)
  have hunit : ∀ l ∈ I, S.wei_121 (u l) = N → S.w d (u l) = Non_101 := fun l hl h_ne_zero_180 =>
    directional_height_order_bound S u hu d h_ne_zero_180 (hat l hl h_ne_zero_180)
  set n := sum_109 (S.w d (P * recursive_weight_bound D u ^ 7)) - 4 * sum_109 Non_101 with h_arg_14238
  have hn : 0 < n := by omega
  have hnd : sum_109 (S.w d (P * recursive_weight_bound D u ^ 7)) = 4 * sum_109 Non_101 + n := by omega
  have h_diff_27 : sum_109 (S.w d (P ^ 2 * C.E com_109 ^ 7 / u com_109)) = 0 := by
    have := (hM.2.2.1 (C.σ com_109) (C.E com_109) (C.valuation_condition_comp_1 com_109) (by rw [C.fix com_109]; exact h_arg_10797)).1 d
    rwa [C.fix com_109] at this
  have h_loc_12811 : S.w d (recursive_weight_bound D u ^ 2 / A) ^ 7 = integer_value_scale (2 * n) := by
    rw [← map_pow, h_arg_14139, quotient_sq_pow_seven _ _ _ _ (hu com_109) h_loc_1940 hP0]
    exact directional_quartic_scale_bound S d he0 lie_103 hne_106 matrix_comparison_of_local_data ((hX com_109).1 h_arg_10797) (by rw [pairwise_disjoint_1]; exact hnd) h_diff_27
  have h_mem_1416 : ∀ l, ∃ (κ : K) (η g r : F), l ∈ I → S.wei_121 (u l) = N →
      u l * C.E l / A = algebraMap K F κ + η ^ 8 * g + r ∧ S.w d g ≤ 1 ∧
        S.w d η ^ 14 ≤ integer_value_scale n ∧ is_admissible_value (S.w d r) := by
    intro l
    by_cases exists_compatible_local_transform : com_109 = l
    · refine ⟨1, 0, 0, 0, fun _ _ => ⟨?_, by simp, ?_, Or.inl (by simp)⟩⟩
      · rw [← exists_compatible_local_transform, div_self h_ne_zero_861]
        simp
      · rw [map_zero, zero_pow (by norm_num)]
        exact zero_le
    · by_cases hl : l ∈ I ∧ S.wei_121 (u l) = N
      · obtain ⟨κ, η, g, r, h⟩ := smooth_presentation_max_product_bound hS hM C d h_arg_10797 matrix_comparison_of_local_data hl.1 hl.2 exists_compatible_local_transform h_loc_9611 hne_106
          pairwise_disjoint_1 hn hnd (hunit l hl.1 hl.2)
        exact ⟨κ, η, g, r, fun _ _ => h⟩
      · exact ⟨0, 0, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hl⟩
  choose κ η g r h_mem_1416 using h_mem_1416
  set J := L.filter (fun k => k ∈ I) with h_loc_2352
  set J' := L.filter (fun k => k ∉ I) with h_arg_6489
  have hsplit : ∑ k ∈ L, u k * C.E k = ∑ k ∈ J, u k * C.E k + ∑ k ∈ J', u k * C.E k :=
    (Finset.sum_filter_add_sum_filter_not L _ _).symm
  have blo_104 : ∀ k ∈ J, k ∈ I ∧ S.wei_121 (u k) = N := fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    exact ⟨h2, (Finset.mem_filter.mp h1).2⟩
  have hJ' : ∀ k ∈ J', k ∉ I ∧ S.wei_121 (u k) = N := fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    exact ⟨h2, (Finset.mem_filter.mp h1).2⟩
  set err := recursive_weight_bound D u ^ 2 + ∑ k ∈ L, u k * C.E k with h_arg_13539
  have h_loc_16133 : is_admissible_value (S.w d (err / A)) := admissible_directional_ratio S d h_ne_zero_861 h_lt_261
  have h_mem_2217 : is_admissible_value (S.w d ((∑ k ∈ J', u k * C.E k) / A)) := by
    rw [Finset.sum_div]
    exact admissible_valuation_sum _ _ _ fun k hk =>
      admissible_directional_ratio S d h_ne_zero_861 (hAn k (hJ' k hk).2 (hJ' k hk).1)
  have etale_solution_span_pow : is_admissible_value (S.w d (∑ k ∈ J, r k)) :=
    admissible_valuation_sum _ _ _ fun k hk => (h_mem_1416 k (blo_104 k hk).1 (blo_104 k hk).2).2.2.2
  set valuation_filtration_piece := err / A - (∑ k ∈ J', u k * C.E k) / A - ∑ k ∈ J, r k with h_arg_9770
  have h_loc_21109 : is_admissible_value (S.w d valuation_filtration_piece) :=
    is_admissible_value_sub _ (is_admissible_value_sub _ h_loc_16133 h_mem_2217) etale_solution_span_pow
  set finite_place_sum := ∑ k ∈ J, η k ^ 8 * g k with h_arg_4988
  have spe_100 : integer_value_scale n ^ 4 = integer_value_scale (4 * n) := by
    rw [integer_value_scale_pow]
    norm_num
  have hHs : S.w d finite_place_sum ^ 7 ≤ integer_value_scale (4 * n) := by
    refine valuation_sum_pow_seven_le _ _ _ fun k hk => ?_
    obtain ⟨-, hg1, hη, -⟩ := h_mem_1416 k (blo_104 k hk).1 (blo_104 k hk).2
    have e1 : S.w d (η k ^ 8 * g k) ^ 7 = S.w d (η k) ^ 56 * S.w d (g k) ^ 7 := by
      rw [map_mul, map_pow, mul_pow, ← pow_mul]
    have e2 : S.w d (η k) ^ 56 = (S.w d (η k) ^ 14) ^ 4 := by rw [← pow_mul]
    calc S.w d (η k ^ 8 * g k) ^ 7 = S.w d (η k) ^ 56 * S.w d (g k) ^ 7 := e1
      _ ≤ S.w d (η k) ^ 56 := mul_le_of_le_one_right' (pow_le_one' hg1 7)
      _ = (S.w d (η k) ^ 14) ^ 4 := e2
      _ ≤ integer_value_scale n ^ 4 := pow_le_pow_left₀ zero_le hη 4
      _ = integer_value_scale (4 * n) := spe_100
  have hsum : ∑ k ∈ J, u k * C.E k / A = algebraMap K F (∑ k ∈ J, κ k) + finite_place_sum + ∑ k ∈ J, r k := by
    rw [map_sum, h_arg_4988, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => (h_mem_1416 k (blo_104 k hk).1 (blo_104 k hk).2).1
  have key : recursive_weight_bound D u ^ 2 / A = valuation_filtration_piece - algebraMap K F (∑ k ∈ J, κ k) - finite_place_sum := by
    have h0 : recursive_weight_bound D u ^ 2 = err - (∑ k ∈ J, u k * C.E k) - ∑ k ∈ J', u k * C.E k := by
      rw [h_arg_13539, hsplit]
      ring
    have h1 : recursive_weight_bound D u ^ 2 / A = err / A - (∑ k ∈ J', u k * C.E k) / A -
        ∑ k ∈ J, u k * C.E k / A := by
      rw [← Finset.sum_div, h0]
      ring
    rw [h1, hsum, h_arg_9770]
    ring
  have hκ : is_admissible_value (S.w d (algebraMap K F (∑ k ∈ J, κ k))) := by
    apply admissible_directional_constant S d
    have finite_prime_condition_of_max_valuation_diff : algebraMap K F (∑ k ∈ J, κ k) = valuation_filtration_piece - finite_place_sum - recursive_weight_bound D u ^ 2 / A := by
      rw [key]
      ring
    rw [finite_prime_condition_of_max_valuation_diff]
    have h5 : S.w d (recursive_weight_bound D u ^ 2 / A) < 1 := by
      have : S.w d (recursive_weight_bound D u ^ 2 / A) ^ 7 < 1 ^ 7 := by
        rw [h_loc_12811, one_pow, ← integer_value_scale_zero]
        exact integer_value_scale_strict_anti (by omega)
      exact lt_of_pow_lt_pow_left₀ 7 zero_le this
    have abv_100 : S.w d finite_place_sum < 1 := by
      have : S.w d finite_place_sum ^ 7 < 1 ^ 7 := by
        rw [one_pow, ← integer_value_scale_zero]
        exact lt_of_le_of_lt hHs (integer_value_scale_strict_anti (by omega))
      exact lt_of_pow_lt_pow_left₀ 7 zero_le this
    exact lt_of_le_of_lt ((S.w d).map_sub _ _)
      (max_lt (lt_of_le_of_lt ((S.w d).map_sub _ _) (max_lt h_loc_21109.lt_one_of_admissible abv_100)) h5)
  have hfin : S.w d (recursive_weight_bound D u ^ 2 / A) ^ 7 ≤ integer_value_scale (4 * n) := by
    rw [key]
    exact valuation_sub_seventh_pow_le _ (valuation_sub_seventh_pow_le _
      ((h_loc_21109.admissible_pow_1 (by norm_num)).admissible_lt_integer_scale _).le
      ((hκ.admissible_pow_1 (by norm_num)).admissible_lt_integer_scale _).le) hHs
  rw [h_loc_12811] at hfin
  exact absurd hfin (not_le.mpr (integer_value_scale_strict_anti (by omega)))

theorem one_le_of_level_nonneg_order_zero {γ : Γ} (h0 : γ ≠ 0) (hl : 0 ≤ eta_100 γ) (ho : sum_109 γ = 0) : 1 ≤ γ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  refine WithZero.one_le_coe.mpr ?_
  show (0 : ℝ ×ₗ ℤ) ≤ Multiplicative.toAdd x
  rcases hl.lt_or_eq with h | h
  · exact (Prod.Lex.le_iff).mpr (Or.inl h)
  · exact (Prod.Lex.le_iff).mpr (Or.inr ⟨h, le_of_eq ho.symm⟩)

theorem lt_one_of_level_neg {γ : Γ} (hl : eta_100 γ < 0) : γ < 1 := by
  by_contra h
  have h1 := weight_le_of_value_le one_ne_zero (not_lt.mp h)
  have h2 : eta_100 (1 : Γ) = 0 := by simp [eta_100]; rfl
  linarith

theorem directional_lt_of_base_lt_7 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) {x z : F} (h : S.wei_121 z < S.wei_121 x) (d : S.Dir) :
    S.w d z < S.w d x := by
  have hx : x ≠ 0 := fun e => by simp [e] at h
  by_cases hz : z = 0
  · rw [hz, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hx)
  have hq : z / x ≠ 0 := div_ne_zero hz hx
  have h1 : S.wei_121 (z / x) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.wei_121.ne_zero_iff.mpr hx))]
    exact h
  have hl : eta_100 (S.wei_121 (z / x)) < 0 := by
    by_contra h2
    exact absurd h1
      (not_lt.mpr (one_le_of_level_nonneg_order_zero (S.wei_121.ne_zero_iff.mpr hq) (not_lt.mp h2) (S.sum_compl_eq_zero_1 _)))
  rw [← S.size d] at hl
  have h2 := lt_one_of_level_neg hl
  rwa [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hx))] at h2

theorem order_nat_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : sum_109 (a ^ n) = n * sum_109 a := by
  induction n with
  | zero => simp [sum_109]; rfl
  | succ n ih =>
    rw [pow_succ, sum_compl_coordinates_mul_2 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem valuation_add_seventh_powers_le {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w y = w x) : w (x ^ 7 + y ^ 7) ≤ w (x + y) * w x ^ 6 := by
  have e : x ^ 7 + y ^ 7 = (x + y) * (x ^ 6 * y ^ 0 - x ^ 5 * y ^ 1 + x ^ 4 * y ^ 2 -
      x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 - x ^ 1 * y ^ 5 + x ^ 0 * y ^ 6) := by ring
  have hk : ∀ k m : ℕ, k + m = 6 → w (x ^ k * y ^ m) ≤ w x ^ 6 := fun k m global_bound_of_local_estimates_1 => by
    rw [map_mul, map_pow, map_pow, h, ← pow_add, global_bound_of_local_estimates_1]
  rw [e, map_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le
    (hk 6 0 rfl) (hk 5 1 rfl)) (hk 4 2 rfl)) (hk 3 3 rfl)) (hk 2 4 rfl)) (hk 1 5 rfl))
    (hk 0 6 rfl)

theorem valuation_gram_form_le_sq_size {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : ∀ x, w (q x) ≤ w x ^ 2)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : w (gram_form_eq_quadratic_of_sum D δ q g h) ≤ size D w δ g h ^ 2 := by
  have blo_104 : w (sec_103 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have hG : w (exists_integral_adjoint_separator D g) ≤ size D w δ g h := le_trans (le_max_left _ _) (le_max_right _ _)
  have hH : w (exists_integral_adjoint_separator D h) ≤ size D w δ g h := le_trans (le_max_right _ _) (le_max_right _ _)
  have h_loc_6467 : ∀ x, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := fun x hx => by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ (w.ne_zero_iff.mpr hx)))]
    exact hq x
  unfold gram_form_eq_quadratic_of_sum
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' blo_104 2
  · rw [map_mul, map_pow, ← one_mul (size D w δ g h ^ 2)]
    exact mul_le_mul' (h_loc_6467 g hg) (pow_le_pow_left' hH 2)
  · rw [map_mul, map_pow, ← one_mul (size D w δ g h ^ 2)]
    exact mul_le_mul' (h_loc_6467 h hh) (pow_le_pow_left' hG 2)
  · rw [map_mul, sq]
    exact mul_le_mul' hG hH

theorem size_neg_neg_le {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : size D w δ (-g) (-h) ≤ size D w δ g h := by
  have h2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hom : ∀ x : F, exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := fun x => by
    unfold exists_integral_adjoint_separator
    rw [map_neg, neg_div_neg_eq]
  have d0 : δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have key : ∀ x : F, x ≠ 0 → w ((δ (-x) + δ x) / (2 * x)) ≤ 1 := by
    intro x hx
    have ha := hA.add x (-x)
    have e : δ (x + -x) - δ x - δ (-x) = -(δ (-x) + δ x) := by
      rw [add_neg_cancel, d0]
      ring
    rw [e, Valuation.map_neg, Valuation.map_neg, max_self] at ha
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (w.ne_zero_iff.mpr (mul_ne_zero h2 hx))),
      map_mul]
    exact ha
  have e : sec_103 D δ (-g) (-h) = sec_103 D δ g h + (δ (-h) + δ h) / (2 * h) * exists_integral_adjoint_separator D g -
      (δ (-g) + δ g) / (2 * g) * exists_integral_adjoint_separator D h := by
    unfold sec_103 symbol exists_integral_adjoint_separator
    rw [map_neg, map_neg]
    field_simp
    ring
  unfold size
  rw [hom, hom]
  refine max_le ?_ (le_max_right _ _)
  rw [e]
  refine w.map_sub_le (w.map_add_le (le_max_left _ _) ?_) ?_
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (key h hh)).trans
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (key g hg)).trans
      (le_trans (le_max_right _ _) (le_max_right _ _))

theorem mul_max_seventh_pow_le {t a b J : Γ} (ha : t * a ^ 7 ≤ J) (hb : t * b ^ 7 ≤ J) :
    t * max a b ^ 7 ≤ J := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem weighted_square_pow_seven_lt {t M J : Γ} (exc_101 : 0 < t) (mem_base_of_mem_dvr_localizations : t < 1) (blo_104 : 0 < J)
    (hM : t * M ^ 7 ≤ J) : t * (t * M ^ 2) ^ 7 < J ^ 2 := by
  have e : t * (t * M ^ 2) ^ 7 = t ^ 6 * (t * M ^ 7) ^ 2 := by
    simp only [mul_pow, ← pow_mul]
    rw [show t * (t ^ 7 * M ^ (2 * 7)) = t ^ 8 * M ^ 14 by rw [← mul_assoc, ← pow_succ']]
    rw [show t ^ 6 * (t ^ 2 * M ^ (7 * 2)) = t ^ 8 * M ^ 14 by rw [← mul_assoc, ← pow_add]]
  rw [e]
  calc t ^ 6 * (t * M ^ 7) ^ 2 ≤ t ^ 6 * J ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left' hM 2) zero_le
    _ < J ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ blo_104.ne'))
      (pow_lt_one₀ exc_101.le mem_base_of_mem_dvr_localizations (by norm_num))

theorem tuple_quadratic_estimate {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hA : WeightedFiberEstimate 2 w δ)
    (hq : ∀ x, w (q x) ≤ w x ^ 2) (v : Fin 4 → F) (wed_100 : ∀ i, v i ≠ 0) (J : Γ)
    (h0 : w (v 0) < n746359 w v) (h1 : w (v 1) = n746359 w v) (h2 : w (v 2) = n746359 w v)
    (h3 : w (v 3) = n746359 w v) (hep : f670928 D w v < J) (hjk : jacobian_matrix_identity D w δ (v ∘ swap 0 2) ≤ J) :
    exists_fixed_tripotent_of_idempotent w v (v 0 * transfer_derivation_bounds D δ q (v ∘ swap 0 2) / v 2 ^ 2 + exists_integral_adjoint_separator D (v 1 / v 3) * recursive_weight_bound D v / v 2) <
      J ^ 14 := by
  have hN : n746359 w v ≠ 0 := h1 ▸ w.ne_zero_iff.mpr (wed_100 1)
  have hs0 : w (v 0) ≠ 0 := w.ne_zero_iff.mpr (wed_100 0)
  obtain ⟨t, ht⟩ : ∃ t, t = w (v 0) / n746359 w v := ⟨_, rfl⟩
  have exc_101 : 0 < t := ht ▸ zero_lt_iff.mpr (div_ne_zero hs0 hN)
  have mem_base_of_mem_dvr_localizations : t < 1 := by
    rw [ht, div_lt_one₀ (zero_lt_iff.mpr hN)]
    exact h0
  have h_loc_16021 : 0 < J := lt_of_le_of_lt zero_le hep
  have hpe : ∀ i j, pp D w v i j ≤ f670928 D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hpp : ∀ i j, pp D w v i j ≤ J := fun i j => le_trans (hpe i j) hep.le
  have h_loc_12645 : pp D w v 1 3 = w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h1, h3]
    field_simp
  have h_mem_1088 : pp D w v 2 3 = w (exists_integral_adjoint_separator D (v 2 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h2, h3]
    field_simp
  have h_loc_24590 : pp D w v 0 3 = t * w (exists_integral_adjoint_separator D (v 0 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h3, ht]
    field_simp
  have h_loc_17818 : pp D w v 0 1 = t * w (exists_integral_adjoint_separator D (v 0 / v 1)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h1, ht]
    field_simp
  have s1 : (swap 0 2 : Perm (Fin 4)) 1 = 1 := by decide
  have s2 : (swap 0 2 : Perm (Fin 4)) 2 = 0 := by decide
  have mul_vec_eq_zero_of_det_ne_zero : (swap 0 2 : Perm (Fin 4)) 3 = 3 := by decide
  have hP : w (∏ i, v i) = w (v 0) * n746359 w v * n746359 w v * n746359 w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h1, h2, h3]
  have h_loc_4529 : jacobian_matrix_identity D w δ (v ∘ swap 0 2) = t * w (sec_103 D δ (v 1 / v 3) (v 0 / v 3)) ^ 7 := by
    have hp : ∏ i, (v ∘ swap 0 2) i = ∏ i, v i := Equiv.prod_comp (swap 0 2) v
    rw [jacobian_matrix_identity, quadruple_norm_perm, hp]
    simp only [Function.comp_apply, s1, s2, mul_vec_eq_zero_of_det_ne_zero]
    rw [map_mul, map_pow, hP, ht]
    field_simp
  have hM : t * size D w δ (v 1 / v 3) (v 0 / v 3) ^ 7 ≤ J := by
    unfold size
    refine mul_max_seventh_pow_le (h_loc_4529 ▸ hjk) (mul_max_seventh_pow_le ?_ (h_loc_24590 ▸ hpp 0 3))
    refine le_trans (mul_le_of_le_one_left' mem_base_of_mem_dvr_localizations.le) ?_
    exact h_loc_12645 ▸ hpp 1 3
  have hga : t * w (recursive_weight_bound D v) ^ 7 ≤ f670928 D w v := by
    have hle : w (recursive_weight_bound D v) ≤ max (w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 2 / v 3))) :=
      w.map_add _ _
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hle 7) zero_le) ?_
    refine mul_max_seventh_pow_le (h_loc_17818 ▸ hpe 0 1) ?_
    exact le_trans (mul_le_of_le_one_left' mem_base_of_mem_dvr_localizations.le) (h_mem_1088 ▸ hpe 2 3)
  have h_ne_zero_940 : w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7 ≤ f670928 D w v := h_loc_12645 ▸ hpe 1 3
  have symmetric_shear_conjugation : v 1 / v 3 ≠ 0 := div_ne_zero (wed_100 1) (wed_100 3)
  have g1 : v 0 / v 3 ≠ 0 := div_ne_zero (wed_100 0) (wed_100 3)
  have hH : w (transfer_derivation_bounds D δ q (v ∘ swap 0 2)) ≤ size D w δ (v 1 / v 3) (v 0 / v 3) ^ 2 := by
    have e : transfer_derivation_bounds D δ q (v ∘ swap 0 2) = gram_form_eq_quadratic_of_sum D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
      simp only [transfer_derivation_bounds, Function.comp_apply, s1, s2, mul_vec_eq_zero_of_det_ne_zero, neg_div]
    rw [e]
    exact le_trans (valuation_gram_form_le_sq_size D w δ q hq (neg_ne_zero.mpr symmetric_shear_conjugation) (neg_ne_zero.mpr g1))
      (pow_le_pow_left' (size_neg_neg_le D w δ hA symmetric_shear_conjugation g1) 2)
  have h_loc_24907 : n746359 w v * w (v 0 * transfer_derivation_bounds D δ q (v ∘ swap 0 2) / v 2 ^ 2 +
      exists_integral_adjoint_separator D (v 1 / v 3) * recursive_weight_bound D v / v 2) ≤ max (t * w (transfer_derivation_bounds D δ q (v ∘ swap 0 2)))
      (w (exists_integral_adjoint_separator D (v 1 / v 3)) * w (recursive_weight_bound D v)) := by
    have hle : w (v 0 * transfer_derivation_bounds D δ q (v ∘ swap 0 2) / v 2 ^ 2 +
        exists_integral_adjoint_separator D (v 1 / v 3) * recursive_weight_bound D v / v 2) ≤ max (w (v 0 * transfer_derivation_bounds D δ q (v ∘ swap 0 2) / v 2 ^ 2))
        (w (exists_integral_adjoint_separator D (v 1 / v 3) * recursive_weight_bound D v / v 2)) := w.map_add _ _
    have complex_linear_part_basis : n746359 w v * w (v 0 * transfer_derivation_bounds D δ q (v ∘ swap 0 2) / v 2 ^ 2) =
        t * w (transfer_derivation_bounds D δ q (v ∘ swap 0 2)) := by
      rw [map_div₀, map_mul, map_pow, h2, ht]
      field_simp
    have antilinear_part_eq : n746359 w v * w (exists_integral_adjoint_separator D (v 1 / v 3) * recursive_weight_bound D v / v 2) =
        w (exists_integral_adjoint_separator D (v 1 / v 3)) * w (recursive_weight_bound D v) := by
      rw [map_div₀, map_mul, h2]
      field_simp
    rw [← complex_linear_part_basis, ← antilinear_part_eq, ← mul_max]
    exact mul_le_mul_of_nonneg_left hle zero_le
  have exists_bounded_index_equiv : ∀ E, exists_fixed_tripotent_of_idempotent w v E = (t * (n746359 w v * w E) ^ 7) ^ 7 := by
    intro E
    rw [exists_fixed_tripotent_of_idempotent, map_div₀, map_mul, map_pow, map_pow, hP, ht]
    field_simp
  rw [exists_bounded_index_equiv, show J ^ 14 = (J ^ 2) ^ 7 by rw [← pow_mul]]
  refine pow_lt_pow_left₀ ?_ zero_le (by norm_num)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left' h_loc_24907 7) zero_le) ?_
  rcases le_total (t * w (transfer_derivation_bounds D δ q (v ∘ swap 0 2))) (w (exists_integral_adjoint_separator D (v 1 / v 3)) * w (recursive_weight_bound D v))
    with h | h
  · rw [max_eq_right h]
    have e : t * (w (exists_integral_adjoint_separator D (v 1 / v 3)) * w (recursive_weight_bound D v)) ^ 7 =
        (t * w (recursive_weight_bound D v) ^ 7) * w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7 := by
      rw [mul_pow, mul_comm (w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7), mul_assoc]
    rw [e]
    calc (t * w (recursive_weight_bound D v) ^ 7) * w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7 ≤ f670928 D w v * f670928 D w v :=
          mul_le_mul' hga h_ne_zero_940
      _ = f670928 D w v ^ 2 := (sq _).symm
      _ < J ^ 2 := pow_lt_pow_left₀ hep zero_le (by norm_num)
  · rw [max_eq_left h]
    refine lt_of_le_of_lt ?_ (weighted_square_pow_seven_lt exc_101 mem_base_of_mem_dvr_localizations h_loc_16021 hM)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left' (mul_le_mul_of_nonneg_left hH zero_le) 7) zero_le

theorem three_maximal_coordinates_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (wed_100 : ∀ i, v i ≠ 0)
    (h0 : w (v 0) = n746359 w v) (h1 : w (v 1) = n746359 w v) (h3 : w (v 3) = n746359 w v) :
    w (∏ i, v i) ^ 2 / n746359 w v * w (exists_integral_adjoint_separator D (v 2 / v 3) * recursive_weight_bound D v / v 1) ^ 7 ≤ f670928 D w v ^ 2 := by
  have hN : n746359 w v ≠ 0 := h1 ▸ w.ne_zero_iff.mpr (wed_100 1)
  have h_loc_10168 : w (v 2) ≤ n746359 w v := Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 2)
  obtain ⟨t, ht⟩ : ∃ t, t = w (v 2) / n746359 w v := ⟨_, rfl⟩
  have mem_base_of_mem_dvr_localizations : t ≤ 1 := by
    rw [ht, div_le_one₀ (zero_lt_iff.mpr hN)]
    exact h_loc_10168
  have hpe : ∀ i j, pp D w v i j ≤ f670928 D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have h_loc_17818 : pp D w v 0 1 = w (exists_integral_adjoint_separator D (v 0 / v 1)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h0, h1]
    field_simp
  have h_mem_1088 : pp D w v 2 3 = t * w (exists_integral_adjoint_separator D (v 2 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h3, ht]
    field_simp
  have hga : t * w (recursive_weight_bound D v) ^ 7 ≤ f670928 D w v := by
    have hle : w (recursive_weight_bound D v) ≤ max (w (exists_integral_adjoint_separator D (v 0 / v 1))) (w (exists_integral_adjoint_separator D (v 2 / v 3))) :=
      w.map_add _ _
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hle 7) zero_le) ?_
    refine mul_max_seventh_pow_le ?_ (h_mem_1088 ▸ hpe 2 3)
    exact le_trans (mul_le_of_le_one_left' mem_base_of_mem_dvr_localizations) (h_loc_17818 ▸ hpe 0 1)
  have hP : w (∏ i, v i) = n746359 w v * n746359 w v * w (v 2) * n746359 w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, h3]
  have e : w (∏ i, v i) ^ 2 / n746359 w v * w (exists_integral_adjoint_separator D (v 2 / v 3) * recursive_weight_bound D v / v 1) ^ 7 =
      (t * w (exists_integral_adjoint_separator D (v 2 / v 3)) ^ 7) * (t * w (recursive_weight_bound D v) ^ 7) := by
    rw [hP, map_div₀, map_mul, h1, ht]
    field_simp
  rw [e, sq]
  exact mul_le_mul' (h_mem_1088 ▸ hpe 2 3) hga

theorem valuation_div_sub_div_lt_one {F : Type} [Field F] (w : Valuation F Γ) {x y c c' : F}
    (hx : w x = 1) (hy : w y = 1) (hc : w (x - c) < 1) (hc' : w (y - c') < 1) :
    w (x / y - c / c') < 1 := by
  have h_loc_8932 : w c = 1 := by
    have e : c = x - (x - c) := by ring
    rw [e, w.map_sub_eq_of_lt_left (by rw [hx]; exact hc), hx]
  have h_loc_1331 : w c' = 1 := by
    have e : c' = y - (y - c') := by ring
    rw [e, w.map_sub_eq_of_lt_left (by rw [hy]; exact hc'), hy]
  have frame_residual : y ≠ 0 := fun e => by simp [e] at hy
  have c0 : c' ≠ 0 := fun e => by simp [e] at h_loc_1331
  have e : x / y - c / c' = ((x - c) * c' - c * (y - c')) / (y * c') := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, hy, h_loc_1331, mul_one, div_one]
  refine w.map_sub_lt ?_ ?_
  · rw [map_mul, h_loc_1331, mul_one]
    exact hc
  · rw [map_mul, h_loc_8932, one_mul]
    exact hc'

theorem exists_two_other_indices : ∀ (k a : Fin 4), k ≠ a →
    ∃ x y : Fin 4, x ≠ y ∧ x ≠ k ∧ x ≠ a ∧ y ≠ k ∧ y ≠ a := by
  decide

theorem exists_perm_of_three_distinct : ∀ (k a c : Fin 4), k ≠ a → k ≠ c → a ≠ c →
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = a ∧ σ 3 = c := by
  decide

theorem smooth_presentation_index_case {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I)
    (hI : I.Nonempty) (hz : ¬ exists_transformed_value_lt_threshold D S.wei_121 u)
    (hB : ∀ (σ : Perm (Fin 4)) E, valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ σ) E →
      (σ 0 ∈ I → exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ σ) E = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u) ∧
        (σ 0 ∉ I → exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ σ) E < arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u))
    (hR : ∀ (σ : Perm (Fin 4)) E, valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
      (∀ d, sum_109 (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
        ∃ c : K, S.wei_121 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
          S.wei_121 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)))
    (hP : ∀ i j, pp D S.wei_121 u i j = f670928 D S.wei_121 u → ∀ d, 0 ≤ sum_109 (pp D (S.w d) u i j))
    (hK : ∀ σ : Perm (Fin 4), S.wei_121 (u (σ 0)) = n746359 S.wei_121 u → S.wei_121 (u (σ 1)) = n746359 S.wei_121 u →
      S.wei_121 (u (σ 3)) = n746359 S.wei_121 u →
      S.wei_121 ((∏ i, u i) ^ 2 * (transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0) * transfer_derivation_bounds D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
        exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)) * recursive_weight_bound D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
        S.wei_121 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u) (blo_104 : f670928 D S.wei_121 u < derivation_valuation_scale D S.wei_121 S.δ0 u) : False := by
  have hs : Com_101 D u := hS.2.1
  have wed_100 : ∀ i, u i ≠ 0 := hs.ne
  have hsy := hS.1.2.1 K F D u hs S.wei_121 S.δ0 q0 S.small S.mul_vec_projection hS.2.2.2.1
  have hnl := hS.1.2.2.2.1 K F D u hs S.wei_121 S.δ0 q0 S.small S.mul_vec_projection hS.2.2.2.1
  have hq : ∀ x, S.wei_121 (q0 x) ≤ S.wei_121 x ^ 2 := hS.2.2.2.1.bound
  have hle : ∀ i, S.wei_121 (u i) ≤ n746359 S.wei_121 u := fun i =>
    Finset.le_sup (f := fun k => S.wei_121 (u k)) (Finset.mem_univ i)
  have lie_103 : n746359 S.wei_121 u ≠ 0 := fun h =>
    (S.wei_121.ne_zero_iff.mpr (wed_100 0)) (le_antisymm (h ▸ hle 0) zero_le)
  have h_loc_16021 : 0 < derivation_valuation_scale D S.wei_121 S.δ0 u := lt_of_le_of_lt zero_le blo_104
  have h_loc_4634 : arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u = derivation_valuation_scale D S.wei_121 S.δ0 u ^ 14 := by
    rw [arithmetic_compatibility_of_three_comparisons, dite_eq_right hz]
    show max (f670928 D S.wei_121 u) (derivation_valuation_scale D S.wei_121 S.δ0 u) ^ 14 = _
    rw [max_eq_right blo_104.le]
  have hjk : ∀ ρ : Perm (Fin 4), jacobian_matrix_identity D S.wei_121 S.δ0 (u ∘ ρ) ≤ derivation_valuation_scale D S.wei_121 S.δ0 u := by
    intro ρ
    have hR : derivation_valuation_scale D S.wei_121 S.δ0 u ^ 14 =
        max (f670928 D S.wei_121 (u ∘ ρ)) (derivation_valuation_scale D S.wei_121 S.δ0 (u ∘ ρ)) ^ 14 := by
      rw [← h_loc_4634, ← hsy.2.1 ρ, arithmetic_compatibility_of_three_comparisons, dite_eq_right fun h => hz (finite_condition_of_perm D S.wei_121 u ρ h)]
      rfl
    have hm : max (f670928 D S.wei_121 (u ∘ ρ)) (derivation_valuation_scale D S.wei_121 S.δ0 (u ∘ ρ)) ≤ derivation_valuation_scale D S.wei_121 S.δ0 u :=
      (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (14 : ℕ) ≠ 0)).mp hR.ge
    refine le_trans ?_ (le_trans (le_max_right _ _) hm)
    have := Finset.le_sup (f := fun k : Fin 4 => jacobian_matrix_identity D S.wei_121 S.δ0 ((u ∘ ρ) ∘ Equiv.swap 0 k))
      (Finset.mem_univ 0)
    simp only [swap_self, Equiv.coe_refl, Function.comp_id] at this
    exact this
  have h_loc_19040 : ∀ ρ : Perm (Fin 4), ¬ SquareCornerBounds D S.wei_121 (u ∘ ρ) := by
    intro ρ h
    apply hz
    apply finite_condition_of_perm D S.wei_121 u ρ
    refine ⟨0, ?_⟩
    have e : mul_eq_map_inv_of_inv_eq 0 (u ∘ ρ) = u ∘ ρ := by
      funext x
      simp [mul_eq_map_inv_of_inv_eq]
    rw [e]
    exact h.1
  have h_loc_6753 : ∀ ρ : Perm (Fin 4), S.wei_121 (u (ρ 0)) = n746359 S.wei_121 u →
      valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ ρ) (transfer_derivation_bounds D S.δ0 q0 (u ∘ ρ) / u (ρ 0)) := by
    intro ρ h
    refine Or.inr ⟨fun i => ?_, Or.inl ⟨?_, rfl⟩⟩
    · have := h_loc_19040 (ρ * swap 1 i.succ)
      rw [Perm.coe_mul, ← Function.comp_assoc] at this
      show ¬ SquareCornerBounds D S.wei_121 ((u ∘ ⇑ρ) ∘ ⇑(swap 1 i.succ))
      exact this
    · rw [quadruple_norm_perm]
      exact h
  have h_loc_6260 : ∀ (ρ : Perm (Fin 4)) E, exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ ρ) E =
      (S.wei_121 (∏ i, u i) ^ 2 * S.wei_121 E ^ 7 / S.wei_121 (u (ρ 0))) ^ 7 := by
    intro ρ E
    have hp : ∏ i, (u ∘ ρ) i = ∏ i, u i := Equiv.prod_comp ρ u
    rw [exists_fixed_tripotent_of_idempotent, map_div₀, map_mul, map_pow, map_pow, hp]
    rfl
  have h_loc_18716 : ∀ k, S.wei_121 (u k) < n746359 S.wei_121 u → k ∉ I := by
    intro k hk h_mem_1724
    obtain ⟨σ, E, hσ, hE⟩ := hnl.1 k
    have hk' : S.wei_121 (u (σ 0)) < n746359 S.wei_121 u := by rw [hσ]; exact hk
    have hle_121 := (hB σ E hE).1 (by rw [hσ]; exact h_mem_1724)
    rcases hE with ⟨hn, -⟩ | ⟨-, ⟨h0, -⟩ | ⟨-, h2, h3, rfl⟩⟩
    · exact h_loc_19040 σ hn
    · rw [quadruple_norm_perm] at h0
      exact (ne_of_lt hk') h0
    · have h1 : S.wei_121 (u (σ 1)) = n746359 S.wei_121 u :=
        smooth_presentation_coordinate hS (σ 0) (σ 1) (σ.injective.ne (by decide)) hk'
      rw [quadruple_norm_perm] at h2 h3
      have hj2 := hjk (σ * swap 0 2)
      rw [Perm.coe_mul, ← Function.comp_assoc] at hj2
      have hb := tuple_quadratic_estimate D S.wei_121 S.δ0 q0 S.mul_vec_projection hq (u ∘ σ) (fun i => wed_100 _)
        (derivation_valuation_scale D S.wei_121 S.δ0 u) (by rw [quadruple_norm_perm]; exact hk') (by rw [quadruple_norm_perm]; exact h1)
        (by rw [quadruple_norm_perm]; exact h2) (by rw [quadruple_norm_perm]; exact h3) (by rw [valuation_invariant_comp_perm]; exact blo_104) hj2
      rw [hle_121, h_loc_4634] at hb
      exact lt_irrefl _ hb
  have h_loc_7251 : ∀ σ : Perm (Fin 4), S.wei_121 (u (σ 0)) = n746359 S.wei_121 u →
      S.wei_121 (u (σ 1)) = n746359 S.wei_121 u → S.wei_121 (u (σ 3)) = n746359 S.wei_121 u → σ 0 ∈ I →
      σ 1 ∈ I ∧ ∀ d, sum_109 (S.w d (u (σ 0) / u (σ 1))) = 0 := by
    intro σ h0 h1 h3 hI0
    have hP0 : S.wei_121 (∏ i, u i) ≠ 0 :=
      S.wei_121.ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => wed_100 i)
    have hc0 : 0 < S.wei_121 (∏ i, u i) ^ 2 / n746359 S.wei_121 u :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero _ hP0) lie_103)
    have frame_sub_ne_zero : (σ * swap 0 1 : Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
    have h_loc_17364 := h_loc_6753 σ h0
    have h_loc_3752 := h_loc_6753 (σ * swap 0 1) (by rw [frame_sub_ne_zero]; exact h1)
    rw [frame_sub_ne_zero, Perm.coe_mul] at h_loc_3752
    obtain ⟨witt_places, h_loc_23418⟩ : ∃ witt_places, witt_places = transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / u (σ 0) := ⟨_, rfl⟩
    obtain ⟨NaturalMatrixEmbedding, h_arg_12295⟩ : ∃ NaturalMatrixEmbedding, NaturalMatrixEmbedding = transfer_derivation_bounds D S.δ0 q0 (u ∘ ⇑σ ∘ ⇑(swap 0 1)) / u (σ 1) := ⟨_, rfl⟩
    rw [← h_loc_23418] at h_loc_17364
    rw [← h_arg_12295] at h_loc_3752
    have hQ : ∀ ρ : Perm (Fin 4), S.wei_121 (u (ρ 0)) = n746359 S.wei_121 u → ∀ E, exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ ρ) E =
        (S.wei_121 (∏ i, u i) ^ 2 / n746359 S.wei_121 u * S.wei_121 E ^ 7) ^ 7 := by
      intro ρ hρ E
      rw [h_loc_6260, hρ, mul_div_right_comm]
    have hKs := hK σ h0 h1 h3
    have residue_coordinate_1 : transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0) * transfer_derivation_bounds D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
        exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)) * recursive_weight_bound D (u ∘ σ) / u (σ 1) =
        witt_places + u (σ 0) / u (σ 1) * NaturalMatrixEmbedding - exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)) * recursive_weight_bound D (u ∘ σ) / u (σ 1) := by
      rw [h_loc_23418, h_arg_12295]
      ring
    rw [residue_coordinate_1, map_div₀, map_mul, map_pow, map_pow, h0, h_loc_4634,
      mul_div_right_comm (S.wei_121 (∏ i, u i) ^ 2)] at hKs
    have h2 : S.wei_121 (2 : F) < 1 := by simpa using S.small
    have hX : S.wei_121 (∏ i, u i) ^ 2 / n746359 S.wei_121 u *
        S.wei_121 (witt_places + u (σ 0) / u (σ 1) * NaturalMatrixEmbedding - exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)) * recursive_weight_bound D (u ∘ σ) /
          u (σ 1)) ^ 7 < derivation_valuation_scale D S.wei_121 S.δ0 u ^ 2 := by
      refine lt_of_pow_lt_pow_left' 7 (lt_of_le_of_lt hKs ?_)
      rw [← pow_mul]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ h_loc_16021.ne'))
        (pow_lt_one₀ zero_le h2 (by norm_num))
    have hY : S.wei_121 (∏ i, u i) ^ 2 / n746359 S.wei_121 u *
        S.wei_121 (exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)) * recursive_weight_bound D (u ∘ σ) / u (σ 1)) ^ 7 <
        derivation_valuation_scale D S.wei_121 S.δ0 u ^ 2 := by
      have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
      have := three_maximal_coordinates_estimate D S.wei_121 (u ∘ σ) (fun i => wed_100 _) (by rw [quadruple_norm_perm]; exact h0)
        (by rw [quadruple_norm_perm]; exact h1) (by rw [quadruple_norm_perm]; exact h3)
      rw [hp, quadruple_norm_perm, valuation_invariant_comp_perm] at this
      exact lt_of_le_of_lt this (pow_lt_pow_left₀ blo_104 zero_le (by norm_num))
    have hsum : S.wei_121 (∏ i, u i) ^ 2 / n746359 S.wei_121 u * S.wei_121 (witt_places + u (σ 0) / u (σ 1) * NaturalMatrixEmbedding) ^ 7 <
        derivation_valuation_scale D S.wei_121 S.δ0 u ^ 2 := by
      have e : witt_places + u (σ 0) / u (σ 1) * NaturalMatrixEmbedding =
          (witt_places + u (σ 0) / u (σ 1) * NaturalMatrixEmbedding - exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)) * recursive_weight_bound D (u ∘ σ) / u (σ 1)) +
            exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)) * recursive_weight_bound D (u ∘ σ) / u (σ 1) := by ring
      rw [e]
      refine lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (pow_le_pow_left' (S.wei_121.map_add _ _) 7) zero_le) ?_
      rcases le_total (S.wei_121 (witt_places + u (σ 0) / u (σ 1) * NaturalMatrixEmbedding -
        exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)) * recursive_weight_bound D (u ∘ σ) / u (σ 1)))
        (S.wei_121 (exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)) * recursive_weight_bound D (u ∘ σ) / u (σ 1))) with h | h
      · rw [max_eq_right h]
        exact hY
      · rw [max_eq_left h]
        exact hX
    have hnA := (hB σ witt_places h_loc_17364).1 hI0
    rw [hQ σ h0, h_loc_4634, show derivation_valuation_scale D S.wei_121 S.δ0 u ^ 14 = (derivation_valuation_scale D S.wei_121 S.δ0 u ^ 2) ^ 7 by
      rw [← pow_mul]] at hnA
    have hQa : S.wei_121 (∏ i, u i) ^ 2 / n746359 S.wei_121 u * S.wei_121 witt_places ^ 7 = derivation_valuation_scale D S.wei_121 S.δ0 u ^ 2 :=
      le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp
        hnA.le) ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp hnA.ge)
    have h_ne_zero_535 : S.wei_121 witt_places ≠ 0 := by
      intro h
      rw [h, zero_pow (by norm_num), mul_zero] at hQa
      exact (pow_ne_zero _ h_loc_16021.ne') hQa.symm
    have hlt : S.wei_121 (witt_places + u (σ 0) / u (σ 1) * NaturalMatrixEmbedding) < S.wei_121 witt_places := by
      by_contra has_independent_restrictions
      refine (lt_irrefl (derivation_valuation_scale D S.wei_121 S.δ0 u ^ 2)) (lt_of_le_of_lt ?_ hsum)
      rw [← hQa]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left' (not_lt.mp has_independent_restrictions) 7) zero_le
    have hr : S.wei_121 (u (σ 0) / u (σ 1)) = 1 := by
      rw [map_div₀, h0, h1, div_self lie_103]
    have h_loc_16990 : S.wei_121 (u (σ 0) / u (σ 1) * NaturalMatrixEmbedding) = S.wei_121 witt_places := by
      have e : u (σ 0) / u (σ 1) * NaturalMatrixEmbedding = (witt_places + u (σ 0) / u (σ 1) * NaturalMatrixEmbedding) - witt_places := by ring
      rw [e, S.wei_121.map_sub_eq_of_lt_right hlt]
    have h_loc_19525 : S.wei_121 NaturalMatrixEmbedding = S.wei_121 witt_places := by
      rw [← h_loc_16990, map_mul, hr, one_mul]
    have h_loc_14671 : σ 1 ∈ I := by
      by_contra hb
      have hei_109 := (hB (σ * swap 0 1) NaturalMatrixEmbedding (by rw [Perm.coe_mul]; exact h_loc_3752)).2
        (by rw [frame_sub_ne_zero]; exact hb)
      rw [hQ (σ * swap 0 1) (by rw [frame_sub_ne_zero]; exact h1), h_loc_19525, hQa, h_loc_4634,
        show derivation_valuation_scale D S.wei_121 S.δ0 u ^ 14 = (derivation_valuation_scale D S.wei_121 S.δ0 u ^ 2) ^ 7 by rw [← pow_mul]] at hei_109
      exact lt_irrefl _ hei_109
    refine ⟨h_loc_14671, fun d => ?_⟩
    have h_le_4113 := (hR σ witt_places h_loc_17364 hI0).1 d
    have h_loc_25128 := (hR (σ * swap 0 1) NaturalMatrixEmbedding (by rw [Perm.coe_mul]; exact h_loc_3752)
      (by rw [frame_sub_ne_zero]; exact h_loc_14671)).1 d
    rw [frame_sub_ne_zero] at h_loc_25128
    have hu0 := wed_100 (σ 0)
    have hu1 := wed_100 (σ 1)
    have h_mem_1963 : (∏ i, u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => wed_100 i
    have h_ne_zero_638 : witt_places ≠ 0 := fun h => h_ne_zero_535 (by rw [h, map_zero])
    have h_ne_zero_645 : NaturalMatrixEmbedding ≠ 0 := fun h => h_ne_zero_535 (by rw [← h_loc_19525, h, map_zero])
    have specialize_integer_variables : (∏ i, u i) ^ 2 * witt_places ^ 7 / u (σ 0) +
        (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * NaturalMatrixEmbedding ^ 7 / u (σ 1)) =
        (∏ i, u i) ^ 2 * (witt_places ^ 7 + (u (σ 0) / u (σ 1) * NaturalMatrixEmbedding) ^ 7) / u (σ 0) := by
      field_simp
    have h_loc_8439 : S.wei_121 ((∏ i, u i) ^ 2 * witt_places ^ 7 / u (σ 0) +
        (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * NaturalMatrixEmbedding ^ 7 / u (σ 1))) <
        S.wei_121 ((∏ i, u i) ^ 2 * witt_places ^ 7 / u (σ 0)) := by
      rw [specialize_integer_variables, map_div₀, map_mul, map_div₀, map_mul, map_pow, map_pow, h0,
        mul_div_right_comm, mul_div_right_comm (S.wei_121 (∏ i, u i) ^ 2)]
      refine mul_lt_mul_of_pos_left ?_ hc0
      refine lt_of_le_of_lt (valuation_add_seventh_powers_le S.wei_121 _ _ h_loc_16990) ?_
      rw [pow_succ' (S.wei_121 witt_places) 6]
      exact mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ h_ne_zero_535))
    have h_diff_64 := directional_lt_of_base_lt_7 S h_loc_8439 d
    have h_le_3771 : S.w d ((u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * NaturalMatrixEmbedding ^ 7 / u (σ 1))) =
        S.w d ((∏ i, u i) ^ 2 * witt_places ^ 7 / u (σ 0)) := by
      have e : (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * NaturalMatrixEmbedding ^ 7 / u (σ 1)) =
          ((∏ i, u i) ^ 2 * witt_places ^ 7 / u (σ 0) +
            (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * NaturalMatrixEmbedding ^ 7 / u (σ 1))) -
          (∏ i, u i) ^ 2 * witt_places ^ 7 / u (σ 0) := by ring
      rw [e, (S.w d).map_sub_eq_of_lt_right h_diff_64]
    have hr0 : S.w d (u (σ 0) / u (σ 1)) ≠ 0 := (S.w d).ne_zero_iff.mpr (div_ne_zero hu0 hu1)
    have analytic_polynomial_condition_of_special_linear : S.w d ((∏ i, u i) ^ 2 * NaturalMatrixEmbedding ^ 7 / u (σ 1)) ≠ 0 := (S.w d).ne_zero_iff.mpr
      (div_ne_zero (mul_ne_zero (pow_ne_zero _ h_mem_1963) (pow_ne_zero _ h_ne_zero_645)) hu1)
    have ho := congrArg sum_109 h_le_3771
    rw [map_mul, sum_compl_coordinates_mul_2 (by rw [map_pow]; exact pow_ne_zero _ hr0) analytic_polynomial_condition_of_special_linear, h_loc_25128, h_le_4113,
      map_pow, order_nat_pow hr0] at ho
    omega
  obtain ⟨k, h_mem_1724⟩ := hI
  have h_loc_21313 : S.wei_121 (u k) = n746359 S.wei_121 u := by
    by_contra h
    exact h_loc_18716 k (lt_of_le_of_ne (hle k) h) h_mem_1724
  have bounded_field_representation_one : ∀ a, S.wei_121 (u a) = n746359 S.wei_121 u → ∃ c : K,
      S.wei_121 (u k / u a - algebraMap K F c) < 1 := by
    intro a ha
    by_cases hka : k = a
    · refine ⟨1, ?_⟩
      rw [hka, div_self (wed_100 a), map_one, sub_self, map_zero]
      exact zero_lt_one
    obtain ⟨x, y, hxy, hxk, hxa, hyk, hya⟩ := exists_two_other_indices k a hka
    obtain ⟨c', h_arg_4873, h_arg_6326, hc'⟩ : ∃ c', c' ≠ k ∧ c' ≠ a ∧ S.wei_121 (u c') = n746359 S.wei_121 u := by
      by_cases hx : S.wei_121 (u x) = n746359 S.wei_121 u
      · exact ⟨x, hxk, hxa, hx⟩
      · exact ⟨y, hyk, hya, smooth_presentation_coordinate hS x y hxy (lt_of_le_of_ne (hle x) hx)⟩
    obtain ⟨σ, e0, e1, spe_100⟩ := exists_perm_of_three_distinct k a c' hka (Ne.symm h_arg_4873) (Ne.symm h_arg_6326)
    have hp := h_loc_7251 σ (by rw [e0]; exact h_loc_21313) (by rw [e1]; exact ha) (by rw [spe_100]; exact hc')
      (by rw [e0]; exact h_mem_1724)
    rw [e0, e1] at hp
    have h_le_3549 : ∀ d, S.w d (u k / u a) ≤ 1 := fun d =>
      le_one_of_coordinate_signs ((S.w d).ne_zero_iff.mpr (div_ne_zero (wed_100 k) (wed_100 a)))
        (by rw [S.size, map_div₀, h_loc_21313, ha, div_self lie_103]; exact log_weight_nonpos one_ne_zero le_rfl)
        (hp.2 d)
    exact S.regular _ h_le_3549
  obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
  by_cases hj : S.wei_121 (u j) = n746359 S.wei_121 u
  · obtain ⟨ci, hci⟩ := bounded_field_representation_one i hi
    obtain ⟨exists_alg_equiv_of_fixed_values, hcj⟩ := bounded_field_representation_one j hj
    apply hc (ci / exists_alg_equiv_of_fixed_values)
    have hx : S.wei_121 (u k / u j) = 1 := by rw [map_div₀, h_loc_21313, hj, div_self lie_103]
    have hy : S.wei_121 (u k / u i) = 1 := by rw [map_div₀, h_loc_21313, hi, div_self lie_103]
    have := valuation_div_sub_div_lt_one S.wei_121 hy hx hci hcj
    have e : u k / u i / (u k / u j) = u j / u i := by
      have := wed_100 i
      have := wed_100 j
      have := wed_100 k
      field_simp
    rw [map_div₀ (algebraMap K F), ← e]
    exact this
  · apply hc 0
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.wei_121.ne_zero_iff.mpr (wed_100 i))),
      hi]
    exact lt_of_le_of_ne (hle j) hj

theorem smooth_presentation_index_comparison {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I)
    (hI : I.Nonempty) (hz : ¬ exists_transformed_value_lt_threshold D S.wei_121 u)
    (hB : ∀ (σ : Perm (Fin 4)) E, valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ σ) E →
      (σ 0 ∈ I → exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ σ) E = arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u) ∧
        (σ 0 ∉ I → exists_fixed_tripotent_of_idempotent S.wei_121 (u ∘ σ) E < arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u))
    (hR : ∀ (σ : Perm (Fin 4)) E, valuation_constraint D S.wei_121 S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
      (∀ d, sum_109 (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
        ∃ c : K, S.wei_121 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
          S.wei_121 ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)))
    (hP : ∀ i j, pp D S.wei_121 u i j = f670928 D S.wei_121 u → ∀ d, 0 ≤ sum_109 (pp D (S.w d) u i j))
    (hK : ∀ σ : Perm (Fin 4), S.wei_121 (u (σ 0)) = n746359 S.wei_121 u → S.wei_121 (u (σ 1)) = n746359 S.wei_121 u →
      S.wei_121 (u (σ 3)) = n746359 S.wei_121 u →
      S.wei_121 ((∏ i, u i) ^ 2 * (transfer_derivation_bounds D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0) * transfer_derivation_bounds D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
        exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)) * recursive_weight_bound D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
        S.wei_121 2 ^ 49 * arithmetic_compatibility_of_three_comparisons D S.wei_121 S.δ0 u) (blo_104 : derivation_valuation_scale D S.wei_121 S.δ0 u ≤ f670928 D S.wei_121 u) : False := by
  have hM : directional_coordinate_condition u S q0 I := ⟨hz, hB, hR, hP, hK, blo_104⟩
  obtain ⟨C⟩ := smooth_presentation_max_bound hS hM
  have hsq := smooth_presentation_max_case hS hM C
  by_cases hg : S.wei_121 (recursive_weight_bound D u) ^ 28 * S.wei_121 (∏ i, u i) ^ 4 < exists_polynomial_of_unit_derivative D S.wei_121 u ∨ recursive_weight_bound D u = 0
  · exact smooth_presentation_index_bound hS hI hM C hg
  rw [not_or] at hg
  have hx : (∏ i, u i) * recursive_weight_bound D u ^ 7 ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hS.2.1.ne i) (pow_ne_zero _ hg.2)
  have hg' : ¬ S.wei_121 (recursive_weight_bound D u) ^ 28 * S.wei_121 (∏ i, u i) ^ 4 < exists_polynomial_of_unit_derivative D S.wei_121 u := hg.1
  obtain ⟨d, hd⟩ := smooth_presentation_element_bound hS hx 4 (by norm_num)
  have hd' : 4 * sum_109 (n746359 (S.w d) u) < sum_109 (S.w d ((∏ i, u i) * recursive_weight_bound D u ^ 7)) := by
    exact_mod_cast hd
  exact smooth_presentation_max_power_bound hS hM C hg' hsq d hd' (smooth_presentation_max_estimate hS hM C hg' hsq d hd')


theorem smooth_presentation_index_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DirectionalValuationData 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : SmoothHomogeneousPresentation u S q0 q I)
    (hI : I.Nonempty) (hz : ¬ exists_transformed_value_lt_threshold D S.wei_121 u) : False := by
  have hB := fun σ E hE => smooth_presentation_perm hS σ E hE
  have hR := fun σ E hE hk => smooth_presentation_permutation hS σ E hE hk
  have hP := fun i j h d => smooth_presentation_pair_estimate hS i j h d
  have hK := fun σ h0 h1 h3 => smooth_presentation_zero_case hS hz σ h0 h1 h3
  rcases lt_or_ge (f670928 D S.wei_121 u) (derivation_valuation_scale D S.wei_121 S.δ0 u) with blo_104 | blo_104
  · exact smooth_presentation_index_case hS hI hz hB hR hP hK blo_104
  · exact smooth_presentation_index_comparison hS hI hz hB hR hP hK blo_104

theorem finite_condition_of_local (hL : Loc) : homogeneous_presentation_condition := by
  intro K F _ _ _ _ _ D u hs S q0 q hb eq_zero_of_rat_mul_integral hf I hT hM hE i hi
  have hS : SmoothHomogeneousPresentation u S q0 q I := ⟨hL, hs, hb, eq_zero_of_rat_mul_integral, hf, hT, hM, hE⟩
  have key : ∀ ρ : Perm (Fin 4), o153732 D S.wei_121 (u ∘ ρ) < f670928 D S.wei_121 u → ρ 0 ∈ I → ρ 1 ∈ I := by
    intro ρ hρ h0
    have := smooth_presentation_directional_bound (homogeneous_presentation_perm hS ρ) (by rwa [valuation_invariant_comp_perm]) (by simpa using h0)
    simpa using this
  set τ : Perm (Fin 4) := swap 1 i.succ with hτ
  have h_lt_6 : o153732 D S.wei_121 (u ∘ τ) < f670928 D S.wei_121 u := hi
  have coordinate_height_bound_one : o153732 D S.wei_121 (u ∘ ⇑(τ * swap (0 : Fin 4) 1)) < f670928 D S.wei_121 u := by
    have e : u ∘ ⇑(τ * swap (0 : Fin 4) 1) = (u ∘ ⇑τ) ∘ ⇑(swap (0 : Fin 4) 1) := rfl
    rw [e, pair_height_swap_first]
    exact h_lt_6
  have hz2 : o153732 D S.wei_121 (u ∘ ⇑(τ * four_coordinate_perm)) < f670928 D S.wei_121 u := by
    have e : u ∘ ⇑(τ * four_coordinate_perm) = (u ∘ τ) ∘ four_coordinate_perm := rfl
    rw [e, invariant_under_four_coordinate_perm]
    exact h_lt_6
  have hz3 : o153732 D S.wei_121 (u ∘ ⇑(τ * four_coordinate_perm * swap (0 : Fin 4) 1)) < f670928 D S.wei_121 u := by
    have e : u ∘ ⇑(τ * four_coordinate_perm * swap (0 : Fin 4) 1) =
        (u ∘ ⇑(τ * four_coordinate_perm)) ∘ ⇑(swap (0 : Fin 4) 1) := rfl
    rw [e, pair_height_swap_first]
    exact hz2
  have a := key τ h_lt_6
  have b := key _ coordinate_height_bound_one
  have c := key _ hz2
  have d := key _ hz3
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right] at b c d
  have p0 : four_coordinate_perm 0 = 2 := by decide
  have p1 : four_coordinate_perm 1 = 3 := by decide
  rw [p0, p1] at c d
  exact ⟨⟨a, b⟩, ⟨c, d⟩⟩

theorem valuation_condition_of_local (hL : Loc) : directional_valuation_condition := by
  intro K F _ _ _ _ _ D u hs S q0 q hb eq_zero_of_rat_mul_integral hf I hI hT hM hE
  by_contra hz
  exact smooth_presentation_index_estimate ⟨hL, hs, hb, eq_zero_of_rat_mul_integral, hf, hT, hM, hE⟩ hI hz

end valuation_extension_condition_holds_8

theorem valuation_extension_condition_holds_8 : valuation_extension_condition_210 := by
  intro hL
  exact valuation_extension_condition_holds_8.directional_valuation_bound_of_top (valuation_extension_condition_holds_8.valuation_condition_of_local hL) (valuation_extension_condition_holds_8.finite_condition_of_local hL)

end w_arith.LevelSeven_1
