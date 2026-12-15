import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.InvariantSiegelFamily_M40294

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1

namespace valuation_integrality_holds

theorem alg_111 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (bombieri_lang_height_conjecture_holds_1 (Option τ) Empty g g' H 0).1 h hb, he⟩

theorem system_condition_mono {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : polynomial_direction_condition_1 g z) : polynomial_direction_condition_1 g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => alg_111 h (hw l), hgen⟩

theorem direction_condition_of_siegel_invariance {d s : ℕ} (X : CharZeroCoordinateData d) (hy : X.Inv_100 s X.y) : polynomial_direction_condition_1 s X.τ := by
  have hinj : Function.Injective X.T := fun i j h =>
    X.basis.1.injective (show X.y (X.T i) = X.y (X.T j) by rw [h])
  have hT := Fintype.card_le_of_injective X.T hinj
  simp only [Fintype.card_fin] at hT
  exact ⟨X.basis.1, hT.trans hy.1, d + 2, hy.1, X.y, hy.2, X.top⟩

theorem derivation_height_eq_div {K : Type} [Field K] [CharZero K] {n : ℕ} (D : Fin n → Derivation ℚ K K)
    (u : Fin n → K) :
    derivation_height D u = exists_section_derivative_matrix D u / ∏ i, u i := by
  unfold derivation_height exists_section_derivative_matrix
  have h : (Matrix.of fun a i => D a (u i) / u i) =
      Matrix.of fun a i => (u i)⁻¹ * Matrix.transpose (Matrix.of fun i j => D j (u i)) a i := by
    ext a i
    simp [div_eq_inv_mul]
  rw [h, Matrix.det_mul_row, Matrix.det_transpose, Finset.prod_inv_distrib, div_eq_mul_inv,
    mul_comm]

theorem derivative_matrix_valuation_eq {K : Type} [Field K] [CharZero K] {n : ℕ} (O : ValuationSubring K)
    (D : Fin n → Derivation ℚ K K) {u : Fin n → K} (hu : ∀ i, O.valuation (u i) = 1) :
    O.valuation (derivation_height D u) = O.valuation (exists_section_derivative_matrix D u) := by
  rw [derivation_height_eq_div, map_div₀, map_prod]
  simp [hu]

theorem integral_derivation_section {K : Type} [Field K] [CharZero K] {n : ℕ} (O : ValuationSubring K)
    (D : Fin n → Derivation ℚ K K) {u : Fin n → K} (hD : ∀ j, ∀ x ∈ O, D j x ∈ O)
    (hu : ∀ l, u l ∈ O) : exists_section_derivative_matrix D u ∈ O := by
  let M : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨D j (u i), hD j _ (hu i)⟩
  have h : exists_section_derivative_matrix D u = O.subtype M.det := by
    rw [RingHom.map_det]
    rfl
  rw [h]
  exact M.det.2

theorem valuation_eq_one_of_off_boundary {K : Type} [Field K] (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h1 : x ∈ O) (h2 : x⁻¹ ∈ O) : O.valuation x = 1 := by
  have ha := (O.valuation_le_one_iff x).2 h1
  have hb := (O.valuation_le_one_iff x⁻¹).2 h2
  refine le_antisymm ha (not_lt.1 fun hlt => ?_)
  have h : O.valuation x * O.valuation x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have h' : O.valuation x * O.valuation x⁻¹ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' hb) hlt
  rw [h] at h'
  exact lt_irrefl _ h'

theorem bounded_var_pow {σ : Type} (i : σ) {m g : ℕ} (h : m ≤ g) :
    Bounded_1 g (MvPolynomial.X i ^ m : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ Empty (m * 1) g (MvPolynomial.X i ^ m) 0).1 (by omega)
    ((bombieri_lang_height_conjecture_holds_1 σ Empty 1 1 (MvPolynomial.X i) 0).2.2.2.2.2.2.2.1
      ((bombieri_lang_height_conjecture_holds_1 σ Empty 1 1 0 0).2.2.1 i) m)

theorem bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (MvPolynomial.C 1 : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ Empty g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])

end valuation_integrality_holds

open valuation_integrality_holds in
theorem valuation_integrality_holds : valuation_integrality_condition_6 := by
  intro h_finite_24 hSC G G' hG hS hRb hSt s d m X b O u hy hm hb hO hu hunit hω
  have hlo_168 := hG.1
  have height_linear_forms_le : ∀ k, s ≤ G^[k] s := fun k => hlo_168.le_iterate_of_growth k s
  have hn : X.n ≤ s := hu.1
  have hcard : ∀ k, Fintype.card (Fin X.n) ≤ G^[k] s := fun k => by
    rw [Fintype.card_fin]; exact hn.trans (height_linear_forms_le k)
  have h_ne_zero_968 : exists_section_derivative_matrix (⇑X.D) u ≠ 0 := fun h => hω (by rw [derivation_height_eq_div, h, zero_div])
  obtain ⟨hind, D, h_le_2598, hchain⟩ := (h_finite_24 X.K X.n (⇑X.D) u).2 h_ne_zero_968
  have h_loc_12675 := (h_finite_24 X.K X.n D u).1 h_le_2598
  obtain ⟨h_arg_6599, trace_bound_of_entry_bounds⟩ := hRb s X.K X.n X.τ u (direction_condition_of_siegel_invariance X hy) hind hu.2
  let E₀ : FinitelyIndexedField := ⟨X.K, Fin X.n, X.τ, X.basis.1⟩
  have h_mem_1466 := hS.1
  have h_loc_13567 := hS.2.1
  have h_loc_18705 := hS.2.2.2.2.2.2.2.1
  have hτ : ∀ {k k' : ℕ} {x : X.K}, k ≤ k' → Alg_102 (G^[k] s) X.τ x →
      Alg_102 (G^[k'] s) X.τ x :=
    fun hk hx => alg_111 (hlo_168.iterate_le_size_add_mul hk le_rfl) hx
  have hU : ∀ {k k' : ℕ} {x : X.K}, k ≤ k' → Alg_102 (G^[k] s) u x → Alg_102 (G^[k'] s) u x :=
    fun hk hx => alg_111 (hlo_168.iterate_le_size_add_mul hk le_rfl) hx
  have h_loc_19694 : ∀ {k : ℕ} {x : X.K}, Alg_102 (G^[k] s) X.τ x → Alg_102 (G^[k + 1] s) u x := by
    intro k x hx; rw [Function.iterate_succ_apply']; exact (trace_bound_of_entry_bounds _ (height_linear_forms_le k) x).1 hx
  have toT : ∀ {k : ℕ} {x : X.K}, Alg_102 (G^[k] s) u x → Alg_102 (G^[k + 1] s) X.τ x := by
    intro k x hx; rw [Function.iterate_succ_apply']; exact (trace_bound_of_entry_bounds _ (height_linear_forms_le k) x).2 hx
  have h0 : ∀ {x : X.K}, Alg_102 s X.τ x → Alg_102 (G^[0] s) X.τ x := fun hx => hx
  have hconst : ∀ k : ℤ, k.natAbs ≤ 2 ^ s → Alg_102 (G^[1] s) X.τ (k : X.K) :=
    (h_mem_1466 E₀ s (X.y 0) (X.y 0) (hy.2 0) (hy.2 0)).2.2.2.2.2
  have bounded_field_representation_one : Alg_102 (G^[1] s) X.τ (1 : X.K) := by
    simpa using hconst 1 (by simp [Nat.one_le_two_pow])
  have h_loc_14607 : ∀ a i, Alg_102 (G^[2] s) X.τ (X.D a (u i)) := by
    intro a i
    have extended_function_family : E₀.Inv_100 (G^[1] s) fun l => X.D a (E₀.y l) := by
      refine ⟨hcard 1, hcard 1, fun l => ?_⟩
      change Alg_102 (G^[1] s) X.τ (X.D a (X.τ l))
      rw [show X.D a (X.τ l) = _ from X.dual a l]
      split_ifs
      · exact bounded_field_representation_one
      · simpa using hconst 0 (by simp)
    rw [Function.iterate_succ_apply']
    exact h_loc_18705 E₀ (G^[1] s) (X.D a) (u i) extended_function_family (hτ (k := 0) (by norm_num) (hu.2 i))
  have h_loc_11579 : ∀ i, Alg_102 (G^[1] s) X.τ (u i)⁻¹ := fun i =>
    (h_mem_1466 E₀ s (u i) (u i) (hu.2 i) (hu.2 i)).2.2.2.1
  have hentry : ∀ a i, Alg_102 (G^[3] s) X.τ (X.D a (u i) / u i) := by
    intro a i
    rw [div_eq_mul_inv, Function.iterate_succ_apply']
    exact (h_mem_1466 E₀ _ _ _ (h_loc_14607 a i) (hτ (by norm_num) (h_loc_11579 i))).2.1
  have h_loc_13950 : Alg_102 (G^[4] s) X.τ (derivation_height (⇑X.D) u) := by
    rw [Function.iterate_succ_apply']
    exact (h_loc_13567 E₀ (G^[3] s) (Fin X.n)).2 (Matrix.of fun a i => X.D a (u i) / u i) (hcard 3)
      fun a i => hentry a i
  have h_loc_17327 : ∀ a c, Alg_102 (G^[2] s) X.τ (X.y a - X.y c) := fun a c => by
    rw [sub_eq_add_neg, Function.iterate_succ_apply']
    exact (h_mem_1466 E₀ (G^[1] s) _ _ (hτ (k := 0) (k' := 1) (by norm_num) (hy.2 a))
      (show Alg_102 (G^[1] s) X.τ (-X.y c) from
        (h_mem_1466 E₀ s (X.y c) (X.y c) (hy.2 c) (hy.2 c)).2.2.1)).1
  have h_loc_4673 : ∀ a c, Alg_102 (G^[3] s) X.τ (X.y a - X.y c)⁻¹ := fun a c => by
    rw [Function.iterate_succ_apply']
    exact (h_mem_1466 E₀ _ _ _ (h_loc_17327 a c) (h_loc_17327 a c)).2.2.2.1
  set ω := derivation_height (⇑X.D) u with h_arg_13914
  have h_mem_865 : s ≤ G' s := hG.le (i := 0) le_rfl (by norm_num)
  by_cases h_mem_2233 : ∃ x ∈ O, Alg_102 (G (G^[7] s)) u x ∧ ∃ j, D j x ∉ O
  ·
    obtain ⟨x, h_loc_13692, hxs, j, hxj⟩ := h_mem_2233
    right; left
    rw [← Function.iterate_succ_apply' G 7 s] at hxs
    have h_loc_6446 : Alg_102 (G^[9] s) X.τ x := toT hxs
    obtain ⟨w, hw1, h_mem_1693, hws⟩ : ∃ w, O.valuation w = 1 ∧ D j w = D j x ∧
        Alg_102 (G^[10] s) X.τ w := by
      by_cases hx1 : O.valuation x = 1
      · exact ⟨x, hx1, rfl, hτ (by norm_num) h_loc_6446⟩
      · have h_lt_943 : O.valuation x < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff x).2 h_loc_13692) hx1
        refine ⟨1 + x, Valuation.map_one_add_of_lt _ h_lt_943, by simp, ?_⟩
        rw [Function.iterate_succ_apply']
        exact (h_mem_1466 E₀ _ 1 x (hτ (k := 1) (by norm_num) bounded_field_representation_one) h_loc_6446).1
    have h_loc_11524 : ∀ l, O.valuation (Function.update u j w l) = 1 := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using hw1
      · simpa [hl] using hunit l
    have h_loc_16857 : exists_section_derivative_matrix (⇑X.D) (Function.update u j w) = D j x * exists_section_derivative_matrix (⇑X.D) u := by
      rw [hchain (Function.update u j w), h_loc_12675 j w, h_mem_1693]
    have hne_103 : 1 < O.valuation (D j x) := by
      rw [← not_le, O.valuation_le_one_iff]
      exact hxj
    have hlt : O.valuation ω < O.valuation (derivation_height (⇑X.D) (Function.update u j w)) := by
      rw [h_arg_13914, derivative_matrix_valuation_eq O _ hunit, derivative_matrix_valuation_eq O _ h_loc_11524, h_loc_16857, map_mul]
      have hpos : 0 < O.valuation (exists_section_derivative_matrix (⇑X.D) u) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 h_ne_zero_968
      simpa using mul_lt_mul_of_pos_right hne_103 hpos
    refine ⟨Function.update u j w, ⟨hn.trans h_mem_865, fun l => ?_⟩, h_loc_11524, hlt⟩
    rcases eq_or_ne l j with rfl | hl
    · simpa using alg_111 (hG.le le_rfl (by norm_num)) hws
    · simpa [hl] using alg_111 h_mem_865 (hu.2 l)
  ·
    push Not at h_mem_2233
    by_cases hle : X.Le O m b u
    · exact Or.inl hle
    right; right
    have hlt : O.valuation ω ^ m < O.valuation b := not_le.1 (by simpa [CharZeroCoordinateData.Le] using hle)
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
      rintro rfl
      simp at hlt
    have h_loc_2699 : Alg_102 (G^[4] s) X.τ b := hτ (k := 0) (by norm_num) hb
    have h_le_5642 : 1 ≤ G^[4] s := by have := hlo_168.add_le_iterate_succ_of_le_iterate_2 4 s; omega
    have hc : Alg_102 (G^[5] s) X.τ (ω ^ m * b⁻¹) := by
      rw [Function.iterate_succ_apply']
      refine (h_loc_13567 E₀ (G^[4] s) (Fin 2)).1 ![ω, b] _ (fun l => by fin_cases l; exacts [h_loc_13950, h_loc_2699])
        ⟨MvPolynomial.X 0 ^ m, MvPolynomial.X 1 ^ 1, bounded_var_pow 0 (hm.trans (height_linear_forms_le 4)),
          bounded_var_pow 1 h_le_5642, by simpa using analytic_polynomial_condition_of_special_linear, ?_⟩
      simp
      field_simp
    have hl : Alg_102 (G^[5] s) X.τ (ω ^ m)⁻¹ := by
      rw [Function.iterate_succ_apply']
      refine (h_loc_13567 E₀ (G^[4] s) (Fin 1)).1 ![ω] _ (fun l => by fin_cases l; exact h_loc_13950)
        ⟨MvPolynomial.C 1, MvPolynomial.X 0 ^ m, bounded_of_variable_or_constant _, bounded_var_pow 0 (hm.trans (height_linear_forms_le 4)),
          by simpa using pow_ne_zero m hω, ?_⟩
      simp [hω]
    have hcU : Alg_102 (G^[7] s) u (ω ^ m * b⁻¹) := hU (by norm_num) (h_loc_19694 hc)
    have hcb : ω ^ m * b⁻¹ * b = ω ^ m := inv_mul_cancel_right₀ analytic_polynomial_condition_of_special_linear _
    have hvc : O.valuation (ω ^ m * b⁻¹) < 1 := by
      by_contra has_independent_restrictions
      push Not at has_independent_restrictions
      have h' := mul_le_mul_left has_independent_restrictions (O.valuation b)
      rw [one_mul, ← map_mul, hcb, map_pow] at h'
      exact absurd hlt (not_lt.2 h')
    have hc0 : ω ^ m * b⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero _ hω) (inv_ne_zero analytic_polynomial_condition_of_special_linear)
    have hOu : rationals_and_tuple_mem_valuation_subring O u := ⟨hO.1.1, fun l => (O.valuation_le_one_iff _).1 (hunit l).le⟩
    obtain ⟨O', height_ratio_le, h_loc_24513, hdom⟩ := hSt (G^[7] s) X.K O X.n u D (ω ^ m * b⁻¹)
      (system_condition_mono (show G s ≤ G^[7] s from hlo_168.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl) h_arg_6599)
      h_le_2598 hOu hc0 hcU hvc h_mem_2233
    have h_loc_23214 : ∀ {k : ℕ} {x : X.K}, k ≤ 7 → Alg_102 (G^[k] s) u x → x ∈ O → x ∈ O' :=
      fun hk hx h_loc_13692 => (hdom _ (hU hk hx)).1 h_loc_13692
    have h_loc_22346 : ∀ {k : ℕ} {x : X.K}, k ≤ 7 → Alg_102 (G^[k] s) u x →
        Alg_102 (G^[k] s) u x⁻¹ → O.valuation x = 1 → O'.valuation x = 1 := by
      intro k x hk hx hxi h1
      have hx0 : x ≠ 0 := by rintro rfl; simp at h1
      refine valuation_eq_one_of_off_boundary O' hx0 (h_loc_23214 hk hx ((O.valuation_le_one_iff _).1 h1.le))
        (h_loc_23214 hk hxi ((O.valuation_le_one_iff _).1 ?_))
      rw [map_inv₀, h1, inv_one]
    have hu' : ∀ i, O'.valuation (u i) = 1 := fun i =>
      h_loc_22346 (k := 2) (by norm_num) (hU (by norm_num) (h_loc_19694 (h0 (hu.2 i)))) (h_loc_19694 (h_loc_11579 i))
        (hunit i)
    have h_loc_17805 : X.Num_100 O' := by
      refine ⟨⟨fun q => by simpa using height_ratio_le.1 q, fun a => ?_⟩, fun a c hac => ?_⟩
      · exact h_loc_23214 (k := 1) (by norm_num) (h_loc_19694 (h0 (hy.2 a))) (hO.1.2 a)
      · exact h_loc_22346 (k := 4) (by norm_num) (hU (by norm_num) (h_loc_19694 (h_loc_17327 a c)))
          (h_loc_19694 (h_loc_4673 a c)) (hO.2 a c hac)
    have h_loc_20223 : rationals_and_tuple_mem_valuation_subring O' u := ⟨h_loc_17805.1.1, fun i => (O'.valuation_le_one_iff _).1 (hu' i).le⟩
    obtain ⟨I, hI⟩ := hSC X.K O' X.n u D hind h_le_2598 h_loc_20223 h_loc_24513
    refine ⟨O', (ω ^ m)⁻¹, ⟨u ∘ I, ⟨h_loc_20223.1, fun i => h_loc_20223.2 (I i)⟩,
      fun i => alg_111 h_mem_865 (hu.2 (I i)), hI⟩,
      alg_111 (hG.le le_rfl (by norm_num)) hl, ?_, ?_⟩
    · intro hbl
      have hc' := (hdom _ hcU).2 hvc
      have h1 : ω ^ m * b⁻¹ * (b * (ω ^ m)⁻¹) = 1 := by field_simp
      have h' := mul_le_of_le_one_right' (a := O'.valuation (ω ^ m * b⁻¹))
        ((O'.valuation_le_one_iff _).2 hbl)
      rw [← map_mul, h1, map_one] at h'
      exact lt_irrefl _ (lt_of_le_of_lt h' hc')
    · intro f hf
      obtain ⟨u'', h_arg_7023, h_loc_15971⟩ := hf O' height_ratio_le
      have hu'' := h_arg_7023 h_loc_17805
      have h_loc_5792 : O'.valuation (exists_section_derivative_matrix D u'') ≤ 1 := (O'.valuation_le_one_iff _).2
        (integral_derivation_section O' D h_loc_24513 fun l => (O'.valuation_le_one_iff _).1 (hu'' l).le)
      have hvol : O'.valuation (derivation_height (⇑X.D) u'') ≤ O'.valuation ω := by
        rw [derivative_matrix_valuation_eq O' _ hu'', hchain u'', map_mul, h_arg_13914, derivative_matrix_valuation_eq O' _ hu']
        exact mul_le_of_le_one_left' h_loc_5792
      have hf' : O'.valuation f ≤ O'.valuation ω ^ m :=
        le_trans (by simpa [CharZeroCoordinateData.Le] using h_loc_15971) (pow_le_pow_left' hvol m)
      rw [← O'.valuation_le_one_iff]
      by_contra hgt
      push Not at hgt
      have hpos : 0 < O'.valuation (ω ^ m) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hω)
      have h' := mul_lt_mul_of_pos_right hgt hpos
      rw [one_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hω), mul_one, map_pow] at h'
      exact absurd hf' (not_le.2 h')

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
