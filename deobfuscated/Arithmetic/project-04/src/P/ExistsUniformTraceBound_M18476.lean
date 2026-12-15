import P.BombieriLangHeightConjectureHolds_M88644
import P.ExistsChartForParameterFiber_M91011

noncomputable section

namespace w_arith.HeightTransfer_1.complex_coordinate_relation_1

open MvPolynomial NumberField Height AbcStatement_1 V.EffectiveForm_1 Module Classical

variable {K : Type} [Field K] {M : ℕ} (x : Fin (M + 1) → K)

def filtration_polynomial_data {R : Type} [One R] (y : Fin (M + 1) → R) (b : Fin (M + 1)) : R := if x b = 0 then 1 else y b

def map_coefficients_of_algebra_compatibility : MvPolynomial (Fin (M + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin (M + 1)) ℤ :=
  aeval fun b => if x b = 0 then 0 else X b

variable {x}

theorem filtration_coordinate_of_ne_zero {R : Type} [One R] (y : Fin (M + 1) → R) {b : Fin (M + 1)} (h : x b ≠ 0) : filtration_polynomial_data x y b = y b :=
  if_neg h

theorem filtration_polynomial_eq_one_of_zero {R : Type} [One R] (y : Fin (M + 1) → R) {b : Fin (M + 1)} (h : x b = 0) : filtration_polynomial_data x y b = 1 :=
  if_pos h

theorem filtration_polynomial_ne_zero (b : Fin (M + 1)) : filtration_polynomial_data x x b ≠ 0 := by
  unfold filtration_polynomial_data
  split_ifs with h
  exacts [one_ne_zero, h]

theorem filtration_polynomial_data_eq_coordinate (hx : x 0 = 1) (b : Fin (M + 1)) :
    ∃ c, x c ≠ 0 ∧ ∀ (R : Type) [One R] (y : Fin (M + 1) → R), y 0 = 1 → filtration_polynomial_data x y b = y c := by
  by_cases h : x b = 0
  · exact ⟨0, hx ▸ one_ne_zero, fun _ _ y hy => (filtration_polynomial_eq_one_of_zero y h).trans hy.symm⟩
  · exact ⟨b, h, fun _ _ y _ => filtration_coordinate_of_ne_zero y h⟩

theorem aeval_support_substitution {R : Type} [CommRing R] {y z : Fin (M + 1) → R} (h : ∀ b, x b = 0 → y b = 0)
    (hz : ∀ b, x b ≠ 0 → z b = y b) (p : MvPolynomial (Fin (M + 1)) ℤ) : aeval z (map_coefficients_of_algebra_compatibility x p) = aeval y p := by
  rw [map_coefficients_of_algebra_compatibility, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext b
  split_ifs with hb
  · rw [map_zero, h b hb]
  · rw [aeval_X, hz b hb]

theorem aeval_map_coefficients {R : Type} [CommRing R] {y : Fin (M + 1) → R} (h : ∀ b, x b = 0 → y b = 0)
    (p : MvPolynomial (Fin (M + 1)) ℤ) : aeval (filtration_polynomial_data x y) (map_coefficients_of_algebra_compatibility x p) = aeval y p :=
  aeval_support_substitution h (fun _ hb => filtration_coordinate_of_ne_zero y hb) p

theorem map_coefficients_is_homogeneous {p : MvPolynomial (Fin (M + 1)) ℤ} {e : ℕ} (h : p.IsHomogeneous e) :
    (map_coefficients_of_algebra_compatibility x p).IsHomogeneous e := by
  have := h.aeval (n := 1) (fun b => if x b = 0 then (0 : MvPolynomial (Fin (M + 1)) ℤ) else X b) fun b => by
    split_ifs
    exacts [isHomogeneous_zero _ _ _, isHomogeneous_X _ _]
  rwa [one_mul] at this

theorem exists_uniform_eval_bound {p : MvPolynomial (Fin (M + 1)) ℤ} {g : ℕ} (h : Bounded_1 g p) : Bounded_1 (g + g * 1) (map_coefficients_of_algebra_compatibility x p) :=
  (bombieri_lang_height_conjecture_holds_1 _ _ g 1 p 0).2.2.2.2.2.2.2.2.2.2.2.1 h _ fun b => by
    split_ifs
    exacts [(bombieri_lang_height_conjecture_holds_1 _ Unit 1 1 0 0).2.1, (bombieri_lang_height_conjecture_holds_1 _ Unit 1 1 0 0).2.2.1 b]

variable {F : Type} [Field F] {y : Fin (M + 1) → F}

theorem jacobian_power_relation_specialization (h : Specialises_1 x y) (b : Fin (M + 1)) (hb : x b = 0) : y b = 0 := by
  simpa using h (X b) (by simpa using hb)

theorem period_jacobian_relation (h : Specialises_1 x y) (hx : x 0 = 1) : y 0 = 1 := by
  have := h (X 0 - 1) (by simp [hx])
  simpa [sub_eq_zero] using this

theorem derivation_minor_specialises (h : Specialises_1 x y) : Specialises_1 (filtration_polynomial_data x x) (filtration_polynomial_data x y) := fun f hf => by
  have key : ∀ (R : Type) [CommRing R] (z : Fin (M + 1) → R),
      aeval z (aeval (filtration_polynomial_data x (X : _ → MvPolynomial (Fin (M + 1)) ℤ)) f) = aeval (filtration_polynomial_data x z) f := fun R _ z => by
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext b
    unfold filtration_polynomial_data
    split_ifs <;> simp
  rw [← key] at hf ⊢
  exact h _ hf

theorem log_height_filtration_data [NumberField F] (h₀ : ∀ b, x b = 0 → y b = 0) (hy : y 0 = 1) :
    logHeight (filtration_polynomial_data x y) = logHeight y := by
  refine le_antisymm ?_ ?_
  · have : filtration_polynomial_data x y = y ∘ fun b => if x b = 0 then 0 else b := funext fun b => by
      simp only [filtration_polynomial_data, Function.comp]
      split_ifs <;> simp [hy]
    rw [this]
    exact logHeight_comp_le _ _
  · have : y = Matrix.vecCons 0 (filtration_polynomial_data x y) ∘ fun b => if x b = 0 then 0 else b.succ := funext fun b => by
      simp only [Function.comp]
      split_ifs with hb
      · simp [h₀ b hb]
      · simp [filtration_coordinate_of_ne_zero y hb]
    calc logHeight y = _ := congrArg logHeight this
      _ ≤ _ := logHeight_comp_le _ _
      _ = _ := logHeight_cons_zero _

theorem exists_lt_filtration_valuation_iff {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (hx : x 0 = 1)
    (h₀ : ∀ b, x b = 0 → y b = 0) (hy : y 0 = 1) (a : Γ) (e : ℕ) :
    (∃ b, a < v (filtration_polynomial_data x y b) ^ e) ↔ ∃ b, a < v (y b) ^ e := by
  refine ⟨fun ⟨b, hb⟩ => ?_, fun ⟨b, hb⟩ => ⟨b, hb.trans_le (pow_le_pow_left' ?_ e)⟩⟩
  · obtain ⟨c, -, hc⟩ := filtration_polynomial_data_eq_coordinate hx b
    exact ⟨c, by rwa [hc F y hy] at hb⟩
  · by_cases h : x b = 0
    · simp [h₀ b h]
    · rw [filtration_coordinate_of_ne_zero y h]

abbrev exi_114 [CharZero K] (hx : x 0 = 1) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) {n r : ℕ}
    (D : Basis (Fin n) K (Derivation ℚ K K)) {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ}
    (hB : ∀ j, (B j).IsHomogeneous (e j)) (ne : ∃ j, aeval x (B j) ≠ 0) : Pair where
  K := K
  M := M
  x := filtration_polynomial_data x x
  x_zero := (filtration_coordinate_of_ne_zero x (hx ▸ one_ne_zero)).trans hx
  x_ne := filtration_polynomial_ne_zero
  integral_comparison_eq := by
    refine top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))
    rintro _ ⟨b, rfl⟩
    by_cases h : x b = 0
    · rw [h]
      exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨b, filtration_coordinate_of_ne_zero x h⟩
  n := n
  aev_100 := D
  r := r
  g j := map_coefficients_of_algebra_compatibility x (B j)
  deg := e
  homogeneous j := map_coefficients_is_homogeneous (hB j)
  proper := ne.imp fun j hj => by rwa [aeval_map_coefficients fun _ h => h]

theorem exists_chart_for_parameter_fiber (hx : x 0 = 1) (O : ValuationSubring K) (b : Fin (M + 1)) (h : ∀ i, filtration_polynomial_data x x i / filtration_polynomial_data x x b ∈ O) :
    ∃ c, x c ≠ 0 ∧ filtration_polynomial_data x x b = x c ∧ (∀ i, x i / x c ∈ O) ∧
      ∀ p, aeval (fun i => filtration_polynomial_data x x i / filtration_polynomial_data x x b) (map_coefficients_of_algebra_compatibility x p) = aeval (fun i => x i / x c) p := by
  obtain ⟨c, hc, e⟩ := filtration_polynomial_data_eq_coordinate hx b
  replace e := e K x hx
  refine ⟨c, hc, e, fun i => ?_, aeval_support_substitution (fun i hi => by rw [hi, zero_div]) fun i hi => by rw [filtration_coordinate_of_ne_zero x hi, e]⟩
  by_cases hi : x i = 0
  · rw [hi, zero_div]
    exact zero_mem _
  · simpa only [filtration_coordinate_of_ne_zero x hi, e] using h i

end w_arith.HeightTransfer_1.complex_coordinate_relation_1
