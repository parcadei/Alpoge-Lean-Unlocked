import P.EquivariantRadialContraction_M86133

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds

namespace IntegralFieldExtension_1

open Module IntermediateFieldIndependence_2 IntermediateField Filter
open scoped Classical

section One

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (L : Bou_101)
include L

theorem neighborhood_condition_prod (P : Place_1 k F) : P.valuation_pow_degree_le_of_total_degree_le 1 = 0 := by
  simpa using L.field_algebra_condition k F P 1 one_ne_zero

theorem valuation_exponent_pow (P : Place_1 k F) {a : F} (ha : a ≠ 0) (c : ℕ) : P.valuation_pow_degree_le_of_total_degree_le (a ^ c) = c * P.valuation_pow_degree_le_of_total_degree_le a := by
  induction c with
  | zero => simp [neighborhood_condition_prod L P]
  | succ c ih =>
    rw [pow_succ, L.intermediate_field_polynomial_condition_holds_6 k F P _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem valuation_exponent_inv_3 (P : Place_1 k F) {a : F} (ha : a ≠ 0) : P.valuation_pow_degree_le_of_total_degree_le a⁻¹ = -P.valuation_pow_degree_le_of_total_degree_le a := by
  have h := L.intermediate_field_polynomial_condition_holds_6 k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, neighborhood_condition_prod L P] at h
  omega

theorem order_div_pow_1 (P : Place_1 k F) {f y : F} (hf : f ≠ 0) (hy : y ≠ 0) (c : ℕ) :
    P.valuation_pow_degree_le_of_total_degree_le (f / y ^ c) = P.valuation_pow_degree_le_of_total_degree_le f - c * P.valuation_pow_degree_le_of_total_degree_le y := by
  rw [div_eq_mul_inv, L.intermediate_field_polynomial_condition_holds_6 k F P _ _ hf (inv_ne_zero (pow_ne_zero _ hy)),
    valuation_exponent_inv_3 L P (pow_ne_zero _ hy), valuation_exponent_pow L P hy]
  ring

theorem holomorphic_order_eq_valuation_exponent {y : F} (hy : y ≠ 0) (P : Place_1 k F) : hol_100 k y P = P.valuation_pow_degree_le_of_total_degree_le y := by
  have h : (Function.support fun P : Place_1 k F => P.valuation_pow_degree_le_of_total_degree_le y).Finite := L.algebraic_relation k F y hy
  unfold hol_100 CartierDivisor.witt_vector_of_family
  simp only [h, ↓reduceDIte]
  rfl

omit L

def element_cartier_divisor (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (y : F) (c : ℕ) : CartierDivisor k F :=
  (c : ℤ) • (hol_100 k y).mapRange (fun n => max 0 (-n)) (by simp)

omit [IsCurveFunctionField k F] in
theorem cartier_coefficient_eq_max (y : F) (c : ℕ) (P : Place_1 k F) :
    element_cartier_divisor k y c P = c * max 0 (-(hol_100 k y P)) := by
  simp [element_cartier_divisor]

omit [IsCurveFunctionField k F] in
theorem rank_eq_divisor_degree (y : F) (c : ℕ) : (element_cartier_divisor k y c).finrank_adjoin_le_card_of_galois_labels = c * (hol_100 k y).divisor_degree_1 := by
  unfold element_cartier_divisor CartierDivisor.finrank_adjoin_le_card_of_galois_labels CartierDivisor.divisor_degree_1
  rw [Finsupp.sum_smul_index (by simp), Finsupp.sum_mapRange_index (by simp), Finsupp.mul_sum]

include L

theorem mem_cartier_space_iff_local {y : F} (hy : y ≠ 0) (c : ℕ) (f : F) : f ∈ galois_double_theta_translate k (element_cartier_divisor k y c) ↔
    ∀ P : Place_1 k F, (y ∈ P.R → f ∈ P.R) ∧ (y ∉ P.R → f / y ^ c ∈ P.R) := by
  rw [L.algebraic_extension_condition_1 k F]
  refine forall_congr' fun P => ?_
  rw [cartier_coefficient_eq_max, holomorphic_order_eq_valuation_exponent L hy, L.field_algebra_condition_4 k F P y, L.field_algebra_condition_4 k F P f, L.field_algebra_condition_4 k F P (f / y ^ c)]
  simp only [Place_1.finrank_le_sum_local_contributions, hy, false_or]
  by_cases hf : f = 0
  · simp [hf]
  have hq : f / y ^ c ≠ 0 := div_ne_zero hf (pow_ne_zero _ hy)
  simp only [hf, hq, false_or, order_div_pow_1 L P hf hy]
  rcases le_or_gt 0 (P.valuation_pow_degree_le_of_total_degree_le y) with h | h
  · rw [max_eq_left (by omega)]
    simp [h]
  · rw [max_eq_right (by omega)]
    have h' : ¬ 0 ≤ P.valuation_pow_degree_le_of_total_degree_le y := by omega
    simp only [h', false_imp_iff, true_and, not_false_eq_true, forall_const]
    constructor <;> intro h2 <;> linarith

theorem finrank_divisor_space_le {y : F} (hy : ∀ c : k, y ≠ algebraMap k F c) (c : ℕ) :
    (finrank k (galois_double_theta_translate k (element_cartier_divisor k y c)) : ℤ) ≤ c * finrank k⟮y⟯ F + 1 := by
  obtain ⟨_, hp⟩ := L.divisor_degree_1 k F y hy
  have h := L.field_algebra_condition_13 k F (element_cartier_divisor k y c) (by rw [rank_eq_divisor_degree, hp]; positivity)
  rwa [rank_eq_divisor_degree, hp] at h

theorem le_finrank_divisor_space {y : F} (hy : ∀ c : k, y ≠ algebraMap k F c) (c : ℕ) :
    (c * finrank k⟮y⟯ F : ℤ) + 1 - prime_matrix_condition_of_siegel_geometry k F ≤ finrank k (galois_double_theta_translate k (element_cartier_divisor k y c)) := by
  obtain ⟨_, hp⟩ := L.divisor_degree_1 k F y hy
  obtain ⟨D, hD⟩ := L.continuous_polynomial_eq k F y hy
  have h := L.chart_compatibility k F ⟨y, D, hD⟩ (element_cartier_divisor k y c)
  rw [rank_eq_divisor_degree, hp] at h
  have h0 : (0 : ℤ) ≤ finrank k (galois_double_theta_translate k ((⟨y, D, hD⟩ : Frame k F).K - element_cartier_divisor k y c)) := by positivity
  linarith

omit L

theorem ne_const_of_span {y : F} {s : ℕ} (e : Fin s → F) (h : Submodule.span k⟮y⟯ (Set.range e) = ⊤) :
    ∀ c : k, y ≠ algebraMap k F c := by
  rintro c rfl
  have : Module.Finite k⟮algebraMap k F c⟯ F :=
    ⟨h ▸ Submodule.fg_span (Set.finite_range e)⟩
  have : FiniteDimensional k k⟮algebraMap k F c⟯ := adjoin.finiteDimensional isIntegral_algebraMap
  have : Module.Finite k F := Module.Finite.trans k⟮algebraMap k F c⟯ F
  obtain ⟨z, hz, _⟩ := IsCurveFunctionField.group_scheme_of_fiber_conditions (k := k) (F := F)
  exact hz (Algebra.IsAlgebraic.isAlgebraic z)

omit [IsCurveFunctionField k F] in
theorem finite_extension_tower_bound {y : F} {s : ℕ} (e : Fin s → F) (h : Submodule.span k⟮y⟯ (Set.range e) = ⊤) :
    finrank k⟮y⟯ F ≤ s := by
  have h1 := finrank_range_le_card (R := k⟮y⟯) e
  rw [Set.finrank, h, finrank_top, Fintype.card_fin] at h1
  exact h1

end One

section residue_polynomial_condition

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i}

theorem specialize_place_bounds [∀ i, Nonempty (Place_1 k (F i))] (hL : TwoPointTestFunction U φ Φ)
    (hQ : ∀ Q : ∀ i, Place_1 k (F i), IndependentTriple U Φ Q ∨ ∃ P : Place_1 k₀ F₀, tends_to_order U Φ Q P) {x f : F₀} {c : ℕ}
    (hf : ∀ P : Place_1 k₀ F₀, (x ∈ P.R → f ∈ P.R) ∧ (x ∉ P.R → f / x ^ c ∈ P.R)) :
    ∀ᶠ i in U, ∀ Q : Place_1 k (F i),
      (Φ i x ∈ Q.R → Φ i f ∈ Q.R) ∧ (Φ i x ∉ Q.R → Φ i f / Φ i x ^ c ∈ Q.R) := by
  refine eventually_forall_of_forall_eventually_1 U (fun i (Q : Place_1 k (F i)) =>
    (Φ i x ∈ Q.R → Φ i f ∈ Q.R) ∧ (Φ i x ∉ Q.R → Φ i f / Φ i x ^ c ∈ Q.R)) fun Q => ?_
  have hd : ∀ᶠ i in U, Φ i (f / x ^ c) = Φ i f / Φ i x ^ c := by
    filter_upwards [hL.hom.hol_100 f (x ^ c), hL.hom.pow x c] with i h1 h2
    rw [h1, h2]
  rcases hQ Q with hF | ⟨P, hP⟩
  · filter_upwards [hF f, hF (f / x ^ c), hd] with i h1 h2 h3
    exact ⟨fun _ => h1, fun _ => h3 ▸ h2⟩
  · by_cases hx : x ∈ P.R
    · filter_upwards [(hP f).mp ((hf P).1 hx), (hP x).mp hx] with i h1 h2
      exact ⟨fun _ => h1, fun h => absurd h2 h⟩
    · have hx' : ∀ᶠ i in U, Φ i x ∉ (Q i).R :=
        Ultrafilter.eventually_not.mpr fun h => hx ((hP x).mpr h)
      filter_upwards [(hP _).mp ((hf P).2 hx), hd, hx'] with i h1 h2 h3
      exact ⟨fun h => absurd h h3, fun _ => h2 ▸ h1⟩

end residue_polynomial_condition

end IntegralFieldExtension_1

open Module IntermediateFieldIndependence_2 IntermediateField Filter IntegralFieldExtension_1

theorem integral_submodule_criterion : subspace_degree_of_pairing_cone := by
  intro L _ hI hC hS I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL x hx
  have : ∀ i, Nonempty (Place_1 k (F i)) := fun i =>
    have := L.algebraic_field_condition_1 k (F i); Infinite.nonempty _
  obtain ⟨hfin, _⟩ := L.divisor_degree_1 k₀ F₀ x hx
  have height_linear_forms_le := hS I U k₀ F₀ k F φ Φ hL x _ (fun j => Module.finBasis k₀⟮x⟯ F₀ j)
    (by simp [Basis.span_eq])
  have hx0 : x ≠ 0 := fun h => hx 0 (by simp [h])
  have := L.field_algebra_condition_18 k₀ F₀ (element_cartier_divisor k₀ x (prime_matrix_condition_of_siegel_geometry k₀ F₀ + 1))
  let b := Module.finBasis k₀ (galois_double_theta_translate k₀ (element_cartier_divisor k₀ x (prime_matrix_condition_of_siegel_geometry k₀ F₀ + 1)))
  let f : Fin (finrank k₀ (galois_double_theta_translate k₀ (element_cartier_divisor k₀ x (prime_matrix_condition_of_siegel_geometry k₀ F₀ + 1)))) → F₀ := fun j => b j
  have hfi : LinearIndependent k₀ f := b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have h_exists_120 := fun j => (mem_cartier_space_iff_local L hx0 _ (f j)).mp (b j).2
  have exi_115 := eventually_all.mpr fun j => specialize_place_bounds U hL
    (fun Q => (hC I U k₀ F₀ k F φ Φ hL Q).1) (h_exists_120 j)
  have hind := hI I U k₀ F₀ k F φ Φ hL _ f hfi
  have hlo := le_finrank_divisor_space L hx (prime_matrix_condition_of_siegel_geometry k₀ F₀ + 1)
  filter_upwards [height_linear_forms_le, exi_115, hind] with i h1 h2 h3
  have hy := ne_const_of_span _ h1
  refine ⟨hy, ?_⟩
  have hle := finite_extension_tower_bound _ h1
  have hy0 : Φ i x ≠ 0 := fun h => hy 0 (by simp [h])
  have hyi := finrank_divisor_space_le L hy (prime_matrix_condition_of_siegel_geometry k₀ F₀ + 1)
  have := L.field_algebra_condition_18 k (F i) (element_cartier_divisor k (Φ i x) (prime_matrix_condition_of_siegel_geometry k₀ F₀ + 1))
  have hmem : ∀ j, Φ i (f j) ∈ galois_double_theta_translate k (element_cartier_divisor k (Φ i x) (prime_matrix_condition_of_siegel_geometry k₀ F₀ + 1)) := fun j =>
    (mem_cartier_space_iff_local L hy0 _ _).mpr (h2 j)
  have hm := LinearIndependent.fintype_card_le_finrank
    (b := fun j => (⟨Φ i (f j), hmem j⟩ : galois_double_theta_translate k (element_cartier_divisor k (Φ i x) (prime_matrix_condition_of_siegel_geometry k₀ F₀ + 1))))
    (LinearIndependent.of_comp (Submodule.subtype _) h3)
  rw [Fintype.card_fin] at hm
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hlt' : (finrank k⟮Φ i x⟯ (F i) : ℤ) + 1 ≤ finrank k₀⟮x⟯ F₀ := by exact_mod_cast hlt
  have hm' : (finrank k₀ (galois_double_theta_translate k₀ (element_cartier_divisor k₀ x (prime_matrix_condition_of_siegel_geometry k₀ F₀ + 1))) : ℤ) ≤
      finrank k (galois_double_theta_translate k (element_cartier_divisor k (Φ i x) (prime_matrix_condition_of_siegel_geometry k₀ F₀ + 1))) := by exact_mod_cast hm
  push_cast at hlo hyi
  have hg : (0 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry k₀ F₀ := by positivity
  nlinarith

end w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds
