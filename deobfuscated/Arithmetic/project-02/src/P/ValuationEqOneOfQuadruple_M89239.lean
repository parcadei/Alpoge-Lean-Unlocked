module
public import P.WittLiftSubtractionCompatibility_M59692

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.WittLiftSubtractionCompatibility
open MvPolynomial

variable {E : Type} [Field E] (O : ValuationSubring E)

private lemma valuation_mul_sub_mul_le {γ : O.ValueGroup} {a b c d : E} (hac : O.valuation (a - c) ≤ γ)
    (noe_100 : O.valuation (b - d) ≤ γ) (hb : O.valuation b ≤ 1) (hc : O.valuation c ≤ 1) :
    O.valuation (a * b - c * d) ≤ γ := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  refine O.valuation.map_add_le ?_ ?_ <;> rw [map_mul]
  · simpa using mul_le_mul' hac hb
  · simpa using mul_le_mul' hc noe_100

private lemma mixed_difference_mul (a₁₁ a₁₀ h_arg_2163 h_arg_11375 b₁₁ h_arg_5830 h_arg_3856 h_arg_14407 : E) :
    a₁₁ * b₁₁ - a₁₀ * h_arg_5830 - h_arg_2163 * h_arg_3856 + h_arg_11375 * h_arg_14407 = (a₁₁ - a₁₀ - h_arg_2163 + h_arg_11375) * b₁₁ +
      (a₁₀ - h_arg_11375) * (b₁₁ - h_arg_5830) + (h_arg_2163 - h_arg_11375) * (b₁₁ - h_arg_3856) + h_arg_11375 * (b₁₁ - h_arg_5830 - h_arg_3856 + h_arg_14407) := by
  ring

private lemma valuation_matrix_entry_bound {γ γ' : O.ValueGroup} {m a b c d b₁₁ : E}
    (hm : O.valuation m ≤ γ * γ') (h_arg_13097 : O.valuation b₁₁ ≤ 1) (ha : O.valuation a ≤ γ) (hb : O.valuation b ≤ γ')
    (hc : O.valuation c ≤ γ') (hd : O.valuation d ≤ γ) :
    O.valuation (m * b₁₁ + a * b + c * d) ≤ γ * γ' := by
  refine O.valuation.map_add_le (O.valuation.map_add_le ?_ ?_) ?_ <;> rw [map_mul]
  · simpa using mul_le_mul' hm h_arg_13097
  · exact mul_le_mul' ha hb
  · rw [mul_comm γ]; exact mul_le_mul' hc hd

def valuation_quadruple_subring (γ γ' : O.ValueGroup) : Subring (E × E × E × E) where
  carrier := {a | a.1 ∈ O ∧ a.2.1 ∈ O ∧ a.2.2.1 ∈ O ∧ a.2.2.2 ∈ O ∧
    O.valuation (a.1 - a.2.2.1) ≤ γ ∧ O.valuation (a.2.1 - a.2.2.2) ≤ γ ∧
    O.valuation (a.1 - a.2.1) ≤ γ' ∧ O.valuation (a.2.2.1 - a.2.2.2) ≤ γ' ∧
    O.valuation (a.1 - a.2.1 - a.2.2.1 + a.2.2.2) ≤ γ * γ'}
  mul_mem' := by
    rintro ⟨a₁₁, a₁₀, h_arg_2163, h_arg_11375⟩ ⟨b₁₁, h_arg_5830, h_arg_3856, h_arg_14407⟩ ⟨ha₁, ha₂, ha₃, h_loc_8915, h_arg_643, h_ne_zero_923, h_arg_6695, h_arg_10123, h_arg_9801⟩
      ⟨hb₁, hb₂, h_mem_2249, h_ne_zero_235, h_loc_18382, h_loc_19943, h_loc_12418, h_loc_24234, h_arg_4381⟩
    dsimp only at *
    simp only [← O.valuation_le_one_iff] at ha₁ ha₂ ha₃ h_loc_8915 hb₁ hb₂ h_mem_2249 h_ne_zero_235
    simp only [Prod.mk_mul_mk, Set.mem_setOf_eq, ← O.valuation_le_one_iff, map_mul]
    refine ⟨mul_le_one' ha₁ hb₁, mul_le_one' ha₂ hb₂, mul_le_one' ha₃ h_mem_2249, mul_le_one' h_loc_8915 h_ne_zero_235,
      valuation_mul_sub_mul_le O h_arg_643 h_loc_18382 hb₁ ha₃, valuation_mul_sub_mul_le O h_ne_zero_923 h_loc_19943 hb₂ h_loc_8915,
      valuation_mul_sub_mul_le O h_arg_6695 h_loc_12418 hb₁ ha₂, valuation_mul_sub_mul_le O h_arg_10123 h_loc_24234 h_mem_2249 h_loc_8915, ?_⟩
    rw [mixed_difference_mul]
    refine O.valuation.map_add_le (valuation_matrix_entry_bound O h_arg_9801 hb₁ h_ne_zero_923 h_loc_12418 h_arg_10123 h_loc_18382) ?_
    rw [map_mul]
    simpa using mul_le_mul' h_loc_8915 h_arg_4381
  one_mem' := by simp
  add_mem' := by
    rintro ⟨a₁₁, a₁₀, h_arg_2163, h_arg_11375⟩ ⟨b₁₁, h_arg_5830, h_arg_3856, h_arg_14407⟩ ⟨ha₁, ha₂, ha₃, h_loc_8915, h_arg_643, h_ne_zero_923, h_arg_6695, h_arg_10123, h_arg_9801⟩
      ⟨hb₁, hb₂, h_mem_2249, h_ne_zero_235, h_loc_18382, h_loc_19943, h_loc_12418, h_loc_24234, h_arg_4381⟩
    dsimp only at *
    simp only [Prod.mk_add_mk, Set.mem_setOf_eq]
    refine ⟨add_mem ha₁ hb₁, add_mem ha₂ hb₂, add_mem ha₃ h_mem_2249, add_mem h_loc_8915 h_ne_zero_235, ?_, ?_, ?_, ?_, ?_⟩
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le h_arg_643 h_loc_18382
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le h_ne_zero_923 h_loc_19943
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le h_arg_6695 h_loc_12418
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le h_arg_10123 h_loc_24234
    · rw [show a₁₁ + b₁₁ - (a₁₀ + h_arg_5830) - (h_arg_2163 + h_arg_3856) + (h_arg_11375 + h_arg_14407) =
        (a₁₁ - a₁₀ - h_arg_2163 + h_arg_11375) + (b₁₁ - h_arg_5830 - h_arg_3856 + h_arg_14407) by ring]
      exact O.valuation.map_add_le h_arg_9801 h_arg_4381
  zero_mem' := by simp
  neg_mem' := by
    rintro ⟨a₁₁, a₁₀, h_arg_2163, h_arg_11375⟩ ⟨ha₁, ha₂, ha₃, h_loc_8915, h_arg_643, h_ne_zero_923, h_arg_6695, h_arg_10123, h_arg_9801⟩
    dsimp only at *
    simp only [Prod.neg_mk, Set.mem_setOf_eq]
    refine ⟨neg_mem ha₁, neg_mem ha₂, neg_mem ha₃, neg_mem h_loc_8915, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [← neg_sub', Valuation.map_neg]
    · rwa [← neg_sub', Valuation.map_neg]
    · rwa [← neg_sub', Valuation.map_neg]
    · rwa [← neg_sub', Valuation.map_neg]
    · rw [show -a₁₁ - -a₁₀ - -h_arg_2163 + -h_arg_11375 = -(a₁₁ - a₁₀ - h_arg_2163 + h_arg_11375) by ring, Valuation.map_neg]
      exact h_arg_9801

private lemma mem_valuation_rectangle_iff {γ γ' : O.ValueGroup} {a : E × E × E × E} :
    a ∈ valuation_quadruple_subring O γ γ' ↔ a.1 ∈ O ∧ a.2.1 ∈ O ∧ a.2.2.1 ∈ O ∧ a.2.2.2 ∈ O ∧
      O.valuation (a.1 - a.2.2.1) ≤ γ ∧ O.valuation (a.2.1 - a.2.2.2) ≤ γ ∧
      O.valuation (a.1 - a.2.1) ≤ γ' ∧ O.valuation (a.2.2.1 - a.2.2.2) ≤ γ' ∧
      O.valuation (a.1 - a.2.1 - a.2.2.1 + a.2.2.2) ≤ γ * γ' :=
  Iff.rfl

variable {O}

theorem valuation_eq_one_of_quadruple {γ γ' : O.ValueGroup} (hγ : γ < 1) (hγ' : γ' < 1) {a : E × E × E × E}
    (ha : a ∈ valuation_quadruple_subring O γ γ') (h : O.valuation a.2.2.2 = 1) :
    O.valuation a.1 = 1 ∧ O.valuation a.2.1 = 1 ∧ O.valuation a.2.2.1 = 1 := by
  obtain ⟨-, -, -, -, h₅, h₆, -, h₈, -⟩ := ha
  have h₃ : O.valuation a.2.2.1 = 1 :=
    h ▸ Valuation.map_eq_of_sub_lt _ (h ▸ h₈.trans_lt hγ')
  exact ⟨h₃ ▸ Valuation.map_eq_of_sub_lt _ (h₃ ▸ h₅.trans_lt hγ),
    h ▸ Valuation.map_eq_of_sub_lt _ (h ▸ h₆.trans_lt hγ), h₃⟩

private lemma valuation_inv_sub_inv {p q : E} (hp : O.valuation p = 1) (hq : O.valuation q = 1) :
    O.valuation (p⁻¹ - q⁻¹) = O.valuation (p - q) := by
  have hp0 : p ≠ 0 := fun h0 => by simp [h0] at hp
  have tan_101 : q ≠ 0 := fun h0 => by simp [h0] at hq
  rw [inv_sub_inv' hp0 tan_101, map_mul, map_mul, map_inv₀, map_inv₀, hp, hq, Valuation.map_sub_swap]
  simp

theorem inv_mem_of_unit_valuation {γ γ' : O.ValueGroup} (hγ : γ < 1) (hγ' : γ' < 1) {a : E × E × E × E}
    (ha : a ∈ valuation_quadruple_subring O γ γ') (h : O.valuation a.2.2.2 = 1) :
    a⁻¹ ∈ valuation_quadruple_subring O γ γ' := by
  obtain ⟨h₁₁, h₁₀, h₀₁⟩ := valuation_eq_one_of_quadruple hγ hγ' ha h
  obtain ⟨a₁₁, a₁₀, h_arg_2163, h_arg_11375⟩ := a
  obtain ⟨-, -, -, -, h_arg_643, h_ne_zero_923, h_arg_6695, h_arg_10123, h_arg_9801⟩ := ha
  dsimp only at h h₁₁ h₁₀ h₀₁ h_arg_643 h_ne_zero_923 h_arg_6695 h_arg_10123 h_arg_9801
  have hu : ∀ {p : E}, O.valuation p = 1 → p * p⁻¹ = 1 := fun hp =>
    mul_inv_cancel₀ fun h0 => by simp [h0] at hp
  have h_loc_18382 := (valuation_inv_sub_inv h₁₁ h₀₁).trans_le h_arg_643
  have h_loc_19943 := (valuation_inv_sub_inv h₁₀ h).trans_le h_ne_zero_923
  have h_loc_12418 := (valuation_inv_sub_inv h₁₁ h₁₀).trans_le h_arg_6695
  have h_loc_24234 := (valuation_inv_sub_inv h₀₁ h).trans_le h_arg_10123
  have hinv : ∀ {p : E}, O.valuation p = 1 → O.valuation p⁻¹ ≤ 1 := fun hp => by simp [map_inv₀, hp]
  simp only [Prod.inv_mk]
  refine ⟨(O.valuation_le_one_iff _).1 (hinv h₁₁), (O.valuation_le_one_iff _).1 (hinv h₁₀),
    (O.valuation_le_one_iff _).1 (hinv h₀₁), (O.valuation_le_one_iff _).1 (hinv h), h_loc_18382, h_loc_19943, h_loc_12418, h_loc_24234, ?_⟩
  have key : h_arg_11375 * (a₁₁⁻¹ - a₁₀⁻¹ - h_arg_2163⁻¹ + h_arg_11375⁻¹) = -((a₁₁ - a₁₀ - h_arg_2163 + h_arg_11375) * a₁₁⁻¹ +
      (a₁₀ - h_arg_11375) * (a₁₁⁻¹ - a₁₀⁻¹) + (h_arg_2163 - h_arg_11375) * (a₁₁⁻¹ - h_arg_2163⁻¹)) := by
    linear_combination hu h₁₁ - hu h₁₀ - hu h₀₁ + hu h
  have com_102 := congrArg O.valuation key
  rw [map_mul, h, one_mul, Valuation.map_neg] at com_102
  rw [com_102]
  exact valuation_matrix_entry_bound O h_arg_9801 (hinv h₁₁) h_ne_zero_923 h_loc_12418 h_arg_10123 h_loc_18382

theorem polynomial_valuation_difference_bound {k σ : Type} [CommRing k] [Algebra k E] (P : MvPolynomial (σ ⊕ σ) k)
    (hP : ∀ α, algebraMap k E (P.coeff α) ∈ O) {γ γ' : O.ValueGroup} {x x₀ y y₀ : σ → E} (hx : ∀ i, x i ∈ O)
    (hx₀ : ∀ i, x₀ i ∈ O) (hy : ∀ i, y i ∈ O) (hy₀ : ∀ i, y₀ i ∈ O) (hxx : ∀ i, O.valuation (x i - x₀ i) ≤ γ)
    (h_loc_7969 : ∀ i, O.valuation (y i - y₀ i) ≤ γ') :
    (aeval (Sum.elim x y) P, aeval (Sum.elim x y₀) P, aeval (Sum.elim x₀ y) P, aeval (Sum.elim x₀ y₀) P) ∈
      valuation_quadruple_subring O γ γ' := by
  let φ := (aeval (Sum.elim x y)).prod ((aeval (Sum.elim x y₀)).prod
    ((aeval (Sum.elim x₀ y)).prod (aeval (R := k) (Sum.elim x₀ y₀))))
  change φ P ∈ _
  rw [aeval_unique φ, aeval_def, eval₂_eq]
  refine Subring.sum_mem _ fun α _ => Subring.mul_mem _ ?_ (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  · simp [mem_valuation_rectangle_iff, Prod.algebraMap_apply, hP α]
  · rcases i with i | i
    · simp [mem_valuation_rectangle_iff, φ, hx i, hx₀ i, hxx i]
    · simp [mem_valuation_rectangle_iff, φ, hy i, hy₀ i, h_loc_7969 i]

end Corollaries_1.LogCotangent_1.WittLiftSubtractionCompatibility
