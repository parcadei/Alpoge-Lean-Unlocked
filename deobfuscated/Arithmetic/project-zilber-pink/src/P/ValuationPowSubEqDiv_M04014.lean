module

public import P.FinitePlaceValuationNatCastLeOne_M60256

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Finset

def intermediate_valuation_condition_6 : Prop :=
  valuation_unique_of_henselian_comap →
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → IntermediateField.relfinrank F M = l →
    ∃ α ∈ M, α ≠ 0 ∧
      ((∀ i ∈ Ioo 0 l, ∀ c ∈ F, O.valuation (α ^ i) ≠ O.valuation c) ∨
        (O.valuation α = 1 ∧ ∀ a : ℕ → K, (∀ i, a i ∈ F) →
          (∀ i ∈ range l, O.valuation (a i) ≤ 1) → (∃ j ∈ range l, O.valuation (a j) = 1) →
          O.valuation (∑ i ∈ range l, a i * α ^ i) = 1))

def valuation_extension_condition_104 : Prop :=
  intermediate_valuation_condition_6 → valuation_independence_condition_5

section Sums

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

private theorem valuation_le_sum_of_pairwise_distinct (s : Finset ℕ) (t : ℕ → K)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → t i ≠ 0 → t j ≠ 0 → v (t i) ≠ v (t j)) :
    ∀ j ∈ s, v (t j) ≤ v (∑ i ∈ s, t i) := by
  intro j hj
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image (fun i => v (t i)) ⟨j, hj⟩
  by_cases h0 : t m = 0
  · have : v (t j) = 0 := le_antisymm (by simpa [h0] using hmax j hj) zero_le
    rw [this]
    exact zero_le
  have hlt : v (∑ i ∈ s.erase m, t i) < v (t m) := by
    refine v.map_sum_lt ((v.ne_zero_iff).2 h0) fun i hi => ?_
    obtain ⟨eva_108, his⟩ := Finset.mem_erase.1 hi
    by_cases mul_vec_mem_kernel : t i = 0
    · rw [mul_vec_mem_kernel, v.map_zero]
      exact zero_lt_iff.2 ((v.ne_zero_iff).2 h0)
    · exact lt_of_le_of_ne (hmax i his) (hdist i his m hm eva_108 mul_vec_mem_kernel h0)
  rw [← Finset.add_sum_erase s t hm, v.map_add_eq_of_lt_left hlt]
  exact hmax j hj

end Sums

section Orthogonal

variable {L' K : Type} [Field L'] [Field K] [Algebra L' K]

private theorem valuation_pow_sub_eq_div (O : ValuationSubring K) {α : K} (hα : α ≠ 0) (a : ℕ → K)
    {i j : ℕ} (hij : i < j) (hj0 : a j * α ^ j ≠ 0)
    (heq : O.valuation (a i * α ^ i) = O.valuation (a j * α ^ j)) :
    O.valuation (α ^ (j - i)) = O.valuation (a i / a j) := by
  have haj : a j ≠ 0 := left_ne_zero_of_mul hj0
  have hsplit : a i / a j = α ^ (j - i) * (a i * α ^ i) / (a j * α ^ j) := by
    rw [← pow_sub_mul_pow α hij.le]
    field_simp
  have eva_108 : O.valuation (a j * α ^ j) ≠ 0 := (O.valuation.ne_zero_iff).2 hj0
  rw [hsplit, map_div₀, map_mul, heq, mul_div_assoc, div_self eva_108, mul_one]

private theorem valuation_term_le_sum_of_distinct_powers (F : IntermediateField L' K) (O : ValuationSubring K) (l : ℕ)
    {α : K} (hα : α ≠ 0) (com_102 : ∀ i ∈ Ioo 0 l, ∀ c ∈ F, O.valuation (α ^ i) ≠ O.valuation c) :
    ∀ a : ℕ → K, (∀ i, a i ∈ F) → ∀ j ∈ range l,
      O.valuation (a j * α ^ j) ≤ O.valuation (∑ i ∈ range l, a i * α ^ i) := by
  intro a ha
  refine valuation_le_sum_of_pairwise_distinct O.valuation _ (fun i => a i * α ^ i)
    fun i hi j hj hij mul_vec_mem_kernel hj0 heq => ?_
  simp only [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact com_102 (j - i) (Finset.mem_Ioo.2 ⟨by omega, by omega⟩) _ (F.div_mem (ha i) (ha j))
      (valuation_pow_sub_eq_div O hα a h hj0 heq)
  · exact com_102 (i - j) (Finset.mem_Ioo.2 ⟨by omega, by omega⟩) _ (F.div_mem (ha j) (ha i))
      (valuation_pow_sub_eq_div O hα a h mul_vec_mem_kernel heq.symm)

private theorem valuation_polynomial_of_unit_coeff (F : IntermediateField L' K) (O : ValuationSubring K)
    (l : ℕ) {α : K} (hα1 : O.valuation α = 1)
    (hres : ∀ a : ℕ → K, (∀ i, a i ∈ F) → (∀ i ∈ range l, O.valuation (a i) ≤ 1) →
      (∃ j ∈ range l, O.valuation (a j) = 1) → O.valuation (∑ i ∈ range l, a i * α ^ i) = 1) :
    ∀ a : ℕ → K, (∀ i, a i ∈ F) → ∀ j ∈ range l,
      O.valuation (a j * α ^ j) ≤ O.valuation (∑ i ∈ range l, a i * α ^ i) := by
  intro a ha j hj
  have hvt : ∀ i, O.valuation (a i * α ^ i) = O.valuation (a i) := fun i => by
    rw [map_mul, map_pow, hα1, one_pow, mul_one]
  obtain ⟨m, hm, hmax⟩ := (range l).exists_max_image (fun i => O.valuation (a i)) ⟨j, hj⟩
  by_cases h0 : a m = 0
  · have : O.valuation (a j) = 0 := le_antisymm (by simpa [h0] using hmax j hj) zero_le
    rw [hvt, this]
    exact zero_le
  have hpos : 0 < O.valuation (a m) := zero_lt_iff.2 ((O.valuation.ne_zero_iff).2 h0)
  have hc := hres (fun i => a i / a m) (fun i => F.div_mem (ha i) (ha m))
    (fun i hi => by rw [map_div₀, div_le_one₀ hpos]; exact hmax i hi)
    ⟨m, hm, by rw [div_self h0, map_one]⟩
  have hsum : ∑ i ∈ range l, a i * α ^ i = a m * ∑ i ∈ range l, a i / a m * α ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [hsum, O.valuation.map_mul (a m), hc, mul_one, hvt]
  exact hmax j hj

private theorem valuation_bound_of_relative_finrank (F M : IntermediateField L' K) (h_le_5627 : F ≤ M)
    (O : ValuationSubring K) (l : ℕ) (hl : 0 < l) (hrank : IntermediateField.relfinrank F M = l)
    {α : K}
    (h_loc_21744 : α ∈ M) (hα : α ≠ 0)
    (h_loc_2977 : ∀ a : ℕ → K, (∀ i, a i ∈ F) → ∀ j ∈ range l,
      O.valuation (a j * α ^ j) ≤ O.valuation (∑ i ∈ range l, a i * α ^ i)) :
    ∀ y ∈ M, ∃ a : ℕ → K, (∀ i, a i ∈ F) ∧ y = ∑ i ∈ range l, a i * α ^ i := by
  set E := IntermediateField.extendScalars h_le_5627
  have hfin : Module.finrank F E = l := by
    rw [← IntermediateField.relfinrank_eq_finrank_of_le h_le_5627]
    exact hrank
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (hfin ▸ hl)
  let b : Fin l → E := fun i => ⟨α ^ (i : ℕ), (IntermediateField.mem_extendScalars h_le_5627).2
    (pow_mem h_loc_21744 _)⟩
  let seq : (Fin l → F) → ℕ → K := fun c k => if h : k < l then ((c ⟨k, h⟩ : F) : K) else 0
  have h_mem_1620 : ∀ c i, seq c i ∈ F := fun c i => by
    simp only [seq]
    split_ifs
    · exact (c _).2
    · exact F.zero_mem
  have hseq : ∀ c : Fin l → F, ((∑ i, c i • b i : E) : K) = ∑ i ∈ range l, seq c i * α ^ i := by
    intro c
    rw [← Fin.sum_univ_eq_sum_range (fun i => seq c i * α ^ i) l]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [seq, b, Algebra.smul_def]
  have hli : LinearIndependent F b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := hseq c
    rw [hc] at h0
    have hi := h_loc_2977 (seq c) (h_mem_1620 c) i (Finset.mem_range.2 i.2)
    rw [← h0] at hi
    simp only [ZeroMemClass.coe_zero, map_zero, le_zero_iff, map_eq_zero, mul_eq_zero,
      pow_eq_zero_iff', hα, false_and, or_false] at hi
    simp only [seq, i.2, ↓reduceDIte] at hi
    exact_mod_cast hi
  have hlo_136 := hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfin])
  intro y hy
  have h_loc_18099 : (⟨y, hy⟩ : E) ∈ Submodule.span F (Set.range b) := by
    rw [hlo_136]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 h_loc_18099
  refine ⟨seq c, h_mem_1620 c, ?_⟩
  rw [← hseq c, hc]

end Orthogonal

theorem valuation_independence_of_intermediate_valuation : valuation_extension_condition_104 := by
  intro hG hU L' K _ _ _ _ l hl F M O h_le_5627 h_loc_6526 h_arg_7099 hrank
  obtain ⟨α, h_loc_21744, hα, h_mem_2233⟩ := hG hU L' K l hl F M O h_le_5627 h_loc_6526 h_arg_7099 hrank
  have h_loc_2977 : ∀ a : ℕ → K, (∀ i, a i ∈ F) → ∀ j ∈ range l,
      O.valuation (a j * α ^ j) ≤ O.valuation (∑ i ∈ range l, a i * α ^ i) := by
    rcases h_mem_2233 with h | ⟨h1, h⟩
    · exact valuation_term_le_sum_of_distinct_powers F O l hα h
    · exact valuation_polynomial_of_unit_coeff F O l h1 h
  exact ⟨α, h_loc_21744, hα, valuation_bound_of_relative_finrank F M h_le_5627 O l hl.pos hrank h_loc_21744 hα h_loc_2977, h_loc_2977⟩

end w_arith.AbelianHeights_1
