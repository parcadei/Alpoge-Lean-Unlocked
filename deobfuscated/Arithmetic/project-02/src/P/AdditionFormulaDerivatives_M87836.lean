import P.AdmissibleSubobjectAction_M14858
import P.LieWordBoundOfInjectiveSumElim_M54676
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace FunctionFieldBasis

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K]

theorem addition_formula_derivatives (hC : Bou_101) (P : Place_1 L K) {a b : K} (ha : a ≠ 0) (hb : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le a + 1) b) :
    a + b ≠ 0 := by
  intro h
  have hb' : b = -a := eq_neg_of_add_eq_zero_right h
  rcases hb with analytic_polynomial_condition_of_special_linear | hb1
  · rw [analytic_polynomial_condition_of_special_linear] at hb'
    exact ha (neg_eq_zero.1 hb'.symm)
  · rw [hb', P.valuation_neg hC.intermediate_field_polynomial_condition_holds_6] at hb1
    omega

theorem alg_100 (hC : Bou_101) (P : Place_1 L K) {ι : Type} (v : ι → K) (wed_100 : ∀ i, v i ≠ 0)
    (hinj : Function.Injective fun i => P.valuation_pow_degree_le_of_total_degree_le (v i)) : LinearIndependent L v := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  have eva_108 : (s.filter fun j => g j ≠ 0).Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
  obtain ⟨i0, mul_vec_mem_kernel, stable_subspace_of_commuting_span⟩ := (s.filter fun j => g j ≠ 0).exists_min_image (fun j => P.valuation_pow_degree_le_of_total_degree_le (v j)) eva_108
  have h1 : ∑ j ∈ s.filter (fun j => g j ≠ 0), g j • v j = ∑ j ∈ s, g j • v j :=
    Finset.sum_filter_of_ne fun x _ hx h0 => hx (by rw [h0, zero_smul])
  have hmem := Finset.mem_filter.1 mul_vec_mem_kernel
  have ha : g i0 • v i0 ≠ 0 := smul_ne_zero hmem.2 (wed_100 i0)
  have h_le_4113 : P.valuation_pow_degree_le_of_total_degree_le (g i0 • v i0) = P.valuation_pow_degree_le_of_total_degree_le (v i0) := by
    rw [Algebra.smul_def]
    exact P.valuation_mul_constant hC.intermediate_field_polynomial_condition_holds_6 hC.field_algebra_condition hmem.2 _
  have h_mem_588 : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le (g i0 • v i0) + 1) (∑ j ∈ (s.filter fun j => g j ≠ 0).erase i0, g j • v j) := by
    apply P.local_bound_sum hC.to_add_valuation_1
    intro j hj
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.1 hj
    have h_ne_zero_181 := (Finset.mem_filter.1 hjs).2
    right
    rw [h_le_4113, Algebra.smul_def, P.valuation_mul_constant hC.intermediate_field_polynomial_condition_holds_6 hC.field_algebra_condition h_ne_zero_181]
    have h2 := stable_subspace_of_commuting_span j hjs
    have h3 : P.valuation_pow_degree_le_of_total_degree_le (v j) ≠ P.valuation_pow_degree_le_of_total_degree_le (v i0) := fun h => hji (hinj h)
    omega
  exact addition_formula_derivatives hC P ha h_mem_588 ((Finset.add_sum_erase _ (fun j => g j • v j) mul_vec_mem_kernel).trans (h1.trans hg))

theorem relation_of_nonmembership (hC : Bou_101) (P : Place_1 L K) (W : Submodule L K) [Module.Finite L W] :
    ∃ O : Finset ℤ, O.card = finrank L W ∧ ∀ j, j ∈ O ↔ ∃ q ∈ W, q ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le q = j := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Set ℤ, S = {j | ∃ q ∈ W, q ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le q = j} := ⟨_, rfl⟩
  have h_loc_8925 : ∀ j, j ∈ S ↔ ∃ q ∈ W, q ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le q = j := by intro j; rw [hS]; rfl
  have h_mem_2091 : ∀ j ∈ S, ∃ q, q ∈ W ∧ q ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le q = j := fun j hj => by
    obtain ⟨q, hq, h0, ho⟩ := (h_loc_8925 j).1 hj
    exact ⟨q, hq, h0, ho⟩
  choose! pick hpW hp0 hpo using h_mem_2091
  have hli : ∀ T : Finset ℤ, (↑T ⊆ S) → T.card ≤ finrank L W := by
    intro T hT
    have hind : LinearIndependent L (fun j : T => (⟨pick j, hpW j (hT j.2)⟩ : W)) := by
      apply LinearIndependent.of_comp W.subtype
      apply alg_100 hC P
      · intro j
        exact hp0 j (hT j.2)
      · intro a b h
        change P.valuation_pow_degree_le_of_total_degree_le (pick a) = P.valuation_pow_degree_le_of_total_degree_le (pick b) at h
        rw [hpo a (hT a.2), hpo b (hT b.2)] at h
        exact Subtype.ext h
    have := hind.fintype_card_le_finrank
    simpa using this
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨T, hT, hme_102⟩ := Set.Infinite.exists_subset_card_eq hinf (finrank L W + 1)
    have := hli T hT
    omega
  have h_le_1884 : ∀ j, j ∈ hfin.toFinset ↔ j ∈ S := fun j => hfin.mem_toFinset
  have hlo_136 : ∀ n : ℕ, ∀ w ∈ W, (hfin.toFinset.filter (fun j => P.valuation_pow_degree_le_of_total_degree_le w ≤ j)).card ≤ n →
      w ∈ Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K) := by
    intro n
    induction n with
    | zero =>
      intro w hw hc
      by_cases hw0 : w = 0
      · rw [hw0]; exact Submodule.zero_mem _
      · exfalso
        have hm : P.valuation_pow_degree_le_of_total_degree_le w ∈ hfin.toFinset.filter (fun j => P.valuation_pow_degree_le_of_total_degree_le w ≤ j) :=
          Finset.mem_filter.2 ⟨(h_le_1884 _).2 ((h_loc_8925 _).2 ⟨w, hw, hw0, rfl⟩), le_refl _⟩
        have := Finset.card_pos.2 ⟨_, hm⟩
        omega
    | succ n ih =>
      intro w hw hc
      by_cases hw0 : w = 0
      · rw [hw0]; exact Submodule.zero_mem _
      have h_mem_2158 : P.valuation_pow_degree_le_of_total_degree_le w ∈ S := (h_loc_8925 _).2 ⟨w, hw, hw0, rfl⟩
      have hb := hpW _ h_mem_2158
      have analytic_polynomial_condition_of_special_linear := hp0 _ h_mem_2158
      have hbo := hpo _ h_mem_2158
      have hmem : P.val (w / pick (P.valuation_pow_degree_le_of_total_degree_le w)) • pick (P.valuation_pow_degree_le_of_total_degree_le w) ∈
          Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K) :=
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2
          (Finset.mem_image_of_mem pick ((h_le_1884 _).2 h_mem_2158))))
      have hw' : w - P.val (w / pick (P.valuation_pow_degree_le_of_total_degree_le w)) • pick (P.valuation_pow_degree_le_of_total_degree_le w) ∈ W := W.sub_mem hw (W.smul_mem _ hb)
      have tan_101 : P.valuation_pow_degree_le_of_total_degree_le (w / pick (P.valuation_pow_degree_le_of_total_degree_le w)) = 0 := by
        rw [P.ord_div hC.intermediate_field_polynomial_condition_holds_6 hw0 analytic_polynomial_condition_of_special_linear, hbo, sub_self]
      have hx := P.sub_residue_mem_next hC.field_extension_condition_31 (Or.inr tan_101.ge : P.finrank_le_sum_local_contributions 0 (w / pick (P.valuation_pow_degree_le_of_total_degree_le w)))
      have local_valuation_transfer_of_variable_family : w - P.val (w / pick (P.valuation_pow_degree_le_of_total_degree_le w)) • pick (P.valuation_pow_degree_le_of_total_degree_le w) =
          pick (P.valuation_pow_degree_le_of_total_degree_le w) * (w / pick (P.valuation_pow_degree_le_of_total_degree_le w) - algebraMap L K (P.val (w / pick (P.valuation_pow_degree_le_of_total_degree_le w)))) := by
        rw [Algebra.smul_def]
        field_simp
        try ring
      have has_independent_restrictions : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le w + 1) (w - P.val (w / pick (P.valuation_pow_degree_le_of_total_degree_le w)) • pick (P.valuation_pow_degree_le_of_total_degree_le w)) := by
        rw [local_valuation_transfer_of_variable_family]
        exact P.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (Or.inr (le_of_eq hbo.symm)) hx
      by_cases h0 : w - P.val (w / pick (P.valuation_pow_degree_le_of_total_degree_le w)) • pick (P.valuation_pow_degree_le_of_total_degree_le w) = 0
      · rw [sub_eq_zero.1 h0]; exact hmem
      have hlt : P.valuation_pow_degree_le_of_total_degree_le w < P.valuation_pow_degree_le_of_total_degree_le (w - P.val (w / pick (P.valuation_pow_degree_le_of_total_degree_le w)) • pick (P.valuation_pow_degree_le_of_total_degree_le w)) := by
        rcases has_independent_restrictions with h | h
        · exact absurd h h0
        · omega
      have hsub : hfin.toFinset.filter (fun i => P.valuation_pow_degree_le_of_total_degree_le (w - P.val (w / pick (P.valuation_pow_degree_le_of_total_degree_le w)) • pick (P.valuation_pow_degree_le_of_total_degree_le w)) ≤ i)
          ⊂ hfin.toFinset.filter (fun i => P.valuation_pow_degree_le_of_total_degree_le w ≤ i) := by
        refine (Finset.ssubset_iff_of_subset ?_).2 ⟨P.valuation_pow_degree_le_of_total_degree_le w, ?_, ?_⟩
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, by omega⟩
        · exact Finset.mem_filter.2 ⟨(h_le_1884 _).2 h_mem_2158, le_refl _⟩
        · rw [Finset.mem_filter]
          omega
      have hcard := Finset.card_lt_card hsub
      have h2 := ih _ hw' (by omega)
      have h3 : w = (w - P.val (w / pick (P.valuation_pow_degree_le_of_total_degree_le w)) • pick (P.valuation_pow_degree_le_of_total_degree_le w)) +
          P.val (w / pick (P.valuation_pow_degree_le_of_total_degree_le w)) • pick (P.valuation_pow_degree_le_of_total_degree_le w) := by abel
      rw [h3]
      exact Submodule.add_mem _ h2 hmem
  have heq : W = Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K) := by
    apply le_antisymm
    · intro w hw
      exact hlo_136 _ w hw le_rfl
    · rw [Submodule.span_le]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact hpW j ((h_le_1884 j).1 hj)
  refine ⟨hfin.toFinset, le_antisymm (hli _ (by simp)) ?_, fun j => by rw [h_le_1884, h_loc_8925]⟩
  calc finrank L W = finrank L (Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K)) := by
        rw [← heq]
    _ ≤ (hfin.toFinset.image pick).card := finrank_span_finset_le_card _
    _ ≤ hfin.toFinset.card := Finset.card_image_le

end FunctionFieldBasis

theorem modular_independence_of_span : modular_image_condition_1 := by
  intro hC L K _ _ _ _ P
  exact ⟨fun ι v wed_100 hinj => FunctionFieldBasis.alg_100 hC P v wed_100 hinj, fun W _ => FunctionFieldBasis.relation_of_nonmembership hC P W⟩

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
