import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.LogarithmicBoundData_M65696
import P.ListProductBoundEqSum_M42227

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound one_le_list_prod_bound)

namespace number_field_matrix_condition_9

private theorem length_le_sum_map {β : Type*} (f : β → ℕ) :
    ∀ l : List β, (∀ b ∈ l, 1 ≤ f b) → l.length ≤ (l.map f).sum
  | [], _ => by simp
  | b :: l, hf => by
    have h1 : 1 ≤ f b := hf b (by simp)
    have h2 := length_le_sum_map f l fun c hc => hf c (by simp [hc])
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private def derivation_minor_term {α : Type} : BoundedLatticePairs α → List α
  | .atom a => [a]
  | .sup x y => derivation_minor_term x ++ derivation_minor_term y
  | .inf x y => derivation_minor_term x ++ derivation_minor_term y

private theorem length_minor_term {α : Type} (x : BoundedLatticePairs α) : (derivation_minor_term x).length = matrix_list_prod_bound x := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp [derivation_minor_term, matrix_list_prod_bound, ih, ih']
  | inf x y ih ih' => simp [derivation_minor_term, matrix_list_prod_bound, ih, ih']

private theorem box_property_of_forall_mem {α : Type} (q : α → Prop) (x : BoundedLatticePairs α) :
    (∀ a ∈ derivation_minor_term x, q a) → x.box_parametrization_principle q := by
  induction x with
  | atom a => intro h; exact h a (by simp [derivation_minor_term])
  | sup x y ih ih' =>
    intro h
    exact ⟨ih fun a ha => h a (by simp [derivation_minor_term, ha]),
      ih' fun a ha => h a (by simp [derivation_minor_term, ha])⟩
  | inf x y ih ih' =>
    intro h
    exact ⟨ih fun a ha => h a (by simp [derivation_minor_term, ha]),
      ih' fun a ha => h a (by simp [derivation_minor_term, ha])⟩

end number_field_matrix_condition_9

open number_field_matrix_condition_9 in
theorem finite_nonnegative_bound : core_algebraic_condition := by
  intro A T K s m h hQ
  have hk := h.wf.card
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    calc m * m ≤ m * m * m := Nat.le_mul_of_pos_right _ hm
      _ ≤ 100 * (m * m * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 100 * m ^ 3 := by ring
  have h_loc_17958 : m ≤ K.Q := (Nat.le_mul_of_pos_right m hm).trans hmm
  have h_le_6249 : T.k ≤ K.Q := h.k.trans h_loc_17958
  have h_le_3337 : T.rules.length ≤ m :=
    calc T.rules.length ≤ (T.rules.map fun r => matrix_list_prod_bound (r.K T.o)).sum :=
          length_le_sum_map _ _ fun r _ => one_le_list_prod_bound _
      _ ≤ T.k := h.wf.size
      _ ≤ m := h.k
  have h_loc_17933 := (E.RationalUltrascale.logarithmic_bound_data.differential_membership_iff T s m h).2.1
  set select_player_value : List T.V := ((E.PrimeListAlgorithms.differential_membership_iff T s).flatMap fun x => (derivation_minor_term x).map fun i => i.y.1) ++
    T.rules.map fun r => r.z with hlo_127
  have hlen : select_player_value.length ≤ K.Q := by
    have h1 : ((E.PrimeListAlgorithms.differential_membership_iff T s).flatMap fun x => (derivation_minor_term x).map fun i => i.y.1).length ≤
        35 * m ^ 3 := by
      rw [List.length_flatMap]
      calc ((E.PrimeListAlgorithms.differential_membership_iff T s).map fun x => ((derivation_minor_term x).map fun i => i.y.1).length).sum
          = ((E.PrimeListAlgorithms.differential_membership_iff T s).map matrix_list_prod_bound).sum := by
            congr 1
            exact List.map_congr_left fun x _ => by rw [List.length_map, length_minor_term]
        _ ≤ 35 * m ^ 3 := h_loc_17933
    have h2 : m ≤ 65 * m ^ 3 := by
      calc m ≤ m * (m * m) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hm hm)
        _ ≤ 65 * (m * (m * m)) := Nat.le_mul_of_pos_left _ (by norm_num)
        _ = 65 * m ^ 3 := by ring
    rw [hlo_127, List.length_append, List.length_map, hQ]
    omega
  refine ⟨⟨h.wf.dep, h.tau, ?_⟩, ?_, (hk.1.trans h.k).trans h_loc_17958, fun r hr => ?_,
    select_player_value, hlen, fun r hr => ?_, fun x hx => ?_⟩
  ·
    calc Fintype.card (w_arith.G.FilteredNilpotentGenerators T.dep) ≤ Fintype.card T.ι * T.n :=
          E.PrimeListAlgorithms.card_filtered_generators_le_1 T.dep T.n fun l => (h.wf.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
      _ ≤ K.Q := hmm
  · exact h_le_3337.trans h_loc_17958
  · have h_loc_17530 := h.wf.rule r hr
    have hK := h_loc_17530.2.1
    unfold w_arith.WeightedFiniteSupport.K at hK
    rw [BoundedLatticePairs.box_principle_fold] at hK
    have hc : (w_arith.SevenIndexConstraint.c r.ω r.γ : w_arith.SevenIndexConstraint T.ι T.V).AffineRelationSystem T.k := ((BoundedLatticePairs.atom_satisfies_iff _ _).1 hK.1).1
    have hS : (w_arith.SevenIndexConstraint.t r.z r.T r.θ : w_arith.SevenIndexConstraint T.ι T.V).AffineRelationSystem T.k := by
      have h1 := h_loc_17530.1
      unfold w_arith.WeightedFiniteSupport.S at h1
      exact (BoundedLatticePairs.atom_satisfies_iff _ _).1 h1
    simp only [w_arith.SevenIndexConstraint.AffineRelationSystem] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have h_loc_5752 := h_loc_17530.2.2 f hf
    have ht : (w_arith.SevenIndexConstraint.t T.o {f.ϖ} (f.g + r.θ) : w_arith.SevenIndexConstraint T.ι T.V).AffineRelationSystem T.k :=
      (E.PrimeListAlgorithms.modular_counting_principle T h.wf r hr).2 f hf |>.2
    simp only [w_arith.SevenIndexConstraint.AffineRelationSystem] at ht
    have hN : 0 < s.N := s.period_index_pos
    have hg : f.g ≤ (K.Q : ℝ) := by
      have : (T.k : ℝ) ≤ K.Q := by exact_mod_cast h_le_6249
      linarith [hS.2.1, ht.2.2]
    refine ⟨h_loc_5752.1, mul_nonneg h_loc_5752.2 hN.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left h.N h_loc_5752.2
      _ ≤ K.Q := by rw [mul_one]; exact hg
  · exact List.mem_append_right _ (List.mem_map_of_mem hr)
  · refine box_property_of_forall_mem _ x fun i hi => List.mem_append_left _ ?_
    exact List.mem_flatMap.2 ⟨x, hx, List.mem_map_of_mem hi⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
