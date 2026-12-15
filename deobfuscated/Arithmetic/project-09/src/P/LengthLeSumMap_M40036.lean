import P.ModelLiftingPrinciples_M74246
import P.PrimePowPos_M66878
import P.ListProductBoundEqSum_M42227

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound one_le_list_prod_bound)

theorem length_le_sum_map {β : Type*} (f : β → ℕ) :
    ∀ l : List β, (∀ b ∈ l, 1 ≤ f b) → l.length ≤ (l.map f).sum
  | [], _ => by simp
  | b :: l, hf => by
    have h1 : 1 ≤ f b := hf b (by simp)
    have h2 := length_le_sum_map f l fun c hc => hf c (by simp [hc])
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem finite_nonnegative_bound : core_algebraic_condition := by
  intro _ A d T K s m h hQ
  have hk := h.wf.card
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    calc m * m ≤ m * m * m := Nat.le_mul_of_pos_right _ hm
      _ ≤ 100 * (m * m * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 100 * m ^ 3 := by ring
  have h_loc_17958 : m ≤ K.Q := (Nat.le_mul_of_pos_right m hm).trans hmm
  have h_le_6249 : T.k ≤ K.Q := h.k.trans h_loc_17958
  refine ⟨⟨h.wf.dep, h.tau, ?_⟩, ?_, fun r hr => ?_⟩
  ·
    calc Fintype.card (w_arith.G.FilteredNilpotentGenerators T.dep) ≤ Fintype.card T.ι * T.n :=
          PrimeListAlgorithms.card_filtered_generators_le_1 T.dep T.n fun l => (h.wf.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
      _ ≤ K.Q := hmm
  ·
    calc T.rules.length ≤ (T.rules.map fun r => matrix_list_prod_bound (r.K T.o)).sum :=
          length_le_sum_map _ _ fun r _ => one_le_list_prod_bound _
      _ ≤ T.k := h.wf.size
      _ ≤ K.Q := h_le_6249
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
      (PrimeListAlgorithms.modular_counting_principle T h.wf r hr).2 f hf |>.2
    simp only [w_arith.SevenIndexConstraint.AffineRelationSystem] at ht
    have hN : 0 < s.N := s.period_index_pos
    have hg : f.g ≤ (K.Q : ℝ) := by
      have : (T.k : ℝ) ≤ K.Q := by exact_mod_cast h_le_6249
      linarith [hS.2.1, ht.2.2]
    refine ⟨h_loc_5752.1, mul_nonneg h_loc_5752.2 hN.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left h.N h_loc_5752.2
      _ ≤ K.Q := by rw [mul_one]; exact hg

end w_arith.E.RationalUltrascale
