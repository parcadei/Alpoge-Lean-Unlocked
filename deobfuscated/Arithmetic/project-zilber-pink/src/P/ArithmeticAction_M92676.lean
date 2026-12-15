module

public import P.EquivariantPrimeFamilyBound_M44042
public import P.PolynomialListBounds_M83122

@[expose] public section

namespace Ari_102.PolynomialEliminationData.IndexedFunctionCompatibility
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

abbrev Equ_100 (PrimeAdicLiftingHypotheses Kv : Type) := (Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv
abbrev arithmeticAction_1 {PrimeAdicLiftingHypotheses Kv : Type} : Equ_100 PrimeAdicLiftingHypotheses Kv := .inl (.inl true)

section
variable {J P V PrimeAdicLiftingHypotheses Kv : Type} [Fintype J] {S : J → F} {ν : J → P}

lemma root_presentation_apply_1 (h : Set.InjOn ν {i | S i = 1}) {i : J} (hi : S i = 1) (v : J → F) :
    exists_full_root_presentation S ν v (ν i) = v i := by
  rw [exists_full_root_presentation, Fintype.sum_eq_single i fun j hj => by
    rw [indicator_eq_zero_of_not fun e => hj (h e.1 hi e.2), zero_mul]]
  simp [hi]

lemma root_fiber_eq_zero_of_empty {p : P} (h : ¬ ∃ i, S i = 1 ∧ ν i = p) (v : J → F) : exists_full_root_presentation S ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [indicator_eq_zero_of_not fun e => h ⟨j, e⟩, zero_mul]

lemma integral_realization_eq_one {x : P × Equ_100 PrimeAdicLiftingHypotheses Kv → F} (h : ∀ i, x (i, arithmeticAction_1) ≠ 1) : IntegralFieldRealization x = 1 :=
  indicator_eq_one_of_true ⟨fun i hi => absurd hi (h i), fun i _ m => absurd m.1 (h i)⟩

lemma root_presentation_eq_realization (x : J × Equ_100 PrimeAdicLiftingHypotheses Kv → F) (hS : ∀ i, S i = x (i, arithmeticAction_1))
    (h : Set.InjOn ν {i | S i = 1}) :
    IntegralFieldRealization (fun p : P × Equ_100 PrimeAdicLiftingHypotheses Kv => exists_full_root_presentation S ν (fun i => x (i, p.2)) p.1) = IntegralFieldRealization x := by
  rw [selected_coordinate_lift (K := Unit) (fun _ => x) _ (fun _ => ν) (fun p hp => by_contra fun n =>
    zero_ne_one ((root_fiber_eq_zero_of_empty (fun ⟨i, a, b⟩ => n ⟨(), i, (hS i).symm.trans a, b⟩) _).symm.trans
      hp)) fun _ i hi => ?_, Fintype.prod_unique]
  have e := root_presentation_apply_1 h ((hS _).trans hi)
  exact ⟨fun _ => e _, fun _ => e _, fun _ _ _ => rfl, fun j hj =>
    ⟨h ((hS _).trans hi) ((hS _).trans hj), forall_congr' fun _ => by
      dsimp only; rw [e, root_presentation_apply_1 h ((hS _).trans hj)]⟩⟩

lemma prod_root_presentations_eq_filtered_prod [Fintype P] (h : Set.InjOn ν {i | S i = 1}) (Y : J → V → F)
    (Φ : (V → F) → DifferentialHeightData) (h0 : Φ 0 = 1) :
    ∏ p, Φ (fun c => exists_full_root_presentation S ν (Y · c) p) = ∏ i, if S i = 1 then Φ (Y i) else 1 := by
  rw [← prod_filter]
  refine (prod_of_injOn ν (by simpa using h)
    (fun _ _ => mem_univ _) (fun p _ hp => ?_) fun i hi => ?_).symm
  · rw [← h0]; congr 1; funext c
    exact root_fiber_eq_zero_of_empty (fun ⟨i, a, b⟩ => hp ⟨i, by simpa using a, b⟩) _
  · congr 1; funext c; exact (root_presentation_apply_1 h (by simpa using hi) (Y · c)).symm
end

lemma equivariant_coordinate_transfer : ∃ c, ∀ (a j k κ : ℕ) (J PrimeAdicLiftingHypotheses Kv : Type) [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv],
    card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j →
    ∃ (J₁ : Type) (_ : Fintype J₁) (Y : (J × Equ_100 PrimeAdicLiftingHypotheses Kv → F) → J₁ × Equ_100 PrimeAdicLiftingHypotheses Kv → F),
      card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ x, PolynomialListBounds a κ (wt fun i => x (i, arithmeticAction_1)) → IntegralFieldRealization (Y x) = IntegralFieldRealization x) ∧
      Mie_100 (c * (j + 1) ^ 2 * 2 ^ j * a * (card PrimeAdicLiftingHypotheses + card Kv + k + 1))
        fun x => Sum.elim (fun _ : Unit => algebraic_independent_of_adjoin_eq_top (PolynomialListBounds a κ (wt fun i => x (i, arithmeticAction_1)))) (Y x) := by
  obtain ⟨c, hc⟩ := estimate_of_single_depth_weight
  refine ⟨60 * c + 300, fun a j k κ J PrimeAdicLiftingHypotheses Kv _ _ _ blo_104 ha a0 hκ => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  have hJ' : card J ≤ 2 ^ i * (2 ^ κ * a) := blo_104.trans_eq (by rw [pow_add]; ring)
  obtain ⟨J₁, _, ν, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := hc J (Equ_100 PrimeAdicLiftingHypotheses Kv) i (2 ^ κ * a) (κ + k) hJ'
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ ha)
  refine ⟨J₁, inferInstance, fun x => if PolynomialListBounds a κ (wt fun i => x (i, arithmeticAction_1)) then
      fun q => exists_full_root_presentation (fun i => x (i, arithmeticAction_1)) (ν fun i => x (i, arithmeticAction_1)) (fun i => x (i, q.2)) q.1
    else 0, ?_, fun x hx => ?_, ?_⟩
  · exact c1.trans (by rw [← mul_assoc]; gcongr <;> omega)
  · simp only [hx, ↓reduceIte]; exact root_presentation_eq_realization x (fun _ => rfl) (c2 _ hx.le)
  unfold Mie_100
  refine joint_weight_filtration.mono (joint_weight_filtration.mul (indicator_equality_filtration_bound (act := fun z i => z (.inl (i, arithmeticAction_1)))
    (o := fun z => z (.inr (.inl ()))) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _) (depends_on_one_coordinate.exists_complex_lattice_realization _) blo_104 ha hκ)
    (joint_weight_filtration_ite (depends_on_one_coordinate.exists_complex_lattice_realization (.inr (.inl ())))
    (joint_weight_filtration_reindex curve_point_vanishing_of_fiber_hypotheses (Sum.elim (fun j => .inl (j, arithmeticAction_1)) fun q => Sum.elim (fun j => .inl (j, q.2))
      (fun p => .inr (.inr (p, q.2))) q.1))
    (joint_weight_eq_indicator (f := fun z q => z (.inr (.inr q))) (g := fun _ _ => 0) (fun _ => depends_on_one_coordinate.exists_complex_lattice_realization _)
      fun _ => (depends_on_one_coordinate.exists_complex_lattice_realization (.inr (.inl ()))).map fun _ => 0))) ?_ fun z => ?_
  · have e1 : card J₁ ≤ c * (κ + i + 1) * (2 ^ i * (2 ^ κ * a)) :=
      c1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left c (by omega))
        (Nat.le_mul_of_pos_left _ (by positivity)))
    have e2 : 0 < 2 ^ i * (2 ^ κ * a) := by positivity
    have hM : κ + i + k + 1 + (card PrimeAdicLiftingHypotheses + card Kv) ≤ (κ + i + 1) * (card PrimeAdicLiftingHypotheses + card Kv + k + 1) := by
      nlinarith [Nat.zero_le ((κ + i) * (card PrimeAdicLiftingHypotheses + card Kv + k))]
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool]
    calc _ ≤ (60 * c + 300) * ((κ + i + 1) * ((2 ^ i * (2 ^ κ * a)) *
          ((κ + i + 1) * (card PrimeAdicLiftingHypotheses + card Kv + k + 1)))) := ?_
      _ = _ := by ring
    generalize 2 ^ i * (2 ^ κ * a) = N at hJ' e1 e2 ⊢
    generalize (κ + i + 1) * (card PrimeAdicLiftingHypotheses + card Kv + k + 1) = M at hM ⊢
    calc _ ≤ 50 * (2 * N) * (2 * M) + (10 * (c * (κ + i + 1) * N * (3 * M)) +
          10 * (c * (κ + i + 1) * N * (3 * M))) := by gcongr <;> omega
      _ ≤ _ := by nlinarith [Nat.le_mul_of_pos_left (N * M) (show 0 < κ + i + 1 by omega),
        Nat.zero_le (N * M)]
  · have key : ∀ g h : Unit ⊕ J₁ × Equ_100 PrimeAdicLiftingHypotheses Kv → F,
        g = h ↔ g (.inl ()) = h (.inl ()) ∧ ∀ q, g (.inr q) = h (.inr q) :=
      fun _ _ => ⟨fun e => e ▸ ⟨rfl, fun _ => rfl⟩, fun ⟨a, b⟩ => funext fun t => by
        rcases t with _ | q; exacts [a, b q]⟩
    simp only [conditional_residual_eq, indicator_mul_indicator, key, Sum.elim_inl, Sum.elim_inr]
    refine indicator_congr ?_
    by_cases hC : PolynomialListBounds a κ (wt fun i => z (.inl (i, arithmeticAction_1))) <;>
      by_cases ho : z (.inr (.inl ())) = 1 <;>
      simp [hC, ho, PolynomialListBounds.le, exists_full_root_presentation, funext_iff, Prod.forall]

end
end Ari_102.PolynomialEliminationData.IndexedFunctionCompatibility
