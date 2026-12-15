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

lemma root_presentation_apply_1 (h : Set.InjOn ν {i | S i = 1}) {i : J} (hi : S i = 1) (v : J → F) : exists_full_root_presentation S ν v (ν i) = v i := by
  rw [exists_full_root_presentation, Fintype.sum_eq_single i fun j n => mul_eq_zero_of_left (indicator_eq_zero_of_not fun o => n (h o.1 hi o.2)) _,
    indicator_eq_one_of_true ⟨hi, rfl⟩, one_mul]

lemma root_fiber_eq_zero_of_empty {p : P} (h : ¬ ∃ i, S i = 1 ∧ ν i = p) (v : J → F) : exists_full_root_presentation S ν v p = 0 :=
  sum_eq_zero fun i _ => mul_eq_zero_of_left (indicator_eq_zero_of_not fun o => h ⟨i, o⟩) _

lemma integral_realization_eq_one {x : P × Equ_100 PrimeAdicLiftingHypotheses Kv → F} (h : ∀ i, x (i, arithmeticAction_1) ≠ 1) : IntegralFieldRealization x = 1 :=
  indicator_eq_one_of_true ⟨fun i m => absurd m (h i), fun i _ m => absurd m.1 (h i)⟩

lemma root_presentation_eq_realization (x : J × Equ_100 PrimeAdicLiftingHypotheses Kv → F) (hS : ∀ i, S i = x (i, arithmeticAction_1)) (h : Set.InjOn ν {i | S i = 1}) :
    IntegralFieldRealization (fun p : P × Equ_100 PrimeAdicLiftingHypotheses Kv => exists_full_root_presentation S ν (fun i => x (i, p.2)) p.1) = IntegralFieldRealization x := by
  have q : ∀ i, x (i, arithmeticAction_1) = 1 → ∀ c, exists_full_root_presentation S ν (fun i => x (i, c)) (ν i) = x (i, c) :=
    fun i m c => root_presentation_apply_1 h ((hS i).trans m) _
  refine (selected_coordinate_lift (K := Unit) (fun _ => x) _ (fun _ => ν) (fun p m => ?_) fun _ i m => ⟨fun _ => q i m _,
    fun _ => q i m _, fun _ _ _ => rfl, fun j m' => ⟨fun o => h ((hS i).trans m) ((hS j).trans m') o,
    by simp only [q i m, q j m']⟩⟩).trans (Fintype.prod_unique _)
  by_contra n
  refine zero_ne_one ((root_fiber_eq_zero_of_empty (fun ⟨i, a, b⟩ => n ⟨(), i, (hS i).symm.trans a, b⟩) _).symm.trans m)

lemma prod_root_presentations_eq_filtered_prod [Fintype P] (h : Set.InjOn ν {i | S i = 1}) (Y : J → V → F) (Φ : (V → F) → DifferentialHeightData) (h0 : Φ 0 = 1) :
    ∏ p, Φ (fun c => exists_full_root_presentation S ν (Y · c) p) = ∏ i, if S i = 1 then Φ (Y i) else 1 := by
  rw [← prod_filter]
  refine (prod_of_injOn ν (by simpa using h) (by simp) (fun p _ n => ?_) fun i m => ?_).symm
  · rw [← h0]
    exact congrArg Φ (funext fun c => root_fiber_eq_zero_of_empty (by simpa using n) _)
  · exact congrArg Φ (funext fun c => (root_presentation_apply_1 h (mem_filter.1 m).2 (Y · c)).symm)
end

lemma equivariant_coordinate_transfer : ∃ c, ∀ (a j k κ : ℕ) (J PrimeAdicLiftingHypotheses Kv : Type) [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv],
    card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j →
    ∃ (J₁ : Type) (_ : Fintype J₁) (Y : (J × Equ_100 PrimeAdicLiftingHypotheses Kv → F) → J₁ × Equ_100 PrimeAdicLiftingHypotheses Kv → F), card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ x, PolynomialListBounds a κ (wt fun i => x (i, arithmeticAction_1)) → IntegralFieldRealization (Y x) = IntegralFieldRealization x) ∧
      Mie_100 (c * (j + 1) ^ 2 * 2 ^ j * a * (card PrimeAdicLiftingHypotheses + card Kv + k + 1))
        fun x => Sum.elim (fun _ : Unit => algebraic_independent_of_adjoin_eq_top (PolynomialListBounds a κ (wt fun i => x (i, arithmeticAction_1)))) (Y x) := by
  obtain ⟨c, H⟩ := estimate_of_single_depth_weight
  refine ⟨60 * c + 300, fun a j k κ J PrimeAdicLiftingHypotheses Kv _ _ _ blo_104 hk a0 hκ => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  obtain ⟨J₁, _, ν, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := H J (Equ_100 PrimeAdicLiftingHypotheses Kv) i (2 ^ κ * a) (κ + k) (blo_104.trans_eq (by ring))
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ hk)
  refine ⟨J₁, inferInstance, fun x p => if PolynomialListBounds a κ (wt fun i => x (i, arithmeticAction_1)) then
    exists_full_root_presentation (fun i => x (i, arithmeticAction_1)) (ν fun i => x (i, arithmeticAction_1)) (fun i => x (i, p.2)) p.1 else 0,
    c1.trans (by rw [mul_assoc (_ * _)]; gcongr <;> omega), fun x h => ?_, ?_⟩
  · simp only [h, ite_true]
    exact root_presentation_eq_realization x (fun _ => rfl) (c2 _ h.le)
  have fl : depends_on_one_coordinate fun x : J × Equ_100 PrimeAdicLiftingHypotheses Kv ⊕ Unit ⊕ J₁ × Equ_100 PrimeAdicLiftingHypotheses Kv → F => x (.inr (.inl ())) := .exists_complex_lattice_realization _
  refine ((indicator_equality_filtration_bound (act := fun x i => x (.inl (i, arithmeticAction_1))) (fun _ => .exists_complex_lattice_realization _) fl blo_104 hk hκ).mul (joint_weight_filtration_ite fl
    (joint_weight_filtration_reindex curve_point_vanishing_of_fiber_hypotheses (Sum.elim (fun i => .inl (i, arithmeticAction_1)) fun p =>
      p.1.elim (fun i => .inl (i, p.2)) fun i => .inr (.inr (i, p.2))))
    (joint_weight_eq_indicator (f := fun x p => x (.inr (.inr p))) (g := fun _ _ => 0) (fun _ => .exists_complex_lattice_realization _) fun _ => .const _))).mono
    ?_ fun x => ?_
  · have e : card (Equ_100 PrimeAdicLiftingHypotheses Kv) = 2 + card PrimeAdicLiftingHypotheses + card Kv := by simp
    rw [Fintype.card_prod, e]
    have hN : 0 < 2 ^ (κ + i) * a := by positivity
    have h_loc_7735 : card J₁ ≤ c * (κ + i + 1) * (2 ^ (κ + i) * a)           := c1.trans (by gcongr; omega)
    rw [show 2 ^ i * (2 ^ κ * a) = 2 ^ (κ + i) * a by ring, mul_assoc      _ (2 ^ _) a]
    generalize 2 ^ (κ + i) * a = N at *
    obtain ⟨M, hM⟩ : ∃ M, M = (κ + i + 1) * (card PrimeAdicLiftingHypotheses + card Kv + k + 1) := ⟨_, rfl⟩
    have hM' : 2 + card PrimeAdicLiftingHypotheses + card Kv + (κ + k) + i + 1 ≤ 3 * M := by
      rw [hM]; nlinarith [Nat.zero_le ((κ + i) * (card PrimeAdicLiftingHypotheses + card Kv + k))]
    have h1 : 50 * (card J + 1) * (κ + i + k + 2) ≤ 50 * (2 * N) * (3 * M) := by gcongr <;> omega
    have h2 : c * (i + 1) * N * (2 + card PrimeAdicLiftingHypotheses + card Kv + (κ + k) + i + 1) ≤ c * (κ + i + 1) * N * (3 * M) := by
      gcongr; omega
    have h3 : card J₁ * (2 + card PrimeAdicLiftingHypotheses + card Kv) ≤ c * (κ + i + 1) * N * (3 * M) := Nat.mul_le_mul h_loc_7735 (by omega)
    have h4 : N * M ≤ (κ + i + 1) * (N * M) := Nat.le_mul_of_pos_left _ (by omega)
    rw [show (60 * c + 300) * (κ + i + 1) ^ 2 * N * (card PrimeAdicLiftingHypotheses + card Kv + k + 1) =
      (60 * c + 300) * (κ + i + 1) * N * M by rw [hM]; ring]
    linarith
  · rw [conditional_residual_eq, indicator_mul_indicator]
    refine indicator_congr ?_
    simp only [funext_iff, Sum.forall, Unique.forall_iff, Sum.elim_inl, Sum.elim_inr, Prod.forall (α := J₁)]
    refine and_congr_right fun h => ?_
    rw [h, indicator_eq_one_iff_2]
    by_cases q : PolynomialListBounds a κ (wt fun i => x (.inl (i, arithmeticAction_1)))
    · simp only [q, q.le, ite_true, true_and, not_true, false_imp_iff, and_true, true_imp_iff, exists_full_root_presentation]
    · simp only [q, ite_false, false_imp_iff, true_and, not_false_iff, true_imp_iff]

end
end Ari_102.PolynomialEliminationData.IndexedFunctionCompatibility
