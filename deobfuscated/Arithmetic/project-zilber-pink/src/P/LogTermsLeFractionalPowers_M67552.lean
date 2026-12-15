module
public import P.LocalizedIndicatorWeightSubEq_M05497
public import P.ReindexSigmaOfAdmissible_M08076
public import P.ExistsCombinedThetaData_M77173

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteModularConfigurations
open Finset FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {J PrimeAdicLiftingHypotheses Kg : Type} [Fintype J]

def permute_signed_indices (d : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (π : J → J) (z : J × Bool) : J × Bool :=
  if d z.1 (.inl true) = 1 then (π z.1, z.2) else (z.1, !z.2)
def boolean_coordinate_1 (d : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (z : J × Bool) : F :=
  if d z.1 (.inl true) = 1 then d z.1 (.inl false) else cond z.2 1 0
def adic_coordinate_extension (w : ℕ) (d : J → Bool ⊕ PrimeAdicLiftingHypotheses → F) (z : J × Bool) : PrimeAdicLiftingHypotheses ⊕ Fin w → F :=
  Sum.elim (fun k => d z.1 (.inr k)) fun i =>
    if d z.1 (.inl true) = 1 then valuation_nat_cast_eq_one_of_ne_zero w (cond z.2 1 0) i else valuation_nat_cast_eq_one_of_ne_zero w (reindex_sigma_of_admissible z.1 + 2) i

lemma transform_compatible_of_involution {w : ℕ} (hw : card J + 2 ≤ 2 ^ w) {d : J → Bool ⊕ PrimeAdicLiftingHypotheses → F} {π : J → J} (h : PositiveTraceInvolution d π) :
    transform_compatible (adic_coordinate_extension w d) (boolean_coordinate_1 d) (permute_signed_indices d π) := by
  obtain ⟨valuation_bound_weighted_family, htv⟩ : ∃ valuation_bound_weighted_family : J × Bool → ℕ,
      ∀ z, valuation_bound_weighted_family z = if d z.1 (.inl true) = 1 then cond z.2 1 0 else reindex_sigma_of_admissible z.1 + 2 := ⟨_, fun _ => rfl⟩
  have hlt : ∀ z, valuation_bound_weighted_family z < 2 ^ w := by
    intro z
    have := reindex_lt_card z.1
    rw [htv]
    split_ifs
    · cases z.2 <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
    · omega
  have hdt : ∀ z, adic_coordinate_extension w d z = Sum.elim (fun k => d z.1 (.inr k)) (valuation_nat_cast_eq_one_of_ne_zero w (valuation_bound_weighted_family z)) := by
    intro z
    funext u
    rcases u with k | i
    · rfl
    · simp only [adic_coordinate_extension, htv, Sum.elim_inr]
      split_ifs <;> rfl
  have h_loc_1044 : ∀ x y, adic_coordinate_extension w d x = adic_coordinate_extension w d y ↔ (∀ k, d x.1 (.inr k) = d y.1 (.inr k)) ∧ valuation_bound_weighted_family x = valuation_bound_weighted_family y := by
    intro x y
    rw [hdt, hdt]
    constructor
    · intro e
      refine ⟨fun k => congrFun e (.inl k), ?_⟩
      rw [← decode_encode_of_lt_two_pow (hlt x), ← decode_encode_of_lt_two_pow (hlt y)]
      exact congrArg integral_field_realization_norm_of_coords (funext fun i => congrFun e (.inr i))
    · rintro ⟨h1, h2⟩
      rw [h2]
      funext u
      rcases u with k | i
      · exact h1 k
      · rfl
  unfold transform_compatible
  rintro ⟨i, a⟩ ⟨j, b⟩
  rw [h_loc_1044, htv, htv]
  obtain ⟨-, -, hact⟩ := h i
  by_cases definable_formula_forall_of_reindex : d i (.inl true) = 1 <;> by_cases eval_tensor_polynomial : d j (.inl true) = 1 <;>
    simp only [boolean_coordinate_1, permute_signed_indices, definable_formula_forall_of_reindex, eval_tensor_polynomial, ↓reduceIte]
  · obtain ⟨hr, hm⟩ := hact definable_formula_forall_of_reindex
    have hc : cond a 1 0 = cond b 1 0 ↔ a = b := by cases a <;> cases b <;> decide
    rw [hc, Prod.mk.injEq]
    have h_le_2117 := hm j
    simp only [compatible_rows, definable_formula_forall_of_reindex, eval_tensor_polynomial, true_and] at h_le_2117
    constructor
    · rintro ⟨⟨ht, rfl⟩, eva_108⟩
      rcases h_le_2117.1 ht with rfl | rfl
      · exact absurd rfl eva_108
      · exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨h_le_2117.2 (Or.inr rfl), rfl⟩, hr⟩
  · have hpi : d (π i) (.inl true) = 1 := (((hact definable_formula_forall_of_reindex).2 (π i)).2 (Or.inr rfl)).2.1
    constructor
    · rintro ⟨⟨-, hc⟩, -⟩
      cases a <;> simp only [Bool.cond_true, Bool.cond_false] at hc <;> omega
    · intro e
      rw [Prod.mk.injEq] at e
      rw [e.1] at eval_tensor_polynomial
      exact absurd hpi eval_tensor_polynomial
  · constructor
    · rintro ⟨⟨-, hc⟩, -⟩
      cases b <;> simp only [Bool.cond_true, Bool.cond_false] at hc <;> omega
    · intro e
      rw [Prod.mk.injEq] at e
      rw [e.1] at eval_tensor_polynomial
      exact absurd eval_tensor_polynomial definable_formula_forall_of_reindex
  · constructor
    · rintro ⟨⟨-, hix⟩, hr⟩
      obtain rfl := injective_sigma_reindex (by omega : reindex_sigma_of_admissible i = reindex_sigma_of_admissible j)
      refine Prod.ext rfl ?_
      cases a <;> cases b <;> simp_all
    · intro e
      rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨⟨fun _ => rfl, rfl⟩, ?_⟩
      cases a <;> decide

omit [Fintype J] in
lemma transform_compatible_tail {X : Type} {w : ℕ} {p : X → Fin (w + 1) → F} {n : X → ℕ} {σ : X → X} (hp : ∀ z, integral_field_realization_norm_of_coords (p z) = n z)
    (h : ∀ x y, n x / 2 = n y / 2 ∧ n x % 2 ≠ n y % 2 ↔ y = σ x) :
    transform_compatible (fun z (i : Fin w) => p z i.succ) (fun z => p z 0) σ := by
  unfold transform_compatible
  intro x y
  show (fun i : Fin w => p x i.succ) = (fun i => p y i.succ) ∧ p x 0 ≠ p y 0 ↔ y = σ x
  have e1 : (fun i : Fin w => p x i.succ) = (fun i => p y i.succ) ↔
      integral_field_realization_norm_of_coords (fun i : Fin w => p x i.succ) = integral_field_realization_norm_of_coords (fun i => p y i.succ) := binary_encoding_injective.eq_iff.symm
  have e2 : p x 0 ≠ p y 0 ↔ (p x 0).val ≠ (p y 0).val := (ZMod.val_injective 2).ne_iff.symm
  have hx := binary_value_succ (p x)
  have hy := binary_value_succ (p y)
  rw [hp] at hx hy
  have affine_relation_system_and := ZMod.val_lt (p x 0)
  have ay := ZMod.val_lt (p y 0)
  rw [e1, e2, ← h x y]
  omega

omit [Fintype J] in
lemma permutation_cycle_constraint {A C : Finset J} {σ : J × Bool → J × Bool} {s : J × Bool → F} {v : F} (hσ : σ.Injective)
    (hs : ∀ z, s (σ z) = s z + 1) (hC : ∀ j ∈ C, (σ (j, false)).1 ∈ C)
    (h1 : ∀ i ∈ C, ∀ j ∈ C, (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j)
    (hA : ∀ j ∈ A, j ∈ C ∧ s (j, false) = v) : 2 * #A ≤ #C + 1 := by
  have eva_108 : ∀ a : F, a + 1 ≠ a := by decide
  have hsub : A ⊆ C := fun j hj => (hA j hj).1
  have ht : #(A.filter fun j => (σ (j, false)).2 = true) ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter] at hi hj
    exact h1 i (hA i hi.1).1 j (hA j hj.1).1 hi.2 hj.2
  have hf : #(A.filter fun j => ¬ (σ (j, false)).2 = true) ≤ #(C \ A) := by
    refine Finset.card_le_card_of_injOn (fun j => (σ (j, false)).1) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter] at hj
      have e : σ (j, false) = ((σ (j, false)).1, false) := Prod.ext rfl (Bool.eq_false_iff.2 hj.2)
      refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hC j (hA j hj.1).1, fun hm => eva_108 v ?_⟩)
      have := hs (j, false)
      rw [e, (hA _ hm).2, (hA j hj.1).2] at this
      exact this.symm
    · intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_filter] at hi hj
      have e : σ (i, false) = σ (j, false) :=
        Prod.ext hij ((Bool.eq_false_iff.2 hi.2).trans (Bool.eq_false_iff.2 hj.2).symm)
      exact (Prod.mk.inj (hσ e)).1
  have e1 := Finset.card_sdiff_add_card_eq_card hsub
  have e2 := Finset.card_filter_add_card_filter_not (s := A) (fun j => (σ (j, false)).2 = true)
  omega

variable [Fintype PrimeAdicLiftingHypotheses] [Fintype Kg]

def addition_formula_derivatives (c : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) → F) (j : J) (i : Fin (card (Bool ⊕ Kg))) : F :=
  c (j, Sum.map .inl id ((Fintype.equivFin _).symm i))
omit [Fintype J] [Fintype PrimeAdicLiftingHypotheses] in
lemma exists_matching_color_rows (c : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) → F) (i j : J) : integral_field_realization_norm_of_coords (addition_formula_derivatives c i) = integral_field_realization_norm_of_coords (addition_formula_derivatives c j) ↔
    (∀ b, c (i, .inl (.inl b)) = c (j, .inl (.inl b))) ∧ ∀ t, c (i, .inr t) = c (j, .inr t) := by
  rw [binary_encoding_injective.eq_iff]
  constructor
  · intro h
    refine ⟨fun b => ?_, fun t => ?_⟩
    · simpa [addition_formula_derivatives] using congrFun h (Fintype.equivFin _ (.inl b))
    · simpa [addition_formula_derivatives] using congrFun h (Fintype.equivFin _ (.inr t))
  · rintro ⟨h1, h2⟩
    funext u
    obtain ⟨v, rfl⟩ := (Fintype.equivFin (Bool ⊕ Kg)).surjective u
    rcases v with b | t <;> simp [addition_formula_derivatives, h1, h2]

def signed_index (z : J × Bool) : ℕ := cond z.2 (card J) 0 + reindex_sigma_of_admissible z.1
lemma signed_index_injective : (signed_index : J × Bool → ℕ).Injective := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hi := reindex_lt_card i
  have hj := reindex_lt_card j
  cases a <;> cases b <;> simp only [signed_index, Bool.cond_true, Bool.cond_false] at h
  · rw [injective_sigma_reindex (by omega : reindex_sigma_of_admissible i = reindex_sigma_of_admissible j)]
  · omega
  · omega
  · rw [injective_sigma_reindex (by omega : reindex_sigma_of_admissible i = reindex_sigma_of_admissible j)]
lemma signed_index_lt_twice_card (z : J × Bool) : signed_index z < 2 * card J := by
  have := reindex_lt_card z.1
  cases h : z.2 <;> simp [signed_index, h] <;> omega

lemma log_terms_le_fractional_powers {n σ : ℕ} (h : n ≤ 2 ^ σ) : 2 * n < 2 ^ (σ + 2) ∧ n + 2 ≤ 2 ^ (σ + 2) := by
  have h1 := Nat.one_le_two_pow (n := σ)
  rw [pow_add]
  generalize 2 ^ σ = m at *
  norm_num
  omega

lemma finite_encoding_bound_1 {σ : ℕ} (blo_104 : card J ≤ 2 ^ σ) (π : (J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) → F) → J → J)
    (ν : (J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) → F) → J × Bool → J × Bool)
    (hν : ∀ c x y, localized_indicator_weight_sub_eq (fun z => integral_field_realization_norm_of_coords (addition_formula_derivatives c z.1) * 2 ^ (σ + 2) + signed_index z) x / 2 =
      localized_indicator_weight_sub_eq (fun z => integral_field_realization_norm_of_coords (addition_formula_derivatives c z.1) * 2 ^ (σ + 2) + signed_index z) y / 2 ∧
      localized_indicator_weight_sub_eq (fun z => integral_field_realization_norm_of_coords (addition_formula_derivatives c z.1) * 2 ^ (σ + 2) + signed_index z) x % 2 ≠
      localized_indicator_weight_sub_eq (fun z => integral_field_realization_norm_of_coords (addition_formula_derivatives c z.1) * 2 ^ (σ + 2) + signed_index z) y % 2 ↔ y = ν c x) :
    int_102 (fun x : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J → F => PositiveTraceInvolution (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (5 * 10 ^ 6 * card J * (card PrimeAdicLiftingHypotheses + card Kg + σ + 1) ^ 3) fun x => (fun j => x (.inr j)) = fun j =>
      max_101 (permute_signed_indices (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i))) (ν fun i => x (.inl i)) (j, false) +
        x (.inl (j, .inl (.inl false))) := by
  have hr := log_terms_le_fractional_powers blo_104
  have hX : card (J × Bool) < 2 ^ (σ + 2) := by
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm]; exact hr.1
  have hdl : ∀ y : J × Bool, signed_index y < 2 ^ (σ + 2) := fun y => (signed_index_lt_twice_card y).trans hr.1
  have h1 := joint_weight_filtration_forall (ι := (J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (p := fun (y : J × Bool) (z : ((J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inr (y, .inl false)) =
      boolean_coordinate_1 (fun j k => z (.inl (.inl (j, .inl k)))) y) fun y =>
    joint_weight_filtration_ternary (f := fun (z : ((J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inr (y, .inl false))) (g := fun (z : ((J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inl (y.1, .inl (.inl true)))))
      (k := fun (z : ((J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inl (y.1, .inl (.inl false))))) ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩
      ⟨_, id, fun _ => rfl⟩ fun a g k => a = if g = 1 then k else cond y.2 1 0
  have h2 := finite_encoding_dependence (ι := (J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (h := card (Bool ⊕ Kg)) hX signed_index_injective hdl (k := fun (z : ((J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => addition_formula_derivatives (fun i => z (.inl (.inl i))) y.1)
    (p := fun (z : ((J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y t => z (.inr (y, .inr t))) (fun _ _ => ⟨_, id, fun _ => rfl⟩) (fun _ _ => ⟨_, id, fun _ => rfl⟩)
  have h3 := single_coordinate_dependence_comparison (ι := (J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses ⊕ Fin (σ + 2)) (parity_subring := Fin (σ + 1)) hX
    (T := fun (z : ((J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => adic_coordinate_extension (σ + 2) (fun j k => z (.inl (.inl (j, .inl k)))) y)
    (S := fun (z : ((J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y i => z (.inr (y, .inr i.succ))) (r := fun (z : ((J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => z (.inr (y, .inl false)))
    (r' := fun (z : ((J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => z (.inr (y, .inr 0))) (o := fun (z : ((J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => z (.inr (y, .inl true)))
    (fun y k => by
      rcases k with k | i
      · exact ⟨_, id, fun _ => rfl⟩
      · exact ⟨_, fun a => if a = 1 then valuation_nat_cast_eq_one_of_ne_zero (σ + 2) (cond y.2 1 0) i else valuation_nat_cast_eq_one_of_ne_zero (σ + 2) (reindex_sigma_of_admissible y.1 + 2) i,
          fun _ => rfl⟩)
    (fun _ _ => ⟨_, id, fun _ => rfl⟩) (fun _ => ⟨_, id, fun _ => rfl⟩) (fun _ => ⟨_, id, fun _ => rfl⟩)
    (fun _ => ⟨_, id, fun _ => rfl⟩)
    (fun (z : ((J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => permute_signed_indices (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))))
    (fun (z : ((J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => ν fun i => z (.inl (.inl i)))
  have h4 := joint_weight_filtration_forall (ι := (J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (p := fun (j : J) (z : ((J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inr j)) = z (.inr ((j, false), .inl true)) +
      z (.inl (.inl (j, .inl (.inl false))))) fun j =>
    joint_weight_filtration_ternary (f := fun (z : ((J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inr j))) (g := fun (z : ((J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inr ((j, false), .inl true)))
      (k := fun (z : ((J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inl (j, .inl (.inl false))))) ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩
      ⟨_, id, fun _ => rfl⟩ fun a b c => a = b + c
  have MatrixPolynomial_1 := int_102.reindex_bounded_family (P := fun (z : ((J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => PositiveTraceInvolution (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))))
    (joint_weight_filtration_and h1 h2) fun _ _ => Iff.rfl
  have root_pairing_trichotomy_2 := h3.mono le_rfl (P' := fun (z : ((J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => PositiveTraceInvolution (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))) ∧
      ((∀ y : J × Bool, z (.inr (y, .inl false)) = boolean_coordinate_1 (fun j k => z (.inl (.inl (j, .inl k)))) y) ∧
      ∀ y, integral_field_realization_norm_of_coords (fun t => z (.inr (y, .inr t))) = localized_indicator_weight_sub_eq (fun y => integral_field_realization_norm_of_coords (addition_formula_derivatives (fun i => z (.inl (.inl i))) y.1) * 2 ^ (σ + 2) + signed_index y) y))
    (fun z hz => by
      refine ⟨?_, transform_compatible_tail (fun y => hz.2.2 y) (hν _)⟩
      have e : (fun y => z (.inr (y, .inl false))) = boolean_coordinate_1 (fun j k => z (.inl (.inl (j, .inl k)))) := funext hz.2.1
      simp only [e]
      exact transform_compatible_of_involution hr.2 hz.1) fun _ _ => Iff.rfl
  have derivative_independence := int_102.reindex_bounded_family (P := fun (z : ((J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => (PositiveTraceInvolution (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))) ∧
      ((∀ y : J × Bool, z (.inr (y, .inl false)) = boolean_coordinate_1 (fun j k => z (.inl (.inl (j, .inl k)))) y) ∧
      ∀ y, integral_field_realization_norm_of_coords (fun t => z (.inr (y, .inr t))) = localized_indicator_weight_sub_eq (fun y => integral_field_realization_norm_of_coords (addition_formula_derivatives (fun i => z (.inl (.inl i))) y.1) * 2 ^ (σ + 2) + signed_index y) y)) ∧
      ∀ y, z (.inr (y, .inl true)) = max_101 (permute_signed_indices (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))))
        (ν fun i => z (.inl (.inl i))) y) h4 fun _ _ => Iff.rfl
  have A := int_102.eve_100 MatrixPolynomial_1 (int_102.eve_100 root_pairing_trichotomy_2 derivative_independence)
  have E := int_102.elim (P := fun x : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J → F => PositiveTraceInvolution (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
    (B := (J × Bool) × (Bool ⊕ Fin (σ + 2))) (q := fun x : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J → F => (fun j => x (.inr j)) = fun j =>
      max_101 (permute_signed_indices (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i))) (ν fun i => x (.inl i)) (j, false) +
        x (.inl (j, .inl (.inl false)))) A
    (fun (x : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) ⊕ J → F) (u : (J × Bool) × (Bool ⊕ Fin (σ + 2))) => Sum.elim (fun b => cond b (max_101 (permute_signed_indices (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
        (ν fun i => x (.inl i)) u.1) (boolean_coordinate_1 (fun j k => x (.inl (j, .inl k))) u.1))
      (fun t => valuation_nat_cast_eq_one_of_ne_zero (σ + 2) (localized_indicator_weight_sub_eq (fun y => integral_field_realization_norm_of_coords (addition_formula_derivatives (fun i => x (.inl i)) y.1) * 2 ^ (σ + 2) + signed_index y) u.1) t) u.2)
    (by
      intro x b hx
      constructor
      · rintro ⟨⟨e1, e2⟩, spe_100, finite_prime_condition_of_max_valuation_diff⟩
        refine ⟨funext fun pair_condition_1 => ?_, funext fun j => ?_⟩
        · obtain ⟨y, (_ | _) | t⟩ := pair_condition_1
          · exact e1 y
          · exact spe_100 y
          · exact congrFun (tuple_eq_of_code (e2 y)) t
        · exact (finite_prime_condition_of_max_valuation_diff j).trans (congrArg (· + x (.inl (j, .inl (.inl false)))) (spe_100 (j, false)))
      · rintro ⟨rfl, hq⟩
        exact ⟨⟨fun y => rfl, fun y => decode_encode_of_lt_two_pow ((indicator_index_le_rank _ _).trans_lt hX)⟩, fun y => rfl,
          fun j => congrFun hq j⟩)
  refine E.mono ?_ (fun _ h => h) fun _ _ => Iff.rfl
  have key : ∀ a g s : ℕ, 2 * (s + 4) + 3 + 6000 * (g + 2 * s + 7) * (s + 4) ^ 2 +
      40000 * (a + 3 * s + 6) * (s + 4) ^ 2 ≤ 5 * 10 ^ 6 * (a + g + s + 1) ^ 3 := by
    intro a g s
    have hb : 1 ≤ a + g + s + 1 := by omega
    have h4 : s + 4 ≤ 4 * (a + g + s + 1) := by omega
    have h7 : g + 2 * s + 7 ≤ 7 * (a + g + s + 1) := by omega
    have abv_100 : a + 3 * s + 6 ≤ 6 * (a + g + s + 1) := by omega
    generalize a + g + s + 1 = β at *
    have hq : (s + 4) ^ 2 ≤ 16 * β ^ 2 := by nlinarith
    have h_loc_14860 := Nat.mul_le_mul h7 hq
    have eval_zero_combination_eq_sq := Nat.mul_le_mul abv_100 hq
    have hb2 : β ≤ β ^ 3 := by nlinarith
    nlinarith
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
  have := Nat.mul_le_mul_left (card J) (key (card PrimeAdicLiftingHypotheses) (card Kg) σ)
  nlinarith

lemma modular_transition {σ : ℕ} (blo_104 : card J ≤ 2 ^ σ) : ∃ t : (J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) → F) → J → F,
    Mie_100 (10 ^ 8 * card J * (card PrimeAdicLiftingHypotheses + card Kg + σ + 1) ^ 3) t ∧ ∀ c, lifting_coefficient_condition (fun j k => c (j, .inl k)) →
      (∀ i j, compatible_rows (fun j k => c (j, .inl k)) i j → t c i = t c j) ∧ ∀ (γ : Kg → F) (ρ v : F),
        2 * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) ∧ t c j = v} ≤
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k} + 1 := by
  rcases Nat.eq_zero_or_pos (card J) with h0 | hpos
  · have : IsEmpty J := Fintype.card_eq_zero_iff.1 h0
    refine ⟨fun _ _ => 0, ?_, fun c _ => ⟨fun i => isEmptyElim i, fun γ ρ v => by simp⟩⟩
    unfold Mie_100
    refine exists_bounded_sum_product_representation.2 ⟨Empty, Empty, inferInstance, inferInstance, Empty.elim, Empty.elim, by simp, by simp,
      fun x => ?_⟩
    simp [algebraic_independent_of_adjoin_eq_top, funext_iff]
  have hr := log_terms_le_fractional_powers blo_104
  choose π hπ using fun c : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) → F => exi_104 (fun j k => c (j, .inl k))
  have hdl : ∀ y : J × Bool, signed_index y < 2 ^ (σ + 2) := fun y => (signed_index_lt_twice_card y).trans hr.1
  have hb : ∀ i j : J, signed_index (i, false) < signed_index (j, true) := by
    intro i j
    have := reindex_lt_card i
    simp only [signed_index, Bool.cond_true, Bool.cond_false]
    omega
  choose ν h_loc_14326 h_le_6071 h_le_1983 using fun c : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) → F =>
    exists_block_reindexing (fun j => integral_field_realization_norm_of_coords (addition_formula_derivatives c j)) signed_index_injective hdl hb
  have hpp := finite_encoding_bound_1 blo_104 π ν h_loc_14326
  have h_loc_15804 : differential_data_joint_weight_filtration (1002 * (card J * (card PrimeAdicLiftingHypotheses + card Empty + 2 * σ + 4) * (σ + 1) ^ 2))
      fun c : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) → F => algebraic_independent_of_adjoin_eq_top (lifting_coefficient_condition fun j k => c (j, .inl k)) := by
    refine joint_weight_filtration_congr (joint_weight_filtration_reindex (joint_weight_bound (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Empty) le_rfl blo_104 le_rfl)
      fun p => (p.1, Sum.elim Sum.inl Empty.elim p.2)) fun c => ?_
    simp only [IntegralFieldRealization]
    congr 1
    exact propext ⟨fun h => ⟨h, fun _ _ _ k => k.elim⟩, And.left⟩
  have h_le_3987 := int_102.lie_word_functional_of_graph_condition (P := fun c : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kg) → F => lifting_coefficient_condition fun j k => c (j, .inl k))
    (g := fun c j => max_101 (permute_signed_indices (fun j k => c (j, .inl k)) (π c)) (ν c) (j, false) + c (j, .inl (.inl false)))
    h_loc_15804 (hpp.mono le_rfl (fun z hz => hπ _ hz) fun _ _ => Iff.rfl)
  refine ⟨_, lie_word_functional_mono h_le_3987 ?_, fun c wed_100 => ?_⟩
  · have key : ∀ n a g s : ℕ, 1 ≤ n → 10 * (1002 * (n * (a + 0 + 2 * s + 4) * (s + 1) ^ 2) +
        5 * 10 ^ 6 * n * (a + g + s + 1) ^ 3 + n) + 3 ≤ 10 ^ 8 * n * (a + g + s + 1) ^ 3 := by
      intro n a g s hn
      have h4 : a + 0 + 2 * s + 4 ≤ 4 * (a + g + s + 1) := by omega
      have h1 : s + 1 ≤ a + g + s + 1 := by omega
      have hb : 1 ≤ a + g + s + 1 := by omega
      generalize a + g + s + 1 = β at *
      have hq : (s + 1) ^ 2 ≤ β ^ 2 := Nat.pow_le_pow_left h1 2
      have e := Nat.mul_le_mul h4 hq
      have h_mem_2364 : 1 ≤ β ^ 3 := Nat.one_le_pow _ _ hb
      have hnb : n ≤ n * β ^ 3 := Nat.le_mul_of_pos_right n h_mem_2364
      have e2 : n * (a + 0 + 2 * s + 4) * (s + 1) ^ 2 ≤ n * (4 * β ^ 3) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left n (by nlinarith)
      nlinarith
    rw [Fintype.card_empty]
    exact key _ _ _ _ hpos
  simp only [wed_100, ↓reduceIte]
  have hI := hπ c wed_100
  have hmt := transform_compatible_of_involution hr.2 hI
  have h_loc_21403 : ∀ z, ν c z ≠ z := fun z e => ((h_loc_14326 c z (ν c z)).2 rfl).2 (by rw [e])
  have h_loc_3788 : Function.Involutive (ν c) := fun x =>
    ((h_loc_14326 c (ν c x) x).1 (let h := (h_loc_14326 c x (ν c x)).2 rfl; ⟨h.1.symm, Ne.symm h.2⟩)).symm
  have h_loc_17759 := involution_index_succ (fun x => hmt.exists_weight_parity_involution x) hmt.eval_ne_zero_iff_eventually h_loc_3788 h_loc_21403
  refine ⟨fun i j hij => ?_, fun γ ρ v => ?_⟩
  · obtain ⟨-, -, hact⟩ := hI i
    rcases ((hact hij.1).2 j).1 hij with rfl | rfl
    · rfl
    · have hd : permute_signed_indices (fun j k => c (j, .inl k)) (π c) (i, false) = (π c i, false) := by
        simp [permute_signed_indices, hij.1]
      have hs := (h_loc_17759 (i, false)).1
      rw [hd] at hs
      have two : ∀ a b : F, a ≠ b → b = a + 1 := by decide
      have h_loc_9652 := two _ _ (hact hij.1).1
      have neg_eq_of_pairing_le_neg_two : ∀ a b : F, a + b = a + 1 + (b + 1) := by decide
      rw [hs]
      exact (neg_eq_of_pairing_le_neg_two _ _).trans (congrArg _ h_loc_9652.symm)
  · have exists_root_action_scalar : ∀ i j, (c (i, .inl (.inl true)) = 1 ∧ c (i, .inl (.inl false)) = ρ ∧ ∀ k, c (i, .inr k) = γ k) →
        (integral_field_realization_norm_of_coords (addition_formula_derivatives c i) = integral_field_realization_norm_of_coords (addition_formula_derivatives c j) ↔
          c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) := by
      rintro i j ⟨a, r, g⟩
      rw [exists_matching_color_rows]
      constructor
      · rintro ⟨hb, ht⟩
        exact ⟨(hb true).symm.trans a, (hb false).symm.trans r, fun k => (ht k).symm.trans (g k)⟩
      · rintro ⟨a', r', g'⟩
        refine ⟨fun b => ?_, fun k => (g k).trans (g' k).symm⟩
        cases b
        · exact r.trans r'.symm
        · exact a.trans a'.symm
    refine permutation_cycle_constraint (σ := ν c) (s := max_101 (permute_signed_indices (fun j k => c (j, .inl k)) (π c)) (ν c)) (v := v - ρ)
      h_loc_3788.injective (fun z => (h_loc_17759 z).2) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (exists_root_action_scalar j _ hj).1 (h_le_6071 c (j, false)).symm
    · intro i hi j hj hti integral_polynomial_relation_holds
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact h_le_1983 c i j ((exists_root_action_scalar i j hi).2 hj) hti integral_polynomial_relation_holds
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨hj.1, ?_⟩
      rw [← hj.2, hj.1.2.1]
      ring

end
end Ari_102.PolynomialEliminationData.FiniteModularConfigurations
