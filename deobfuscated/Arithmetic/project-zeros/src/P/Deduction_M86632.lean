module

public import P.FiniteEvaluationBound_M75134

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
noncomputable section

lemma finite_matrix_family_condition.option_equiv_marked_label {p : IndexedFrame} {k : ℕ} {X X' R : Type} [Fintype X] [Fintype X'] [Fintype R]
    {f : X → DifferentialHeightData} {scaled_pair_sum : R → Option (ℕ × Bool)} {V : (R → F) → X → DifferentialHeightData} (H : finite_matrix_family_condition p k f scaled_pair_sum V)
    (e : X' ≃ X) :
    finite_matrix_family_condition p k (fun x => f (e x)) scaled_pair_sum fun κ x => V κ (e x) := by
  unfold finite_matrix_family_condition at H ⊢
  refine ⟨H.1, fun Q _ hQ L hL hn => ?_⟩
  have e1 : ∀ {M : Type} [AddCommMonoid M] (g : (Q → X) → M),
      ∑ y, g y = ∑ x : Q → X', g fun q => e (x q) := fun g =>
    (Fintype.sum_equiv (.piCongrRight fun _ => e) _ g fun _ => rfl).symm
  simpa only [e1, Equiv.symm_apply_apply] using H.2 Q hQ (fun y => L fun q => e.symm (y q))
    (fun _ => hL _) (by simpa only [e1, Equiv.symm_apply_apply])

namespace FiniteEnumeration_5
variable {RationalMatrixFamilyBounds FiniteComparisonData S relation_witness_compatible CompatibleLevelOperators : Type} {l : ℕ}

abbrev ValuedLinearData (S RationalMatrixFamilyBounds : Type) (l : ℕ) := Bool × S × modular_matrix_space l ⊕ RationalMatrixFamilyBounds × modular_matrix_space l

def name (nm : S → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData)) : ValuedLinearData S RationalMatrixFamilyBounds l → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData) × modular_matrix_space l :=
  Sum.elim (fun a => (cond a.1 (nm a.2.1) none, a.2.2)) fun a => (some (.inl a.1), a.2)

def evaluate_linear_data (v : S → BoundedLatticePairs l) (x : RationalMatrixFamilyBounds → BoundedLatticePairs l) : ValuedLinearData S RationalMatrixFamilyBounds l → F :=
  Sum.elim (fun a => cond a.1 (v a.2.1 a.2.2) 0) fun a => x a.1 a.2

def Deduction_1 (nm : S → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData)) (v : S → BoundedLatticePairs l) (x : RationalMatrixFamilyBounds → BoundedLatticePairs l) : Prop :=
  ∀ a b : ValuedLinearData S RationalMatrixFamilyBounds l, name nm a = name nm b → evaluate_linear_data v x a = evaluate_linear_data v x b

lemma deduction_of_sum_elim (nm : S → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData)) (x : RationalMatrixFamilyBounds → BoundedLatticePairs l) (y : FiniteComparisonData → BoundedLatticePairs l) :
    Deduction_1 nm (fun s => (nm s).elim 0 (Sum.elim x y)) x := by
  rintro (⟨_ | _, s, p⟩ | ⟨o, p⟩) (⟨_ | _, t, q⟩ | ⟨o', q⟩) h <;> simp_all [name, evaluate_linear_data] <;>
    simp [← h.1]

lemma Deduction_1.filtration_polynomial_data {nm : S → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData)} {v : S → BoundedLatticePairs l} {x : RationalMatrixFamilyBounds → BoundedLatticePairs l} (h : Deduction_1 nm v x) :
    ∃ y : FiniteComparisonData → BoundedLatticePairs l, (∀ t, (∀ s, nm s ≠ some (.inr t)) → y t = 0) ∧
      ∀ s, v s = (nm s).elim 0 (Sum.elim x y) := by
  refine ⟨fun t => if h : ∃ s, nm s = some (.inr t) then v h.choose else 0,
    fun t ht => dif_neg fun ⟨s, hs⟩ => ht s hs, fun s => funext fun p => ?_⟩
  rcases hs : nm s with _ | o | t
  · exact h (.inl (true, s, p)) (.inl (false, s, p)) (by simp [name, hs])
  · exact h (.inl (true, s, p)) (.inr (o, p)) (by simp [name, hs])
  · have hx : ∃ s, nm s = some (.inr t) := ⟨s, hs⟩
    simp only [Option.elim_some, Sum.elim_inr, dif_pos hx]
    exact h (.inl (true, s, p)) (.inl (true, hx.choose, p)) (by simp [name, hs, hx.choose_spec])

def exists_bounded_projection_code (extension_set_of_finset : Option RationalMatrixFamilyBounds → relation_witness_compatible → F) (bounded_weighted_family_estimate : Option FiniteComparisonData → CompatibleLevelOperators → F) (n : Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData) × modular_matrix_space l) :
    (relation_witness_compatible ⊕ CompatibleLevelOperators) ⊕ Fin l → F :=
  Sum.elim (Sum.elim (extension_set_of_finset (n.1.bind Sum.getLeft?)) (bounded_weighted_family_estimate (n.1.bind Sum.getRight?))) n.2

lemma binary_encoding_inj_on (extension_set_of_finset : Option RationalMatrixFamilyBounds ↪ (relation_witness_compatible → F)) (bounded_weighted_family_estimate : Option FiniteComparisonData ↪ (CompatibleLevelOperators → F)) :
    (exists_bounded_projection_code (l := l) extension_set_of_finset bounded_weighted_family_estimate).Injective := by
  rintro ⟨a, p⟩ ⟨b, q⟩ h
  have h1 := extension_set_of_finset.injective (funext fun k => congrFun h (.inl (.inl k)))
  have h2 := bounded_weighted_family_estimate.injective (funext fun k => congrFun h (.inl (.inr k)))
  obtain rfl : p = q := funext fun k => congrFun h (.inr k)
  clear h
  rcases a with _ | a | a <;> rcases b with _ | b | b <;> simp_all

variable {fin_200 iterated_ratio_closure EvenHeightInequalities : Type}

def comparison_alternative (tg : fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)) (s : fin_200 × EvenHeightInequalities) : Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData) :=
  (tg s.1 s.2).map (Sum.map id Prod.fst)

lemma target_avoidance_iff {tg : fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)} {t : FiniteComparisonData} :
    (∀ s, comparison_alternative tg s ≠ some (.inr t)) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := by
  refine ⟨fun h b j s e => h (j, s) (by simp [comparison_alternative, e]), fun h ⟨j, s⟩ e => ?_⟩
  rcases hj : tg j s with _ | o | ⟨t', b⟩ <;> simp [comparison_alternative, hj] at e
  exact h b j s (e ▸ hj)

lemma reindexed_optional_assignment_eval (tg : fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)) (x : RationalMatrixFamilyBounds → BoundedLatticePairs l) (y : FiniteComparisonData → BoundedLatticePairs l)
    (j : fin_200) (s : EvenHeightInequalities) :
    (comparison_alternative tg (j, s)).elim 0 (Sum.elim x y) = (tg j s).elim 0 (Sum.elim x fun t => y t.1) := by
  simp only [comparison_alternative]
  rcases tg j s with _ | o | ⟨t, b⟩ <;> rfl

def relation_generator_set (w : fin_200 × (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) → F) (s : fin_200 × EvenHeightInequalities) : BoundedLatticePairs l := fun p => w (s.1, .inr (s.2, p))

def family_step_condition (separating_coordinates_smul : fin_200 → iterated_ratio_closure → F) (tg : fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)) (x : RationalMatrixFamilyBounds → BoundedLatticePairs l)
    (w : fin_200 × (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) → F) : Prop :=
  (∀ k : fin_200 × iterated_ratio_closure, w (k.1, .inl k.2) = separating_coordinates_smul k.1 k.2) ∧ Deduction_1 (comparison_alternative tg) (relation_generator_set w) x

lemma finite_comparison_selector [Fintype FiniteComparisonData] [Fintype fin_200] [Fintype iterated_ratio_closure] [Fintype EvenHeightInequalities]
    {E : (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l → F) → DifferentialHeightData} {separating_coordinates_smul : fin_200 → iterated_ratio_closure → F} {tg : fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)}
    {v : (RationalMatrixFamilyBounds → BoundedLatticePairs l) → DifferentialHeightData} (h : matrix_witness_selector E separating_coordinates_smul tg v) (x : RationalMatrixFamilyBounds → BoundedLatticePairs l) :
    v x = ∑ w, algebraic_independent_of_adjoin_eq_top (family_step_condition separating_coordinates_smul tg x w) * ∏ j, E fun i => w (j, i) := by
  rw [h.2.2 x]
  refine prod_filter_eq_of_bijection (fun y k => Sum.elim (separating_coordinates_smul k.1)
    (fun p => (tg k.1 p.1).elim 0 (Sum.elim x fun t => y t.1) p.2) k.2) ?_ ?_ ?_
  · intro y _
    refine ⟨⟨fun _ => rfl, ?_⟩, rfl⟩
    convert deduction_of_sum_elim (comparison_alternative tg) x y using 1
    exact funext fun s => (reindexed_optional_assignment_eval tg x y s.1 s.2).symm
  · intro a b ha hb he
    funext t
    by_cases ht : ∀ c j s, tg j s ≠ some (.inr (t, c))
    · rw [ha t ht, hb t ht]
    · push_neg at ht
      obtain ⟨c, j, s, hjs⟩ := ht
      exact funext fun p => by simpa [hjs] using congrFun he (j, .inr (s, p))
  · intro w hw
    obtain ⟨y, hy0, hy⟩ := hw.2.filtration_polynomial_data
    refine ⟨y, fun t ht => hy0 t (target_avoidance_iff.2 ht), funext fun ⟨j, k⟩ => ?_⟩
    rcases k with a | ⟨s, p⟩
    · exact (hw.1 (j, a)).symm
    · have e := congrFun (hy (j, s)) p
      rw [reindexed_optional_assignment_eval] at e
      exact e.symm

abbrev adic_lift_compatibility (fin_200 iterated_ratio_closure EvenHeightInequalities relation_witness_compatible CompatibleLevelOperators : Type) := fin_200 × (iterated_ratio_closure ⊕ EvenHeightInequalities × (relation_witness_compatible ⊕ CompatibleLevelOperators ⊕ Unit))

def extend_assignment (extension_set_of_finset : Option RationalMatrixFamilyBounds → relation_witness_compatible → F) (c : adic_lift_compatibility fin_200 iterated_ratio_closure EvenHeightInequalities relation_witness_compatible CompatibleLevelOperators → F) :
    ValuedLinearData (fin_200 × EvenHeightInequalities) RationalMatrixFamilyBounds l → (relation_witness_compatible ⊕ CompatibleLevelOperators) ⊕ Fin l → F :=
  Sum.elim (fun a => Sum.elim (fun k => cond a.1 (c (a.2.1.1, .inr (a.2.1.2, k.map id .inl))) 0)
    a.2.2) fun a => Sum.elim (Sum.elim (extension_set_of_finset (some a.1)) 0) a.2

lemma exists_reduced_target_family {extension_set_of_finset : Option RationalMatrixFamilyBounds → relation_witness_compatible → F} {bounded_weighted_family_estimate : Option FiniteComparisonData → CompatibleLevelOperators → F} (h0 : extension_set_of_finset none = 0)
    (h_loc_23187 : bounded_weighted_family_estimate none = 0) (separating_coordinates_smul : fin_200 → iterated_ratio_closure → F) (tg : fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool))
    (a : ValuedLinearData (fin_200 × EvenHeightInequalities) RationalMatrixFamilyBounds l) :
    extend_assignment extension_set_of_finset (weighted_family_map extension_set_of_finset bounded_weighted_family_estimate separating_coordinates_smul tg) a = exists_bounded_projection_code extension_set_of_finset bounded_weighted_family_estimate (name (comparison_alternative tg) a) := by
  rcases a with ⟨_ | _, ⟨j, s⟩, p⟩ | ⟨o, p⟩ <;> ext ((k | k) | k) <;>
    simp [extend_assignment, weighted_family_map, exists_bounded_projection_code, name, comparison_alternative, *] <;>
    rcases tg j s with _ | o | ⟨t, b⟩ <;> simp [*]

def compatible_lattice_coefficients (extension_set_of_finset : Option RationalMatrixFamilyBounds → relation_witness_compatible → F) (c : adic_lift_compatibility fin_200 iterated_ratio_closure EvenHeightInequalities relation_witness_compatible CompatibleLevelOperators → F) (x : RationalMatrixFamilyBounds → BoundedLatticePairs l)
    (w : fin_200 × (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) → F) : Prop :=
  (∀ k : fin_200 × iterated_ratio_closure, w (k.1, .inl k.2) = c (k.1, .inl k.2)) ∧
    ∀ a b : ValuedLinearData (fin_200 × EvenHeightInequalities) RationalMatrixFamilyBounds l, extend_assignment extension_set_of_finset c a = extend_assignment extension_set_of_finset c b → evaluate_linear_data (relation_generator_set w) x a = evaluate_linear_data (relation_generator_set w) x b

lemma target_family_of_embedding {extension_set_of_finset : Option RationalMatrixFamilyBounds ↪ (relation_witness_compatible → F)} {bounded_weighted_family_estimate : Option FiniteComparisonData ↪ (CompatibleLevelOperators → F)} (h0 : extension_set_of_finset none = 0)
    (h_loc_23187 : bounded_weighted_family_estimate none = 0) (separating_coordinates_smul : fin_200 → iterated_ratio_closure → F) (tg : fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool))
    (x : RationalMatrixFamilyBounds → BoundedLatticePairs l) (w : fin_200 × (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) → F) :
    compatible_lattice_coefficients extension_set_of_finset (weighted_family_map extension_set_of_finset bounded_weighted_family_estimate separating_coordinates_smul tg) x w ↔ family_step_condition separating_coordinates_smul tg x w := by
  simp [compatible_lattice_coefficients, family_step_condition, Deduction_1, weighted_family_map, exists_reduced_target_family h0 h_loc_23187, (binary_encoding_inj_on extension_set_of_finset bounded_weighted_family_estimate).eq_iff]

lemma finite_relation_witness_bound [Fintype RationalMatrixFamilyBounds] [Fintype fin_200] [Fintype iterated_ratio_closure] [Fintype EvenHeightInequalities] [Fintype relation_witness_compatible] [Fintype CompatibleLevelOperators]
    {ι : Type} {σ : ℕ} (extension_set_of_finset : Option RationalMatrixFamilyBounds → relation_witness_compatible → F) (rc : adic_lift_compatibility fin_200 iterated_ratio_closure EvenHeightInequalities relation_witness_compatible CompatibleLevelOperators → ι)
    (reindex_sum_matrix : RationalMatrixFamilyBounds × modular_matrix_space l → ι) (rw : fin_200 × (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) → ι)
    (hσ : card (ValuedLinearData (fin_200 × EvenHeightInequalities) RationalMatrixFamilyBounds l) ≤ 2 ^ σ) :
    differential_data_joint_weight_filtration (card (fin_200 × iterated_ratio_closure) + 1000 * card (ValuedLinearData (fin_200 × EvenHeightInequalities) RationalMatrixFamilyBounds l) * (card relation_witness_compatible + card CompatibleLevelOperators + l + 2) *
      (σ + 1) ^ 2)
      fun z : ι → F =>
        algebraic_independent_of_adjoin_eq_top (compatible_lattice_coefficients extension_set_of_finset (fun k => z (rc k)) (fun o p => z (reindex_sum_matrix (o, p))) fun k => z (rw k)) := by
  letI : Val := Val.aeval_zero_of_universal_vanishing
  have hι : ∀ a : ValuedLinearData (fin_200 × EvenHeightInequalities) RationalMatrixFamilyBounds l, Nonempty ι := by
    rintro (⟨_, s, p⟩ | a)
    exacts [⟨rw (s.1, .inr (s.2, p))⟩, ⟨reindex_sum_matrix a⟩]
  have hA := joint_weight_filtration_forall fun k : fin_200 × iterated_ratio_closure => joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (rw (k.1, .inl k.2)))
    (depends_on_one_coordinate.exists_complex_lattice_realization (rc (k.1, .inl k.2))) (depends_on_one_coordinate.exists_complex_lattice_realization (rc (k.1, .inl k.2))) fun a b _ => a = b
  have hB := coordinate_field_cons _ _ _ Unit σ (fun z a => extend_assignment extension_set_of_finset (fun k => z (rc k)) a)
    (fun z a _ => evaluate_linear_data (relation_generator_set fun k => z (rw k)) (fun o p => z (reindex_sum_matrix (o, p))) a) hσ
    (fun a k => by
      haveI := hι a
      rcases a with ⟨_ | _, s, p⟩ | ⟨o, p⟩ <;> rcases k with (k | k) | k <;> dsimp [extend_assignment] <;>
        first | exact depends_on_one_coordinate.exists_complex_lattice_realization _ | exact depends_on_one_coordinate.const _)
    (fun a _ => by
      haveI := hι a
      rcases a with ⟨_ | _, s, p⟩ | ⟨o, p⟩ <;> dsimp [evaluate_linear_data, relation_generator_set] <;>
        first | exact depends_on_one_coordinate.exists_complex_lattice_realization _ | exact depends_on_one_coordinate.const _)
  refine joint_weight_filtration_congr (growth_le_of_power_bound (joint_weight_filtration_and hA hB) ?_) fun z => indicator_congr ?_
  · simp [add_assoc]
  · simp only [compatible_lattice_coefficients, funext_iff, forall_const]

lemma card_modular_matrix_bound [Fintype RationalMatrixFamilyBounds] [Fintype fin_200] [Fintype iterated_ratio_closure] [Fintype EvenHeightInequalities] :
    card (ValuedLinearData (fin_200 × EvenHeightInequalities) RationalMatrixFamilyBounds l) ≤ 2 * (card fin_200 * card (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) + card (RationalMatrixFamilyBounds × modular_matrix_space l)) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  nlinarith

lemma card_target_family_bound [Fintype fin_200] [Fintype iterated_ratio_closure] [Fintype EvenHeightInequalities] (Λ : ℕ) :
    card (adic_lift_compatibility fin_200 iterated_ratio_closure EvenHeightInequalities (Fin Λ) (Fin Λ)) ≤ card fin_200 * card (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) * (2 * Λ + 1) := by
  have hB : 1 ≤ card (modular_matrix_space l) := Fintype.card_pos
  simp only [adic_lift_compatibility, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  nlinarith [Nat.zero_le (card fin_200 * card iterated_ratio_closure * Λ),
    Nat.mul_le_mul_left (card fin_200 * card EvenHeightInequalities * (2 * Λ + 1)) hB]

lemma auxiliary_index_card_le [Fintype RationalMatrixFamilyBounds] [Fintype fin_200] [Fintype iterated_ratio_closure] [Fintype EvenHeightInequalities] (Λ : ℕ) :
    card (adic_lift_compatibility fin_200 iterated_ratio_closure EvenHeightInequalities (Fin Λ) (Fin Λ)) + (card (fin_200 × iterated_ratio_closure) +
      1000 * card (ValuedLinearData (fin_200 × EvenHeightInequalities) RationalMatrixFamilyBounds l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2) ≤
      10 ^ 6 * (card fin_200 * card (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) + card (RationalMatrixFamilyBounds × modular_matrix_space l) + 1) * (Λ + l + 1) ^ 3 := by
  have h1 := card_target_family_bound (fin_200 := fin_200) (iterated_ratio_closure := iterated_ratio_closure) (EvenHeightInequalities := EvenHeightInequalities) (l := l) Λ
  have h2 := card_modular_matrix_bound (fin_200 := fin_200) (iterated_ratio_closure := iterated_ratio_closure) (EvenHeightInequalities := EvenHeightInequalities) (RationalMatrixFamilyBounds := RationalMatrixFamilyBounds) (l := l)
  have h3 : card (fin_200 × iterated_ratio_closure) ≤ card fin_200 * card (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) := by
    simp only [Fintype.card_prod, Fintype.card_sum]
    exact Nat.mul_le_mul_left _ (by omega)
  generalize card fin_200 * card (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) = A at *
  generalize card (RationalMatrixFamilyBounds × modular_matrix_space l) = G at *
  have h4 : A * (2 * Λ + 2) ≤ (A + G + 1) * (3 * (Λ + l + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h5 : 1000 * card (ValuedLinearData (fin_200 × EvenHeightInequalities) RationalMatrixFamilyBounds l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2 ≤
      1000 * (2 * (A + G + 1)) * (2 * (Λ + l + 1)) * (Λ + l + 1) ^ 2 := by
    gcongr <;> omega
  linarith [Nat.zero_le ((A + G + 1) * (Λ + l + 1) ^ 3), Nat.mul_le_mul_left
    ((A + G + 1) * (3 * (Λ + l + 1))) (Nat.one_le_pow 2 (Λ + l + 1) (by omega))]

lemma operator_family_lipschitz_bound [Fintype RationalMatrixFamilyBounds] [Fintype FiniteComparisonData] [Fintype fin_200] [Fintype iterated_ratio_closure] [Fintype EvenHeightInequalities] {R X : Type} {Λ s : ℕ}
    (e : X ≃ RationalMatrixFamilyBounds × modular_matrix_space l) {extension_set_of_finset : Option RationalMatrixFamilyBounds ↪ (Fin Λ → F)} {bounded_weighted_family_estimate : Option FiniteComparisonData ↪ (Fin Λ → F)}
    (h0 : extension_set_of_finset none = 0) (h_loc_23187 : bounded_weighted_family_estimate none = 0) {separating_coordinates_smul : (R → F) → fin_200 → iterated_ratio_closure → F}
    {tg : (R → F) → fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)}
    (hF : Mie_100 s fun κ => weighted_family_map extension_set_of_finset bounded_weighted_family_estimate (separating_coordinates_smul κ) (tg κ)) (hΛ : card (ValuedLinearData (fin_200 × EvenHeightInequalities) RationalMatrixFamilyBounds l) ≤ 2 ^ Λ) :
    differential_data_joint_weight_filtration (s + 10 ^ 6 * (card fin_200 * card (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) + card (RationalMatrixFamilyBounds × modular_matrix_space l) + 1) *
      (Λ + l + 1) ^ 3)
      fun z : (R ⊕ X) ⊕ fin_200 × (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) → F => algebraic_independent_of_adjoin_eq_top (family_step_condition (separating_coordinates_smul fun r => z (.inl (.inl r)))
        (tg fun r => z (.inl (.inl r))) (fun o p => z (.inl (.inr (e.symm (o, p)))))
        fun k => z (.inr k)) := by
  letI : Val := Val.aeval_zero_of_universal_vanishing
  have h := Mie_100.use (hF.exists_polynomial_lift_with_support (Sum.inl ∘ Sum.inl)) (finite_relation_witness_bound extension_set_of_finset Sum.inr
    (fun o => Sum.inl (Sum.inl (Sum.inr (e.symm o)))) (fun k => Sum.inl (Sum.inr k)) hΛ)
  refine joint_weight_filtration_congr (growth_le_of_power_bound h ?_) fun z =>
    indicator_congr (target_family_of_embedding h0 h_loc_23187 _ _ _ _).symm
  simp only [Fintype.card_fin]
  linarith [auxiliary_index_card_le (fin_200 := fin_200) (iterated_ratio_closure := iterated_ratio_closure) (EvenHeightInequalities := EvenHeightInequalities) (RationalMatrixFamilyBounds := RationalMatrixFamilyBounds) (l := l) Λ]

end FiniteEnumeration_5
end
end Ari_102.PolynomialEliminationData
