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

lemma finite_matrix_family_condition.option_equiv_marked_label {p : IndexedFrame} {k : ℕ} {X X' R : Type} [Fintype X] [Fintype X'] [Fintype R] {f : X → DifferentialHeightData}
    {scaled_pair_sum : R → Option (ℕ × Bool)} {V : (R → F) → X → DifferentialHeightData} (H : finite_matrix_family_condition p k f scaled_pair_sum V) (e : X' ≃ X) :
    finite_matrix_family_condition p k (fun x => f (e x)) scaled_pair_sum fun κ x => V κ (e x) := by
  refine ⟨H.1, fun Q _ hQ L hL hn => ?_⟩
  let E : (Q → X') ≃ (Q → X) := Equiv.piCongrRight fun _ => e
  have key := H.2 Q hQ (fun x => L (E.symm x)) (fun x => hL _) (by rwa [E.symm.sum_comp fun x => isi_100 p.DifferentialGeneratingSystem.D (L x)])
  rw [← E.sum_comp, ← E.sum_comp] at key
  simp only [Equiv.symm_apply_apply] at key
  exact key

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
  have key : ∀ a : ValuedLinearData S RationalMatrixFamilyBounds l, evaluate_linear_data (fun s => (nm s).elim 0 (Sum.elim x y)) x a =
      (name nm a).1.elim 0 (Sum.elim x y) (name nm a).2 := by
    rintro (⟨_ | _, s, p⟩ | ⟨o, p⟩) <;> rfl
  intro a b h
  rw [key, key, h]

lemma Deduction_1.filtration_polynomial_data {nm : S → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData)} {v : S → BoundedLatticePairs l} {x : RationalMatrixFamilyBounds → BoundedLatticePairs l} (h : Deduction_1 nm v x) :
    ∃ y : FiniteComparisonData → BoundedLatticePairs l, (∀ t, (∀ s, nm s ≠ some (.inr t)) → y t = 0) ∧ ∀ s, v s = (nm s).elim 0 (Sum.elim x y) := by
  refine ⟨fun t => if ht : ∃ s, nm s = some (.inr t) then v ht.choose else 0,
    fun t ht => dite_eq_right (not_exists.2 ht), fun s => funext fun p => ?_⟩
  rcases hs : nm s with _ | o | t
  · exact h (.inl (true, s, p)) (.inl (false, s, p)) (Prod.ext hs rfl)
  · exact h (.inl (true, s, p)) (.inr (o, p)) (Prod.ext hs rfl)
  · have ht : ∃ s, nm s = some (.inr t) := ⟨s, hs⟩
    simp only [Option.elim_some, Sum.elim_inr, dite_eq_left ht]
    exact h (.inl (true, s, p)) (.inl (true, ht.choose, p)) (Prod.ext (hs.trans ht.choose_spec.symm) rfl)

def exists_bounded_projection_code (extension_set_of_finset : Option RationalMatrixFamilyBounds → relation_witness_compatible → F) (bounded_weighted_family_estimate : Option FiniteComparisonData → CompatibleLevelOperators → F) (n : Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData) × modular_matrix_space l) :
    (relation_witness_compatible ⊕ CompatibleLevelOperators) ⊕ Fin l → F :=
  Sum.elim (Sum.elim (extension_set_of_finset (n.1.bind Sum.getLeft?)) (bounded_weighted_family_estimate (n.1.bind Sum.getRight?))) n.2

lemma binary_encoding_inj_on (extension_set_of_finset : Option RationalMatrixFamilyBounds ↪ (relation_witness_compatible → F)) (bounded_weighted_family_estimate : Option FiniteComparisonData ↪ (CompatibleLevelOperators → F)) :
    (exists_bounded_projection_code (l := l) extension_set_of_finset bounded_weighted_family_estimate).Injective := by
  rintro ⟨n, p⟩ ⟨n', p'⟩ h
  have h1 := extension_set_of_finset.injective (funext fun k => congrFun h (.inl (.inl k)))
  have h2 := bounded_weighted_family_estimate.injective (funext fun k => congrFun h (.inl (.inr k)))
  refine Prod.ext ?_ (funext fun k => congrFun h (.inr k))
  rcases n with _ | _ | _ <;> rcases n' with _ | _ | _ <;> simp_all

variable {fin_200 iterated_ratio_closure EvenHeightInequalities : Type}

def comparison_alternative (tg : fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)) (s : fin_200 × EvenHeightInequalities) : Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData) :=
  (tg s.1 s.2).map (Sum.map id Prod.fst)

lemma target_avoidance_iff {tg : fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)} {t : FiniteComparisonData} :
    (∀ s, comparison_alternative tg s ≠ some (.inr t)) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := by
  refine ⟨fun h b j s e => h (j, s) (by simp [comparison_alternative, e]), fun h ⟨j, s⟩ e => ?_⟩
  rcases hs : tg j s with _ | o | ⟨t', b⟩ <;> simp [comparison_alternative, hs] at e
  exact h b j s (e ▸ hs)

lemma reindexed_optional_assignment_eval (tg : fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)) (x : RationalMatrixFamilyBounds → BoundedLatticePairs l) (y : FiniteComparisonData → BoundedLatticePairs l) (j : fin_200) (s : EvenHeightInequalities) :
    (comparison_alternative tg (j, s)).elim 0 (Sum.elim x y) = (tg j s).elim 0 (Sum.elim x fun t => y t.1) := by
  unfold comparison_alternative
  rcases tg j s with _ | _ | _ <;> rfl

def relation_generator_set (w : fin_200 × (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) → F) (s : fin_200 × EvenHeightInequalities) : BoundedLatticePairs l := fun p => w (s.1, .inr (s.2, p))

def family_step_condition (separating_coordinates_smul : fin_200 → iterated_ratio_closure → F) (tg : fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)) (x : RationalMatrixFamilyBounds → BoundedLatticePairs l)
    (w : fin_200 × (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) → F) : Prop :=
  (∀ k : fin_200 × iterated_ratio_closure, w (k.1, .inl k.2) = separating_coordinates_smul k.1 k.2) ∧ Deduction_1 (comparison_alternative tg) (relation_generator_set w) x

lemma finite_comparison_selector [Fintype FiniteComparisonData] [Fintype fin_200] [Fintype iterated_ratio_closure] [Fintype EvenHeightInequalities] {E : (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l → F) → DifferentialHeightData}
    {separating_coordinates_smul : fin_200 → iterated_ratio_closure → F} {tg : fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)} {v : (RationalMatrixFamilyBounds → BoundedLatticePairs l) → DifferentialHeightData} (h : matrix_witness_selector E separating_coordinates_smul tg v)
    (x : RationalMatrixFamilyBounds → BoundedLatticePairs l) : v x = ∑ w, algebraic_independent_of_adjoin_eq_top (family_step_condition separating_coordinates_smul tg x w) * ∏ j, E fun i => w (j, i) := by
  rw [h.2.2]
  simp only [← target_avoidance_iff, ← reindexed_optional_assignment_eval]
  refine prod_filter_eq_of_bijection (fun y k => Sum.elim (separating_coordinates_smul k.1) (fun p => (comparison_alternative tg (k.1, p.1)).elim 0 (Sum.elim x y) p.2) k.2)
    (fun y _ => ⟨⟨fun _ => rfl, deduction_of_sum_elim _ x y⟩, rfl⟩) (fun y y' hy hy' e => funext fun t => ?_) fun w hw => ?_
  · by_cases ht : ∀ s, comparison_alternative tg s ≠ some (.inr t)
    · rw [hy t ht, hy' t ht]
    · push Not at ht
      obtain ⟨⟨j, s⟩, ht⟩ := ht
      funext p
      simpa [ht] using congrFun e (j, .inr (s, p))
  · obtain ⟨y, hy, wed_100⟩ := hw.2.filtration_polynomial_data
    refine ⟨y, hy, funext ?_⟩
    rintro ⟨j, i | ⟨s, p⟩⟩
    exacts [(hw.1 (j, i)).symm, (congrFun (wed_100 (j, s)) p).symm]

abbrev adic_lift_compatibility (fin_200 iterated_ratio_closure EvenHeightInequalities relation_witness_compatible CompatibleLevelOperators : Type) := fin_200 × (iterated_ratio_closure ⊕ EvenHeightInequalities × (relation_witness_compatible ⊕ CompatibleLevelOperators ⊕ Unit))

def extend_assignment (extension_set_of_finset : Option RationalMatrixFamilyBounds → relation_witness_compatible → F) (c : adic_lift_compatibility fin_200 iterated_ratio_closure EvenHeightInequalities relation_witness_compatible CompatibleLevelOperators → F) : ValuedLinearData (fin_200 × EvenHeightInequalities) RationalMatrixFamilyBounds l → (relation_witness_compatible ⊕ CompatibleLevelOperators) ⊕ Fin l → F :=
  Sum.elim (fun a => Sum.elim (fun k => cond a.1 (c (a.2.1.1, .inr (a.2.1.2, k.map id .inl))) 0) a.2.2)
    fun a => Sum.elim (Sum.elim (extension_set_of_finset (some a.1)) 0) a.2

lemma exists_reduced_target_family {extension_set_of_finset : Option RationalMatrixFamilyBounds → relation_witness_compatible → F} {bounded_weighted_family_estimate : Option FiniteComparisonData → CompatibleLevelOperators → F} (h0 : extension_set_of_finset none = 0) (h_loc_23187 : bounded_weighted_family_estimate none = 0)
    (separating_coordinates_smul : fin_200 → iterated_ratio_closure → F) (tg : fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)) (a : ValuedLinearData (fin_200 × EvenHeightInequalities) RationalMatrixFamilyBounds l) :
    extend_assignment extension_set_of_finset (weighted_family_map extension_set_of_finset bounded_weighted_family_estimate separating_coordinates_smul tg) a = exists_bounded_projection_code extension_set_of_finset bounded_weighted_family_estimate (name (comparison_alternative tg) a) := by
  funext k
  rcases a with ⟨_ | _, ⟨j, s⟩, p⟩ | ⟨o, p⟩ <;> rcases k with (k | k) | k <;>
    simp [extend_assignment, exists_bounded_projection_code, name, comparison_alternative, weighted_family_map, h0, h_loc_23187]
  all_goals rcases tg j s with _ | _ | _ <;> rfl

def compatible_lattice_coefficients (extension_set_of_finset : Option RationalMatrixFamilyBounds → relation_witness_compatible → F) (c : adic_lift_compatibility fin_200 iterated_ratio_closure EvenHeightInequalities relation_witness_compatible CompatibleLevelOperators → F) (x : RationalMatrixFamilyBounds → BoundedLatticePairs l)
    (w : fin_200 × (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) → F) : Prop :=
  (∀ k : fin_200 × iterated_ratio_closure, w (k.1, .inl k.2) = c (k.1, .inl k.2)) ∧
    ∀ a b : ValuedLinearData (fin_200 × EvenHeightInequalities) RationalMatrixFamilyBounds l, extend_assignment extension_set_of_finset c a = extend_assignment extension_set_of_finset c b → evaluate_linear_data (relation_generator_set w) x a = evaluate_linear_data (relation_generator_set w) x b

lemma target_family_of_embedding {extension_set_of_finset : Option RationalMatrixFamilyBounds ↪ (relation_witness_compatible → F)} {bounded_weighted_family_estimate : Option FiniteComparisonData ↪ (CompatibleLevelOperators → F)} (h0 : extension_set_of_finset none = 0) (h_loc_23187 : bounded_weighted_family_estimate none = 0)
    (separating_coordinates_smul : fin_200 → iterated_ratio_closure → F) (tg : fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)) (x : RationalMatrixFamilyBounds → BoundedLatticePairs l)
    (w : fin_200 × (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) → F) : compatible_lattice_coefficients extension_set_of_finset (weighted_family_map extension_set_of_finset bounded_weighted_family_estimate separating_coordinates_smul tg) x w ↔ family_step_condition separating_coordinates_smul tg x w := by
  simp only [compatible_lattice_coefficients, exists_reduced_target_family h0 h_loc_23187, (binary_encoding_inj_on extension_set_of_finset bounded_weighted_family_estimate).eq_iff]
  rfl

lemma finite_relation_witness_bound [Fintype RationalMatrixFamilyBounds] [Fintype fin_200] [Fintype iterated_ratio_closure] [Fintype EvenHeightInequalities] [Fintype relation_witness_compatible] [Fintype CompatibleLevelOperators] {ι : Type} {σ : ℕ}
    (extension_set_of_finset : Option RationalMatrixFamilyBounds → relation_witness_compatible → F) (rc : adic_lift_compatibility fin_200 iterated_ratio_closure EvenHeightInequalities relation_witness_compatible CompatibleLevelOperators → ι) (reindex_sum_matrix : RationalMatrixFamilyBounds × modular_matrix_space l → ι)
    (rw : fin_200 × (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) → ι) (hσ : card (ValuedLinearData (fin_200 × EvenHeightInequalities) RationalMatrixFamilyBounds l) ≤ 2 ^ σ) :
    differential_data_joint_weight_filtration (card (fin_200 × iterated_ratio_closure) + 1000 * card (ValuedLinearData (fin_200 × EvenHeightInequalities) RationalMatrixFamilyBounds l) * (card relation_witness_compatible + card CompatibleLevelOperators + l + 2) * (σ + 1) ^ 2)
      fun z : ι → F => algebraic_independent_of_adjoin_eq_top (compatible_lattice_coefficients extension_set_of_finset (fun k => z (rc k)) (fun o p => z (reindex_sum_matrix (o, p))) fun k => z (rw k)) := by
  let := Val.aeval_zero_of_universal_vanishing
  have cons := coordinate_field_cons ι (ValuedLinearData (fin_200 × EvenHeightInequalities) RationalMatrixFamilyBounds l) ((relation_witness_compatible ⊕ CompatibleLevelOperators) ⊕ Fin l) Unit σ (fun z => extend_assignment extension_set_of_finset fun k => z (rc k))
    (fun z a _ => evaluate_linear_data (relation_generator_set fun k => z (rw k)) (fun o p => z (reindex_sum_matrix (o, p))) a) hσ ?_ ?_
  · refine joint_weight_filtration_congr (growth_le_of_power_bound (joint_weight_filtration_and (joint_weight_filtration_forall fun k : fin_200 × iterated_ratio_closure => joint_weight_filtration_ternary (depends_on_one_coordinate.exists_complex_lattice_realization (rw (k.1, .inl k.2)))
      (depends_on_one_coordinate.exists_complex_lattice_realization (rc (k.1, .inl k.2))) (depends_on_one_coordinate.exists_complex_lattice_realization (rc (k.1, .inl k.2))) fun a b _ => a = b) cons) (by simp))
      fun z => indicator_congr ?_
    simp only [compatible_lattice_coefficients, funext_iff (α := Unit), forall_const]
  · rintro (⟨b, s, p⟩ | ⟨o, p⟩) k
    · have : Nonempty ι := ⟨rw (s.1, .inr (s.2, p))⟩
      rcases b with _ | _ <;> rcases k with k | k
      exacts [depends_on_one_coordinate.const _, depends_on_one_coordinate.const _, depends_on_one_coordinate.exists_complex_lattice_realization _, depends_on_one_coordinate.const _]
    · have : Nonempty ι := ⟨reindex_sum_matrix (o, p)⟩
      exact depends_on_one_coordinate.const _
  · rintro (⟨b, s, p⟩ | ⟨o, p⟩) _
    · have : Nonempty ι := ⟨rw (s.1, .inr (s.2, p))⟩
      rcases b with _ | _
      exacts [depends_on_one_coordinate.const _, depends_on_one_coordinate.exists_complex_lattice_realization _]
    · exact depends_on_one_coordinate.exists_complex_lattice_realization _

lemma card_modular_matrix_bound [Fintype RationalMatrixFamilyBounds] [Fintype fin_200] [Fintype iterated_ratio_closure] [Fintype EvenHeightInequalities] :
    card (ValuedLinearData (fin_200 × EvenHeightInequalities) RationalMatrixFamilyBounds l) ≤ 2 * (card fin_200 * card (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) + card (RationalMatrixFamilyBounds × modular_matrix_space l)) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, mul_add, mul_assoc]
  omega

lemma card_target_family_bound [Fintype fin_200] [Fintype iterated_ratio_closure] [Fintype EvenHeightInequalities] (Λ : ℕ) :
    card (adic_lift_compatibility fin_200 iterated_ratio_closure EvenHeightInequalities (Fin Λ) (Fin Λ)) ≤ card fin_200 * card (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) * (2 * Λ + 1) := by
  have hS : card EvenHeightInequalities ≤ card EvenHeightInequalities * card (modular_matrix_space l) := Nat.le_mul_of_pos_right _ Fintype.card_pos
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  rw [mul_assoc, add_mul]
  exact Nat.mul_le_mul_left _ (add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul hS (by omega)))

lemma auxiliary_index_card_le [Fintype RationalMatrixFamilyBounds] [Fintype fin_200] [Fintype iterated_ratio_closure] [Fintype EvenHeightInequalities] (Λ : ℕ) :
    card (adic_lift_compatibility fin_200 iterated_ratio_closure EvenHeightInequalities (Fin Λ) (Fin Λ)) + (card (fin_200 × iterated_ratio_closure) +
      1000 * card (ValuedLinearData (fin_200 × EvenHeightInequalities) RationalMatrixFamilyBounds l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2) ≤
      10 ^ 6 * (card fin_200 * card (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) + card (RationalMatrixFamilyBounds × modular_matrix_space l) + 1) * (Λ + l + 1) ^ 3 := by
  obtain ⟨n, hn⟩ : ∃ n, n = card fin_200 * card (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) + card (RationalMatrixFamilyBounds × modular_matrix_space l) + 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Λ + l + 1 := ⟨_, rfl⟩
  have thr_100 : m ≤ m ^ 3 := Nat.le_self_pow (by omega) _
  have h1 : card (adic_lift_compatibility fin_200 iterated_ratio_closure EvenHeightInequalities (Fin Λ) (Fin Λ)) ≤ n * (2 * m ^ 3) :=
    (card_target_family_bound (l := l) Λ).trans (Nat.mul_le_mul (by omega) (by omega))
  have h2 : card (fin_200 × iterated_ratio_closure) ≤ n * m ^ 3 := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by omega))
    rw [hn, Fintype.card_prod, Fintype.card_sum, mul_add]
    omega
  have h3 : 1000 * card (ValuedLinearData (fin_200 × EvenHeightInequalities) RationalMatrixFamilyBounds l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2 ≤ 1000 * (2 * n) * (2 * m) * m ^ 2 := by
    have := card_modular_matrix_bound (RationalMatrixFamilyBounds := RationalMatrixFamilyBounds) (fin_200 := fin_200) (iterated_ratio_closure := iterated_ratio_closure) (EvenHeightInequalities := EvenHeightInequalities) (l := l)
    gcongr <;> omega
  rw [← hn, ← hm]
  calc _ ≤ n * (2 * m ^ 3) + (n * m ^ 3 + 1000 * (2 * n) * (2 * m) * m ^ 2) := add_le_add h1 (add_le_add h2 h3)
    _ = 4003 * (n * m ^ 3) := by ring
    _ ≤ 10 ^ 6 * (n * m ^ 3) := Nat.mul_le_mul_right _ (by norm_num)
    _ = _ := by ring

lemma operator_family_lipschitz_bound [Fintype RationalMatrixFamilyBounds] [Fintype FiniteComparisonData] [Fintype fin_200] [Fintype iterated_ratio_closure] [Fintype EvenHeightInequalities] {R X : Type} {Λ s : ℕ}
    (e : X ≃ RationalMatrixFamilyBounds × modular_matrix_space l) {extension_set_of_finset : Option RationalMatrixFamilyBounds ↪ (Fin Λ → F)} {bounded_weighted_family_estimate : Option FiniteComparisonData ↪ (Fin Λ → F)} (h0 : extension_set_of_finset none = 0)
    (h_loc_23187 : bounded_weighted_family_estimate none = 0) {separating_coordinates_smul : (R → F) → fin_200 → iterated_ratio_closure → F} {tg : (R → F) → fin_200 → EvenHeightInequalities → Option (RationalMatrixFamilyBounds ⊕ FiniteComparisonData × Bool)}
    (hF : Mie_100 s fun κ => weighted_family_map extension_set_of_finset bounded_weighted_family_estimate (separating_coordinates_smul κ) (tg κ)) (hΛ : card (ValuedLinearData (fin_200 × EvenHeightInequalities) RationalMatrixFamilyBounds l) ≤ 2 ^ Λ) :
    differential_data_joint_weight_filtration (s + 10 ^ 6 * (card fin_200 * card (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) + card (RationalMatrixFamilyBounds × modular_matrix_space l) + 1) * (Λ + l + 1) ^ 3)
      fun z : (R ⊕ X) ⊕ fin_200 × (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) → F => algebraic_independent_of_adjoin_eq_top (family_step_condition (separating_coordinates_smul fun r => z (.inl (.inl r)))
        (tg fun r => z (.inl (.inl r))) (fun o p => z (.inl (.inr (e.symm (o, p))))) fun k => z (.inr k)) := by
  let := Val.aeval_zero_of_universal_vanishing
  have key := Mie_100.use (hF.exists_polynomial_lift_with_support (R := (R ⊕ X) ⊕ fin_200 × (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l)) fun r => .inl (.inl r))
    (finite_relation_witness_bound extension_set_of_finset .inr (fun o => .inl (.inl (.inr (e.symm o)))) (fun k => .inl (.inr k)) hΛ)
  refine joint_weight_filtration_congr (growth_le_of_power_bound key ?_) fun z => indicator_congr (target_family_of_embedding h0 h_loc_23187 ..).symm
  have := auxiliary_index_card_le (RationalMatrixFamilyBounds := RationalMatrixFamilyBounds) (fin_200 := fin_200) (iterated_ratio_closure := iterated_ratio_closure) (EvenHeightInequalities := EvenHeightInequalities) (l := l) Λ
  simp only [Fintype.card_fin]
  rw [add_left_comm]
  exact Nat.add_le_add_left this _

end FiniteEnumeration_5
end
end Ari_102.PolynomialEliminationData
