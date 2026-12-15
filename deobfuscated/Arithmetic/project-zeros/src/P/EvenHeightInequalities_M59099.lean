module
public import P.IndexedClassPresentation_M50238
public import P.DerivationResidueSet_M48178

@[expose] public section

namespace Ari_102.PolynomialEliminationData.complex_pair_condition
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

variable {PrimeAdicLiftingHypotheses Kv : Type} {η : ℕ}

abbrev complex_scalar_tuple_condition (η : ℕ) := modular_matrix_space η × modular_matrix_space η
abbrev EvenHeightInequalities (η : ℕ) := modular_matrix_space η × F × modular_matrix_space η
lemma card_complex_tuples : card (complex_scalar_tuple_condition η) = 2 ^ (2 * η) := by
  simp [two_mul, pow_add]
lemma card_even_height_inequalities : card (EvenHeightInequalities η) = 2 * 2 ^ (2 * η) := by
  simp [two_mul, pow_add]; ring
def slice_intersection_dimension_bound (c : complex_scalar_tuple_condition η → Bool ⊕ PrimeAdicLiftingHypotheses → F) (m : complex_scalar_tuple_condition η → modular_matrix_space η) (i : complex_scalar_tuple_condition η) : EvenHeightInequalities η := (i.1, coeff_inl_false c i, m i)
def derivation_relation_of_vanishing (c : complex_scalar_tuple_condition η → Bool ⊕ PrimeAdicLiftingHypotheses → F) (m : complex_scalar_tuple_condition η → modular_matrix_space η) : EvenHeightInequalities η → Option (Bool × Fin η) → F :=
  aeval_preserves_congruence (AdmissibleSubobjectAction c) (slice_intersection_dimension_bound c m) fun i => option_value (correspondence_growth_conditions i.2 (lead c Prod.fst i))

lemma eq_of_slice_invariant_eq {c : complex_scalar_tuple_condition η → Bool ⊕ PrimeAdicLiftingHypotheses → F} {m : complex_scalar_tuple_condition η → modular_matrix_space η} (h : IndexedClassPresentation c Prod.fst m) (i j : complex_scalar_tuple_condition η) (a : AdmissibleSubobjectAction c i)
    (b : AdmissibleSubobjectAction c j) (e : slice_intersection_dimension_bound c m i = slice_intersection_dimension_bound c m j) : i = j := by
  simp only [slice_intersection_dimension_bound, Prod.mk.injEq] at e
  exact h i j a b e.1 e.2.1 e.2.2

lemma even_height_decomposition {V : Type} [Zero V] {c : complex_scalar_tuple_condition η → Bool ⊕ PrimeAdicLiftingHypotheses → F} {m : complex_scalar_tuple_condition η → modular_matrix_space η} (h : lifting_coefficient_condition c)
    (hm : ∀ i, AdmissibleSubobjectAction c i → m (subobject_of_weighted_submodule c i) = m i) (hn : IndexedClassPresentation c Prod.fst m) (v : complex_scalar_tuple_condition η → V) (u : EvenHeightInequalities η → V) :
    ((∀ s, derivation_relation_of_vanishing c m s none ≠ 1 → u s = 0) ∧
      (∀ μ : modular_matrix_space η, tagged_family_compatible (fun n : modular_matrix_space η ⊕ F × modular_matrix_space η =>
          Sum.elim (fun _ => 0) (fun n => derivation_relation_of_vanishing c m (n.2, n.1, μ) none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (fun _ => 0) fun n t => derivation_relation_of_vanishing c m (n.2, n.1, μ) (some (true, t)))
        (Sum.elim (fun _ => 0) fun n => u (n.2, n.1, μ))) ∧
      ∀ a : modular_matrix_space η, tagged_family_compatible (fun n => Sum.elim (fun n => c (a, n) (.inl true)) (fun n => derivation_relation_of_vanishing c m (a, n) none) n = 1)
        (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => derivation_relation_of_vanishing c m (a, n) (some (false, t)))
        (Sum.elim (fun n => v (a, n)) fun n => u (a, n))) ↔
    u = aeval_preserves_congruence (AdmissibleSubobjectAction c) (slice_intersection_dimension_bound c m) v ∧ ∀ i, AdmissibleSubobjectAction c i → v i = v (subobject_of_weighted_submodule c i) := by
  have hν : ∀ i j, AdmissibleSubobjectAction c i → AdmissibleSubobjectAction c j → slice_intersection_dimension_bound c m i = slice_intersection_dimension_bound c m j → i = j := eq_of_slice_invariant_eq hn
  have h_loc_10960 : ∀ s, derivation_relation_of_vanishing c m s none = 1 ↔ ∃ i, AdmissibleSubobjectAction c i ∧ slice_intersection_dimension_bound c m i = s := fun s =>
    congruence_indicator_eq_one_iff (ac := AdmissibleSubobjectAction c) (ν := slice_intersection_dimension_bound c m) (v := fun i => option_value (correspondence_growth_conditions i.2 (lead c Prod.fst i))) (r := none)
      (fun _ => rfl) s
  have hat : ∀ i, AdmissibleSubobjectAction c i → derivation_relation_of_vanishing c m (slice_intersection_dimension_bound c m i) = option_value (correspondence_growth_conditions i.2 (lead c Prod.fst i)) := fun i a => eval_at_active_index hν a
  have hB := equivariant_coordinate_comparison (c := c) (G := modular_matrix_space η) (X := modular_matrix_space η) (NormalizedWeightCoordinates := modular_matrix_space η) (V := V) h m Prod.fst Prod.fst
    (ta := fun _ _ => (0 : modular_matrix_space η))
    (fb := fun g n => derivation_relation_of_vanishing c m (n.2, n.1, g) none) (tb := fun g n t => derivation_relation_of_vanishing c m (n.2, n.1, g) (some (true, t)))
    (va := fun _ _ => (0 : V)) (vb := fun g n => u (n.2, n.1, g))
    (fun g n => by
      rw [h_loc_10960]
      constructor
      · rintro ⟨i, a, e⟩
        simp only [slice_intersection_dimension_bound, Prod.ext_iff] at e
        exact ⟨i, a, e.2.2, Prod.ext e.2.1 e.1⟩
      · rintro ⟨i, a, rfl, rfl⟩
        exact ⟨i, a, rfl⟩)
    hm (fun i a => by funext t; show derivation_relation_of_vanishing c m (slice_intersection_dimension_bound c m i) _ = _; rw [hat i a]; rfl)
    (fun i j a b h1 h2 h3 => hn i j a b h3 h2 h1)
  have hA := fiber_indicator_sum_comparison (ac := AdmissibleSubobjectAction c) (G := modular_matrix_space η) (A := modular_matrix_space η) (B := F × modular_matrix_space η) (T := modular_matrix_space η) (V := V)
    Prod.fst Prod.snd (fun i => (coeff_inl_false c i, m i))
    (fa := fun g n => c (g, n) (.inl true)) (fb := fun g n => derivation_relation_of_vanishing c m (g, n) none) (ta := fun _ => id)
    (tb := fun g n t => derivation_relation_of_vanishing c m (g, n) (some (false, t))) (va := fun g n => v (g, n)) (vb := fun g n => u (g, n))
    (fun g n => ⟨fun a => ⟨(g, n), a, rfl, rfl⟩, by rintro ⟨i, a, rfl, rfl⟩; exact a⟩)
    (fun g n => by
      rw [h_loc_10960]
      constructor
      · rintro ⟨i, a, e⟩
        simp only [slice_intersection_dimension_bound, Prod.ext_iff] at e
        exact ⟨i, a, e.1, Prod.ext e.2.1 e.2.2⟩
      · rintro ⟨i, a, rfl, rfl⟩
        exact ⟨i, a, rfl⟩)
    (fun i a => by funext t; show derivation_relation_of_vanishing c m (slice_intersection_dimension_bound c m i) _ = _; rw [hat i a]; rfl)
    (fun i j _ _ h1 h2 => Prod.ext h1 h2)
  rw [masked_extension_iff hν]
  constructor
  · rintro ⟨h0, hc, hg⟩
    have hC := hA.1 hg
    have hM := hB.1 hc
    refine ⟨⟨fun i a => (hC i a).symm, fun s hs => h0 s fun e => hs ((h_loc_10960 s).1 e)⟩, fun i a => ?_⟩
    calc v i = u (slice_intersection_dimension_bound c m i) := hC i a
      _ = u (slice_intersection_dimension_bound c m (subobject_of_weighted_submodule c i)) := hM i a
      _ = v (subobject_of_weighted_submodule c i) := (hC _ (admissible_action_weighted_submodule h a)).symm
  · rintro ⟨⟨hu, h0⟩, hmt⟩
    refine ⟨fun s hs => h0 s fun e => hs ((h_loc_10960 s).2 e), hB.2 fun i a => ?_, hA.2 fun i a => (hu i a).symm⟩
    calc u (slice_intersection_dimension_bound c m i) = v i := hu i a
      _ = v (subobject_of_weighted_submodule c i) := hmt i a
      _ = u (slice_intersection_dimension_bound c m (subobject_of_weighted_submodule c i)) := (hu _ (admissible_action_weighted_submodule h a)).symm

variable [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv]

lemma column_projection_presentation (hc : finite_family_condition_3) (PrimeAdicLiftingHypotheses : Type) [Fintype PrimeAdicLiftingHypotheses] (η : ℕ) : ∃ col : (complex_scalar_tuple_condition η → Bool ⊕ PrimeAdicLiftingHypotheses → F) → complex_scalar_tuple_condition η → modular_matrix_space η,
    (∀ c, lifting_coefficient_condition c → (∀ i, AdmissibleSubobjectAction c i → col c (subobject_of_weighted_submodule c i) = col c i) ∧ IndexedClassPresentation c Prod.fst (col c)) ∧
    ∀ (ι : Type) (c : (ι → F) → complex_scalar_tuple_condition η → Bool ⊕ PrimeAdicLiftingHypotheses → F) (o : (ι → F) → EvenHeightInequalities η → Option (Bool × Fin η) → F),
      (∀ j t, depends_on_one_coordinate (c · j t)) → (∀ s t, depends_on_one_coordinate (o · s t)) →
      joint_weight_filtration (3 * 10 ^ 14 * 2 ^ (2 * η) * (card PrimeAdicLiftingHypotheses + η + 1) ^ 5) fun x => algebraic_independent_of_adjoin_eq_top (o x = derivation_relation_of_vanishing (c x) (col (c x)) ∧ lifting_coefficient_condition (c x)) := by
  obtain ⟨col, h_exists_73, h_le_5282⟩ := exists_modular_matrix_encoding hc (complex_scalar_tuple_condition η) PrimeAdicLiftingHypotheses (Fin η) (σ := 2 * η) (η := η) card_complex_tuples.le (by omega)
  refine ⟨fun c => col c Prod.fst, fun c wed_100 => ?_, fun ι c o hc ho => ?_⟩
  · exact ⟨(h_le_5282 c _ wed_100).1, (h_le_5282 c _ wed_100).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2⟩
  have : Nonempty ι := by obtain ⟨i, -⟩ := hc (0, 0) (.inl true); exact ⟨i⟩
  have wed_100 : ∀ i, depends_on_one_coordinate fun y : ι ⊕ Bool × complex_scalar_tuple_condition η × Fin η → F => y i := fun i => ⟨i, id, fun _ => rfl⟩
  have hk : ∀ a : F, depends_on_one_coordinate fun _ : ι ⊕ Bool × complex_scalar_tuple_condition η × Fin η → F => a :=
    fun a => ⟨.inl (Classical.arbitrary ι), fun _ => a, fun _ => rfl⟩
  have hl : ∀ {f : (ι → F) → F}, depends_on_one_coordinate f → depends_on_one_coordinate fun y : ι ⊕ Bool × complex_scalar_tuple_condition η × Fin η → F => f fun i => y (.inl i) := by
    rintro f ⟨i, φ, h⟩; exact ⟨.inl i, φ, fun y => h _⟩
  have hM : 3 * 2 ^ (2 * η) ≤ 2 ^ (2 * η + 2) := by rw [pow_add]; omega
  have h1 := h_exists_73 (ι ⊕ Bool × complex_scalar_tuple_condition η × Fin η) (fun y => c fun i => y (.inl i)) (fun _ j => j.1)
    (fun y j t => y (.inr (false, j, t)))
    (fun j t => hl (hc j t)) (fun _ _ => hk _) (fun _ _ => wed_100 _)
  have h2 := tagged_family_size_bound (ι := ι ⊕ Bool × complex_scalar_tuple_condition η × Fin η) (c := fun y => c fun i => y (.inl i)) (scaled_pair_sum := fun _ j t => j.1 t)
    (w := fun y j t => y (.inr (true, j, t)))
    (fun j t => hl (hc j t)) (fun _ _ => hk _) (fun _ _ => wed_100 _) (M := 3 * 2 ^ (2 * η)) (k := 2 * η + 2)
    (b := 9 * (card PrimeAdicLiftingHypotheses + η + 1)) (by rw [card_complex_tuples]; omega) hM (by simp; omega)
  have h3 := coordinate_dependence_of_action (ι := ι ⊕ Bool × complex_scalar_tuple_condition η × Fin η) (act := fun y i => c (fun i => y (.inl i)) i (.inl true))
    (ν := fun y i => (i.1, c (fun i => y (.inl i)) i (.inl false), fun t => y (.inr (false, i, t))))
    (val := fun y i r => correspondence_growth_conditions i.2 (fun t => y (.inr (true, i, t))) r) flatten_block_vector (out := fun y => o fun i => y (.inl i))
    (fun i => hl (hc i _))
    (fun i t => depends_on_one_coordinate_combination (g := fun _ => i.1) (m := fun y t => y (.inr (false, i, t))) (fun _ => hk _) (hl (hc i _))
      (fun _ => wed_100 _) t)
    (fun i r => depends_on_one_coordinate_pair (fun _ => hk _) (fun _ => wed_100 _) r) (fun s t => hl (ho s t)) (M := 3 * 2 ^ (2 * η))
    (k := 2 * η + 2) (b := 9 * (card PrimeAdicLiftingHypotheses + η + 1)) (by rw [card_complex_tuples, card_even_height_inequalities]; omega) hM (by simp; omega)
  have := joint_weight_of_graph (joint_weight_filtration_and (joint_weight_filtration_and h1 h2) h3)
    (fun x q => cond q.1 (lead (c x) Prod.fst q.2.1 q.2.2) (col (c x) Prod.fst q.2.1 q.2.2))
    (q := fun x => o x = derivation_relation_of_vanishing (c x) (col (c x) Prod.fst) ∧ lifting_coefficient_condition (c x)) fun x b => by
      constructor
      · rintro ⟨⟨e1, e2⟩, spe_100⟩
        obtain ⟨hw, wed_100⟩ := leading_coordinate_iff_repr.1 e2
        obtain rfl : b = fun q => cond q.1 (lead (c x) Prod.fst q.2.1 q.2.2) (col (c x) Prod.fst q.2.1 q.2.2) := by
          funext q
          obtain ⟨_ | _, j, t⟩ := q
          · exact congrFun (congrFun e1 j) t
          · exact congrFun (congrFun hw j) t
        have hn := (h_le_5282 (c x) _ wed_100).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
        exact ⟨rfl, (output_condition_iff flatten_block_vector_injective fun i j a b e => eq_of_slice_invariant_eq hn i j a b e).1 spe_100, wed_100⟩
      · rintro ⟨rfl, e, wed_100⟩
        have hn := (h_le_5282 (c x) _ wed_100).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
        exact ⟨⟨rfl, leading_coordinate_iff_repr.2 ⟨rfl, wed_100⟩⟩, (output_condition_iff flatten_block_vector_injective fun i j a b e => eq_of_slice_invariant_eq hn i j a b e).2 e⟩
  refine growth_le_of_power_bound this ?_
  rw [Fintype.card_prod, Fintype.card_prod, card_complex_tuples, Fintype.card_bool, Fintype.card_fin]
  generalize 2 ^ (2 * η) = N
  generalize card PrimeAdicLiftingHypotheses = a
  have e1 : (a + η + 2 * η + 1) ^ 5 ≤ 243 * (a + η + 1) ^ 5 := by
    calc _ ≤ (3 * (a + η + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  have e2 : (a + η + 1) ^ 3 ≤ (a + η + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have spe_100 : η ≤ (a + η + 1) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  nlinarith [Nat.mul_le_mul_left N e1, Nat.mul_le_mul_left N e2, Nat.mul_le_mul_left N spe_100]

abbrev AnalyticAlgebraicHypotheses (η : ℕ) (Kv : Type) := EvenHeightInequalities η × (Option (Bool × Fin η) ⊕ Kv)

def reindex_modular_coordinates (x : complex_scalar_tuple_condition η × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) ⊕ AnalyticAlgebraicHypotheses η Kv → F) (p : Bool × modular_matrix_space η) :
    (modular_matrix_space η ⊕ F × modular_matrix_space η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
  cond p.1
    (combined_coordinate (Sum.elim (fun _ => 0) fun n => x (.inr ((n.2, n.1, p.2), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim (fun _ => 0) fun n t => x (.inr ((n.2, n.1, p.2), .inl (some (true, t)))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((n.2, n.1, p.2), .inr k))))
    (combined_coordinate (Sum.elim (fun n => x (.inl ((p.2, n), .inl (.inl true)))) fun n => x (.inr ((p.2, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => x (.inr ((p.2, n), .inl (some (false, t)))))
      (Sum.elim (fun n k => x (.inl ((p.2, n), .inr k))) fun n k => x (.inr ((p.2, n), .inr k))))

lemma reindex_depends_on_one_coordinate (p n) : depends_on_one_coordinate fun x : complex_scalar_tuple_condition η × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) ⊕ AnalyticAlgebraicHypotheses η Kv → F => reindex_modular_coordinates x p n := by
  have wed_100 : ∀ i, depends_on_one_coordinate fun x : complex_scalar_tuple_condition η × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) ⊕ AnalyticAlgebraicHypotheses η Kv → F => x i := fun i => ⟨i, id, fun _ => rfl⟩
  have hc : ∀ a : F, depends_on_one_coordinate fun _ : complex_scalar_tuple_condition η × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) ⊕ AnalyticAlgebraicHypotheses η Kv → F => a :=
    fun a => ⟨.inl ((0, 0), .inl (.inl true)), fun _ => a, fun _ => rfl⟩
  obtain ⟨_ | _, μ⟩ := p <;> refine coordinate_dependency_compatibility ?_ ?_ ?_ ?_ n <;> rintro (_ | _) <;> (try intro) <;>
    first | exact hc _ | exact wed_100 _

lemma exists_bounded_weight_map (hc : finite_family_condition_3) (PrimeAdicLiftingHypotheses Kv : Type) [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv] (η : ℕ) :
    ∃ L : (complex_scalar_tuple_condition η × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) ⊕ AnalyticAlgebraicHypotheses η Kv → F) → DifferentialHeightData,
      joint_weight_filtration (3 * 10 ^ 14 * 2 ^ (2 * η) * (card PrimeAdicLiftingHypotheses + η + 1) ^ 5 + 2 * 2 ^ (2 * η) * card Kv) L ∧ (∀ x, is_admissible_scalar (L x)) ∧
      ∀ x, IntegralFieldRealization x = ∑ a, L (Sum.elim x a) * ∏ p, IntegralFieldRealization (reindex_modular_coordinates (Sum.elim x a) p) := by
  obtain ⟨col, h_le_5282, h_exists_73⟩ := column_projection_presentation hc PrimeAdicLiftingHypotheses η
  have wed_100 : ∀ i, depends_on_one_coordinate fun y : complex_scalar_tuple_condition η × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) ⊕ AnalyticAlgebraicHypotheses η Kv → F => y i := fun i => ⟨i, id, fun _ => rfl⟩
  refine ⟨fun y => algebraic_independent_of_adjoin_eq_top ((fun s o => y (.inr (s, .inl o))) = derivation_relation_of_vanishing (fun j k => y (.inl (j, .inl k)))
      (col fun j k => y (.inl (j, .inl k))) ∧ lifting_coefficient_condition fun j k => y (.inl (j, .inl k))) *
    algebraic_independent_of_adjoin_eq_top (∀ q : EvenHeightInequalities η × Kv, y (.inr (q.1, .inl none)) ≠ 1 → y (.inr (q.1, .inr q.2)) = 0), ?_,
    fun _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).mul (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _), fun x => ?_⟩
  ·
    refine joint_weight_filtration.mono (joint_weight_filtration.mul (h_exists_73 _ (fun y j k => y (.inl (j, .inl k))) (fun y s o => y (.inr (s, .inl o)))
      (fun _ _ => wed_100 _) (fun _ _ => wed_100 _)) (joint_weight_filtration_forall fun q : EvenHeightInequalities η × Kv => joint_weight_filtration_ternary (wed_100 (.inr (q.1, .inl none)))
        (wed_100 (.inr (q.1, .inr q.2))) (wed_100 (.inr (q.1, .inl none))) fun a b _ => a ≠ 1 → b = 0)) ?_ fun _ => rfl
    rw [Fintype.card_prod, card_even_height_inequalities]
    ring_nf
    rfl
  set c : complex_scalar_tuple_condition η → Bool ⊕ PrimeAdicLiftingHypotheses → F := fun j k => x (j, .inl k)
  set v : complex_scalar_tuple_condition η → Kv → F := fun i k => x (i, .inr k)
  rw [reindex_right_coordinates]
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, reindex_modular_coordinates, Bool.cond_true, Bool.cond_false, tagged_family_compatibility_1, prod_indicator_eq_indicator_forall,
    indicator_mul_indicator, Sum.elim_inl, Sum.elim_inr]
  refine (h_arg_4220.sum_indicator_unique (fun q => Sum.elim (derivation_relation_of_vanishing c (col c) q.1) (aeval_preserves_congruence (AdmissibleSubobjectAction c) (slice_intersection_dimension_bound c (col c)) v q.1) q.2)
    fun a => ?_).symm
  constructor
  · rintro ⟨⟨⟨hca, h_loc_15804⟩, h0⟩, hP⟩
    have h_loc_11813 : ∀ s o, a (s, .inl o) = derivation_relation_of_vanishing c (col c) s o := fun s o => congrFun (congrFun hca s) o
    obtain ⟨hm, hn⟩ := h_le_5282 c h_loc_15804
    simp only [h_loc_11813] at hP h0
    obtain ⟨hu, hmt⟩ := (even_height_decomposition h_loc_15804 hm hn v fun s k => a (s, .inr k)).1
      ⟨fun s hs => funext fun k => h0 (s, k) hs, hP.1, hP.2⟩
    refine ⟨funext fun q => ?_, h_loc_15804, hmt⟩
    obtain ⟨s, o | k⟩ := q
    · exact h_loc_11813 s o
    · exact congrFun (congrFun hu s) k
  · rintro ⟨rfl, h_loc_15804, hmt⟩
    obtain ⟨hm, hn⟩ := h_le_5282 c h_loc_15804
    obtain ⟨h0, hP⟩ := (even_height_decomposition h_loc_15804 hm hn v (aeval_preserves_congruence (AdmissibleSubobjectAction c) (slice_intersection_dimension_bound c (col c)) v)).2 ⟨rfl, hmt⟩
    exact ⟨⟨⟨rfl, h_loc_15804⟩, fun q hq => congrFun (h0 q.1 hq) q.2⟩, hP⟩

theorem adic_lifting_complexity_bound (hc : finite_family_condition_3) (T η : ℕ) (Q J PrimeAdicLiftingHypotheses Kv : Type) [Fintype Q] [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv]
    (blo_104 : card J ≤ 2 ^ (2 * η)) :
    joint_complexity_bound (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card PrimeAdicLiftingHypotheses + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card PrimeAdicLiftingHypotheses + η + 1)) (modular_differential_height (T := T) (Q := Q) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv))
      (modular_differential_height (Q := Q × Bool × modular_matrix_space η) (J := Fin 3 × modular_matrix_space η) (PrimeAdicLiftingHypotheses := Fin η) (Kv := Kv)) := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  ·
    let r : (Q × J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F) → (Q × Bool × modular_matrix_space η) × (Fin 3 × modular_matrix_space η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
      fun _ k => isEmptyElim k.1.1
    have e : modular_differential_height (T := T) (Q := Q) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv) = fun x =>
        modular_differential_height (T := T) (Q := Q × Bool × modular_matrix_space η) (J := Fin 3 × modular_matrix_space η) (PrimeAdicLiftingHypotheses := Fin η) (Kv := Kv) fun h => r (x h) := by
      funext x; simp [modular_differential_height]
    rw [e]
    exact (joint_complexity_bound.comp r fun k => isEmptyElim k.1.1).mono (Nat.zero_le _) le_rfl (Nat.zero_le _)
  obtain ⟨L, hL, hsg, h_loc_16413⟩ := exists_bounded_weight_map hc PrimeAdicLiftingHypotheses Kv η
  have h1 := joint_complexity_base (T := T) (Q := Q) (Kv := Kv) (J := J) (J' := complex_scalar_tuple_condition η) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (h_arg_3241 := PrimeAdicLiftingHypotheses) (blo_104.trans card_complex_tuples.ge)
    le_rfl
  have h2 := coordinate_dependence_of_expansion (T := T) (Q := Q) (f := IntegralFieldRealization (J := complex_scalar_tuple_condition η) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv)) (g := IntegralFieldRealization) (r := reindex_modular_coordinates) hL hsg
    (fun p n => reindex_depends_on_one_coordinate p n) h_loc_16413
  have h3 := joint_complexity_base (T := T) (Q := Q × Bool × modular_matrix_space η) (Kv := Kv) (J := modular_matrix_space η ⊕ F × modular_matrix_space η) (J' := Fin 3 × modular_matrix_space η)
    (PrimeAdicLiftingHypotheses := Fin η) (h_arg_3241 := Fin η) (by simp; omega) le_rfl
  refine ((h1.trans h2).trans h3).mono ?_ le_rfl ?_
  all_goals
    have h_loc_13629 : card (AnalyticAlgebraicHypotheses η Kv) = 2 * 2 ^ (2 * η) * (2 * η + 1 + card Kv) := by
      rw [Fintype.card_prod, card_even_height_inequalities]; simp
    have hP : 1 ≤ card Q * 2 ^ (2 * η) := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [h_loc_13629] at *
    generalize 2 ^ (2 * η) = N at *
    generalize card Q = q at *
  · have hK : 1 ≤ (card PrimeAdicLiftingHypotheses + η + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul hP hK]
  · nlinarith

end
end Ari_102.PolynomialEliminationData.complex_pair_condition
