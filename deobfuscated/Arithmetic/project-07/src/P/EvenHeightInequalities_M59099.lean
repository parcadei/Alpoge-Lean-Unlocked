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
lemma card_complex_tuples : card (complex_scalar_tuple_condition η) = 2 ^ (2 * η) := by simp [two_mul, pow_add]
lemma card_even_height_inequalities : card (EvenHeightInequalities η) = 2 * 2 ^ (2 * η) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin, two_mul η, pow_add]
  ring
def slice_intersection_dimension_bound (c : complex_scalar_tuple_condition η → Bool ⊕ PrimeAdicLiftingHypotheses → F) (m : complex_scalar_tuple_condition η → modular_matrix_space η) (i : complex_scalar_tuple_condition η) : EvenHeightInequalities η := (i.1, coeff_inl_false c i, m i)
def derivation_relation_of_vanishing (c : complex_scalar_tuple_condition η → Bool ⊕ PrimeAdicLiftingHypotheses → F) (m : complex_scalar_tuple_condition η → modular_matrix_space η) : EvenHeightInequalities η → Option (Bool × Fin η) → F :=
  aeval_preserves_congruence (AdmissibleSubobjectAction c) (slice_intersection_dimension_bound c m) fun i => option_value (correspondence_growth_conditions i.2 (lead c Prod.fst i))

lemma eq_of_slice_invariant_eq {c : complex_scalar_tuple_condition η → Bool ⊕ PrimeAdicLiftingHypotheses → F} {m : complex_scalar_tuple_condition η → modular_matrix_space η} (h : IndexedClassPresentation c Prod.fst m) (i j : complex_scalar_tuple_condition η) (a : AdmissibleSubobjectAction c i)
    (b : AdmissibleSubobjectAction c j) (e : slice_intersection_dimension_bound c m i = slice_intersection_dimension_bound c m j) : i = j :=
  h i j a b (congrArg (·.1) e) (congrArg (·.2.1) e) (congrArg (·.2.2) e)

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
  have fl : ∀ s, derivation_relation_of_vanishing c m s none = 1 ↔ ∃ i, AdmissibleSubobjectAction c i ∧ slice_intersection_dimension_bound c m i = s := congruence_indicator_eq_one_iff (r := none) fun _ => rfl
  have is_term_eval_section : ∀ i, AdmissibleSubobjectAction c i → derivation_relation_of_vanishing c m (slice_intersection_dimension_bound c m i) = option_value (correspondence_growth_conditions i.2 (lead c Prod.fst i)) := fun i a =>
    eval_at_active_index (eq_of_slice_invariant_eq hn) a
  rw [equivariant_coordinate_comparison h m Prod.fst Prod.fst, fiber_indicator_sum_comparison (ac := AdmissibleSubobjectAction c) Prod.fst Prod.snd fun i => (coeff_inl_false c i, m i),
    masked_extension_iff (eq_of_slice_invariant_eq hn)]
  · simp only [ne_eq, fl]
    constructor
    · rintro ⟨z, e1, e2⟩
      exact ⟨⟨fun i a => (e2 i a).symm, z⟩, fun i a => (e2 i a).trans ((e1 i a).trans (e2 _ (admissible_action_weighted_submodule h a)).symm)⟩
    · rintro ⟨⟨e2, z⟩, e1⟩
      exact ⟨z, fun i a => (e2 i a).trans ((e1 i a).trans (e2 _ (admissible_action_weighted_submodule h a)).symm), fun i a => (e2 i a).symm⟩
  · exact fun g n => ⟨fun a => ⟨(g, n), a, rfl, rfl⟩, by rintro ⟨i, a, rfl, rfl⟩; exact a⟩
  · exact fun g n => (fl _).trans (by simp only [slice_intersection_dimension_bound, Prod.ext_iff])
  · exact fun i a => funext fun t => congrFun (is_term_eval_section i a) (some (false, t))
  · exact fun i j _ _ e e' => Prod.ext e e'
  · exact fun g n => (fl _).trans (exists_congr fun i => by simp only [slice_intersection_dimension_bound, Prod.ext_iff]; tauto)
  · exact hm
  · exact fun i a => funext fun t => congrFun (is_term_eval_section i a) (some (true, t))
  · exact fun i j a b e r g => hn i j a b g r e

variable [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv]

lemma column_projection_presentation (hc : finite_family_condition_3) (PrimeAdicLiftingHypotheses : Type) [Fintype PrimeAdicLiftingHypotheses] (η : ℕ) : ∃ col : (complex_scalar_tuple_condition η → Bool ⊕ PrimeAdicLiftingHypotheses → F) → complex_scalar_tuple_condition η → modular_matrix_space η,
    (∀ c, lifting_coefficient_condition c → (∀ i, AdmissibleSubobjectAction c i → col c (subobject_of_weighted_submodule c i) = col c i) ∧ IndexedClassPresentation c Prod.fst (col c)) ∧
    ∀ (ι : Type) (c : (ι → F) → complex_scalar_tuple_condition η → Bool ⊕ PrimeAdicLiftingHypotheses → F) (o : (ι → F) → EvenHeightInequalities η → Option (Bool × Fin η) → F),
      (∀ j t, depends_on_one_coordinate (c · j t)) → (∀ s t, depends_on_one_coordinate (o · s t)) →
      joint_weight_filtration (3 * 10 ^ 14 * 2 ^ (2 * η) * (card PrimeAdicLiftingHypotheses + η + 1) ^ 5) fun x => algebraic_independent_of_adjoin_eq_top (o x = derivation_relation_of_vanishing (c x) (col (c x)) ∧ lifting_coefficient_condition (c x)) := by
  have blo_104 : card (complex_scalar_tuple_condition η) = 2 ^ (2 * η) := card_complex_tuples
  obtain ⟨col, h1, h2⟩ := exists_modular_matrix_encoding hc (complex_scalar_tuple_condition η) PrimeAdicLiftingHypotheses (Fin η) (σ := 2 * η) (η := η) blo_104.le (by omega)
  have h3 := fun c (h : lifting_coefficient_condition c) => (h2 c Prod.fst h).2 Prod.snd fun i j _ _ e _ e' => Prod.ext e e'
  refine ⟨fun c => col c Prod.fst, fun c h => ⟨(h2 c _ h).1, h3 c h⟩, fun ι c o lc lo => ?_⟩
  have : Nonempty ι := ⟨(lo (0, 0, 0) none).choose⟩
  have lb : ∀ b j t, depends_on_one_coordinate fun x : ι ⊕ Bool × complex_scalar_tuple_condition η × Fin η → F => x (.inr (b, j, t)) := fun _ _ _ => .exists_complex_lattice_realization _
  have h_loc_10770 : ∀ j t, depends_on_one_coordinate fun x : ι ⊕ Bool × complex_scalar_tuple_condition η × Fin η → F => c (fun i => x (.inl i)) j t :=
    fun j t => (lc j t).exists_polynomial_lift_with_support Sum.inl
  have hM : 3 * 2 ^ (2 * η) ≤ 2 ^ (2 * η + 2) := by rw [pow_add]; omega
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and (joint_weight_filtration_and (h1 _ _ (fun _ => Prod.fst) _ h_loc_10770 (fun _ _ => .const _) (lb false))
    (tagged_family_size_bound (M := 3 * 2 ^ (2 * η)) (b := 9 * (card PrimeAdicLiftingHypotheses + η + 1)) (scaled_pair_sum := fun _ => Prod.fst) h_loc_10770 (fun _ _ => .const _)
      (lb true) (card_complex_tuples.le.trans (by omega)) hM (by simp; omega)))
    (coordinate_dependence_of_action (M := 3 * 2 ^ (2 * η)) (b := 9 * (card PrimeAdicLiftingHypotheses + η + 1))
      (ν := fun x => slice_intersection_dimension_bound (c fun i => x (.inl i)) fun j t => x (.inr (false, j, t)))
      (val := fun x i => correspondence_growth_conditions i.2 fun t => x (.inr (true, i, t))) flatten_block_vector (fun j => h_loc_10770 j (.inl true))
      (fun j => depends_on_one_coordinate_combination (fun _ => .const _) (h_loc_10770 j _) (lb false j)) (fun j => depends_on_one_coordinate_pair (fun _ => .const _) (lb true j))
      (fun s t => (lo s t).exists_polynomial_lift_with_support Sum.inl) ((congrArg₂ (· + ·) card_complex_tuples card_even_height_inequalities).le.trans (by omega)) hM (by simp; omega)))
    (fun x p => cond p.1 (lead (c x) Prod.fst p.2.1 p.2.2) (col (c x) Prod.fst p.2.1 p.2.2)) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, leading_coordinate_iff_repr]
    constructor
    · rintro ⟨⟨e1, e2, h⟩, spe_100⟩
      rw [e1, output_condition_iff flatten_block_vector_injective (eq_of_slice_invariant_eq (h3 _ h))] at spe_100
      refine ⟨funext ?_, ?_, h⟩
      · rintro ⟨_ | _, j, t⟩
        exacts [congrFun₂ e1 j t, congrFun₂ e2 j t]
      · simpa only [derivation_relation_of_vanishing, ← e2] using spe_100
    · rintro ⟨rfl, e, h⟩
      exact ⟨⟨rfl, rfl, h⟩, (output_condition_iff flatten_block_vector_injective (eq_of_slice_invariant_eq (h3 _ h))).2 e⟩
  · simp only [Fintype.card_prod (Bool), Fintype.card_prod (complex_scalar_tuple_condition η), blo_104, Fintype.card_bool, Fintype.card_fin]
    have a1 : (card PrimeAdicLiftingHypotheses + η + 2 * η + 1) ^ 5 ≤ (3 * (card PrimeAdicLiftingHypotheses + η + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have a2 : (card PrimeAdicLiftingHypotheses + η + 1) ^ 3 ≤ (card PrimeAdicLiftingHypotheses + η + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : η ≤ (card PrimeAdicLiftingHypotheses + η + 1) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    rw [mul_pow] at a1
    rw [mul_pow]
    generalize (card PrimeAdicLiftingHypotheses + η + 1) ^ 5 = y, (card PrimeAdicLiftingHypotheses + η + 1) ^ 3 = z, (card PrimeAdicLiftingHypotheses + η + 2 * η + 1) ^ 5 = w,
      2 ^ (2 * η) = n at *
    nlinarith [Nat.mul_le_mul_left n a1, Nat.mul_le_mul_left n a2, Nat.mul_le_mul_left n a3]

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
  have : Nonempty (complex_scalar_tuple_condition η × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) ⊕ AnalyticAlgebraicHypotheses η Kv) := ⟨.inr ((0, 0, 0), .inl none)⟩
  rcases p with ⟨_ | _, a⟩ <;> refine coordinate_dependency_compatibility ?_ ?_ ?_ ?_ n <;> rintro (j | j) <;> intros <;>
    first | exact .exists_complex_lattice_realization _ | exact .const _

lemma exists_bounded_weight_map (hc : finite_family_condition_3) (PrimeAdicLiftingHypotheses Kv : Type) [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv] (η : ℕ) :
    ∃ L : (complex_scalar_tuple_condition η × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) ⊕ AnalyticAlgebraicHypotheses η Kv → F) → DifferentialHeightData,
      joint_weight_filtration (3 * 10 ^ 14 * 2 ^ (2 * η) * (card PrimeAdicLiftingHypotheses + η + 1) ^ 5 + 2 * 2 ^ (2 * η) * card Kv) L ∧ (∀ x, is_admissible_scalar (L x)) ∧
      ∀ x, IntegralFieldRealization x = ∑ a, L (Sum.elim x a) * ∏ p, IntegralFieldRealization (reindex_modular_coordinates (Sum.elim x a) p) := by
  obtain ⟨col, h1, h2⟩ := column_projection_presentation hc PrimeAdicLiftingHypotheses η
  refine ⟨_, growth_le_of_power_bound (joint_weight_filtration_and (h2 _ (fun x j t => x (.inl (j, .inl t))) (fun x s t => x (.inr (s, .inl t)))
    (fun _ _ => .exists_complex_lattice_realization _) fun _ _ => .exists_complex_lattice_realization _) (joint_weight_filtration_forall fun s : EvenHeightInequalities η => joint_weight_filtration_forall fun k : Kv => joint_weight_filtration_ternary
      (.exists_complex_lattice_realization (.inr (s, .inl none))) (.exists_complex_lattice_realization (.inr (s, .inr k))) (.exists_complex_lattice_realization (.inr (s, .inr k))) fun a b _ => a ≠ 1 → b = 0))
    (by rw [card_even_height_inequalities, mul_one]), fun x => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _, fun x => ?_⟩
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, reindex_modular_coordinates, Bool.cond_true, Bool.cond_false, tagged_family_compatibility_1, prod_indicator_eq_indicator_forall,
    indicator_mul_indicator, reindex_right_coordinates x, Sum.elim_inl, Sum.elim_inr]
  generalize hc : (fun j t => x (j, .inl t)) = c
  simp only [congrFun₂ hc]
  let v : complex_scalar_tuple_condition η → Kv → F := fun i k => x (i, .inr k)
  refine (h_arg_4220.sum_indicator_unique (fun p => p.2.elim (derivation_relation_of_vanishing c (col c) p.1) (aeval_preserves_congruence (AdmissibleSubobjectAction c) (slice_intersection_dimension_bound c (col c)) v p.1)) fun a => ?_).symm
  have key := fun h : lifting_coefficient_condition c => even_height_decomposition h (h1 c h).1 (h1 c h).2 v fun s k => a (s, .inr k)
  constructor
  · rintro ⟨⟨⟨e, h⟩, z⟩, H⟩
    simp only [congrFun₂ e] at z H
    obtain ⟨e1, e2⟩ := (key h).1 ⟨fun s n => funext fun k => z s k n, H⟩
    refine ⟨funext ?_, h, e2⟩
    rintro ⟨s, t | k⟩
    exacts [congrFun₂ e s t, congrFun₂ e1 s k]
  · rintro ⟨rfl, h, e2⟩
    obtain ⟨z, H⟩ := (key h).2 ⟨rfl, e2⟩
    exact ⟨⟨⟨rfl, h⟩, fun s k n => congrFun (z s n) k⟩, H⟩

theorem adic_lifting_complexity_bound (hc : finite_family_condition_3) (T η : ℕ) (Q J PrimeAdicLiftingHypotheses Kv : Type) [Fintype Q] [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv]
    (blo_104 : card J ≤ 2 ^ (2 * η)) :
    joint_complexity_bound (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card PrimeAdicLiftingHypotheses + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card PrimeAdicLiftingHypotheses + η + 1)) (modular_differential_height (T := T) (Q := Q) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv))
      (modular_differential_height (Q := Q × Bool × modular_matrix_space η) (J := Fin 3 × modular_matrix_space η) (PrimeAdicLiftingHypotheses := Fin η) (Kv := Kv)) := by
  rcases isEmpty_or_nonempty Q with _ | _
  · exact ⟨Empty, inferInstance, _, fun _ p => isEmptyElim p.1.1, by simp, differential_height_family_condition.exists_column_choice_for_det_product joint_weight_filtration_one,
      fun x => is_admissible_scalar.witt_filtration_finset_prod fun _ => is_admissible_scalar.tendsto_of_flat_valuation_transfer, fun p => isEmptyElim p.1.1, fun x => by simp [modular_differential_height]⟩
  obtain ⟨L, l1, exists_square_decomposition_of_quartic, exi_119⟩ := exists_bounded_weight_map hc PrimeAdicLiftingHypotheses Kv η
  have H := ((joint_complexity_base (T := T) (Q := Q) (Kv := Kv) (blo_104.trans card_complex_tuples.ge) (le_refl (card PrimeAdicLiftingHypotheses))).trans
    (coordinate_dependence_of_expansion reindex_modular_coordinates l1 exists_square_decomposition_of_quartic reindex_depends_on_one_coordinate exi_119)).trans
    (joint_complexity_base (Q := Q × Bool × modular_matrix_space η) (J' := Fin 3 × modular_matrix_space η) (h_arg_3241 := Fin η) (by simp; omega) le_rfl)
  have hq : 1 ≤ card Q := Fintype.card_pos
  have hn : 1 ≤ 2 ^ (2 * η) := Nat.one_le_two_pow
  have hy : 1 ≤ (card PrimeAdicLiftingHypotheses + η + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  refine H.mono ?_ le_rfl ?_
  · generalize (card PrimeAdicLiftingHypotheses + η + 1) ^ 5 = y, 2 ^ (2 * η) = n, card Q = q, card Kv = v at *
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hq hn) hy, Nat.zero_le (q * n * v)]
  · rw [Fintype.card_prod, card_even_height_inequalities]
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    generalize 2 ^ (2 * η) = n, card Q = q, card Kv = v, card PrimeAdicLiftingHypotheses = τ at *
    nlinarith [Nat.mul_le_mul hq hn, Nat.zero_le (q * n * v), Nat.zero_le (q * n * τ), Nat.zero_le (q * n * η)]

end
end Ari_102.PolynomialEliminationData.complex_pair_condition
