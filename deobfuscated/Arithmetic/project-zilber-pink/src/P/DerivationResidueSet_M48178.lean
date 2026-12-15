module
public import P.GenericPointDegreeComparison_M58773
public import P.ProjectiveGeneratorsTrdegBound_M88508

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

variable {ι κ A G Q J J' PrimeAdicLiftingHypotheses h_arg_3241 Kv : Type} {T s : ℕ}

lemma reindexed_coordinates_compatibility {e : J → J'} (he : e.Injective) {y : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F} {y' : J' × ((Bool ⊕ h_arg_3241) ⊕ Kv) → F}
    (h0 : ∀ j, y' (j, .inl (.inl true)) = 1 → ∃ i, e i = j)
    (h1 : ∀ j b, y' (e j, .inl (.inl b)) = y (j, .inl (.inl b))) (h2 : ∀ j k, y' (e j, .inr k) = y (j, .inr k))
    (h3 : ∀ i j, (∀ k, y' (e i, .inl (.inr k)) = y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y (j, .inl (.inr k))) : IntegralFieldRealization y' = IntegralFieldRealization y := by
  have := selected_coordinate_lift (K := Unit) (fun _ => y) y' (fun _ => e)
    (fun j hj => by obtain ⟨i, rfl⟩ := h0 j hj; exact ⟨(), i, (h1 i true).symm.trans hj, rfl⟩)
    (fun _ i _ => ⟨h1 i, h2 i, fun _ _ _ => Subsingleton.elim _ _, fun j _ => ⟨fun h => he h, h3 i j⟩⟩)
  simpa using this

def reindex_lifting_coordinates (e : J → J') (e' : PrimeAdicLiftingHypotheses → h_arg_3241) (y : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F) : J' × ((Bool ⊕ h_arg_3241) ⊕ Kv) → F :=
  Function.extend (Prod.map e (Sum.map (Sum.map id e') id)) y 0

section
variable {e : J → J'} {e' : PrimeAdicLiftingHypotheses → h_arg_3241} {y y' : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F}
lemma reindex_apply_1 (he : e.Injective) (lie_bracket_eq_zero_of_ne : e'.Injective) (j t) :
    reindex_lifting_coordinates e e' y (e j, Sum.map (Sum.map id e') id t) = y (j, t) :=
  (he.prodMap ((Function.injective_id.sumMap lie_bracket_eq_zero_of_ne).sumMap Function.injective_id)).extend_apply y 0 (j, t)
lemma exists_preimage_of_flag_eq_one {j} (h : reindex_lifting_coordinates e e' y (j, .inl (.inl true)) = 1) : ∃ i, e i = j := by
  by_contra hn
  rw [reindex_lifting_coordinates, Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hn ⟨a.1, congrArg Prod.fst ha⟩] at h
  exact zero_ne_one h
private lemma zero_of_not_mem_embedding_range {j} {k : h_arg_3241} (hk : ¬ ∃ a, e' a = k) : reindex_lifting_coordinates e e' y (j, .inl (.inr k)) = 0 := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨⟨i, (b | a) | v⟩, h⟩ <;> simp [Prod.map] at h
  exact hk ⟨a, h.2⟩
lemma coordinate_agreement_iff (he : e.Injective) (lie_bracket_eq_zero_of_ne : e'.Injective) (i j) :
    (∀ k, reindex_lifting_coordinates e e' y (e i, .inl (.inr k)) = reindex_lifting_coordinates e e' y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y' (j, .inl (.inr k)) := by
  refine ⟨fun h k => (reindex_apply_1 he lie_bracket_eq_zero_of_ne i (.inl (.inr k))).symm.trans ((h (e' k)).trans
    (reindex_apply_1 he lie_bracket_eq_zero_of_ne j (.inl (.inr k)))), fun h k => ?_⟩
  by_cases hk : ∃ a, e' a = k
  · obtain ⟨a, rfl⟩ := hk
    exact (reindex_apply_1 he lie_bracket_eq_zero_of_ne i (.inl (.inr a))).trans ((h a).trans (reindex_apply_1 he lie_bracket_eq_zero_of_ne j (.inl (.inr a))).symm)
  · rw [zero_of_not_mem_embedding_range hk, zero_of_not_mem_embedding_range hk]
private lemma integral_realization_reindex (he : e.Injective) (lie_bracket_eq_zero_of_ne : e'.Injective) : IntegralFieldRealization (reindex_lifting_coordinates e e' y) = IntegralFieldRealization y :=
  reindexed_coordinates_compatibility he (fun _ h => exists_preimage_of_flag_eq_one h) (fun j b => reindex_apply_1 he lie_bracket_eq_zero_of_ne j (.inl (.inl b)))
    (fun j k => reindex_apply_1 he lie_bracket_eq_zero_of_ne j (.inr k)) (coordinate_agreement_iff he lie_bracket_eq_zero_of_ne)
end

lemma joint_complexity_bound_of_extension {f : (modular_matrix_space T → ι → F) → DifferentialHeightData} {g : (modular_matrix_space T → κ → F) → DifferentialHeightData} (r : (ι ⊕ Unit → F) → κ → F)
    (hr : ∀ k, depends_on_one_coordinate (r · k)) (h : ∀ x, f x = g fun h => r (Sum.elim (x h) 0)) : joint_complexity_bound 1 0 1 f g := by
  have hl : depends_on_one_coordinate fun z : ι ⊕ Unit → F => z (.inr ()) := ⟨_, id, fun _ => rfl⟩
  refine ⟨Unit, inferInstance, fun x => ∏ c, algebraic_independent_of_adjoin_eq_top (x c (.inr ()) = 0), r, by simp,
    differential_height_family_condition.exists_column_choice_for_det_product (joint_weight_filtration_ternary hl hl hl fun a _ _ => a = 0), fun x => is_admissible_scalar.witt_filtration_finset_prod fun _ => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _, hr, fun x => ?_⟩
  have e : ∀ u : modular_matrix_space T → Unit → F, (∏ c, algebraic_independent_of_adjoin_eq_top (u c () = 0) : DifferentialHeightData) = algebraic_independent_of_adjoin_eq_top (u = 0) := fun u => by
    rw [prod_indicator_eq_indicator_forall]
    exact indicator_congr ⟨fun h => funext fun c => funext fun _ => h c, fun h c => by simp [h]⟩
  simp only [Sum.elim_inr, e, sum_indicator_eq_mul, h]
  rfl

variable [Fintype Q] [Fintype J] [Fintype J'] [Fintype PrimeAdicLiftingHypotheses] [Fintype h_arg_3241]

lemma joint_complexity_base (blo_104 : card J ≤ card J') (hK : card PrimeAdicLiftingHypotheses ≤ card h_arg_3241) :
    joint_complexity_bound 1 0 1 (modular_differential_height (T := T) (Q := Q) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv))
      (modular_differential_height (Q := Q) (J := J') (PrimeAdicLiftingHypotheses := h_arg_3241) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le blo_104
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le hK
  refine joint_complexity_bound_of_extension (fun z (qp : Q × J' × ((Bool ⊕ h_arg_3241) ⊕ Kv)) => reindex_lifting_coordinates e e' (fun p => z (.inl (qp.1, p))) qp.2)
    (fun _ => depends_on_one_coordinate_extend _ _ _) fun x => ?_
  simp only [modular_differential_height, Sum.elim_inl]
  exact prod_congr rfl fun c _ => prod_congr rfl fun q _ => (integral_realization_reindex e.injective e'.injective).symm

lemma joint_complexity_reindex (blo_104 : card J ≤ card J') :
    joint_complexity_bound 1 0 1 (indexed_differential_height_data (T := T) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv)) (indexed_differential_height_data (J := J') (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le blo_104
  refine joint_complexity_bound_of_extension (fun z (p : J' × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv)) => reindex_lifting_coordinates e id (fun p => z (.inl p)) p)
    (fun _ => depends_on_one_coordinate_extend _ _ _) fun x => ?_
  simp only [indexed_differential_height_data, Sum.elim_inl]
  symm
  refine reindexed_coordinates_compatibility (e := Prod.map id e) (Function.injective_id.prodMap e.injective) (fun j h => ?_)
    (fun j b => reindex_apply_1 (y := x j.1) e.injective Function.injective_id j.2 (.inl (.inl b)))
    (fun j k => reindex_apply_1 (y := x j.1) e.injective Function.injective_id j.2 (.inr k))
    (fun i j => coordinate_agreement_iff (y := x i.1) (y' := x j.1) e.injective Function.injective_id i.2 j.2)
  obtain ⟨i, hi⟩ := exists_preimage_of_flag_eq_one (e' := id) (y := x j.1) h
  exact ⟨(j.1, i), Prod.ext rfl hi⟩

private def derivation_residue_set (q : Q) (w : (Q × ι) ⊕ (Q × A) → F) : ι ⊕ A → F :=
  Sum.elim (fun p => w (.inl (q, p))) fun b => w (.inr (q, b))

lemma coordinate_dependence_of_expansion [Fintype A] [Fintype G] {f : (ι → F) → DifferentialHeightData} {g : (κ → F) → DifferentialHeightData} {L : (ι ⊕ A → F) → DifferentialHeightData}
    (r : (ι ⊕ A → F) → G → κ → F) (hL : joint_weight_filtration s L) (sg : ∀ x, is_admissible_scalar (L x)) (hr : ∀ n k, depends_on_one_coordinate (r · n k))
    (h : ∀ x, f x = ∑ a, L (Sum.elim x a) * ∏ n, g (r (Sum.elim x a) n)) :
    joint_complexity_bound (card Q * s) 0 (card Q * card A) (fun x : modular_matrix_space T → Q × ι → F => ∏ h, ∏ q, f fun p => x h (q, p))
      fun y : modular_matrix_space T → (Q × G) × κ → F => ∏ h, ∏ q, g fun p => y h (q, p) := by
  refine ⟨Q × A, inferInstance, fun z => ∏ c, ∏ q, L (derivation_residue_set q (z c)), fun w quadratic_form_eq_neg_trace => r (derivation_residue_set quadratic_form_eq_neg_trace.1.1 w) quadratic_form_eq_neg_trace.1.2 quadratic_form_eq_neg_trace.2,
    by simp, differential_height_family_condition.exists_column_choice_for_det_product (joint_weight_filtration_prod (Φ := fun q w => L (derivation_residue_set q w)) fun q => joint_weight_filtration_congr (joint_weight_filtration_reindex hL (Sum.map (q, ·) (q, ·))) fun w => ?_),
    fun z => is_admissible_scalar.witt_filtration_finset_prod fun _ => is_admissible_scalar.witt_filtration_finset_prod fun _ => sg _, fun ⟨⟨q, n⟩, k⟩ => ?_, fun x => ?_⟩
  · congr 1; funext t; cases t <;> rfl
  · obtain ⟨i, φ, hφ⟩ := hr n k
    exact ⟨Sum.map (q, ·) (q, ·) i, φ, fun w => by rw [hφ]; cases i <;> rfl⟩
  · simp only [h]
    rw [prod_congr rfl fun c _ => (sum_pi_prod_eq_prod_sum (X := fun _ : Q => A → F) fun q a =>
      L (Sum.elim (fun p => x c (q, p)) a) * ∏ n, g (r (Sum.elim (fun p => x c (q, p)) a) n)).symm]
    rw [prod_congr rfl fun c _ => (sum_curry_eq_sum fun a : Q → A → F => ∏ q,
      L (Sum.elim (fun p => x c (q, p)) (a q)) * ∏ n, g (r (Sum.elim (fun p => x c (q, p)) (a q)) n)).symm]
    rw [← sum_pi_prod_eq_prod_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [derivation_residue_set, Sum.elim_inl, Sum.elim_inr, Fintype.prod_prod_type, prod_mul_distrib]

end
end Ari_102.PolynomialEliminationData.complex_pair_condition
