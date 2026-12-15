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
  refine (selected_coordinate_lift (K := Unit) (I := fun _ => J) (fun _ => y) y' (fun _ => e) (fun j a => ?_) fun _ i _ =>
    ⟨h1 i, h2 i, fun _ _ _ => rfl, fun j _ => ⟨fun h => he h, h3 i j⟩⟩).trans (by simp)
  obtain ⟨i, rfl⟩ := h0 j a
  exact ⟨(), i, (h1 i _).symm.trans a, rfl⟩

def reindex_lifting_coordinates (e : J → J') (e' : PrimeAdicLiftingHypotheses → h_arg_3241) (y : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F) : J' × ((Bool ⊕ h_arg_3241) ⊕ Kv) → F :=
  Function.extend (Prod.map e (Sum.map (Sum.map id e') id)) y 0

section
variable {e : J → J'} {e' : PrimeAdicLiftingHypotheses → h_arg_3241} {y y' : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F}
lemma reindex_apply_1 (he : e.Injective) (lie_bracket_eq_zero_of_ne : e'.Injective) (j t) :
    reindex_lifting_coordinates e e' y (e j, Sum.map (Sum.map id e') id t) = y (j, t) :=
  (he.prodMap ((Function.injective_id.sumMap lie_bracket_eq_zero_of_ne).sumMap Function.injective_id)).extend_apply y 0 (j, t)
lemma exists_preimage_of_flag_eq_one {j} (h : reindex_lifting_coordinates e e' y (j, .inl (.inl true)) = 1) : ∃ i, e i = j := by
  by_contra n
  rw [reindex_lifting_coordinates, Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => n ⟨p.1, congrArg Prod.fst hp⟩] at h
  exact zero_ne_one h
lemma coordinate_agreement_iff (he : e.Injective) (lie_bracket_eq_zero_of_ne : e'.Injective) (i j) :
    (∀ k, reindex_lifting_coordinates e e' y (e i, .inl (.inr k)) = reindex_lifting_coordinates e e' y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y' (j, .inl (.inr k)) := by
  refine ⟨fun h k => (reindex_apply_1 he lie_bracket_eq_zero_of_ne i (.inl (.inr k))).symm.trans ((h _).trans (reindex_apply_1 he lie_bracket_eq_zero_of_ne j (.inl (.inr k)))),
    fun h k => ?_⟩
  by_cases q : ∃ t, e' t = k
  · obtain ⟨t, rfl⟩ := q
    exact (reindex_apply_1 he lie_bracket_eq_zero_of_ne i (.inl (.inr t))).trans ((h _).trans (reindex_apply_1 he lie_bracket_eq_zero_of_ne j (.inl (.inr t))).symm)
  · have z : ∀ (y : J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F) i, reindex_lifting_coordinates e e' y (i, .inl (.inr k)) = 0 := fun y i =>
      Function.extend_apply' _ _ _ (by
        rintro ⟨⟨j, (b | t) | t⟩, h⟩ <;> simp at h
        exact q ⟨t, h.2⟩)
    rw [z, z]
end

lemma joint_complexity_bound_of_extension {f : (modular_matrix_space T → ι → F) → DifferentialHeightData} {g : (modular_matrix_space T → κ → F) → DifferentialHeightData} (r : (ι ⊕ Unit → F) → κ → F)
    (hr : ∀ k, depends_on_one_coordinate (r · k)) (h : ∀ x, f x = g fun h => r (Sum.elim (x h) 0)) : joint_complexity_bound 1 0 1 f g := by
  have z : depends_on_one_coordinate fun x : ι ⊕ Unit → F => x (.inr ()) := .exists_complex_lattice_realization _
  refine ⟨Unit, inferInstance, _, r, by simp, differential_height_family_condition.exists_column_choice_for_det_product (joint_weight_filtration_ternary z z z fun a _ _ => a = 0),
    fun x => is_admissible_scalar.witt_filtration_finset_prod fun _ => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _, hr, fun x => ?_⟩
  refine (h x).trans ((sum_indicator_eq_mul (0 : modular_matrix_space T → Unit → F) fun u => g fun h => r (Sum.elim (x h) (u h))).symm.trans ?_)
  refine sum_congr rfl fun u _ => ?_
  rw [prod_indicator_eq_indicator_forall]
  exact congrArg (· * _) (indicator_congr (by simp [funext_iff, Unique.forall_iff]))

variable [Fintype Q] [Fintype J] [Fintype J'] [Fintype PrimeAdicLiftingHypotheses] [Fintype h_arg_3241]

lemma joint_complexity_base (blo_104 : card J ≤ card J') (hK : card PrimeAdicLiftingHypotheses ≤ card h_arg_3241) :
    joint_complexity_bound 1 0 1 (modular_differential_height (T := T) (Q := Q) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv))
      (modular_differential_height (Q := Q) (J := J') (PrimeAdicLiftingHypotheses := h_arg_3241) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le blo_104
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le hK
  refine joint_complexity_bound_of_extension (fun x p => reindex_lifting_coordinates e e' (fun o => x (.inl (p.1, o))) p.2) (fun p => depends_on_one_coordinate_extend _ _ _) fun x => ?_
  refine prod_congr rfl fun g _ => prod_congr rfl fun q _ =>
    (reindexed_coordinates_compatibility (y' := reindex_lifting_coordinates e e' fun o => x g (q, o)) e.injective (fun j => exists_preimage_of_flag_eq_one) ?_ ?_ ?_).symm
  · exact fun j b => reindex_apply_1 e.injective e'.injective j (.inl (.inl b))
  · exact fun j k => reindex_apply_1 e.injective e'.injective j (.inr k)
  · exact coordinate_agreement_iff e.injective e'.injective

lemma joint_complexity_reindex (blo_104 : card J ≤ card J') :
    joint_complexity_bound 1 0 1 (indexed_differential_height_data (T := T) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv)) (indexed_differential_height_data (J := J') (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le blo_104
  have he := e.injective
  have hi : Function.Injective (id : PrimeAdicLiftingHypotheses → PrimeAdicLiftingHypotheses) := Function.injective_id
  refine joint_complexity_bound_of_extension (fun x => reindex_lifting_coordinates e id fun o => x (.inl o)) (fun p => depends_on_one_coordinate_extend _ _ _) fun x => ?_
  refine (reindexed_coordinates_compatibility (e := Prod.map id e) (Function.injective_id.prodMap he) (fun j a => ?_) ?_ ?_ ?_).symm
  · obtain ⟨i, h⟩ := exists_preimage_of_flag_eq_one a
    exact ⟨(j.1, i), Prod.ext rfl h⟩
  · exact fun j b => reindex_apply_1 he hi j.2 (.inl (.inl b))
  · exact fun j k => reindex_apply_1 he hi j.2 (.inr k)
  · exact fun i j => coordinate_agreement_iff (y := x i.1) (y' := x j.1) he hi i.2 j.2

lemma coordinate_dependence_of_expansion [Fintype A] [Fintype G] {f : (ι → F) → DifferentialHeightData} {g : (κ → F) → DifferentialHeightData} {L : (ι ⊕ A → F) → DifferentialHeightData}
    (r : (ι ⊕ A → F) → G → κ → F) (hL : joint_weight_filtration s L) (sg : ∀ x, is_admissible_scalar (L x)) (hr : ∀ n k, depends_on_one_coordinate (r · n k))
    (h : ∀ x, f x = ∑ a, L (Sum.elim x a) * ∏ n, g (r (Sum.elim x a) n)) :
    joint_complexity_bound (card Q * s) 0 (card Q * card A) (fun x : modular_matrix_space T → Q × ι → F => ∏ h, ∏ q, f fun p => x h (q, p))
      fun y : modular_matrix_space T → (Q × G) × κ → F => ∏ h, ∏ q, g fun p => y h (q, p) := by
  let res : Q → ι ⊕ A → Q × ι ⊕ Q × A := fun q => Sum.map (q, ·) (q, ·)
  have e : ∀ (x : Q × ι → F) (u : Q × A → F) q, (fun i => Sum.elim x u (res q i)) =
      Sum.elim (fun p => x (q, p)) fun p => u (q, p) := fun x u q => funext (by rintro (i | i) <;> rfl)
  refine ⟨Q × A, inferInstance, _, fun x p => r (fun i => x (res p.1.1 i)) p.1.2 p.2, by simp,
    differential_height_family_condition.exists_column_choice_for_det_product (joint_weight_filtration_prod fun q => joint_weight_filtration_reindex hL (res q)), fun x => is_admissible_scalar.witt_filtration_finset_prod fun _ => is_admissible_scalar.witt_filtration_finset_prod fun _ => sg _,
    fun p => (hr _ _).exists_polynomial_lift_with_support _, fun x => ?_⟩
  simp only [e, h, Fintype.prod_prod_type, ← prod_mul_distrib]
  let Ψ : modular_matrix_space T → Q → (A → F) → DifferentialHeightData := fun h q a =>
    L (Sum.elim (fun p => x h (q, p)) a) * ∏ n, g (r (Sum.elim (fun p => x h (q, p)) a) n)
  refine (prod_congr rfl fun h _ => ?_).trans (sum_pi_prod_eq_prod_sum fun h (u : Q × A → F) => ∏ q, Ψ h q fun p => u (q, p)).symm
  exact (sum_pi_prod_eq_prod_sum (Ψ h)).symm.trans (sum_curry_eq_sum fun u => ∏ q, Ψ h q (u q)).symm

end
end Ari_102.PolynomialEliminationData.complex_pair_condition
