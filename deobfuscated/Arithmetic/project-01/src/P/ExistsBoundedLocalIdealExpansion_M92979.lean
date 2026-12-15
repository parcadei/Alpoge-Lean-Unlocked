import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import P.AbsNormSpanNatCast_M27523
import P.MemRangeOfFiniteAutomorphismOrbit_M11823
import P.ExistsAlgClosedValuationExtension_M76893
import P.SubstitutionAdditionLaw_M29070
import P.ExistsBoundedReductionOfLocalBounds_M65448
import P.NsmulMemAdjointRepresentation_M72952
import P.ExistsIterateCloseToConstant_M03938

namespace iterated_twisted_derivation.U

open int_106
open ComplexArithmetic.CompatibleRealComplexCoordinates (RationalMatrixAlgebraConditions exists_iterate_close_to_constant decode_or_default decode_encode_1 saturated_congr uniform_padic_predicate_reindex)
variable {A B : Type} [Primcodable A] [Primcodable B] [Primcodable Alg_100] (e : MarkedSubalgebraFamily)

abbrev idempotent_component_hom (A : Type) := A → ∀ (l : ℕ) [Fact l.Prime], RationalMatrixAlgebraConditions l → Prop

abbrev estimate_le_of_index_le (A : Type) := A → ∀ (l : ℕ) [Fact l.Prime], RationalMatrixAlgebraConditions l → PadicAlgCl l

def HasBoundedRelationComplexity (P : idempotent_component_hom A) : Prop :=
  ∃ Q : prime_indexed_family A, uniform_padic_predicate Q ∧ ∀ a l [Fact l.Prime] V, P a l V ↔ Q a l (exists_iterate_close_to_constant (e l) V)

def IsTerm (F : estimate_le_of_index_le A) : Prop :=
  ∃ G : MonotoneTensorFunctional (A × ℕ), tensor_prime_condition G ∧ ∀ a k l [Fact l.Prime] V,
    F a l (fun s => V (s + k)) = G (a, k) l (exists_iterate_close_to_constant (e l) V)

variable {e} {P Q : idempotent_component_hom A} {F G : estimate_le_of_index_le A}
namespace IsTerm

theorem exists_complex_lattice_realization (s : ℕ) {i : A → ℕ} (hi : Computable i) : IsTerm e fun a _ _ V => V s (i a) :=
  ⟨_, tensor_prime_condition.exists_complex_lattice_realization (i := fun x : A × ℕ => Nat.pair (s + x.2 + 1) (i x.1)) (by fun_prop),
    fun a k l _ V => by simp [exists_iterate_close_to_constant]⟩

theorem const {c : A → Alg_100} (hc : Computable c) : IsTerm e fun a l _ _ => e l (c a) :=
  ⟨_, tensor_prime_condition.exists_complex_lattice_realization (i := fun x : A × ℕ => Nat.pair 0 (Encodable.encode (c x.1))) (by fun_prop),
    fun a k l _ V => by simp [exists_iterate_close_to_constant, decode_encode_1]⟩

theorem exists_bounded_local_ideal_expansion : IsTerm e fun (_ : A) _ _ _ => 0 := ⟨_, tensor_prime_condition.exists_bounded_local_ideal_expansion, fun _ _ _ _ _ => rfl⟩

theorem mul (h : IsTerm e F) (h' : IsTerm e G) : IsTerm e fun a l _ V => F a l V * G a l V := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨_, hf.mul hg, fun a k l _ V => by simp only [h, h']⟩

theorem is_term_list_sum {F : estimate_le_of_index_le (A × B)} (h : IsTerm e F) {L : A → List B}
    (hL : Computable L) : IsTerm e fun a l _ V => ((L a).map fun b => F (a, b) l V).sum := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, tensor_prime_condition.is_term_list_sum (hf.comp (g := fun x : (A × ℕ) × B => ((x.1.1, x.2), x.1.2))
    (by fun_prop)) (l := fun x => L x.1) (by fun_prop), fun a k l _ V => by simp only [h]⟩

theorem is_term_list_prod {F : estimate_le_of_index_le (A × B)} (h : IsTerm e F) {L : A → List B}
    (hL : Computable L) : IsTerm e fun a l _ V => ((L a).map fun b => F (a, b) l V).prod := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, tensor_prime_condition.is_term_list_prod (hf.comp (g := fun x : (A × ℕ) × B => ((x.1.1, x.2), x.1.2))
    (by fun_prop)) (l := fun x => L x.1) (by fun_prop), fun a k l _ V => by simp only [h]⟩

theorem eq (h : IsTerm e F) (h' : IsTerm e G) : HasBoundedRelationComplexity e fun a l _ V => F a l V = G a l V := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨_, (hf.eq hg).index (g := fun a : A => (a, 0)) (by fun_prop), fun a l _ V => by
    rw [← h, ← h']; rfl⟩

end IsTerm

namespace HasBoundedRelationComplexity

theorem finite_condition_congr (h : HasBoundedRelationComplexity e P) (h' : ∀ a l [Fact l.Prime] V, P a l V ↔ Q a l V) : HasBoundedRelationComplexity e Q := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g, hg, fun a l _ V => (h' _ _ _).symm.trans (h a l V)⟩

theorem comp (h : HasBoundedRelationComplexity e P) {g : B → A} (hg : Computable g) : HasBoundedRelationComplexity e fun b l _ V => P (g b) l V := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.index hg, fun a l _ V => h _ l V⟩

theorem prime_power_window_not (h : HasBoundedRelationComplexity e P) : HasBoundedRelationComplexity e fun a l _ V => ¬ P a l V := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.prime_power_window_not, fun a l _ V => by simp only [h]⟩

theorem eve_100 (h : HasBoundedRelationComplexity e P) (h' : HasBoundedRelationComplexity e Q) : HasBoundedRelationComplexity e fun a l _ V => P a l V ∧ Q a l V := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨_, hf.eve_100 hg, fun a l _ V => by simp only [h, h']⟩

theorem projective_point_condition_mono (h : HasBoundedRelationComplexity e P) (h' : HasBoundedRelationComplexity e Q) : HasBoundedRelationComplexity e fun a l _ V => P a l V → Q a l V :=
  (h.eve_100 h'.prime_power_window_not).prime_power_window_not.finite_condition_congr fun _ _ _ _ => by tauto

theorem const {q : A → Prop} (hq : ComputablePred q) : HasBoundedRelationComplexity e fun a _ _ _ => q a :=
  ⟨_, uniform_padic_predicate.const hq, fun _ _ _ _ => Iff.rfl⟩

theorem uniform_padic_forall_list {R : A → idempotent_component_hom B} {L : A → List B} (hL : Computable L)
    (h : HasBoundedRelationComplexity e fun (x : A × B) l _ V => R x.1 x.2 l V) :
    HasBoundedRelationComplexity e fun a l _ V => ∀ b ∈ L a, R a b l V := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.uniform_padic_forall_list hL, fun a l _ V => forall₂_congr fun b _ => h (a, b) l V⟩

theorem bounded_complexity_exists_mem {R : A → idempotent_component_hom B} {L : A → List B} (hL : Computable L)
    (h : HasBoundedRelationComplexity e fun (x : A × B) l _ V => R x.1 x.2 l V) : HasBoundedRelationComplexity e fun a l _ V => ∃ b ∈ L a, R a b l V :=
  (uniform_padic_forall_list (R := fun a b l _ V => ¬ R a b l V) hL h.prime_power_window_not).prime_power_window_not.finite_condition_congr fun _ _ _ _ => by simp

theorem polynomial_relation_bounded_forall {R : A → idempotent_component_hom ℕ} {n : A → ℕ} (hn : Computable n)
    (h : HasBoundedRelationComplexity e fun (x : A × ℕ) l _ V => R x.1 x.2 l V) : HasBoundedRelationComplexity e fun a l _ V => ∀ b < n a, R a b l V :=
  (uniform_padic_forall_list (val_166.exists_preimage_of_polynomial_relation hn) h).finite_condition_congr fun _ _ _ _ => by simp

theorem polynomial_pair_bounded_exists {R : A → idempotent_component_hom ℕ} {n : A → ℕ} (hn : Computable n)
    (h : HasBoundedRelationComplexity e fun (x : A × ℕ) l _ V => R x.1 x.2 l V) : HasBoundedRelationComplexity e fun a l _ V => ∃ b < n a, R a b l V :=
  (bounded_complexity_exists_mem (val_166.exists_preimage_of_polynomial_relation hn) h).finite_condition_congr fun _ _ _ _ => by simp

theorem ex {R : A → ∀ (l : ℕ) [Fact l.Prime], (ℕ → PadicAlgCl l) → RationalMatrixAlgebraConditions l → Prop}
    (h : HasBoundedRelationComplexity e fun a l _ V => R a l (V 0) fun s => V (s + 1)) :
    HasBoundedRelationComplexity e fun a l _ V => ∃ w, R a l w V := by
  obtain ⟨_, ⟨φ, hφ, h0⟩, h⟩ := h
  have h1 : uniform_padic_predicate fun a p _ v => (φ a).IsSaturated_1 p v := ⟨φ, hφ, fun _ _ _ _ => Iff.rfl⟩
  let r : A → ℕ → ℕ := fun a i => if i.unpair.1 = 1 then i.unpair.2 else (φ a).exists_bounded_projection_code + 1 +
    if i.unpair.1 = 0 then i else Nat.pair (i.unpair.1 - 1) i.unpair.2
  have hr : Computable fun x : A × ℕ => r x.1 x.2 :=
    val_166.computable_ite (val_166.computable_pred_eq (by fun_prop) (by fun_prop)) (by fun_prop) (val_166.add (val_166.resolution_step_of_smooth (hφ.comp Computable.fst))
      (val_166.computable_ite (val_166.computable_pred_eq (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)))
  refine ⟨_, (uniform_padic_predicate_reindex h1 hr).exists_padic_list_of_length (val_166.resolution_step_of_smooth hφ), fun a l _ V => ?_⟩
  have key : ∀ (w : ℕ → PadicAlgCl l) (wl : List (PadicAlgCl l)), wl.length = (φ a).exists_bounded_projection_code + 1 →
      (∀ i ≤ (φ a).exists_bounded_projection_code, wl.getD i 0 = w i) →
      (R a l w V ↔ (φ a).IsSaturated_1 l fun i => cont_diff_at_complex_linear_apply wl (exists_iterate_close_to_constant (e l) V) (r a i)) := by
    intro w wl h2 h3
    refine ((h a l fun s => Nat.casesOn s w V).trans (h0 _ _ _)).trans (saturated_congr _ fun i hi => ?_)
    have h4 := (Nat.unpair_right_le i).trans hi
    simp only [r]
    rcases h5 : i.unpair.1 with _ | _ | s
    · simp only [zero_ne_one, if_false, if_true, iterated_transform_add h2, exists_iterate_close_to_constant, h5]
      rfl
    · rw [if_pos (by rfl), list_coordinate_eq_get _ (by omega), ← List.getD_eq_getElem _ 0, h3 _ h4]
      simp only [exists_iterate_close_to_constant, h5]
      rfl
    · rw [if_neg (by omega), if_neg (by omega), iterated_transform_add h2]
      simp [exists_iterate_close_to_constant, h5]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(List.range ((φ a).exists_bounded_projection_code + 1)).map w, by simp, (key w _ (by simp) fun i hi => ?_).mp hw⟩
    rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
    simp
  · rintro ⟨wl, h2, h3⟩
    exact ⟨_, (key (fun i => wl.getD i 0) wl h2 fun _ _ => rfl).mpr h3⟩

theorem all {R : A → ∀ (l : ℕ) [Fact l.Prime], (ℕ → PadicAlgCl l) → RationalMatrixAlgebraConditions l → Prop}
    (h : HasBoundedRelationComplexity e fun a l _ V => R a l (V 0) fun s => V (s + 1)) :
    HasBoundedRelationComplexity e fun a l _ V => ∀ w, R a l w V :=
  (ex (R := fun a l _ w V => ¬ R a l w V) h.prime_power_window_not).prime_power_window_not.finite_condition_congr fun _ _ _ _ => by simp

theorem computable_prime_zero_specialization (he : ComputableAlgebraicPresentation e) (h : HasBoundedRelationComplexity e P) :
    ComputablePred fun x : A × ℕ => ∃ _ : Fact x.2.Prime, P x.1 x.2 fun _ _ => 0 := by
  obtain ⟨_, ⟨φ, hφ, h0⟩, h⟩ := h
  have h1 : uniform_padic_predicate fun a p _ v => (φ a).IsSaturated_1 p v := ⟨φ, hφ, fun _ _ _ _ => Iff.rfl⟩
  refine (val_166.comp_pow_eq_pow_comp (h1.exists_prime_list_encoding he) (g := fun x : A × ℕ => (x.1, x.2,
    (List.range ((φ x.1).exists_bounded_projection_code + 1)).map fun i => if i.unpair.1 = 0 then decode_or_default Alg_100 i.unpair.2 else 0))
    (Computable.fst.pair (Computable.snd.pair (val_166.map (val_166.exists_preimage_of_polynomial_relation (val_166.resolution_step_of_smooth (hφ.comp Computable.fst)))
      (val_166.computable_ite (val_166.computable_pred_eq (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)))))).of_eq
    fun x => ?_
  obtain ⟨a, l⟩ := x
  refine exists_congr fun _ => ?_
  refine (saturated_congr _ fun i hi => ?_).trans ((h a l fun _ _ => 0).trans (h0 _ _ _)).symm
  rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simp only [List.getElem_map, List.getElem_range, exists_iterate_close_to_constant]
  rcases i.unpair.1 with _ | s <;> simp

end HasBoundedRelationComplexity

end iterated_twisted_derivation.U
