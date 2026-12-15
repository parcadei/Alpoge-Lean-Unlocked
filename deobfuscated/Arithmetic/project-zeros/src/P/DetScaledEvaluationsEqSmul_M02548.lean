module

public import P.AlgebraicRelationOfCofiniteSpecializat_M72975
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma exists_unique_controlled_labelling (α : Type) [Fintype α] : ∃ c : Equiv.Perm α,
    ∀ (β : Type) (f : α → β), (∀ a, f a = f (c a)) →
    ∀ a b, f a = f b := by
  obtain ⟨c, hc, -⟩ := (univ : Finset α).exists_cycleOn
  refine ⟨c, fun β f hf a b => ?_⟩
  obtain ⟨n, -, rfl⟩ := hc.exists_pow_eq (mem_univ a) (mem_univ b)
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ← hf, ih]

lemma constant_on_fibers_of_invariant {Y Z : Type} [Fintype Y] (v : Y → Z) : ∃ σ : Equiv.Perm Y, (∀ p, v (σ p) = v p) ∧
    ∀ (β : Type) (w : Y → β), (∀ p, w p = w (σ p)) → ∀ p q, v q = v p → w p = w q := by
  choose c hc using fun z : Z => exists_unique_controlled_labelling {p // v p = z}
  refine ⟨(Equiv.sigmaFiberEquiv v).permCongr (Equiv.Perm.sigmaCongrRight c), fun p => (c _ _).2,
    fun β w hw p q hq => ?_⟩
  have key z (s t : {p // v p = z}) : w s = w t :=
    hc z β (fun s => w s.1) (by rintro ⟨y, rfl⟩; exact hw y) s t
  exact key _ ⟨p, rfl⟩ ⟨q, hq⟩

abbrev Non_101 (C A Pl U : Type) := C × A ⊕ Option (Pl ⊕ U)

namespace Non_101
variable {C A Pl U : Type} {T T' l : ℕ} (ε : modular_matrix_space T' × modular_matrix_space l ≃+ modular_matrix_space T)
  (arg : C → A → modular_matrix_space T × (Pl ⊕ U))

def exists_bounded_monomial_representation : Non_101 C A Pl U → Option (Pl ⊕ U) := Sum.elim (fun p => some (arg p.1 p.2).2) id
def exists_common_exceptional_integer : Non_101 C A Pl U → modular_matrix_space T' := Sum.elim (fun p => (ε.symm (arg p.1 p.2).1).1) 0
def eventually_exists_algebraic_model (ρ : Equiv.Perm A) : Equiv.Perm (Non_101 C A Pl U) :=
  ((Equiv.refl C).prodCongr ρ).sumCongr (.refl _)
def optional_place_transition : Non_101 C A Pl U × modular_matrix_space T' → Option A → Option (Option (Pl × modular_matrix_space T'))
  | (.inl _, _), _ => some none
  | (.inr (some (.inl o)), g), none => some (some (o, g))
  | (.inr (some (.inr _)), _), none => some none
  | (.inr none, _), none => none
  | (.inr _, _), some _ => none

lemma exists_optional_place_preimage (o : Pl × modular_matrix_space T') :
    ∃! p : (Non_101 C A Pl U × modular_matrix_space T') × Option A, optional_place_transition p.1 p.2 = some (some o) := by
  refine ⟨((.inr (some (.inl o.1)), o.2), none), rfl, ?_⟩
  rintro ⟨⟨(_ | (_ | (_ | _))), g⟩, _ | _⟩ h <;> simp [optional_place_transition] at h
  subst h; rfl

variable (x : Pl × modular_matrix_space T' → BoundedLatticePairs l)
def det_scaled_evaluations_eq_smul (u : modular_matrix_space T → U → F) : Option (Pl ⊕ U) → modular_matrix_space T' → BoundedLatticePairs l
  | none, _ => 0
  | some (.inl o), g => x (o, g)
  | some (.inr j), g => fun q => u (ε (g, q)) j
def exists_field_model_of_ne_bot (u : modular_matrix_space T → U → F) (p : Non_101 C A Pl U) (g : modular_matrix_space T') : BoundedLatticePairs l :=
  det_scaled_evaluations_eq_smul ε x u (exists_bounded_monomial_representation arg p) (g + exists_common_exceptional_integer ε arg p)
def extend_frame_evaluation (u : modular_matrix_space T → U → F) : Non_101 C A Pl U × modular_matrix_space T' → Option A → BoundedLatticePairs l
  | (p, g), none => exists_field_model_of_ne_bot ε arg x u p g
  | (.inl c, g), some r => exists_field_model_of_ne_bot ε arg x u (.inl (c.1, r)) g
  | (.inr _, _), some _ => 0

structure Deduction_1 (σ : Equiv.Perm (Non_101 C A Pl U)) (ρ : Equiv.Perm A)
    (a : Non_101 C A Pl U × modular_matrix_space T' → Option A → BoundedLatticePairs l) :
    Prop where
  sat : ∀ v i, IsSaturated_1 x (optional_place_transition v i) (a v i)
  own : ∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none
  var : ∀ p g, a (p, g) none = a (σ p, g + (exists_common_exceptional_integer ε arg p - exists_common_exceptional_integer ε arg (σ p))) none
  fac : ∀ p g r, a (p, g) (some r) = a (eventually_exists_algebraic_model ρ p, g) (some r)

variable {σ : Equiv.Perm (Non_101 C A Pl U)} {ρ : Equiv.Perm A}
lemma extend_frame_injective : (extend_frame_evaluation ε arg x).Injective := by
  intro u u' h
  funext G j
  simpa [extend_frame_evaluation, exists_field_model_of_ne_bot, det_scaled_evaluations_eq_smul, exists_bounded_monomial_representation, exists_common_exceptional_integer] using
    congr($h (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2)

lemma deduction_extend_frame (s1 : ∀ p, exists_bounded_monomial_representation arg (σ p) = exists_bounded_monomial_representation arg p) (u : modular_matrix_space T → U → F) :
    Deduction_1 ε arg x σ ρ (extend_frame_evaluation ε arg x u) :=
  ⟨by rintro ⟨(_ | (_ | (_ | _))), g⟩ (_ | _) <;> simp [IsSaturated_1, optional_place_transition, extend_frame_evaluation, exists_field_model_of_ne_bot, det_scaled_evaluations_eq_smul, exists_bounded_monomial_representation, exists_common_exceptional_integer],
    fun _ _ _ => rfl, fun p g => by simp only [extend_frame_evaluation, exists_field_model_of_ne_bot, s1, add_assoc, sub_add_cancel],
    fun p g r => by cases p <;> rfl⟩

variable {ε arg x} in
lemma Deduction_1.invariant_eq_of_deduction {a} (h : Deduction_1 ε arg x σ ρ a)
    (s2 : ∀ (β : Type) (w : Non_101 C A Pl U → β), (∀ p, w p = w (σ p)) →
      ∀ p q, exists_bounded_monomial_representation arg q = exists_bounded_monomial_representation arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') :
    a = extend_frame_evaluation ε arg x fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2 := by
  set u := fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2
  have wed_100 v g' : a (.inr v, g') none = det_scaled_evaluations_eq_smul ε x u v g' := by
    have := h.sat (.inr v, g') none
    rcases v with _ | (_ | _) <;> simpa [IsSaturated_1, optional_place_transition, det_scaled_evaluations_eq_smul, u] using this
  have hnone p g : a (p, g) none = Non_101.exists_field_model_of_ne_bot ε arg x u p g := by
    have e := congrFun (s2 _ (fun q g' => a (q, g' - exists_common_exceptional_integer ε arg q) none)
      (fun q => funext fun g' => by rw [h.var q]; congr 3; abel) p (.inr (exists_bounded_monomial_representation arg p)) rfl)
      (g + exists_common_exceptional_integer ε arg p)
    simp [exists_common_exceptional_integer] at e
    rw [e, wed_100]; rfl
  ext ⟨p, g⟩ (_ | r) : 2
  · exact hnone p g
  rcases p with ⟨c, t⟩ | v
  · rw [r2 _ (fun t' => a (.inl (c, t'), g) (some r)) (fun t' => h.fac _ g r) t r,
      h.own, hnone]; rfl
  · simpa [IsSaturated_1, optional_place_transition, extend_frame_evaluation] using h.sat (.inr v, g) (some r)

variable [Fintype C] [Fintype A] [Fintype Pl] [Fintype U]
lemma invariant_fiber_criterion (s1 : ∀ p, exists_bounded_monomial_representation arg (σ p) = exists_bounded_monomial_representation arg p)
    (s2 : ∀ (β : Type) (w : Non_101 C A Pl U → β), (∀ p, w p = w (σ p)) →
      ∀ p q, exists_bounded_monomial_representation arg q = exists_bounded_monomial_representation arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t')
    (Φ : (Non_101 C A Pl U × modular_matrix_space T' → Option A → BoundedLatticePairs l) → DifferentialHeightData) :
    ∑ u, Φ (extend_frame_evaluation ε arg x u) = ∑ a, algebraic_independent_of_adjoin_eq_top (Deduction_1 ε arg x σ ρ a) * Φ a := by
  refine Fintype.sum_of_injective _ (extend_frame_injective ε arg x) _ _
    (fun a ha => by rw [indicator_eq_zero_of_not fun hc => ha ⟨_, (hc.invariant_eq_of_deduction s2 r2).symm⟩, zero_mul])
    fun u => by rw [indicator_eq_one_of_true (deduction_extend_frame ε arg x s1 u), one_mul]

lemma prod_frame_reindex (φ : C → (A → F) → DifferentialHeightData) (t₀ : A) (u : modular_matrix_space T → U → F) :
    ∏ g, ∏ c, ∏ q, φ c (fun r => extend_frame_evaluation ε arg x u (.inl (c, t₀), g) (some r)
      (q + (ε.symm (arg c r).1).2)) =
      ∏ G, ∏ c, φ c fun r =>
        Sum.elim (fun o => x (o, (ε.symm (G + (arg c r).1)).1) (ε.symm (G + (arg c r).1)).2)
        (u (G + (arg c r).1)) (arg c r).2 := by
  rw [← ε.toEquiv.prod_comp, Fintype.prod_prod_type]
  refine prod_congr rfl fun g _ => ?_
  rw [prod_comm]
  refine prod_congr rfl fun q _ => prod_congr rfl fun c _ => ?_
  congr 1; funext r
  have e2 a : ε (g + (ε.symm a).1, q + (ε.symm a).2) = ε (g, q) + a := by simp [← Prod.mk_add_mk]
  rcases hh : (arg c r).2 with o | j <;> simp [extend_frame_evaluation, exists_field_model_of_ne_bot, det_scaled_evaluations_eq_smul, exists_bounded_monomial_representation, exists_common_exceptional_integer, hh, map_add, e2]

end Non_101
end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
