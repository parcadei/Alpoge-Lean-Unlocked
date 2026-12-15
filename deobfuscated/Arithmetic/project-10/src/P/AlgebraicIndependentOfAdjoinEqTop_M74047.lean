module

public import P.IsIntegralOfPrimeLocalTests_M24896
public import Q.FinitePolynomialSystemEstimate_M58372
public import Q.ValuationNatCastEqOneOfNeZero_M82482

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
noncomputable section
variable {K X V W ι α : Type} [CommRing K]

def algebraic_independent_of_adjoin_eq_top (p : Prop) : K := if p then 1 else 0
lemma indep_congr_1 (p : Prop) [Decidable p] : (algebraic_independent_of_adjoin_eq_top p : K) = if p then 1 else 0 := by
  unfold algebraic_independent_of_adjoin_eq_top; congr
@[simp] lemma indicator_true : (algebraic_independent_of_adjoin_eq_top True : K) = 1 := by simp [algebraic_independent_of_adjoin_eq_top]
@[simp] lemma false_indicator_eq_zero : (algebraic_independent_of_adjoin_eq_top False : K) = 0 := by simp [algebraic_independent_of_adjoin_eq_top]
lemma indicator_mul_indicator (p q : Prop) : (algebraic_independent_of_adjoin_eq_top p * algebraic_independent_of_adjoin_eq_top q : K) = algebraic_independent_of_adjoin_eq_top (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [*]
lemma indicator_eq_zero_of_not {p : Prop} (h : ¬ p) : (algebraic_independent_of_adjoin_eq_top p : K) = 0 := by simp [h]
lemma indicator_eq_one_of_true {p : Prop} (h : p) : (algebraic_independent_of_adjoin_eq_top p : K) = 1 := by simp [h]
lemma indicator_congr {p q : Prop} (h : p ↔ q) : (algebraic_independent_of_adjoin_eq_top p : K) = algebraic_independent_of_adjoin_eq_top q := by rw [propext h]
lemma of_indicator_ne_zero {p : Prop} (h : (algebraic_independent_of_adjoin_eq_top p : K) ≠ 0) : p := by by_contra hp; simp [hp] at h
variable [Fintype X] [Fintype V] [Fintype W]
lemma prod_indicator_eq_indicator_forall (p : X → Prop) : (∏ i, algebraic_independent_of_adjoin_eq_top (p i) : K) = algebraic_independent_of_adjoin_eq_top (∀ i, p i) := by
  simp only [indep_congr_1, prod_boole]; congr 1; simp
@[simp] lemma sum_indicator_unique (a : X) (f : X → K) : ∑ i, algebraic_independent_of_adjoin_eq_top (a = i) * f i = f a := by simp [indep_congr_1]
@[simp] lemma sum_indicator_eq_mul (a : X) (f : X → K) : ∑ i, algebraic_independent_of_adjoin_eq_top (i = a) * f i = f a := by simp [indep_congr_1]
lemma sum_indicator_eq_indicator [Fintype α] {Q : α → Prop} {p : Prop} (h1 : ∀ a, Q a → p)
    (h2 : p → ∃! a, Q a) : ∑ a, (algebraic_independent_of_adjoin_eq_top (Q a) : K) = algebraic_independent_of_adjoin_eq_top p := by
  by_cases hp : p
  · obtain ⟨a, ha, hu⟩ := h2 hp
    rw [Fintype.sum_eq_single a fun b hb => by simp [mt (hu b) hb]]; simp [*]
  · simp [hp, fun a => mt (h1 a) hp]
lemma sum_pi_prod_eq_prod_sum {X : V → Type} [∀ v, Fintype (X v)] (F : ∀ v, X v → K) :
    ∑ y : ∀ v, X v, ∏ v, F v (y v) = ∏ v, ∑ y, F v y := (Fintype.prod_sum F).symm
lemma sum_sigma_functions_prod_eq_prod_sum {U : ι → Type} [Fintype ι] [∀ i, Fintype (U i)] (F : ∀ i, (U i → W) → K) :
    ∑ u : (Σ i, U i) → W, ∏ i, F i (fun j => u ⟨i, j⟩) = ∏ i, ∑ u, F i u := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piCurry fun _ _ => W) _ _ fun _ => rfl
lemma sum_pi_sum_type_mul {U U' : Type} [Fintype U] [Fintype U'] (F : (U ⊕ U' → W) → K) :
    ∑ u, F u = ∑ u, ∑ v, F (Sum.elim u v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ W).symm _ _ fun _ => rfl).symm
lemma sum_extend_relation_terms {Y A : Type} [Fintype Y] [Fintype A] (d : A) (pl : X → Y) (hp : pl.Injective)
    (F : (X → A) → K) :
    ∑ a : Y → A, algebraic_independent_of_adjoin_eq_top (∀ y, (¬ ∃ x, pl x = y) → a y = d) * F (fun x => a (pl x)) = ∑ a, F a := by
  refine (Fintype.sum_of_injective (fun a => Function.extend pl a fun _ => d) (fun a b h => ?_)
    _ _ (fun a ha => ?_) fun a => ?_).symm
  · ext x; simpa [hp.extend_apply] using congrFun h (pl x)
  · by_contra eva_108
    refine ha ⟨fun x => a (pl x), funext fun y => ?_⟩
    by_cases hy : ∃ x, pl x = y
    · obtain ⟨x, rfl⟩ := hy; exact hp.extend_apply ..
    · exact (Function.extend_apply' _ _ _ hy).trans (of_indicator_ne_zero (left_ne_zero_of_mul eva_108) y hy).symm
  · rw [indicator_congr (iff_true_intro fun y hy => Function.extend_apply' _ _ _ hy)]
    simp [hp.extend_apply]
lemma sum_function_uncurry {S Λ : Type} [Fintype S] [Fintype Λ] (F : (X → S × Λ → W) → K) :
    ∑ a, F a = ∑ a : X × S → Λ → W, F fun x l => a (x, l.1) l.2 :=
  Fintype.sum_equiv ⟨fun a y l => a y.1 (y.2, l), fun a x l => a (x, l.1) l.2, fun _ => rfl,
    fun _ => rfl⟩ _ _ fun _ => rfl
lemma sum_curry_eq_sum {A B : Type} [Fintype A] [Fintype B] (f : (A → B → V) → K) :
    ∑ u : A × B → V, f (fun a b => u (a, b)) = ∑ u, f u := (Equiv.curry A B V).sum_comp f

def is_admissible_scalar (w : K) : Prop := ∃ s : SignType, w = s
lemma is_admissible_scalar.algebraic_independent_of_adjoin_eq_top (p : Prop) : is_admissible_scalar (algebraic_independent_of_adjoin_eq_top p : K) := by
  by_cases h : p
  exacts [⟨1, by simp [h]⟩, ⟨0, by simp [h]⟩]
lemma is_admissible_scalar.tendsto_of_flat_valuation_transfer : is_admissible_scalar (1 : K) := ⟨1, by simp⟩
lemma is_admissible_scalar.exists_bounded_local_ideal_expansion : is_admissible_scalar (0 : K) := ⟨0, by simp⟩
lemma is_admissible_scalar.admissible_neg_one : is_admissible_scalar (-1 : K) := ⟨-1, by simp⟩
lemma is_admissible_scalar.coe (s : SignType) : is_admissible_scalar (s : K) := ⟨s, rfl⟩
lemma is_admissible_scalar.mul {a b : K} (h : is_admissible_scalar a) (h' : is_admissible_scalar b) : is_admissible_scalar (a * b) :=
  let ⟨s, e⟩ := h; let ⟨t, e'⟩ := h'; ⟨s * t, by simp [e, e']⟩
lemma is_admissible_scalar.witt_filtration_finset_prod {f : X → K} (h : ∀ i, is_admissible_scalar (f i)) : is_admissible_scalar (∏ i, f i) :=
  Finset.prod_induction _ _ (fun _ _ => is_admissible_scalar.mul) is_admissible_scalar.tendsto_of_flat_valuation_transfer fun i _ => h i
lemma is_admissible_scalar.computable_ite {p : Prop} {_ : Decidable p} {a b : K} (h : is_admissible_scalar a) (h' : is_admissible_scalar b) : is_admissible_scalar (if p then a else b) := by
  split_ifs <;> assumption
macro "h_arg_5272" : tactic => `(tactic| (intros; repeat' first
  | exact is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _ | exact is_admissible_scalar.tendsto_of_flat_valuation_transfer | exact is_admissible_scalar.exists_bounded_local_ideal_expansion | exact is_admissible_scalar.admissible_neg_one | exact is_admissible_scalar.coe _ | assumption
  | apply is_admissible_scalar.computable_ite | apply is_admissible_scalar.mul))
end
end Ari_102.PolynomialEliminationData
