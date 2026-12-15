module

public import P.WedgeDerivativePullbackSmul_M61814
public import P.PlaneCurveParametrizationData_M01060

@[expose] public section

namespace Ari_102.PolynomialEliminationData.finite_window
open Finset FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {R J K M A ι Λ : Type} {D i w s : ℕ}

lemma indicator_eq_one_iff {p : Prop} : (algebraic_independent_of_adjoin_eq_top p : F) = 1 ↔ p := by by_cases q : p <;> simp [q]
lemma indicator_eq_zero_iff {p : Prop} : (algebraic_independent_of_adjoin_eq_top p : F) = 0 ↔ ¬ p := by by_cases q : p <;> simp [q]

def state_eval (t : finite_support_data) (e : J → R) : Bool ⊕ R → F := Sum.elim (fun c => algebraic_independent_of_adjoin_eq_top (t = some c)) fun r => algebraic_independent_of_adjoin_eq_top (∃ j, e j = r)

lemma state_eval_compatible_iff {t t' : finite_support_data} {e : J → R} : assignment_compatible (state_eval t e) t' ↔ t = t' := by
  refine ⟨fun h => ?_, fun h c => h ▸ rfl⟩
  have k : ∀ c, t = some c ↔ t' = some c := fun c => by
    rw [← indicator_eq_one_iff (p := t = some c), ← indicator_eq_one_iff (p := t' = some c), ← h c]; rfl
  rcases t with _ | c
  · rcases t' with _ | c
    exacts [rfl, (k c).2 rfl]
  · exact ((k c).1 rfl).symm
lemma state_eq_of_eval_eq {J' : Type} {t t' : finite_support_data} {e : J → R} {e' : J' → R} (h : state_eval t e = state_eval t' e') : t = t' :=
  (state_eval_compatible_iff (e := e)).1 (by rw [h]; exact state_eval_compatible_iff.2 rfl)
lemma log_deriv_empty_state (e : J → R) : wed_100 (state_eval none e) = 0 := by simp [wed_100, wt, state_eval]
lemma log_deriv_state_eval_some (b : Bool) (e : J → R) : wed_100 (state_eval (some b) e) = 1 := by
  simp [wed_100, wt, state_eval, indicator_eq_one_iff, filter_eq]
lemma weight_state_eval [Fintype R] [Fintype J] (t : finite_support_data) {e : J → R} (he : e.Injective) :
    wt (state_eval t e) = wed_100 (state_eval t e) + card J := by
  have : #{r | ∃ j, e j = r} = card J := by
    rw [← card_univ, ← card_image_of_injective univ he]; congr 1; ext; simp
  rw [wed_100, wt, wt, ← this, card_filter, card_filter, card_filter, Fintype.sum_sum_type]
  simp only [state_eval, Sum.elim_inr, indicator_eq_one_iff]

def differential_height_data_of_coordinates (a : Bool ⊕ R → F) (θ : (Bool ⊕ R) × Fin w → F) : Prop := ∀ q, a q.1 = 0 ∨ q.1.isLeft → θ q = 0

lemma differential_indicator_weight_bound [Fintype R] {a : (ι → F) → Bool ⊕ R → F} {θ : (ι → F) → (Bool ⊕ R) × Fin w → F} (ha : ∀ k, depends_on_one_coordinate (a · k))
    (hθ : ∀ k, depends_on_one_coordinate (θ · k)) : PlaneCurveParametrizationData D i ((2 + card R) * w) fun z => algebraic_independent_of_adjoin_eq_top (differential_height_data_of_coordinates (a z) (θ z)) :=
  .line_estimate_of_local_max ((joint_weight_filtration_forall fun q => joint_weight_filtration_ternary (ha q.1) (hθ q) (hθ q) fun a b _ => a = 0 ∨ q.1.isLeft → b = 0).mono (by simp)
    fun _ => rfl)

def reindex_coefficients (e : J → R) (θ : (Bool ⊕ R) × Fin w → F) (q : J × Fin w) : F := θ (.inr (e q.1), q.2)

lemma sum_state_eval_reindex [Fintype R] [Fintype J] (t : finite_support_data) {e : J → R} (he : e.Injective) (H : (J × Fin w → F) → DifferentialHeightData) :
    ∑ θ, algebraic_independent_of_adjoin_eq_top (differential_height_data_of_coordinates (state_eval t e) θ) * H (reindex_coefficients e θ) = ∑ z, H z := by
  rw [← sum_extend_relation_terms 0 (fun q : J × Fin w => ((.inr (e q.1), q.2) : (Bool ⊕ R) × Fin w))
    fun q q' h => Prod.ext (he (by simpa using congrArg Prod.fst h)) (Prod.ext_iff.1 h).2]
  refine sum_congr rfl fun θ _ => congrArg (· * _) (indicator_congr (forall_congr' ?_))
  rintro ⟨c | r, k⟩ <;> simp [state_eval, indicator_eq_zero_iff]

def exists_independent_subfamily_span_eq [Fintype M] (polar_state_value : M → K → F) (a : K → F) (B : M → DifferentialHeightData) : DifferentialHeightData := ∑ m, algebraic_independent_of_adjoin_eq_top (a = polar_state_value m) * B m

section
variable [Fintype M] {polar_state_value : M → K → F} {a : K → F} {B : M → DifferentialHeightData}
lemma extension_apply_of_injective (h : polar_state_value.Injective) (m : M) : exists_independent_subfamily_span_eq polar_state_value (polar_state_value m) B = B m := by
  simp only [exists_independent_subfamily_span_eq, h.eq_iff, sum_indicator_unique]
lemma exists_polar_state_of_ne_zero (h : exists_independent_subfamily_span_eq polar_state_value a B ≠ 0) : ∃ m, a = polar_state_value m :=
  (exists_ne_zero_of_sum_ne_zero h).imp fun _ k => of_indicator_ne_zero (left_ne_zero_of_mul k.2)
lemma polar_state_weight_bound [Fintype K] {a : (ι → F) → K → F} {B : (ι → F) → M → DifferentialHeightData} (ha : ∀ k, depends_on_one_coordinate (a · k))
    (h : ∀ m, PlaneCurveParametrizationData D i s (B · m)) :
    PlaneCurveParametrizationData D i (card M * (card M + 11 + 10 * (card K + s)) + 11) fun z => exists_independent_subfamily_span_eq polar_state_value (a z) (B z) :=
  .plane_curve_parametrization_sum fun m => (PlaneCurveParametrizationData.line_estimate_of_local_max ((joint_weight_filtration_forall fun k => joint_weight_filtration_ternary (ha k) (ha k) (ha k) fun u _ _ => u = polar_state_value m k).mono (by simp)
    fun _ => indicator_congr funext_iff.symm)).mul (h m)
lemma sum_eq_sum_polar_state [Fintype K] (h : polar_state_value.Injective) {f : (K → F) → DifferentialHeightData} (hf : ∀ a, f a ≠ 0 → ∃ m, a = polar_state_value m) :
    ∑ a, f a = ∑ m, f (polar_state_value m) :=
  (Fintype.sum_of_injective polar_state_value h _ _ (fun a ha => by_contra fun k => ha ((hf a k).imp fun _ => Eq.symm))
    fun _ => rfl).symm
end

lemma assignment_indicator_factorization {n : ℕ} (t : finite_support_data) (f : Fin n → DifferentialHeightData) (g : Bool → DifferentialHeightData) :
    ∑ c, algebraic_independent_of_adjoin_eq_top (none = t) * f c + ∑ b, algebraic_independent_of_adjoin_eq_top (some b = t) * g b = t.elim (∑ c, f c) g := by
  rcases t with _ | _ | _ <;> simp

section
variable {sd : Λ → Bool} {b : ℝ}
lemma cut_out_sum [Fintype A] {T : (A → F) → (Λ → F) → DifferentialHeightData} (h : ∀ u, CutOutInWeight_1 sd b (T u)) :
    CutOutInWeight_1 sd (b + card A) fun x => ∑ u, T u x := CutOutInWeight_1.valuation_monomial_lt_comparison (by simp) h
lemma cut_out_in_weight_zero_reindex (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (T : (A → F) → DifferentialHeightData) :
    CutOutInWeight_1 sd 0 fun x => T fun a => x (r a) := .exists_column_choice_for_det_product p fun _ _ h => congrArg T (funext fun a => h _ (hr a))
lemma weight_reindex_bilinear {A' : Type} (r : A → Λ) (r' : A' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (hr' : ∀ a, sd (r' a) = p)
    (T : (A → F) → (A' → F) → DifferentialHeightData) : CutOutInWeight_1 sd 0 fun x => T (fun a => x (r a)) fun a => x (r' a) :=
  .exists_column_choice_for_det_product p fun _ _ h => congrArg₂ T (funext fun a => h _ (hr a)) (funext fun a => h _ (hr' a))
lemma cut_out_in_weight_zero {A' A'' : Type} (r : A → Λ) (r' : A' → Λ) (r'' : A'' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p)
    (hr' : ∀ a, sd (r' a) = p) (h_le_2091 : ∀ a, sd (r'' a) = p) (T : (A → F) → (A' → F) → (A'' → F) → DifferentialHeightData) :
    CutOutInWeight_1 sd 0 fun x => T (fun a => x (r a)) (fun a => x (r' a)) fun a => x (r'' a) :=
  .exists_column_choice_for_det_product p fun _ _ h => congr (congrArg₂ T (funext fun a => h _ (hr a)) (funext fun a => h _ (hr' a)))
    (funext fun a => h _ (h_le_2091 a))
lemma cut_out_diagonal [Fintype A] (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) {T : (A → F) → (Λ → F) → DifferentialHeightData}
    (h : ∀ u, CutOutInWeight_1 sd 0 (T u)) : CutOutInWeight_1 sd (card A) fun x => T (fun a => x (r a)) x :=
  ((cut_out_sum fun u => (cut_out_in_weight_zero_reindex r p hr fun v => algebraic_independent_of_adjoin_eq_top (u = v)).mul (h u)).mono (by simp)).congr fun x =>
    (sum_indicator_eq_mul _ (T · x)).symm
end

end
end Ari_102.PolynomialEliminationData.finite_window
