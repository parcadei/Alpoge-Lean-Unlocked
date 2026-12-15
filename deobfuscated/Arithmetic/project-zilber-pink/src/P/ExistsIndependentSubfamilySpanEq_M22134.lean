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

lemma indicator_eq_one_iff {p : Prop} : (algebraic_independent_of_adjoin_eq_top p : F) = 1 ↔ p := by
  by_cases h : p <;> simp [algebraic_independent_of_adjoin_eq_top, h]
lemma indicator_eq_zero_iff {p : Prop} : (algebraic_independent_of_adjoin_eq_top p : F) = 0 ↔ ¬ p := by
  by_cases h : p <;> simp [algebraic_independent_of_adjoin_eq_top, h]

def state_eval (t : finite_support_data) (e : J → R) : Bool ⊕ R → F := Sum.elim (fun c => algebraic_independent_of_adjoin_eq_top (t = some c)) fun r => algebraic_independent_of_adjoin_eq_top (∃ j, e j = r)

lemma state_eval_compatible_iff {t t' : finite_support_data} {e : J → R} : assignment_compatible (state_eval t e) t' ↔ t = t' := by
  simp only [assignment_compatible, state_eval, Sum.elim_inl]
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  have h1 := h false
  have h2 := h true
  rcases t with _ | _ | _ <;> rcases t' with _ | _ | _ <;> simp_all [algebraic_independent_of_adjoin_eq_top]
lemma state_eq_of_eval_eq {J' : Type} {t t' : finite_support_data} {e : J → R} {e' : J' → R} (h : state_eval t e = state_eval t' e') : t = t' := by
  exact (state_eval_compatible_iff.1 (h ▸ (state_eval_compatible_iff.2 rfl : assignment_compatible (state_eval t e) t))).symm
lemma log_deriv_empty_state (e : J → R) : wed_100 (state_eval none e) = 0 := by
  simp [wed_100, wt, state_eval, algebraic_independent_of_adjoin_eq_top]
lemma log_deriv_state_eval_some (b : Bool) (e : J → R) : wed_100 (state_eval (some b) e) = 1 := by
  simp only [wed_100, wt, state_eval, Sum.elim_inl, indicator_eq_one_iff, Option.some.injEq]
  exact Finset.card_eq_one.2 ⟨b, by ext; simp [eq_comm]⟩
lemma weight_state_eval [Fintype R] [Fintype J] (t : finite_support_data) {e : J → R} (he : e.Injective) :
    wt (state_eval t e) = wed_100 (state_eval t e) + card J := by
  simp only [wt, wed_100, Finset.card_filter, Fintype.sum_sum_type]
  congr 1
  simp only [state_eval, Sum.elim_inr, indicator_eq_one_iff, ← Finset.card_filter]
  rw [← Finset.card_univ (α := J), ← Finset.card_image_of_injective _ he]
  congr 1; ext r; simp

def differential_height_data_of_coordinates (a : Bool ⊕ R → F) (θ : (Bool ⊕ R) × Fin w → F) : Prop := ∀ q, a q.1 = 0 ∨ q.1.isLeft → θ q = 0

lemma differential_indicator_weight_bound [Fintype R] {a : (ι → F) → Bool ⊕ R → F} {θ : (ι → F) → (Bool ⊕ R) × Fin w → F} (ha : ∀ k, depends_on_one_coordinate (a · k))
    (hθ : ∀ k, depends_on_one_coordinate (θ · k)) : PlaneCurveParametrizationData D i ((2 + card R) * w) fun z => algebraic_independent_of_adjoin_eq_top (differential_height_data_of_coordinates (a z) (θ z)) := by
  unfold differential_height_data_of_coordinates
  exact PlaneCurveParametrizationData.line_estimate_of_local_max (growth_le_of_power_bound (joint_weight_filtration_forall fun q => joint_weight_filtration_ternary (ha q.1) (hθ q) (ha q.1) fun u v _ => u = 0 ∨ q.1.isLeft → v = 0)
    (by simp [Fintype.card_sum, Fintype.card_prod]))

def reindex_coefficients (e : J → R) (θ : (Bool ⊕ R) × Fin w → F) (q : J × Fin w) : F := θ (.inr (e q.1), q.2)

lemma sum_state_eval_reindex [Fintype R] [Fintype J] (t : finite_support_data) {e : J → R} (he : e.Injective) (H : (J × Fin w → F) → DifferentialHeightData) :
    ∑ θ, algebraic_independent_of_adjoin_eq_top (differential_height_data_of_coordinates (state_eval t e) θ) * H (reindex_coefficients e θ) = ∑ z, H z := by
  rw [← sum_extend_relation_terms (0 : F) (Prod.map (Sum.inr ∘ e) id : J × Fin w → (Bool ⊕ R) × Fin w)
    (by
      rintro ⟨a, k⟩ ⟨a', k'⟩ h
      simp only [Prod.map, Function.comp, id, Prod.mk.injEq, Sum.inr.injEq] at h
      rw [he h.1, h.2]) H]
  refine Finset.sum_congr rfl fun θ _ => congrArg (· * H (reindex_coefficients e θ)) (indicator_congr (forall_congr' fun ⟨q, k⟩ => ?_))
  refine imp_congr_left ?_
  rcases q with c | r <;> simp [state_eval, indicator_eq_zero_iff]

def exists_independent_subfamily_span_eq [Fintype M] (polar_state_value : M → K → F) (a : K → F) (B : M → DifferentialHeightData) : DifferentialHeightData := ∑ m, algebraic_independent_of_adjoin_eq_top (a = polar_state_value m) * B m

section
variable [Fintype M] {polar_state_value : M → K → F} {a : K → F} {B : M → DifferentialHeightData}
lemma extension_apply_of_injective (h : polar_state_value.Injective) (m : M) : exists_independent_subfamily_span_eq polar_state_value (polar_state_value m) B = B m := by
  simp only [exists_independent_subfamily_span_eq, h.eq_iff, sum_indicator_unique]
lemma exists_polar_state_of_ne_zero (h : exists_independent_subfamily_span_eq polar_state_value a B ≠ 0) : ∃ m, a = polar_state_value m := by
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, of_indicator_ne_zero (left_ne_zero_of_mul hm)⟩
lemma polar_state_weight_bound [Fintype K] {a : (ι → F) → K → F} {B : (ι → F) → M → DifferentialHeightData} (ha : ∀ k, depends_on_one_coordinate (a · k))
    (h : ∀ m, PlaneCurveParametrizationData D i s (B · m)) :
    PlaneCurveParametrizationData D i (card M * (card M + 11 + 10 * (card K + s)) + 11) fun z => exists_independent_subfamily_span_eq polar_state_value (a z) (B z) := by
  refine PlaneCurveParametrizationData.plane_curve_parametrization_sum fun m => PlaneCurveParametrizationData.mul (s := card K) ?_ (h m)
  refine PlaneCurveParametrizationData.line_estimate_of_local_max (p := fun z => a z = polar_state_value m) (joint_weight_filtration_congr (growth_le_of_power_bound (joint_weight_filtration_forall fun k =>
    joint_weight_filtration_ternary (ha k) (ha k) (ha k) fun u _ _ => u = polar_state_value m k) (by simp)) fun z => indicator_congr funext_iff)
lemma sum_eq_sum_polar_state [Fintype K] (h : polar_state_value.Injective) {f : (K → F) → DifferentialHeightData} (hf : ∀ a, f a ≠ 0 → ∃ m, a = polar_state_value m) :
    ∑ a, f a = ∑ m, f (polar_state_value m) := by
  refine (Fintype.sum_of_injective polar_state_value h _ f (fun a ha => ?_) fun _ => rfl).symm
  by_contra eva_108
  obtain ⟨m, rfl⟩ := hf a eva_108
  exact ha ⟨m, rfl⟩
end

lemma assignment_indicator_factorization {n : ℕ} (t : finite_support_data) (f : Fin n → DifferentialHeightData) (g : Bool → DifferentialHeightData) :
    ∑ c, algebraic_independent_of_adjoin_eq_top (none = t) * f c + ∑ b, algebraic_independent_of_adjoin_eq_top (some b = t) * g b = t.elim (∑ c, f c) g := by
  rcases t with _ | _ | _ <;> simp

section
variable {sd : Λ → Bool} {b : ℝ}
lemma cut_out_sum [Fintype A] {T : (A → F) → (Λ → F) → DifferentialHeightData} (h : ∀ u, CutOutInWeight_1 sd b (T u)) :
    CutOutInWeight_1 sd (b + card A) fun x => ∑ u, T u x := by
  exact CutOutInWeight_1.valuation_monomial_lt_comparison (by simp) h
lemma cut_out_in_weight_zero_reindex (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (T : (A → F) → DifferentialHeightData) :
    CutOutInWeight_1 sd 0 fun x => T fun a => x (r a) := by
  exact CutOutInWeight_1.exists_column_choice_for_det_product p fun x y hxy => congrArg T (funext fun a => hxy _ (hr a))
lemma weight_reindex_bilinear {A' : Type} (r : A → Λ) (r' : A' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (hr' : ∀ a, sd (r' a) = p)
    (T : (A → F) → (A' → F) → DifferentialHeightData) : CutOutInWeight_1 sd 0 fun x => T (fun a => x (r a)) fun a => x (r' a) := by
  exact CutOutInWeight_1.exists_column_choice_for_det_product p fun x y hxy => congrArg₂ T (funext fun a => hxy _ (hr a)) (funext fun a => hxy _ (hr' a))
lemma cut_out_in_weight_zero {A' A'' : Type} (r : A → Λ) (r' : A' → Λ) (r'' : A'' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p)
    (hr' : ∀ a, sd (r' a) = p) (h_le_2091 : ∀ a, sd (r'' a) = p) (T : (A → F) → (A' → F) → (A'' → F) → DifferentialHeightData) :
    CutOutInWeight_1 sd 0 fun x => T (fun a => x (r a)) (fun a => x (r' a)) fun a => x (r'' a) := by
  refine CutOutInWeight_1.exists_column_choice_for_det_product p fun x y hxy => ?_
  have e : ∀ {B : Type} (q : B → Λ), (∀ a, sd (q a) = p) → (fun a => x (q a)) = fun a => y (q a) :=
    fun q hq => funext fun a => hxy _ (hq a)
  rw [e r hr, e r' hr', e r'' h_le_2091]
lemma cut_out_diagonal [Fintype A] (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) {T : (A → F) → (Λ → F) → DifferentialHeightData}
    (h : ∀ u, CutOutInWeight_1 sd 0 (T u)) : CutOutInWeight_1 sd (card A) fun x => T (fun a => x (r a)) x := by
  refine ((cut_out_sum fun u => (cut_out_in_weight_zero_reindex r p hr fun v => algebraic_independent_of_adjoin_eq_top (u = v)).mul (h u)).mono (by simp)).congr fun x => ?_
  exact (sum_indicator_eq_mul _ fun u => T u x).symm
end

end
end Ari_102.PolynomialEliminationData.finite_window
