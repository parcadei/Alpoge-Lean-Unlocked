module
public import P.ExistsSignLabeling_M17604
public import P.PlaneCurveParametrizationData_M01060

@[expose] public section

namespace Ari_102.PolynomialEliminationData.finite_window
open Finset FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val] {D i x w s : ℕ} {p : MonomialParameters}

abbrev DifferentialHeightFunctional (x w : ℕ) := (c : Fin (x + 1)) → Fin 4 → (Fin w → F) → (BranchedFiberData x w → F) → (BranchedFiberData c w → F) →
  (BranchedFiberData (x + 1 - c) w → F) → DifferentialHeightData

def hat (P : DifferentialHeightFunctional x w) (c : Fin (x + 1)) (X : Fin 4 → BranchedFiberData x w → F) : DifferentialHeightData :=
  ∑ θ, ∑ f₀, ∑ f₁, ∑ t₀, ∑ t₁,
    P c 0 θ (X 0) f₀ t₀ * P c 1 θ (X 1) f₀ t₁ * P c 2 θ (X 2) f₁ t₁ * P c 3 θ (X 3) f₁ t₀

structure IteratedIdealBounds (D i : ℕ) (p : MonomialParameters) (x w s : ℕ) where
  P : DifferentialHeightFunctional x w
  G : Bool → (Fin 4 → BranchedFiberData x w → F) → DifferentialHeightData
  branched_fiber_condition : ∀ {ι : Type} [Nonempty ι] (c : Fin (x + 1)) v {θ : (ι → F) → Fin w → F} {X : (ι → F) → BranchedFiberData x w → F}
    {f : (ι → F) → BranchedFiberData c w → F} {t : (ι → F) → BranchedFiberData (x + 1 - c) w → F},
    (∀ k, depends_on_one_coordinate (θ · k)) → (∀ k, depends_on_one_coordinate (X · k)) → (∀ k, depends_on_one_coordinate (f · k)) → (∀ k, depends_on_one_coordinate (t · k)) →
    PlaneCurveParametrizationData D i s fun z => P c v (θ z) (X z) (f z) (t z)
  joint_filtration_of_coordinate_dependence_3 : ∀ {ι : Type} b {X : (ι → F) → Fin 4 → BranchedFiberData x w → F}, (∀ v k, depends_on_one_coordinate (X · v k)) → joint_weight_filtration s fun z => G b (X z)
  integral_bound_1 : ∀ b X, isi_100 D (G b X) ≤ 2 ^ (2 * s)
  exi_200 : ∀ X, IndicatorDecomposition D i p (X 0 = X 2 ∧ X 1 = X 3) fun st => st.elim (∑ c, hat P c X) (G · X)

lemma IteratedIdealBounds.parametrization_of_coordinate_dependence (S : IteratedIdealBounds D i p x w s) {ι : Type} (b) {X : (ι → F) → Fin 4 → BranchedFiberData x w → F}
    (h : ∀ v k, depends_on_one_coordinate (X · v k)) : PlaneCurveParametrizationData D i s fun z => S.G b (X z) :=
  ⟨S.joint_filtration_of_coordinate_dependence_3 b h, fun z => ⟨(S.exi_200 (X z)).f670928 (some b), S.integral_bound_1 b (X z)⟩⟩

lemma sum_support_reindex {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → DifferentialHeightData)
    (h : ∀ y, H y ≠ 0 → ∀ q, (¬ ∃ a, e a = q) → y q = 0) : ∑ y, H y = ∑ y, H (Function.extend e y 0) := by
  rw [← sum_supported_eq_sum_extend]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : H y = 0
  · simp [hy]
  · rw [indicator_eq_one_of_true (h y hy), one_mul]

lemma sum_restrict_of_supported {A A' B : Type} [Fintype A] [Fintype A'] [Fintype B] (e : A ↪ B) (e' : A' ↪ B)
    (H : (B → F) → (B → F) → (B → F) → (B → F) → DifferentialHeightData) (h : ∀ a b c d, H a b c d ≠ 0 →
      (∀ q, (¬ ∃ a, e a = q) → a q = 0 ∧ b q = 0) ∧ ∀ q, (¬ ∃ a, e' a = q) → c q = 0 ∧ d q = 0) :
    ∑ a, ∑ b, ∑ c, ∑ d, H a b c d = ∑ a, ∑ b, ∑ c, ∑ d, H (Function.extend e a 0) (Function.extend e b 0)
      (Function.extend e' c 0) (Function.extend e' d 0) := by
  refine (sum_support_reindex e (fun a => ∑ b, ∑ c, ∑ d, H a b c d) fun a ha q hq => ?_).trans
    (sum_congr rfl fun a _ => ?_)
  · obtain ⟨b, -, hb⟩ := exists_ne_zero_of_sum_ne_zero ha
    obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero hb
    obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero hc
    exact ((h _ _ _ _ hd).1 q hq).1
  refine (sum_support_reindex e (fun b => ∑ c, ∑ d, H _ b c d) fun b hb q hq => ?_).trans
    (sum_congr rfl fun b _ => ?_)
  · obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero hb
    obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero hc
    exact ((h _ _ _ _ hd).1 q hq).2
  refine (sum_support_reindex e' (fun c => ∑ d, H _ _ c d) fun c hc q hq => ?_).trans
    (sum_congr rfl fun c _ => sum_support_reindex e' _ fun d hd q hq => ((h _ _ _ _ hd).2 q hq).2)
  obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero hc
  exact ((h _ _ _ _ hd).2 q hq).1

lemma sum_fin_four {α : Type} [Fintype α] (H : α → α → α → α → DifferentialHeightData) :
    ∑ u : Fin 4 → α, H (u 0) (u 1) (u 2) (u 3) = ∑ a, ∑ b, ∑ c, ∑ d, H a b c d := by
  let e : (Fin 4 → α) ≃ α × α × α × α :=
    ⟨fun u => (u 0, u 1, u 2, u 3), fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2],
      fun u => by ext i; fin_cases i <;> rfl, fun _ => rfl⟩
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

def lo (c : Fin (x + 1)) : BranchedFiberData c w ↪ BranchedFiberData (x + 1) w :=
  (Fin.castLEEmb c.2.le).prodMap (.refl _)
def specialize_at_vanishing_parameter (c : Fin (x + 1)) : BranchedFiberData (x + 1 - c) w ↪ BranchedFiberData (x + 1) w :=
  ⟨fun q => (⟨c + q.1, by omega⟩, q.2), fun q q' h => by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) h.2⟩
lemma exists_low_preimage {c : Fin (x + 1)} {q : BranchedFiberData (x + 1) w} (h : q.1.1 < c.1) : ∃ a, lo c a = q :=
  ⟨(⟨_, h⟩, q.2), rfl⟩
lemma exists_specialized_preimage {c : Fin (x + 1)} {q : BranchedFiberData (x + 1) w} (h : ¬ q.1.1 < c.1) : ∃ a, specialize_at_vanishing_parameter c a = q :=
  ⟨(⟨q.1.1 - c, by omega⟩, q.2), Prod.ext (Fin.ext (show (c : ℕ) + (q.1.1 - c) = q.1.1 by omega)) rfl⟩

lemma depends_on_one_coordinate_extend {α β ι : Type} [Nonempty ι] (e : α → β) {f : (ι → F) → α → F} (hf : ∀ k, depends_on_one_coordinate (f · k)) (b) :
    depends_on_one_coordinate fun z => Function.extend e (f z) 0 b := by
  unfold Function.extend
  exact Comp.depends_on_one_coordinate.depends_on_one_coordinate_dite (fun _ => hf _) fun _ => Comp.depends_on_one_coordinate.const 0

theorem nonempty_iterated_ideal_bounds (h : admissible_support_index D i p x w s) : Nonempty (IteratedIdealBounds D i p x w s) := by
  obtain ⟨A, G, hA, hG, h_loc_4851, h_le_7775, -, hz, hT⟩ := h
  refine ⟨{
    P := fun c v θ X f t => A c v (Sum.elim θ (Sum.elim X fun q =>
      cond q.1 (Function.extend (specialize_at_vanishing_parameter c) t 0 q.2) (Function.extend (lo c) f 0 q.2)))
    G := fun b X => G b fun q => X q.1 q.2
    branched_fiber_condition := fun {ι} [Nonempty ι] c v {θ X f t} hθ hX hf ht => PlaneCurveParametrizationData.comp ⟨hA c v, h_loc_4851 c v⟩ <| by
      rintro (k | k | ⟨_ | _, j⟩)
      · exact hθ k
      · exact hX k
      · exact depends_on_one_coordinate_extend (lo c) hf j
      · exact depends_on_one_coordinate_extend (specialize_at_vanishing_parameter c) ht j
    joint_filtration_of_coordinate_dependence_3 := fun {ι} b {X} hX => (hG b).comp fun q => hX q.1 q.2
    integral_bound_1 := fun b X => h_le_7775 b _
    exi_200 := fun X => ?_ }⟩
  refine (congrArg₂ (IndicatorDecomposition D i p) (propext ?_) (funext ?_)).mpr (hT fun q => X q.1 q.2)
  · exact ⟨fun ⟨h₁, h₂⟩ => ⟨congrFun h₁, congrFun h₂⟩, fun ⟨h₁, h₂⟩ => ⟨funext h₁, funext h₂⟩⟩
  rintro (_ | b)
  · refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => ?_
    let H : (BranchedFiberData (x + 1) w → F) → (BranchedFiberData (x + 1) w → F) → (BranchedFiberData (x + 1) w → F) → (BranchedFiberData (x + 1) w → F) → DifferentialHeightData :=
      fun a b t₀ t₁ =>
        A c 0 (Sum.elim θ (Sum.elim (X 0) fun q => cond q.1 (t₀ q.2) (a q.2))) *
        A c 1 (Sum.elim θ (Sum.elim (X 1) fun q => cond q.1 (t₁ q.2) (a q.2))) *
        A c 2 (Sum.elim θ (Sum.elim (X 2) fun q => cond q.1 (t₁ q.2) (b q.2))) *
        A c 3 (Sum.elim θ (Sum.elim (X 3) fun q => cond q.1 (t₀ q.2) (b q.2)))
    have hs : ∀ a b t₀ t₁, H a b t₀ t₁ ≠ 0 → (∀ q, (¬ ∃ r, lo c r = q) → a q = 0 ∧ b q = 0) ∧
        ∀ q, (¬ ∃ r, specialize_at_vanishing_parameter c r = q) → t₀ q = 0 ∧ t₁ q = 0 := by
      intro a b t₀ t₁ hH
      have h₂ := left_ne_zero_of_mul hH
      have h₁ := left_ne_zero_of_mul h₂
      have h₀ := left_ne_zero_of_mul h₁
      replace h₁ := right_ne_zero_of_mul h₁
      replace h₂ := right_ne_zero_of_mul h₂
      have lo' : ∀ q : BranchedFiberData (x + 1) w, (¬ ∃ r, lo c r = q) → (q.1.1 < c.1 ↔ false = true) := fun q hq =>
        ⟨fun hl => (hq (exists_low_preimage hl)).elim, fun h => nomatch h⟩
      have hi' : ∀ q : BranchedFiberData (x + 1) w, (¬ ∃ r, specialize_at_vanishing_parameter c r = q) → (q.1.1 < c.1 ↔ true = true) := fun q hq =>
        ⟨fun _ => rfl, fun _ => by_contra fun hn => hq (exists_specialized_preimage hn)⟩
      exact ⟨fun q hq => ⟨hz c 0 _ h₀ false q (lo' q hq), hz c 2 _ h₂ false q (lo' q hq)⟩,
        fun q hq => ⟨hz c 0 _ h₀ true q (hi' q hq), hz c 1 _ h₁ true q (hi' q hq)⟩⟩
    refine ((sum_restrict_of_supported (lo c) (specialize_at_vanishing_parameter c) H hs).symm.trans (sum_fin_four H).symm).trans
      (sum_congr rfl fun u _ => ?_)
    simp only [H, Fin.prod_univ_four]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_ <;>
      exact congrArg (A c _) (congrArg (Sum.elim θ) (congrArg (Sum.elim _)
        (funext fun ⟨b, j⟩ => by cases b <;> rfl)))
  · rfl

end
end Ari_102.PolynomialEliminationData.finite_window
