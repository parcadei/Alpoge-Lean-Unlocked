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
  ⟨S.joint_filtration_of_coordinate_dependence_3 b h, fun z => ⟨(S.exi_200 (X z)).f670928 (some b), S.integral_bound_1 ..⟩⟩

lemma sum_support_reindex {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → DifferentialHeightData)
    (h : ∀ y, H y ≠ 0 → ∀ q, (¬ ∃ a, e a = q) → y q = 0) : ∑ y, H y = ∑ y, H (Function.extend e y 0) := by
  rw [← sum_supported_eq_sum_extend]
  refine sum_congr rfl fun y _ => ?_
  by_cases q : H y = 0
  · simp [q]
  · rw [indicator_eq_one_of_true (h y q), one_mul]

lemma sum_restrict_of_supported {A A' B : Type} [Fintype A] [Fintype A'] [Fintype B] (e : A ↪ B) (e' : A' ↪ B)
    (H : (B → F) → (B → F) → (B → F) → (B → F) → DifferentialHeightData) (h : ∀ a b c d, H a b c d ≠ 0 →
      (∀ q, (¬ ∃ a, e a = q) → a q = 0 ∧ b q = 0) ∧ ∀ q, (¬ ∃ a, e' a = q) → c q = 0 ∧ d q = 0) :
    ∑ a, ∑ b, ∑ c, ∑ d, H a b c d = ∑ a, ∑ b, ∑ c, ∑ d, H (Function.extend e a 0) (Function.extend e b 0)
      (Function.extend e' c 0) (Function.extend e' d 0) := by
  have ex : ∀ {f : (B → F) → DifferentialHeightData}, ∑ y, f y ≠ 0 → ∃ y, f y ≠ 0 := fun h =>
    (exists_ne_zero_of_sum_ne_zero h).imp fun _ => And.right
  refine (sum_support_reindex e _ fun a k q hq => ?_).trans (sum_congr rfl fun a _ => (sum_support_reindex e _ fun b k q hq => ?_).trans
    (sum_congr rfl fun b _ => (sum_support_reindex e' _ fun c k q hq => ?_).trans
    (sum_congr rfl fun c _ => sum_support_reindex e' _ fun d k q hq => ((h _ _ _ _ k).2 q hq).2)))
  · obtain ⟨b, k⟩ := ex k; obtain ⟨c, k⟩ := ex k; obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).1 q hq).1
  · obtain ⟨c, k⟩ := ex k; obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).1 q hq).2
  · obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).2 q hq).1

lemma sum_fin_four {α : Type} [Fintype α] (H : α → α → α → α → DifferentialHeightData) :
    ∑ u : Fin 4 → α, H (u 0) (u 1) (u 2) (u 3) = ∑ a, ∑ b, ∑ c, ∑ d, H a b c d := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun u => (u 0, u 1, u 2, u 3), fun q => ![q.1, q.2.1, q.2.2.1, q.2.2.2],
    fun u => by ext j : 1; fin_cases j <;> rfl, fun _ => rfl⟩ _ _ fun _ => rfl

def lo (c : Fin (x + 1)) : BranchedFiberData c w ↪ BranchedFiberData (x + 1) w :=
  (Fin.castLEEmb c.2.le).prodMap (.refl _)
def specialize_at_vanishing_parameter (c : Fin (x + 1)) : BranchedFiberData (x + 1 - c) w ↪ BranchedFiberData (x + 1) w :=
  ⟨fun q => (⟨c + q.1, by omega⟩, q.2), fun q q' h => by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) h.2⟩
lemma exists_low_preimage {c : Fin (x + 1)} {q : BranchedFiberData (x + 1) w} (h : q.1.1 < c.1) : ∃ a, lo c a = q := ⟨(⟨q.1, h⟩, q.2), rfl⟩
lemma exists_specialized_preimage {c : Fin (x + 1)} {q : BranchedFiberData (x + 1) w} (h : ¬ q.1.1 < c.1) : ∃ a, specialize_at_vanishing_parameter c a = q :=
  ⟨(⟨q.1 - c, by omega⟩, q.2), Prod.ext (Fin.ext (Nat.add_sub_cancel' (not_lt.1 h))) rfl⟩

lemma depends_on_one_coordinate_extend {α β ι : Type} [Nonempty ι] (e : α → β) {f : (ι → F) → α → F} (hf : ∀ k, depends_on_one_coordinate (f · k)) (b) :
    depends_on_one_coordinate fun z => Function.extend e (f z) 0 b := depends_on_one_coordinate.depends_on_one_coordinate_dite (fun _ => hf _) fun _ => .const _

theorem nonempty_iterated_ideal_bounds (h : admissible_support_index D i p x w s) : Nonempty (IteratedIdealBounds D i p x w s) := by
  obtain ⟨A, G, hA, hG, n746359, h_le_391, -, supp, exi_200⟩ := h
  let A' := fun c v θ X (f t : BranchedFiberData (x + 1) w → F) => A c v (Sum.elim θ (Sum.elim X fun q => cond q.1 t f q.2))
  have s0 : ∀ c v θ X f t, A' c v θ X f t ≠ 0 → ∀ q, (¬ ∃ a, lo c a = q) → f q = 0 := fun c v θ X f t h q hq =>
    supp c v _ h false q (by simpa using mt exists_low_preimage hq)
  have s1 : ∀ c v θ X f t, A' c v θ X f t ≠ 0 → ∀ q, (¬ ∃ a, specialize_at_vanishing_parameter c a = q) → t q = 0 := fun c v θ X f t h q hq =>
    supp c v _ h true q (by simpa using mt exists_specialized_preimage hq)
  refine ⟨fun c v θ X f t => A' c v θ X (Function.extend (lo c) f 0) (Function.extend (specialize_at_vanishing_parameter c) t 0),
    fun b X => G b fun q => X q.1 q.2, fun c v _ _ _ _ h1 h2 h3 h4 => PlaneCurveParametrizationData.comp ⟨hA c v, n746359 c v⟩ ?_,
    fun b _ h => (hG b).comp fun q => h q.1 q.2, fun b X => h_le_391 b _, fun X => ?_⟩
  · rintro (k | k | ⟨_ | _, k⟩)
    exacts [h1 k, h2 k, depends_on_one_coordinate_extend _ h3 k, depends_on_one_coordinate_extend _ h4 k]
  have := exi_200 fun q => X q.1 q.2
  simp only [← funext_iff] at this
  convert this using 2 with st
  rcases st with _ | b
  swap; · rfl
  refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => ?_
  have e : ∀ u : Fin 4 → BranchedFiberData (x + 1) w → F, ∏ v, A c v (Sum.elim θ (Sum.elim (X v) fun q => u (boolean_index_action v q.1) q.2)) =
      A' c 0 θ (X 0) (u 0) (u 2) * A' c 1 θ (X 1) (u 0) (u 3) * A' c 2 θ (X 2) (u 1) (u 3) *
        A' c 3 θ (X 3) (u 1) (u 2) := fun u => by
    have k : ∀ v, (fun q : Bool × BranchedFiberData (x + 1) w => u (boolean_index_action v q.1) q.2) =
        fun q => cond q.1 (u (boolean_index_action v true)) (u (boolean_index_action v false)) q.2 := fun v => funext fun ⟨b, k⟩ => by cases b <;> rfl
    simp only [k, Fin.prod_univ_four]
    rfl
  simp only [e]
  rw [sum_fin_four fun a b c' d => A' c 0 θ (X 0) a c' * A' c 1 θ (X 1) a d * A' c 2 θ (X 2) b d * A' c 3 θ (X 3) b c',
    sum_restrict_of_supported (lo c) (specialize_at_vanishing_parameter c) _ fun a b c' d h => ?_]
  simp only [ne_eq, mul_eq_zero, not_or] at h
  exact ⟨fun q hq => ⟨s0 _ _ _ _ _ _ h.1.1.1 q hq, s0 _ _ _ _ _ _ h.2 q hq⟩,
    fun q hq => ⟨s1 _ _ _ _ _ _ h.2 q hq, s1 _ _ _ _ _ _ h.1.2 q hq⟩⟩

end
end Ari_102.PolynomialEliminationData.finite_window
