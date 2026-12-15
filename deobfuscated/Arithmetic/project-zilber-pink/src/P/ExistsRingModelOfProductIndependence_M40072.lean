module

public import P.ValuationChartOfTranscendental_M14824
import P.WeightedSumOnCountFibre_M13762

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteConfigurations_2
variable {V : Type} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

theorem dependent_function_transfer (φ : BoundedTensorFunctional V) {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (p : ∀ v, X v → Prop)
    (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => f v (x v))
    (h2 : ∀ x, ¬(∀ v, p v (x v)) → S x = 0) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.weighted_tensor_size S ws ≤ φ.weighted_tensor_size T wt := by
  have h : weighted_polynomial_relation_1 S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v) :=
    (weighted_polynomial_relation_1.exists_root_reflection_matrix _ _).exi_108 f p h1 h2 fun x _ => sum_le_sum fun v _ => hw v (x v)
  refine φ.weighted_slope_le_of_fiber_bounds h0 fun n τ hp => φ.valuation_add_weight_le_tensor_size (weighted_polynomial_relation_1.weighted_sum_on_count_fibre (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ := Fin n)] using h.exists_uniform_valuation_bound_of_is_algebraic n

structure RootedDirectionSystem (V : Type) : Type 1 where
  U : Type
  X : Type
  [h_arg_13367 : Fintype U]
  [sum_index_eq : Fintype X]
  c : U → ℚ
  l : U → V → X
  inj : Function.Injective l

attribute [instance] RootedDirectionSystem.h_arg_13367 RootedDirectionSystem.sum_index_eq

namespace RootedDirectionSystem
variable (N : RootedDirectionSystem V)

def exists_ring_model_of_product_independence (z : V → N.X) : ℚ := open Classical in ∑ u, if z = N.l u then N.c u else 0

theorem model_recovers_label_coefficient (u : N.U) : N.exists_ring_model_of_product_independence (N.l u) = N.c u := by
  rw [exists_ring_model_of_product_independence, sum_eq_single u (fun u' _ h => ite_eq_right fun h' => h (N.inj h').symm) (by simp)]
  exact ite_eq_left rfl

variable {N} in
theorem exists_preimage_of_nonzero {z : V → N.X} (h : N.exists_ring_model_of_product_independence z ≠ 0) : ∃ u, z = N.l u := by
  rw [exists_ring_model_of_product_independence] at h
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨u, of_ite_ne_zero hu⟩

variable {N} in
theorem model_ne_zero_of_coeff_ne_zero (h : ∃ u, N.c u ≠ 0) : N.exists_ring_model_of_product_independence ≠ 0 := by
  obtain ⟨u, hu⟩ := h
  exact fun h0 => hu ((N.model_recovers_label_coefficient u).symm.trans (congrFun h0 _))

def val (φ : BoundedTensorFunctional V) (o : V) (w : N.X → ℝ) : ℝ := φ.weighted_tensor_size N.exists_ring_model_of_product_independence fun v a => if v = o then w a else 0

variable {N} {N' : RootedDirectionSystem V} (φ : BoundedTensorFunctional V) (o : V)

theorem val_le_add_of_weight_le (h0 : ∃ u, N.c u ≠ 0) {w w' : N.X → ℝ} {c : ℝ}
    (h : ∀ u, w (N.l u o) ≤ w' (N.l u o) + c) :
    N.val φ o w ≤ N.val φ o w' + c := by
  refine φ.weighted_tensor_size_le_add (model_ne_zero_of_coeff_ne_zero h0) fun x hx => ?_
  obtain ⟨u, rfl⟩ := exists_preimage_of_nonzero hx
  simpa using h u

private theorem injective_of_separating_pairings {e : N'.U → N.U}
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v → N'.l u v = N'.l u' v) :
    Function.Injective e :=
  fun u u' h => N'.inj (funext fun v => hl u u' v (by rw [h]))

theorem valuation_aeval_le (e : N'.U → N.U) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v → N'.l u v = N'.l u' v)
    (hk : ∀ u, (∀ v, ∃ u', N.l (e u') v = N.l u v) → u ∈ Set.range e) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) ≤ w (N.l (e u) o)) :
    N'.val φ o w' ≤ N.val φ o w := by
  classical
  have he := injective_of_separating_pairings hl
  have key : ∀ x u, (∀ v, ∃ u', N'.l u' v = x v ∧ N.l (e u') v = N.l u v) ↔
      ∃ u', e u' = u ∧ x = N'.l u' := by
    refine fun x u => ⟨fun h => ?_, fun ⟨u', hu, hx⟩ v => ⟨u', by rw [hx], by rw [hu]⟩⟩
    obtain ⟨u', rfl⟩ := hk u fun v => (h v).imp fun _ h => h.2
    refine ⟨u', rfl, funext fun v => ?_⟩
    obtain ⟨u'', h1, h2⟩ := h v
    rw [← h1]
    exact hl _ _ v h2
  refine φ.exists_dependent_tuple (fun v a b => if ∃ u, N'.l u v = a ∧ N.l (e u) v = b then 1 else 0)
    (fun x => ?_) (model_ne_zero_of_coeff_ne_zero h0) fun x z hz hA => ?_
  · have hp : ∀ u, (∏ v, ((if ∃ u', N'.l u' v = x v ∧ N.l (e u') v = N.l u v then 1 else 0 : ℤ)
        : ℚ)) = if ∃ u', e u' = u ∧ x = N'.l u' then 1 else 0 := fun u => by
      push_cast
      rw [Fintype.prod_boole]
      exact ite_congr_of_iff (key x u)
    simp only [map_sum_bilinear_columns, exists_ring_model_of_product_independence, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, ite_true, hp]
    refine Fintype.sum_of_injective e he _ _
      (fun u hu => by rw [ite_eq_right fun ⟨u', h1, _⟩ => hu ⟨u', h1⟩, zero_mul]) fun u' => ?_
    by_cases hx : x = N'.l u' <;> simp [hx, he.eq_iff, hc]
  · obtain ⟨u, rfl⟩ := exists_preimage_of_nonzero hz
    obtain ⟨u', rfl, rfl⟩ := (key x u).1 fun v => (ite_ne_right_iff.1 (hA v)).1
    simpa using hw u'

theorem transfer_of_surjective_reindexing (e : N'.U → N.U) (hs : Function.Surjective e) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) :
    N'.val φ o w' = N.val φ o w := by
  have he := injective_of_separating_pairings fun u u' v => (hl u u' v).1
  have hi := Function.surjInv_eq hs
  refine le_antisymm (valuation_aeval_le φ o e hc (fun u u' v => (hl u u' v).1) (fun u _ => hs u) h0
    fun u => (hw u).le) (valuation_aeval_le φ o (Function.surjInv hs) (fun u => by rw [← hc, hi])
    (fun u u' v h => ?_) (fun u _ => ⟨e u, he (hi _)⟩) ?_ fun u => le_of_eq (by rw [hw, hi]))
  · rw [← hi u, ← hi u']
    exact (hl _ _ v).2 h
  · obtain ⟨u, hu⟩ := h0
    exact ⟨e u, by rwa [hc]⟩

theorem weight_comparison_of_reindex (e : N'.U → N.U) (hs : ∀ u ∉ Set.range e, N.c u = 0)
    (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) :
    N'.val φ o w' = N.val φ o w := by
  have he := injective_of_separating_pairings fun u u' v => (hl u u' v).1
  let N₀ : RootedDirectionSystem V := { U := N'.U, X := N.X, c := N'.c, l := N.l ∘ e, inj := N.inj.comp he }
  have ht : N₀.exists_ring_model_of_product_independence = N.exists_ring_model_of_product_independence := funext fun z => by
    unfold exists_ring_model_of_product_independence
    exact Fintype.sum_of_injective e he _ _ (fun u hu => by simp [hs u hu])
      fun u => by simp [N₀, hc]
  rw [transfer_of_surjective_reindexing φ o (N := N₀) (N' := N') id Function.surjective_id (fun _ => rfl) hl h0 hw]
  exact congrArg (fun T => φ.weighted_tensor_size T _) ht

section cat
variable {M : Type} [Fintype M] [DecidableEq M] (N) (b : N.X → Bool) {o} {S : Finset V}
  (ho : o ∈ S) (m₀ : M)

include ho in
theorem category_label_injective : Function.Injective fun (p : {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀})
    (v : V) => (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀) := by
  intro p q h
  have h' := fun v => Prod.ext_iff.1 (congrFun h v)
  exact Subtype.ext (Prod.ext (N.inj (funext fun v => (h' v).1)) (by simpa [ho] using (h' o).2))

def cat : RootedDirectionSystem V where
  U := {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀}
  X := N.X × M
  c p := N.c p.1.1
  l p v := (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀)
  inj := N.category_label_injective b ho m₀

variable {N b} (hb : ∀ u v, b (N.l u v) = b (N.l u o))

private theorem category_label_cost (p : (N.cat b ho m₀).U) :
    curve_chart_of_generic_point (fun _ => b) o S m₀ N.exists_ring_model_of_product_independence ((N.cat b ho m₀).l p) = N.c p.1.1 := by
  obtain ⟨⟨u, m⟩, hp⟩ := p
  dsimp only at hp
  simp only [curve_chart_of_generic_point, cat, model_recovers_label_coefficient]
  split_ifs with h1 h2
  · rw [finite_product_integrality, ite_eq_left fun a ha c hc => by simp [ha, hc], mul_one]
  · rw [mul_one]
  · exact absurd (fun v => by simp [hp.resolve_left h1]) h2

include hb in
private theorem product_support_condition (x : V → N.X × M) (hx : ∀ v, v ∉ S → b (x v).1 → (x v).2 = m₀) :
    (N.cat b ho m₀).exists_ring_model_of_product_independence x = curve_chart_of_generic_point (fun _ => b) o S m₀ N.exists_ring_model_of_product_independence x := by
  by_cases hc : ∃ p, x = (N.cat b ho m₀).l p
  · obtain ⟨p, rfl⟩ := hc
    rw [model_recovers_label_coefficient, category_label_cost]
    rfl
  have h1 : (N.cat b ho m₀).exists_ring_model_of_product_independence x = 0 := by_contra fun h => hc (exists_preimage_of_nonzero h)
  rw [h1, eq_comm]
  by_contra hm
  apply hc
  simp only [curve_chart_of_generic_point] at hm
  obtain ⟨u, hu⟩ := exists_preimage_of_nonzero (left_ne_zero_of_mul hm)
  have h2 := right_ne_zero_of_mul hm
  have hxv : ∀ v, (x v).1 = N.l u v := fun v => congrFun hu v
  split_ifs at h2 with analytic_polynomial_condition_of_special_linear hm0
  · refine ⟨⟨(u, (x o).2), Or.inl (by rw [← hxv]; exact analytic_polynomial_condition_of_special_linear)⟩,
      funext fun v => Prod.ext (hxv v) ?_⟩
    unfold finite_product_integrality at h2
    by_cases wed_100 : v ∈ S
    · simpa [cat, wed_100] using (of_ite_ne_zero h2) v wed_100 o ho
    · simpa [cat, wed_100] using hx v wed_100 (by rw [hxv v, hb u v, ← hxv o]; exact analytic_polynomial_condition_of_special_linear)
  · exact ⟨⟨(u, m₀), Or.inr rfl⟩, funext fun v => Prod.ext (hxv v) (by simp [cat, hm0 v])⟩
  · exact absurd rfl h2

include hb in
theorem value_eq_log_card_correction (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) :
    (N.cat b ho m₀).val φ o (fun a => w a.1) =
      N.val φ o fun a => w a + if b a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have hT := model_ne_zero_of_coeff_ne_zero h0
  obtain ⟨u₀, h_mem_1062⟩ := h0
  have e1 : (N.cat b ho m₀).val φ o (fun a => w a.1) =
      φ.weighted_tensor_size (curve_chart_of_generic_point (fun _ => b) o S m₀ N.exists_ring_model_of_product_independence) fun v a => if v = o then w a.1 else 0 := by
    refine le_antisymm (dependent_function_transfer φ (fun _ a => a) (fun v a => v ∉ S → b a.1 → a.2 = m₀)
      (fun x hx => product_support_condition ho m₀ hb x hx) (fun x hx => by_contra fun h => hx ?_)
      (model_ne_zero_of_coeff_ne_zero ⟨⟨(u₀, m₀), Or.inr rfl⟩, h_mem_1062⟩) fun _ _ => le_rfl)
      (φ.weighted_tensor_size_le_of_pullback (fun v a => (a.1, if v ∉ S ∧ b a.1 then m₀ else a.2)) (fun x => ?_)
        (curve_chart_ne_zero hT) fun _ _ => le_rfl)
    · obtain ⟨p, rfl⟩ := exists_preimage_of_nonzero h
      intro v wed_100 _
      simp [cat, wed_100]
    rw [product_support_condition ho m₀ hb _ fun v wed_100 hbv => by simp_all]
    simp only [curve_chart_of_generic_point]
    by_cases h : N.exists_ring_model_of_product_independence (fun v => (x v).1) = 0
    · simp [h]
    obtain ⟨u, hu⟩ := exists_preimage_of_nonzero h
    have hbx : ∀ v, b (x v).1 = b (x o).1 := fun v => by rw [congrFun hu v, congrFun hu o, hb]
    cases hbo : b (x o).1
    · simp [fun v => (hbx v).trans hbo]
    · simp (config := {contextual := true}) [hbo, finite_product_integrality]
  refine e1.trans ((weighted_tensor_size_reweight φ hT (b := fun _ => b) (S := S) (m₀ := m₀)
    (fun x hx v => by obtain ⟨u, rfl⟩ := exists_preimage_of_nonzero hx; exact hb u v)
    fun v a => if v = o then w a else 0).trans ?_)
  exact congrArg (φ.weighted_tensor_size N.exists_ring_model_of_product_independence)
    (funext fun v => funext fun a => by by_cases wed_100 : v = o <;> simp [wed_100])

end cat
end RootedDirectionSystem
end Ari_102.FiniteConfigurations.FiniteConfigurations_2
