module

public import P.ValuationChartOfTranscendental_M14824
import P.WeightedSumOnCountFibre_M13762

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteConfigurations_2
variable {V : Type} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

theorem dependent_function_transfer (φ : BoundedTensorFunctional V) {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (p : ∀ v, X v → Prop)
    (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => f v (x v)) (h2 : ∀ x, ¬(∀ v, p v (x v)) → S x = 0) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) : φ.weighted_tensor_size S ws ≤ φ.weighted_tensor_size T wt := by
  have h : weighted_polynomial_relation_1 S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v) :=
    (weighted_polynomial_relation_1.exists_root_reflection_matrix _ _).exi_108 f p h1 h2 fun _ _ => sum_le_sum fun _ _ => hw _ _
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
  rw [exists_ring_model_of_product_independence, sum_eq_single u (fun u' _ h => ite_eq_right fun h' => h (N.inj h').symm) (by simp), ite_eq_left rfl]

variable {N} in
theorem exists_preimage_of_nonzero {z : V → N.X} (h : N.exists_ring_model_of_product_independence z ≠ 0) : ∃ u, z = N.l u := by
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨u, of_ite_ne_zero hu⟩

variable {N} in
theorem model_ne_zero_of_coeff_ne_zero (h : ∃ u, N.c u ≠ 0) : N.exists_ring_model_of_product_independence ≠ 0 :=
  let ⟨u, hu⟩ := h
  Function.ne_iff.2 ⟨N.l u, N.model_recovers_label_coefficient u ▸ hu⟩

def val (φ : BoundedTensorFunctional V) (o : V) (w : N.X → ℝ) : ℝ := φ.weighted_tensor_size N.exists_ring_model_of_product_independence fun v a => if v = o then w a else 0

variable {N} {N' : RootedDirectionSystem V} (φ : BoundedTensorFunctional V) (o : V)

private theorem sum_over_compatible_places {A : Type} (w : A → ℝ) (x : V → A) : ∑ v, (if v = o then w (x v) else 0) = w (x o) := by
  simp

theorem val_le_add_of_weight_le (h0 : ∃ u, N.c u ≠ 0) {w w' : N.X → ℝ} {c : ℝ} (h : ∀ u, w (N.l u o) ≤ w' (N.l u o) + c) :
    N.val φ o w ≤ N.val φ o w' + c := by
  refine φ.weighted_tensor_size_le_add (model_ne_zero_of_coeff_ne_zero h0) fun x hx => ?_
  obtain ⟨u, rfl⟩ := exists_preimage_of_nonzero hx
  rw [sum_over_compatible_places, sum_over_compatible_places]
  exact h u

theorem valuation_aeval_le (e : N'.U → N.U) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v → N'.l u v = N'.l u' v)
    (hk : ∀ u, (∀ v, ∃ u', N.l (e u') v = N.l u v) → u ∈ Set.range e) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) ≤ w (N.l (e u) o)) : N'.val φ o w' ≤ N.val φ o w := by
  classical
  have he : Function.Injective e := fun u u' h => N'.inj (funext fun v => hl u u' v (by rw [h]))
  set A : V → N'.X → N.X → ℤ := fun v a b => if ∃ u, N'.l u v = a ∧ N.l (e u) v = b then 1 else 0 with hA
  have hlo_102 (x : V → N'.X) (u : N.U) : (∀ v, A v (x v) (N.l u v) ≠ 0) ↔ ∃ u', e u' = u ∧ x = N'.l u' := by
    simp only [hA, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨u', rfl⟩ := hk u fun v => (h v).imp fun _ h' => h'.2
      refine ⟨u', rfl, funext fun v => ?_⟩
      obtain ⟨u'', h1, h2⟩ := h v
      exact h1.symm.trans (hl _ _ v h2)
    · rintro ⟨u', rfl, rfl⟩ v
      exact ⟨u', rfl, rfl⟩
  have height_bound_prod (x : V → N'.X) (u : N.U) :
      ∏ v, (A v (x v) (N.l u v) : ℚ) = if ∃ u', e u' = u ∧ x = N'.l u' then 1 else 0 := by
    split_ifs with h
    · exact prod_eq_one fun v _ => by
        have := (hlo_102 x u).2 h v
        simp only [hA] at this ⊢
        rw [ite_eq_left (ite_ne_right_iff.1 this).1, Int.cast_one]
    · obtain ⟨v, wed_100⟩ := not_forall.1 (mt (hlo_102 x u).1 h)
      exact prod_eq_zero (mem_univ v) (by rw [not_not.1 wed_100, Int.cast_zero])
  refine φ.exists_dependent_tuple A (fun x => ?_) (model_ne_zero_of_coeff_ne_zero h0) fun x z hz hx => ?_
  · have h1 : map_sum_bilinear_columns (fun v a b => (A v a b : ℚ)) N.exists_ring_model_of_product_independence x = ∑ u, (∏ v, (A v (x v) (N.l u v) : ℚ)) * N.c u := by
      simp only [map_sum_bilinear_columns, exists_ring_model_of_product_independence, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      simp only [sum_ite_eq', mem_univ, ite_true]
    rw [h1, exists_ring_model_of_product_independence]
    refine Fintype.sum_of_injective e he _ _ (fun u hu => ?_) fun u => ?_
    · rw [height_bound_prod, ite_eq_right (fun ⟨u', h, _⟩ => hu ⟨u', h⟩), zero_mul]
    · simp only [height_bound_prod, he.eq_iff, exists_eq_left, hc, ite_mul, one_mul, zero_mul]
  · obtain ⟨u, rfl⟩ := exists_preimage_of_nonzero hz
    obtain ⟨u', rfl, rfl⟩ := (hlo_102 x u).1 hx
    rw [sum_over_compatible_places, sum_over_compatible_places]
    exact hw u'

theorem transfer_of_surjective_reindexing (e : N'.U → N.U) (hs : Function.Surjective e) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) : N'.val φ o w' = N.val φ o w := by
  have he : Function.Injective e := fun u u' h => N'.inj (funext fun v => (hl u u' v).1 (by rw [h]))
  have hinv := Function.surjInv_eq hs
  refine le_antisymm (valuation_aeval_le φ o e hc (fun u u' v => (hl u u' v).1) (fun u _ => hs u) h0 fun u => (hw u).le)
    (valuation_aeval_le φ o (Function.surjInv hs) (fun u => by rw [← hc, hinv]) (fun u u' v h => ?_)
      (fun u _ => ⟨e u, he (hinv _)⟩) (h0.elim fun u hu => ⟨e u, hc u ▸ hu⟩) fun u => by rw [hw, hinv])
  simpa only [hinv] using (hl _ _ v).2 h

theorem weight_comparison_of_reindex (e : N'.U → N.U) (hs : ∀ u ∉ Set.range e, N.c u = 0) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) : N'.val φ o w' = N.val φ o w := by
  have he : Function.Injective e := fun u u' h => N'.inj (funext fun v => (hl u u' v).1 (by rw [h]))
  let N₀ : RootedDirectionSystem V := ⟨N'.U, N.X, N'.c, fun u => N.l (e u), N.inj.comp he⟩
  have h_le_902 : N₀.exists_ring_model_of_product_independence = N.exists_ring_model_of_product_independence := funext fun z =>
    Fintype.sum_of_injective e he _ _ (fun u hu => by rw [hs u hu, ite_self]) fun u => by rw [hc]
  exact (transfer_of_surjective_reindexing (N := N₀) (N' := N') φ o (fun u => u) Function.surjective_id (fun _ => rfl) hl h0 hw).trans
    (congrArg (φ.weighted_tensor_size · _) h_le_902)

section cat
variable {M : Type} [Fintype M] [DecidableEq M] (N) (b : N.X → Bool) {o} {S : Finset V} (ho : o ∈ S) (m₀ : M)

include ho in
theorem category_label_injective : Function.Injective fun (p : {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀}) (v : V) =>
    (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀) := fun p q h => by
  refine Subtype.ext (Prod.ext (N.inj (funext fun v => congrArg Prod.fst (congrFun h v))) ?_)
  simpa [ho] using congrArg Prod.snd (congrFun h o)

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
  change N.exists_ring_model_of_product_independence (N.l u) * (if b (N.l u o) then finite_product_integrality S fun v => if v ∈ S then m else m₀
    else if ∀ v, (if v ∈ S then m else m₀) = m₀ then 1 else 0) = N.c u
  rw [model_recovers_label_coefficient]
  split_ifs with h1 h2
  · rw [finite_product_integrality, ite_eq_left fun u hu v wed_100 => by simp [hu, wed_100], mul_one]
  · exact mul_one _
  · obtain rfl : m = m₀ := hp.resolve_left h1
    simp at h2

include hb in
private theorem product_support_condition (x : V → N.X × M) (hx : ∀ v, v ∉ S → b (x v).1 → (x v).2 = m₀) :
    (N.cat b ho m₀).exists_ring_model_of_product_independence x = curve_chart_of_generic_point (fun _ => b) o S m₀ N.exists_ring_model_of_product_independence x := by
  by_cases h : ∃ p, x = (N.cat b ho m₀).l p
  · obtain ⟨p, rfl⟩ := h
    rw [category_label_cost, model_recovers_label_coefficient]
    rfl
  have h1 : (N.cat b ho m₀).exists_ring_model_of_product_independence x = 0 := by_contra fun h' => h (exists_preimage_of_nonzero h')
  refine h1.trans (Eq.symm (by_contra fun eva_108 => h ?_))
  obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 eva_108
  obtain ⟨u, hu⟩ := exists_preimage_of_nonzero h2
  have hu' (v : V) : (x v).1 = N.l u v := congrFun hu v
  by_cases hm : b (x o).1
  · rw [ite_eq_left hm] at h3
    refine ⟨⟨(u, (x o).2), .inl (hu' o ▸ hm)⟩, funext fun v => Prod.ext (hu' v) ?_⟩
    change _ = if v ∈ S then (x o).2 else m₀
    split_ifs with wed_100
    · exact of_ite_ne_zero h3 v wed_100 o ho
    · exact hx v wed_100 (by rw [hu', hb, ← hu', hm])
  · rw [ite_eq_right hm] at h3
    exact ⟨⟨(u, m₀), .inr rfl⟩, funext fun v => Prod.ext (hu' v) ((of_ite_ne_zero h3 v).trans (ite_self _).symm)⟩

include hb in
theorem value_eq_log_card_correction (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) :
    (N.cat b ho m₀).val φ o (fun a => w a.1) =
      N.val φ o fun a => w a + if b a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have hb' (x : V → N.X) (hx : N.exists_ring_model_of_product_independence x ≠ 0) (v : V) : b (x v) = b (x o) := by
    obtain ⟨u, rfl⟩ := exists_preimage_of_nonzero hx
    exact hb u v
  have h1 := weighted_tensor_size_reweight (b := fun _ => b) (o := o) (S := S) (m₀ := m₀) φ (model_ne_zero_of_coeff_ne_zero h0) hb'
    fun v a => if v = o then w a else 0
  refine Eq.trans (le_antisymm ?_ ?_) (h1.trans ?_)
  · obtain ⟨u, hu⟩ := h0
    refine dependent_function_transfer φ (fun _ a => a) (fun v (a : N.X × M) => v ∉ S → b a.1 → a.2 = m₀)
      (fun x hx => product_support_condition ho m₀ hb x hx) (fun x hx => by_contra fun eva_108 => hx ?_)
      (model_ne_zero_of_coeff_ne_zero ⟨⟨(u, m₀), .inr rfl⟩, hu⟩) fun _ _ => le_rfl
    obtain ⟨p, rfl⟩ := exists_preimage_of_nonzero eva_108
    exact fun v wed_100 _ => ite_eq_right wed_100
  · refine φ.weighted_tensor_size_le_of_pullback (fun v a => (a.1, if v ∉ S ∧ b a.1 then m₀ else a.2)) (fun x => ?_)
      (curve_chart_ne_zero (model_ne_zero_of_coeff_ne_zero h0)) fun _ _ => le_rfl
    rw [product_support_condition ho m₀ hb _ fun v wed_100 hm => ite_eq_left ⟨wed_100, hm⟩]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun eva_108 => ?_)
    have h2 := hb' _ eva_108
    by_cases hm : b (x o).1
    · rw [ite_eq_left hm, ite_eq_left hm]
      exact ite_congr_of_iff (forall₂_congr fun u hu => forall₂_congr fun v wed_100 => by simp [hu, wed_100])
    · rw [ite_eq_right hm, ite_eq_right hm]
      exact ite_congr_of_iff (forall_congr' fun v => by simp [h2 v, hm])
  · congr 1
    funext v a
    by_cases wed_100 : v = o <;> simp [wed_100]

end cat
end RootedDirectionSystem
end Ari_102.FiniteConfigurations.FiniteConfigurations_2
