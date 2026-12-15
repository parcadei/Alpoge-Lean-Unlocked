module

public import P.WronskianValuationBounds_M33991
import P.AxisEvalLeInfluence_M88801

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
open Flat (half_support_integral)
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section tensor_power_eval
variable {A : Type} [Fintype A]

open Classical in
private theorem tensor_power_eval_eq_ite (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    tensor_power_eval T A z = if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [tensor_power_eval, sum_eq_single fun v => z (v, a₀)]
  · exact FiniteSetFamilies.ite_congr_of_iff Prod.forall
  · exact fun x _ hx => ite_eq_right fun hz => hx (funext fun v => (hz (v, a₀)).symm)
  · simp

private theorem tensor_power_eval_ne_zero [Nonempty A] {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : tensor_power_eval T A ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun p => x p.1, ?_⟩
  simpa [tensor_power_eval_eq_ite T (Classical.arbitrary A)] using hx

private theorem tensor_eval_product [Nonempty A] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    tensor_power_eval (exists_bounded_integer_kernel_generators S T) A = exists_bounded_integer_kernel_generators (tensor_power_eval S A) (tensor_power_eval T A) := by
  funext z
  simp only [exists_bounded_integer_kernel_generators, tensor_power_eval_eq_ite _ (Classical.arbitrary A), ite_zero_mul_ite_zero]
  exact FiniteSetFamilies.ite_congr_of_iff ⟨fun h => ⟨fun v a => congrArg Prod.fst (h v a), fun v a => congrArg Prod.snd (h v a)⟩,
    fun h v a => Prod.ext (h.1 v a) (h.2 v a)⟩

private theorem tensor_eval_power [Nonempty A] (n : ℕ) (T : (∀ v, X v) → ℚ) : tensor_power_eval (exists_uniform_valuation_bound_of_is_algebraic n T) A = exists_uniform_valuation_bound_of_is_algebraic n (tensor_power_eval T A) := by
  funext z
  simp only [exists_uniform_valuation_bound_of_is_algebraic, tensor_power_eval_eq_ite _ (Classical.arbitrary A), prod_ite_zero]
  exact FiniteSetFamilies.ite_congr_of_iff ⟨fun h i _ v a => congrFun (h v a) i, fun h v a => funext fun i => h i (mem_univ i) v a⟩

end tensor_power_eval

private theorem prod_indicator_eq_ite_forall {ι : Type} [Fintype ι] {p : ι → Prop} {_ : DecidablePred p} {q : Prop}
    {_ : Decidable q} (h : (∀ i, p i) ↔ q) : (∏ i, if p i then (1 : ℚ) else 0) = if q then 1 else 0 :=
  Fintype.prod_boole.trans (FiniteSetFamilies.ite_congr_of_iff h)

theorem differential_order_condition.exists_bounded_integer_kernel_generators {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → double_block_equiv} {c c' : ℝ} (hS : S ≠ 0)
    (hT : T ≠ 0) (h : differential_order_condition G S y c) (h' : differential_order_condition G T y c') : differential_order_condition G (exists_bounded_integer_kernel_generators S T) y (c + c') := by
  intro A _ _ _ k
  rw [tensor_eval_product, G.mul _ _ _ hS hT, G.mul _ _ _ (tensor_power_eval_ne_zero hS) (tensor_power_eval_ne_zero hT)]
  linarith [h A k, h' A k]

theorem differential_order_condition.exists_uniform_valuation_bound_of_is_algebraic {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → double_block_equiv} {c : ℝ} (hT : T ≠ 0) (h : differential_order_condition G T y c)
    (n : ℕ) : differential_order_condition G (exists_uniform_valuation_bound_of_is_algebraic n T) y (n * c) := by
  have _ := hT
  intro A _ _ _ k
  rw [tensor_eval_power, G.pow, G.pow]
  linarith [mul_le_mul_of_nonneg_left (h A k) n.cast_nonneg]

theorem differential_order_of_product (G : Flat) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {S : Finset V}
    (hS : S.Nonempty) (y : V → double_block_equiv) :
    differential_order_condition G (finite_product_integrality (A := M) S) y ((1 + #Sᶜ) * Real.log (Fintype.card M)) := by
  intro A _ _ _ k
  let D : Option ↥Sᶜ → Finset V := fun i => i.elim S fun v => {v.1}
  have hD : ∀ i, (D i).Nonempty := by rintro (_ | v); exacts [hS, singleton_nonempty _]
  let idx : V → Option ↥Sᶜ := fun v => if wed_100 : v ∈ S then none else some ⟨v, mem_compl.2 wed_100⟩
  have hidx : ∀ i v, v ∈ D i ↔ idx v = i := by
    rintro (_ | u) v <;> by_cases wed_100 : v ∈ S <;> simp [D, idx, wed_100, Subtype.ext_iff]
    exact fun h => mem_compl.1 u.2 (h ▸ wed_100)
  have block : ∀ i, G.val (is_term_eval_section (finite_product_integrality (A := M) (D i ×ˢ univ)) fun p : V × A => y p.1 + k p.2) =
      (FiniteSetFamilies.compact_chart_density_gluing y (D i) + half_support_integral k) * Real.log (Fintype.card M) := fun i => by
    rw [G.eval_section_val, FiniteSetFamilies.density_eq_of_nonempty G (fun p : V × A => y p.1 + k p.2) ((hD i).product univ_nonempty),
      FiniteSetFamilies.chart_density_prod y k (hD i) univ_nonempty, half_support_integral_eq_range, ← Set.image_univ, ← coe_univ]
    rfl
  have res : BasedComparisonFamily (family_comparison_of_pointwise (X := fun _ _ => M) fun i => finite_product_integrality (A := M) (D i ×ˢ (univ : Finset A)))
      (tensor_power_eval (finite_product_integrality (A := M) S) A) := BasedComparisonFamily.sub' (fun p z => z (idx p.1)) fun z => by
    obtain ⟨a₀⟩ := ‹Nonempty A›
    simp only [family_comparison_of_pointwise, tensor_power_eval_eq_ite _ a₀, finite_product_integrality, ← ite_and]
    refine prod_indicator_eq_ite_forall ⟨fun h => ⟨fun v a => ?_, fun u hu v wed_100 => ?_⟩, fun h i p hp p' hp' => ?_⟩
    · exact h (idx v) _ (by simp [hidx]) _ (by simp [hidx])
    · rw [(hidx none u).1 hu, (hidx none v).1 wed_100]
      exact h none _ (by simpa) _ (by simpa)
    · have hi := (hidx i _).1 (mem_product.1 hp).1
      have hi' := (hidx i _).1 (mem_product.1 hp').1
      have h1 := h.1 p.1 p.2
      have h2 := h.1 p'.1 p'.2
      rw [hi] at h1
      rw [hi'] at h2
      rw [h1, h2]
      rcases i with _ | u
      · simpa only [hi, hi'] using h.2 _ (mem_product.1 hp).1 _ (mem_product.1 hp').1
      · rw [mem_singleton.1 (mem_product.1 hp).1, mem_singleton.1 (mem_product.1 hp').1]
  refine le_trans (le_of_eq ?_) (G.exists_residue_specialization res _)
  have h_loc_7363 : ∀ v, FiniteSetFamilies.compact_chart_density_gluing y {v} = 0 := fun v => by rw [FiniteSetFamilies.compact_chart_density_gluing, coe_singleton, Set.image_singleton, singleton_content_eq_zero]
  rw [G.family_comparison_of_pointwise _ fun i => finite_assignment_bound _, G.eval_section_val, FiniteSetFamilies.density_eq_of_nonempty G y hS, sum_congr rfl fun i _ => block i]
  simp only [Fintype.sum_option, D, Option.elim, h_loc_7363, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

theorem differential_order_condition.exists_countable_compatible_extension {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → double_block_equiv} {c : ℝ}
    (e : ∀ v, Y v → X v) (he : ∀ v, Function.Injective (e v)) (h : ∀ z, S (fun v => e v (z v)) = T z)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : differential_order_condition G S y c ↔ differential_order_condition G T y c := by
  classical
  have base := G.congr ⟨tensor_comparison.exists_countable_compatible_extension e he h h0, tensor_comparison.sub' e fun z => (h z).symm⟩ y
  refine forall₄_congr fun A _ _ _ => forall_congr' fun k => ?_
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have h' : ∀ z : ∀ p : V × A, Y p.1, tensor_power_eval S A (fun p => e p.1 (z p)) = tensor_power_eval T A z := fun z => by
    simp only [tensor_power_eval_eq_ite _ a₀, h]
    exact FiniteSetFamilies.ite_congr_of_iff (forall₂_congr fun v _ => (he v).eq_iff)
  have h_loc_23187 : ∀ z, tensor_power_eval S A z ≠ 0 → ∀ p, z p ∈ Set.range (e p.1) := fun z hz p => by
    rw [tensor_power_eval_eq_ite _ a₀, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
    exact (hz.1 p.1 p.2).symm ▸ h0 _ hz.2 p.1
  have wronskian_bounds_of_group_data : rational_weight_compatibility (tensor_power_eval S A) (tensor_power_eval T A) := ⟨tensor_comparison.exists_countable_compatible_extension (fun p : V × A => e p.1) (fun p => he p.1) h' h_loc_23187,
    tensor_comparison.sub' (fun p : V × A => e p.1) fun z => (h' z).symm⟩
  rw [base, G.congr wronskian_bounds_of_group_data]

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
variable {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem BoundedPermutationWeights.val_eval_section_le (h : BoundedPermutationWeights T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (is_term_eval_section T (axis_configuration ξ L)) ≤ (L - 1) * coordinate_influence T (.inl true) + coordinate_influence T (.inl false) + tensor_weight T ξ +
      coordinate_influence T (.inl false) * Y ^ 2 / 4 := FiniteSetFamilies.axis_eval_le_influence h G hL

theorem BoundedPermutationWeights.wronskian_bounds_of_group_data (h : BoundedPermutationWeights T ξ Y Γ ρ) {L D δ Q : ℝ} (hL : 2 ≤ L) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (h_loc_3846 : coordinate_influence T (.inl false) ≤ coordinate_influence T (.inl true) + δ) (hQ : ∀ s, coordinate_influence T (.inl s) * Y ^ 2 ≤ Q) :
    WronskianValuationBounds T (axis_configuration ξ L) (L * coordinate_influence T (.inl true) + tensor_weight T ξ - D)
      (coordinate_influence T (.inl true) - 4 * (D + δ + Q) / L) := fun G hf => FiniteSetFamilies.axis_configuration_influence_lower_bound h G hL h_loc_3846 hQ hf hD hδ
end chain

end Ari_102.FiniteConfigurations
