module

public import P.WronskianValuationBounds_M33991
import P.AxisEvalLeInfluence_M88801
import P.TensorPowerEvalEqIte_M99043

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
open Flat (half_support_integral)
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section tensor_power_eval
variable {A : Type} [Fintype A]

private theorem tensor_power_eval_ne_zero [Nonempty A] {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) :
    tensor_power_eval T A ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun p => x p.1, ?_⟩
  simpa [FiniteProduct.tensor_power_eval_eq_ite T (Classical.arbitrary A)] using hx

private theorem tensor_eval_product [Nonempty A] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    tensor_power_eval (exists_bounded_integer_kernel_generators S T) A = exists_bounded_integer_kernel_generators (tensor_power_eval S A) (tensor_power_eval T A) := by
  funext z
  obtain ⟨a₀⟩ := ‹Nonempty A›
  simp only [exists_bounded_integer_kernel_generators, FiniteProduct.tensor_power_eval_eq_ite _ a₀]
  split_ifs <;> first | rfl | (simp only [Prod.ext_iff, forall_and] at *; tauto) | simp

private theorem tensor_eval_power [Nonempty A] (n : ℕ) (T : (∀ v, X v) → ℚ) :
    tensor_power_eval (exists_uniform_valuation_bound_of_is_algebraic n T) A = exists_uniform_valuation_bound_of_is_algebraic n (tensor_power_eval T A) := by
  funext z
  obtain ⟨a₀⟩ := ‹Nonempty A›
  simp only [exists_uniform_valuation_bound_of_is_algebraic, FiniteProduct.tensor_power_eval_eq_ite _ a₀]
  split_ifs with h
  · exact prod_congr rfl fun i _ => (if_pos fun v a => congrFun (h v a) i).symm
  · push_neg at h
    obtain ⟨v, a, hva⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hva
    exact (prod_eq_zero (mem_univ i) (if_neg fun h' => hi (h' v a))).symm

end tensor_power_eval

theorem differential_order_condition.exists_bounded_integer_kernel_generators {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → double_block_equiv} {c c' : ℝ}
    (hS : S ≠ 0) (hT : T ≠ 0) (h : differential_order_condition G S y c) (h' : differential_order_condition G T y c') :
    differential_order_condition G (exists_bounded_integer_kernel_generators S T) y (c + c') := by
  intro A _ _ _ k
  rw [tensor_eval_product, G.mul _ _ _ hS hT, G.mul _ _ _ (tensor_power_eval_ne_zero hS) (tensor_power_eval_ne_zero hT)]
  linarith [h A k, h' A k]

theorem differential_order_condition.exists_uniform_valuation_bound_of_is_algebraic {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → double_block_equiv} {c : ℝ} (hT : T ≠ 0)
    (h : differential_order_condition G T y c) (n : ℕ) : differential_order_condition G (exists_uniform_valuation_bound_of_is_algebraic n T) y (n * c) := by
  intro A _ _ _ k
  rw [tensor_eval_power, G.pow, G.pow]
  linarith [mul_le_mul_of_nonneg_left (h A k) (Nat.cast_nonneg (α := ℝ) n)]

theorem differential_order_of_product (G : Flat) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    {S : Finset V} (hS : S.Nonempty) (y : V → double_block_equiv) :
    differential_order_condition G (finite_product_integrality (A := M) S) y ((1 + #Sᶜ) * Real.log (Fintype.card M)) := by
  intro A _ _ _ k
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let D : Option (Sᶜ : Finset V) → Finset V := fun i => i.elim S fun v => {v.1}
  let idx : V → Option (Sᶜ : Finset V) := fun v =>
    if wed_100 : v ∈ S then none else some ⟨v, mem_compl.2 wed_100⟩
  have combine_arithmetic_bounds : ∀ v ∈ S, idx v = none := fun v wed_100 => dif_pos wed_100
  have hout : ∀ v (wed_100 : v ∉ S), idx v = some ⟨v, mem_compl.2 wed_100⟩ := fun v wed_100 => dif_neg wed_100
  have hm : ∀ v (a : A), (v, a) ∈ D (idx v) ×ˢ univ := fun v a => mem_product.2 ⟨by
    by_cases wed_100 : v ∈ S
    · rwa [combine_arithmetic_bounds v wed_100]
    · rw [hout v wed_100]; exact mem_singleton_self _, mem_univ _⟩
  have hD : ∀ i, (D i).Nonempty := fun i => i.rec hS fun _ => singleton_nonempty _
  have hres : BasedComparisonFamily (family_comparison_of_pointwise fun i => finite_product_integrality (A := M) (D i ×ˢ (univ : Finset A)))
      (tensor_power_eval (finite_product_integrality (A := M) S) A) := by
    refine BasedComparisonFamily.sub' (fun p w => w (idx p.1)) fun x => ?_
    rw [family_comparison_of_pointwise, FiniteProduct.tensor_power_eval_eq_ite _ a₀]
    simp only [finite_product_integrality]
    split_ifs with hP hQ
    · refine prod_eq_one fun i _ => if_pos ?_
      rcases i with _ | v
      · rintro ⟨u, a⟩ hu ⟨w, b⟩ hw
        have hu' : u ∈ S := (mem_product.1 hu).1
        have hw' : w ∈ S := (mem_product.1 hw).1
        have e := (hP u a).trans ((hQ u hu' w hw').trans (hP w b).symm)
        rwa [combine_arithmetic_bounds u hu', combine_arithmetic_bounds w hw'] at e
      · rintro ⟨u, a⟩ hu ⟨w, b⟩ hw
        obtain rfl : u = v.1 := mem_singleton.1 (mem_product.1 hu).1
        obtain rfl : w = v.1 := mem_singleton.1 (mem_product.1 hw).1
        have e := (hP v.1 a).trans (hP v.1 b).symm
        rwa [hout v.1 (mem_compl.1 v.2)] at e
    · refine prod_eq_zero (mem_univ none) (if_neg fun h => hQ fun u hu w hw => ?_)
      rw [combine_arithmetic_bounds u hu, combine_arithmetic_bounds w hw]
      exact h (u, a₀) (mem_product.2 ⟨hu, mem_univ _⟩) (w, a₀) (mem_product.2 ⟨hw, mem_univ _⟩)
    · push_neg at hP
      obtain ⟨v, a, hva⟩ := hP
      exact prod_eq_zero (mem_univ (idx v)) (if_neg fun h => hva (h _ (hm v a) _ (hm v a₀)))
  have hk : FiniteSetFamilies.compact_chart_density_gluing k (univ : Finset A) = half_support_integral k := by simp [FiniteSetFamilies.compact_chart_density_gluing, half_support_integral_eq_range]
  have h_loc_3813 : ∀ i, G.val (is_term_eval_section (finite_product_integrality (A := M) (D i ×ˢ (univ : Finset A)))
      fun p : V × A => y p.1 + k p.2) =
        (FiniteSetFamilies.compact_chart_density_gluing y (D i) + half_support_integral k) * Real.log (Fintype.card M) :=
    fun i => by
      rw [G.eval_section_val, FiniteSetFamilies.density_eq_of_nonempty G (fun p : V × A => y p.1 + k p.2)
        ((hD i).product univ_nonempty),
        FiniteSetFamilies.chart_density_prod y k (hD i) univ_nonempty, hk]
  have hle := G.exists_residue_specialization hres fun p : V × A => y p.1 + k p.2
  rw [G.family_comparison_of_pointwise _ (fun i => finite_assignment_bound _) _, Fintype.sum_option] at hle
  simp only [h_loc_3813] at hle
  simp only [D, Option.elim, FiniteSetFamilies.compact_chart_density_gluing, coe_singleton, Set.image_singleton, singleton_content_eq_zero,
    zero_add, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at hle
  rw [G.eval_section_val, FiniteSetFamilies.density_eq_of_nonempty G y hS, FiniteSetFamilies.compact_chart_density_gluing]
  linarith

theorem differential_order_condition.exists_countable_compatible_extension {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → double_block_equiv} {c : ℝ}
    (e : ∀ v, Y v → X v) (he : ∀ v, Function.Injective (e v))
    (h : ∀ z, S (fun v => e v (z v)) = T z)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : differential_order_condition G S y c ↔ differential_order_condition G T y c := by
  have hE : rational_weight_compatibility S T := ⟨tensor_comparison.exists_countable_compatible_extension e he h h0, tensor_comparison.sub' e fun z => (h z).symm⟩
  have hA : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A],
      rational_weight_compatibility (tensor_power_eval S A) (tensor_power_eval T A) := by
    intro A _ _ _
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have h' : ∀ z, tensor_power_eval S A (fun p => e p.1 (z p)) = tensor_power_eval T A z := fun z => by
      rw [FiniteProduct.tensor_power_eval_eq_ite _ a₀, FiniteProduct.tensor_power_eval_eq_ite _ a₀, h]
      exact FiniteSetFamilies.ite_congr_of_iff (forall_congr' fun v => forall_congr' fun _ => (he v).eq_iff)
    have h_loc_23187 : ∀ x, tensor_power_eval S A x ≠ 0 → ∀ p, x p ∈ Set.range (e p.1) := by
      rintro x hx ⟨v, a⟩
      rw [FiniteProduct.tensor_power_eval_eq_ite _ a₀] at hx
      split_ifs at hx with hc
      · exact hc v a ▸ h0 _ hx v
      · exact (hx rfl).elim
    exact ⟨tensor_comparison.exists_countable_compatible_extension (fun p => e p.1) (fun p => he p.1) h' h_loc_23187,
      tensor_comparison.sub' (fun p => e p.1) fun z => (h' z).symm⟩
  exact forall_congr' fun A => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun k => by rw [G.congr hE, G.congr (hA A)]

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
variable {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ]
  {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem BoundedPermutationWeights.val_eval_section_le (h : BoundedPermutationWeights T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (is_term_eval_section T (axis_configuration ξ L)) ≤ (L - 1) * coordinate_influence T (.inl true) + coordinate_influence T (.inl false) +
      tensor_weight T ξ + coordinate_influence T (.inl false) * Y ^ 2 / 4 :=
  FiniteSetFamilies.axis_eval_le_influence h G hL

theorem BoundedPermutationWeights.wronskian_bounds_of_group_data (h : BoundedPermutationWeights T ξ Y Γ ρ) {L D δ Q : ℝ} (hL : 2 ≤ L) (hD : 0 ≤ D)
    (hδ : 0 ≤ δ) (h_loc_3846 : coordinate_influence T (.inl false) ≤ coordinate_influence T (.inl true) + δ)
    (hQ : ∀ s, coordinate_influence T (.inl s) * Y ^ 2 ≤ Q) :
    WronskianValuationBounds T (axis_configuration ξ L) (L * coordinate_influence T (.inl true) + tensor_weight T ξ - D)
      (coordinate_influence T (.inl true) - 4 * (D + δ + Q) / L) :=
  fun G hf => FiniteSetFamilies.axis_configuration_influence_lower_bound h G hL h_loc_3846 hQ hf hD hδ
end chain

end Ari_102.FiniteConfigurations
