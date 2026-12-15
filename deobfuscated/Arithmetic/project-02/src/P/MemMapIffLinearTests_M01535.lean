import P.ModelLiftingPrinciples_M72197

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.norm_bound_on_finite_sets.FiniteGroup_1
open w_arith.PolynomialLinearAlgebra_1.Order w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds Equiv

variable {d : ℕ} {V : Type} [DecidableEq V]

private theorem gen_mul_self (i : Fin d) : gen i * gen i = (1 : Order.DirectionalValuationData d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem generator_inv (i : Fin d) : (gen i)⁻¹ = (gen i : Order.DirectionalValuationData d) :=
  inv_eq_of_mul_eq_one_right (gen_mul_self i)

private theorem gen_mul_gen_mul (i : Fin d) (x : Order.DirectionalValuationData d) : gen i * (gen i * x) = x := by
  rw [← mul_assoc, gen_mul_self, one_mul]

private theorem weighted_solution_reflection_mem {e : Sym2 V} {v : V} (h : v ∈ e) : flat_condition_transpose e v ∈ e := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [flat_condition_transpose, Sym2.lift_mk] at *
    rcases Sym2.mem_iff.1 h with rfl | rfl <;> simp

private theorem transpose_apply_of_not_mem_1 {e : Sym2 V} {v : V} (h : v ∉ e) : flat_condition_transpose e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [flat_condition_transpose, Sym2.lift_mk, Sym2.mem_iff, not_or] at *
    exact swap_apply_of_ne_of_ne h.1 h.2

private theorem edge_swap_involutive (e : Sym2 V) (v : V) : flat_condition_transpose e (flat_condition_transpose e v) = v := by
  induction e using Sym2.ind with
  | h p q => simp [flat_condition_transpose]

private theorem transpose_mem_edge_iff (e : Sym2 V) (v : V) : flat_condition_transpose e v ∈ e ↔ v ∈ e :=
  ⟨fun h => edge_swap_involutive e v ▸ weighted_solution_reflection_mem h, weighted_solution_reflection_mem⟩

private theorem transpose_symm_apply (e : Sym2 V) (v : V) : (flat_condition_transpose e)⁻¹ v = flat_condition_transpose e v := by
  rw [Perm.inv_eq_iff_eq, edge_swap_involutive]

private theorem transpose_map_perm (e : Sym2 V) (σ : Perm V) (v : V) :
    flat_condition_transpose (e.map σ) v = σ (flat_condition_transpose e (σ⁻¹ v)) := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [flat_condition_transpose, Sym2.map_mk, Sym2.lift_mk]
    rw [Equiv.swap_apply_apply]
    simp

omit [DecidableEq V] in
private theorem mem_map_iff_linear_tests (e : Sym2 V) (σ : Perm V) (v : V) : v ∈ e.map σ ↔ σ⁻¹ v ∈ e := by
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro h
    exact ⟨_, h, by simp⟩

variable [Fintype V]

private theorem transport_directional_valuation_data (hW : finite_norm_bound_2) (ε ε' : Fin (d + 2) → Sym2 V) (a b : Fin (d + 2))
    (φ : MulAut (Order.DirectionalValuationData (d + 2))) (hφ : is_coordinate_automorphism a b φ) (h1 : ε' b = ε a)
    (h2 : ε' a = (ε b).map (flat_condition_transpose (ε a))) (c : V → Order.DirectionalValuationData (d + 2))
    (hc : ∀ w, c w = if w ∈ ε b ∧ w ∉ ε a then gen b else 1) (g : Order.DirectionalValuationData (d + 2))
    (hg : g ∈ fg_adjoin_and_is_transcendence_basis {a, b}) : ∀ v,
    paired_branch_step ε' v (φ g) = paired_branch_step ε v g ∧ exists_real_invertible_intertwiner ε' v (φ g) = (c v)⁻¹ * φ (exists_real_invertible_intertwiner ε v g) * c (paired_branch_step ε v g) := by
  have d1 : ∀ e w, paired_branch_step e w 1 = w := fun e w => (hW d V e w).2.1
  have l1 : ∀ e w, exists_real_invertible_intertwiner e w 1 = 1 := fun e w => (hW d V e w).2.2.1
  have dg : ∀ e w i, paired_branch_step e w (gen i) = flat_condition_transpose (e i) w := fun e w i => ((hW d V e w).2.2.2.1 i).1
  have eta_100 : ∀ e w i, exists_real_invertible_intertwiner e w (gen i) = if w ∈ e i then gen i else 1 :=
    fun e w i => ((hW d V e w).2.2.2.1 i).2
  have mollify_support_and_fderiv : ∀ e w x y, paired_branch_step e w (x * y) = paired_branch_step e (paired_branch_step e w x) y :=
    fun e w x y => (((hW d V e w).2.2.2.2 x).1 y).1
  have lm : ∀ e w x y, exists_real_invertible_intertwiner e w (x * y) = exists_real_invertible_intertwiner e w x * exists_real_invertible_intertwiner e (paired_branch_step e w x) y :=
    fun e w x y => (((hW d V e w).2.2.2.2 x).1 y).2
  have hgen : ∀ i, i = a ∨ i = b → ∀ v, paired_branch_step ε' v (φ (gen i)) = paired_branch_step ε v (gen i) ∧
      exists_real_invertible_intertwiner ε' v (φ (gen i)) = (c v)⁻¹ * φ (exists_real_invertible_intertwiner ε v (gen i)) * c (paired_branch_step ε v (gen i)) := by
    rintro i (rfl | rfl) v
    · rw [hφ.2.1, dg, dg, h1, eta_100, eta_100, h1]
      refine ⟨rfl, ?_⟩
      by_cases hA : v ∈ ε i
      · simp [hA, hc, weighted_solution_reflection_mem hA, hφ.2.1]
      · simp [hA, transpose_apply_of_not_mem_1 hA]
    · rw [hφ.2.2.1]
      simp only [mollify_support_and_fderiv, lm, dg, eta_100, h1, h2, mem_map_iff_linear_tests, transpose_map_perm, transpose_symm_apply, edge_swap_involutive, transpose_mem_edge_iff]
      refine ⟨by trivial, ?_⟩
      by_cases hB : v ∈ ε i
      · have h_loc_4980 := weighted_solution_reflection_mem hB
        by_cases hA : v ∈ ε a <;> by_cases hτ : flat_condition_transpose (ε i) v ∈ ε a <;>
          simp [hA, hB, hτ, h_loc_4980, hc, hφ.2.2.1, generator_inv, gen_mul_gen_mul, mul_assoc, gen_mul_self]
      · rw [transpose_apply_of_not_mem_1 hB]
        by_cases hA : v ∈ ε a <;>
          simp [hA, hB, hc, gen_mul_self]
  unfold fg_adjoin_and_is_transcendence_basis at hg
  induction hg using Subgroup.closure_induction'' with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact hgen i (by simpa using hi)
  | inv_mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [generator_inv]
    exact hgen i (by simpa using hi)
  | one =>
    intro v
    simp [d1, l1]
  | mul x y _ _ ihx ihy =>
    intro v
    obtain ⟨exists_normalized_moment_derivative, level_ne_one⟩ := ihx v
    obtain ⟨has_deriv_at_linear_mul_difference, exc_100⟩ := ihy (paired_branch_step ε v x)
    rw [map_mul, mollify_support_and_fderiv, exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference, mollify_support_and_fderiv, lm, exists_normalized_moment_derivative, level_ne_one, exc_100, lm, map_mul]
    refine ⟨rfl, ?_⟩
    group

theorem transpose_preserves_edge_morphism (hW : finite_norm_bound_2) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε ε' : Fin (d + 2) → Sym2 V) (a b : Fin (d + 2)) (φ : MulAut (Order.DirectionalValuationData (d + 2)))
    (hφ : is_coordinate_automorphism a b φ) (h1 : ε' b = ε a) (h2 : ε' a = (ε b).map (flat_condition_transpose (ε a))) (v : V)
    (g : Order.DirectionalValuationData (d + 2)) (hg : g ∈ fg_adjoin_and_is_transcendence_basis {a, b}) :
    paired_branch_step ε' v (φ g) = paired_branch_step ε v g ∧
      exists_real_invertible_intertwiner ε' v (φ g) = (if v ∈ ε b ∧ v ∉ ε a then gen b else 1)⁻¹ * φ (exists_real_invertible_intertwiner ε v g) *
        (if paired_branch_step ε v g ∈ ε b ∧ paired_branch_step ε v g ∉ ε a then gen b else 1) :=
  transport_directional_valuation_data hW ε ε' a b φ hφ h1 h2 _ (fun _ => rfl) g hg v

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds.DifferentialIntegration.norm_bound_on_finite_sets.FiniteGroup_1
