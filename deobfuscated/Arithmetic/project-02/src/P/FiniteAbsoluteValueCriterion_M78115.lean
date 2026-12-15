import P.ModelLiftingPrinciples_M72197

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
open Equiv

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma intertwiner_cocycle_2 [Fintype V] (hw : finite_norm_bound_2) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (g h : Order.DirectionalValuationData (d + 2)) : exists_real_invertible_intertwiner ε v h = exists_real_invertible_intertwiner ε v g * exists_real_invertible_intertwiner ε (paired_branch_step ε v g) (g⁻¹ * h) := by
  have := ((hw d V ε v).2.2.2.2 g).1 (g⁻¹ * h)
  rw [mul_inv_cancel_left] at this
  exact this.2

private lemma intertwiner_eq_iff_transport [Fintype V] (hw : finite_norm_bound_2) {ε ε' : Fin (d + 2) → Sym2 V}
    {φ : MulAut (Order.DirectionalValuationData (d + 2))} (hφ : PrescribedLocalFactors φ ε ε') (v : V) (g h : Order.DirectionalValuationData (d + 2)) :
    exists_real_invertible_intertwiner ε' v (φ g) = exists_real_invertible_intertwiner ε' v (φ h) ↔ exists_real_invertible_intertwiner ε v g = exists_real_invertible_intertwiner ε v h := by
  have key := (hφ.2 (paired_branch_step ε v g) (g⁻¹ * h)).2.1
  rw [intertwiner_cocycle_2 hw ε' v (φ g) (φ h), intertwiner_cocycle_2 hw ε v g h, (hφ.2 v g).1,
    ← map_inv, ← map_mul]
  simpa using key

private lemma prescribed_local_factors_refl (ε : Fin d → Sym2 V) : PrescribedLocalFactors 1 ε ε := by
  refine ⟨rfl, fun v g => ⟨rfl, Iff.rfl, fun h => rfl⟩⟩

private lemma prescribed_local_factors_inv {ε ε' : Fin d → Sym2 V} {φ : MulAut (Order.DirectionalValuationData d)}
    (hφ : PrescribedLocalFactors φ ε ε') : PrescribedLocalFactors φ⁻¹ ε' ε := by
  refine ⟨?_, fun v g => ?_⟩
  · conv_lhs => rw [← hφ.1]
    exact φ.symm_apply_apply _
  · have e := hφ.2 v (φ⁻¹ g)
    have hg : φ (φ⁻¹ g) = g := φ.apply_symm_apply g
    rw [hg] at e
    refine ⟨e.1.symm, e.2.1.symm, fun h => ?_⟩
    have e' := e.2.2 (φ⁻¹ h)
    rw [show φ (φ⁻¹ h) = h from φ.apply_symm_apply h] at e'
    exact e'.symm

private lemma prescribed_local_factors_mul {ε ε' ε'' : Fin d → Sym2 V} {φ ψ : MulAut (Order.DirectionalValuationData d)}
    (hφ : PrescribedLocalFactors φ ε ε') (hψ : PrescribedLocalFactors ψ ε' ε'') : PrescribedLocalFactors (ψ * φ) ε ε'' := by
  refine ⟨?_, fun v g => ?_⟩
  · change ψ (φ _) = _
    rw [hφ.1, hψ.1]
  · change paired_branch_step ε'' v (ψ (φ g)) = _ ∧ (exists_real_invertible_intertwiner ε'' v (ψ (φ g)) = 1 ↔ _) ∧
      ∀ h, Order.exists_involution_transversal Order.set_pow_induction_1 (exists_real_invertible_intertwiner ε'' v (ψ (φ g))) (exists_real_invertible_intertwiner ε'' v (ψ (φ h))) = _
    refine ⟨((hψ.2 v (φ g)).1).trans (hφ.2 v g).1,
      ((hψ.2 v (φ g)).2.1).trans (hφ.2 v g).2.1, fun h => ?_⟩
    exact ((hψ.2 v (φ g)).2.2 (φ h)).trans ((hφ.2 v g).2.2 h)

private lemma edge_eq_of_transpose_eq {e e' : Sym2 V} (he : ¬e.IsDiag) (h : flat_condition_transpose e' = flat_condition_transpose e) : e' = e := by
  induction e with | h p q => ?_
  induction e' with | h x y => ?_
  have hpq : p ≠ q := fun c => he (Sym2.mk_isDiag_iff.mpr c)
  change swap x y = swap p q at h
  have hxy : x ≠ y := by
    rintro rfl
    rw [swap_self] at h
    apply hpq
    simpa using congrArg (fun σ : Perm V => σ p) h
  have hx : swap p q x ≠ x := by
    rw [← h, swap_apply_left]
    exact hxy.symm
  have hy : swap p q y ≠ y := by
    rw [← h, swap_apply_right]
    exact hxy
  rw [swap_apply_ne_self_iff] at hx hy
  rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hxy

theorem finite_absolute_value_criterion : absolute_value_extension_condition_1 := by
  intro hw d V _ _ ε
  refine ⟨prescribed_local_factors_refl ε, fun φ ε' hφ => ⟨prescribed_local_factors_inv hφ, fun ψ ε'' hψ => prescribed_local_factors_mul hφ hψ,
    fun v g => ⟨fun h => intertwiner_eq_iff_transport hw hφ v g h, ?_⟩⟩, fun ε' hd hf => ?_⟩
  · refine forall_congr' fun n => not_congr ?_
    have hc : φ (Order.card_le_of_derivative_lower_bound .univ ^ n) = Order.card_le_of_derivative_lower_bound .univ ^ n := by rw [map_zpow, hφ.1]
    have e := intertwiner_eq_iff_transport hw hφ v g (Order.card_le_of_derivative_lower_bound .univ ^ n)
    rwa [hc] at e
  · funext i
    exact edge_eq_of_transpose_eq (hd i) (hf i)

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
