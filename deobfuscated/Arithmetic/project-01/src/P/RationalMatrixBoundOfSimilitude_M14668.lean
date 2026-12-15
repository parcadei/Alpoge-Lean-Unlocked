import P.HomogeneousGradientEstimate_M24009
import P.BoundedPolynomialFieldTransfer_M41899

set_option autoImplicit false
namespace UniformPoints_1.IntermediateFieldPolynomials_1
open MvPolynomial IntermediateField
theorem rational_matrix_bound_of_similitude {ι K L : Type} [Fintype ι] [Field K] [Field L] (φ : K →+* L) {n : ℕ} {y : ι → K} {t : L} : SmoothHypersurfaces_1.EffectiveForm_1.bounded_family_relation n (φ ∘ y) t → ∃ u, φ u = t := fun ⟨s, o, ⟨P, _, p⟩, Q, _, q⟩ =>
  ⟨aeval y Q / aeval y P, by rw [map_div₀, show φ (aeval y Q) = _ from (comp_aeval_apply y φ.toIntAlgHom Q).trans q, show φ (aeval y P) = _ from (comp_aeval_apply y φ.toIntAlgHom P).trans p,
    mul_div_cancel_left₀ _ o]⟩
theorem uniform_points_polynomial_condition_2 (exists_finite_coefficients_of_mem_adjoin : UniformPoints_1.eventual_chain_matrix_conditions_after_map) (exists_weight_exponent_bounds : UniformPoints_1.idempotent_transform_of_lie_realization) : UniformPoints_1.collision_criterion_over_complex_embeddable := fun ⟨c, cc, h⟩ => ⟨c, cc, fun σ k _ _ _ L _ _ m C N s r ξ W κ η f ⟨φ⟩ l adjoin_bound_of_polynomial_relation => by
  let ψ : k →+* ℂ := φ.comp (algebraMap k L)
  let χ : ∀ i, W i →+* ℂ := fun i => φ.comp (algebraMap _ L)
  have h_loc_5319 : ∀ i, ψ = (χ i).comp (algebraMap k _) := fun i => RingHom.ext fun _ => rfl
  let u := Fin.ofNat (c σ + 1)
  let e : ℕ → k := fun n => if h : n.unpair.2 < C then κ (u n.unpair.1) ⟨_, h⟩ else 0
  have aeval_tower_eq_eval_map : ∀ i, homogeneous_gradient_estimate C (ψ ∘ e) i = ψ ∘ κ (u i) := fun i => funext fun l => by simp [homogeneous_gradient_estimate, e]
  obtain ⟨n, ln, i, li, o⟩ := h σ m C N s r (ψ ∘ e) (φ ∘ ξ) (fun i => χ _ ∘ η (u i)) (fun i => χ _ ∘ f (u i)) l
  obtain ⟨c1, cf⟩ := exists_finite_coefficients_of_mem_adjoin k L φ _ (pre e n)
  obtain o | ⟨A, a, b, o⟩ | ⟨v, o⟩ | ⟨j, euler_derivation_extension, ne, ⟨a, a1, a2⟩, o⟩ := o
  · rw [aeval_tower_eq_eval_map] at o
    exact (o (bounded_polynomial_field_transfer φ (adjoin_bound_of_polynomial_relation (u i)).2.2.2.1)).elim
  · obtain ⟨Q, -, rfl⟩ := (cf _).1 n A b
    refine (a ?_).elim
    rw [(adjoin_bound_of_polynomial_relation (u i)).2.2.1.eq_zero_of_aeval_eq_zero Q ((aeval_ad_mul_vec_eq_zero_descends (χ _) (h_loc_5319 _) _ Q).1 ((congrArg (eval · _) (funext fun l => map_div₀ (χ _) _ _)).trans o)), map_zero]
  · exact ((adjoin_bound_of_polynomial_relation (u i)).2.2.2.2 v (exists_weight_exponent_bounds k _ (χ _) _ (pre e n) s r _ n m _ (adjoin_bound_of_polynomial_relation _).1 (adjoin_bound_of_polynomial_relation _).2.1 o)).elim
  choose a' complex_linear_part_basis using fun l => c1 n _ (a1 l)
  obtain rfl : ψ ∘ a' = a := funext complex_linear_part_basis
  have le : ∀ i j, (∀ o, SmoothHypersurfaces_1.EffectiveForm_1.bounded_family_relation n (Sum.elim (ψ ∘ a') (χ i ∘ η i)) (χ j (η j o))) → W j ≤ W i := fun i j q x m =>
    ((adjoin_bound_of_polynomial_relation j).1.ge.trans (adjoin_le_iff.2 (Set.range_subset_iff.2 fun o => (rational_matrix_bound_of_similitude (χ i) (y := Sum.elim (algebraMap k _ ∘ a') (η i)) (by rw [Sum.comp_elim]; exact q o)).elim fun w e =>
      Set.mem_of_eq_of_mem (s := (W i : Set L)) (φ.injective e).symm w.2)) : ⊤ ≤ (W i).comap (W j).val) (mem_top (x := ⟨x, m⟩))
  refine ⟨u i, u j, fun z => ne ?_, le_antisymm (le _ _ fun o => (a2 o).2) (le _ _ fun o => (a2 o).1), o.imp (fun z o => φ.injective (congrFun z o)) fun ⟨P, b, p, q⟩ z => ?_⟩
  · have := congrArg Fin.val z
    rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), eq_comm] at this
  · obtain ⟨Q, -, rfl⟩ := (cf _).1 n P b
    exact q ((aeval_ad_mul_vec_eq_zero_descends (χ _) (h_loc_5319 _) _ Q).2 (z.le ((aeval_ad_mul_vec_eq_zero_descends (χ _) (h_loc_5319 _) _ Q).1 p)))⟩
end UniformPoints_1.IntermediateFieldPolynomials_1
