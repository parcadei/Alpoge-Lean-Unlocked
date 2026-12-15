module
public import P.AlgebraicNonsingularPointBaseChange_M17393
public import P.MemBaseRangeOfGaloisFixed_M03178

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

section Galois

variable {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
  (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)

omit [NumberField F] in
private theorem x_coord_galois_action (T : weierstrass_representation_space W) :
    point_x_coord (galois_action_on_points W g T) = g (point_x_coord T) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact (map_zero g).symm
  · rfl

omit [NumberField F] in
private theorem point_y_galois_action (T : weierstrass_representation_space W) :
    point_y (galois_action_on_points W g T) = g (point_y T) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact (map_zero g).symm
  · rfl

omit [NumberField F] in
open Classical in
private theorem galois_action_on_points_injective : Function.Injective (galois_action_on_points W g) :=
  Point.map_injective (W' := W) (f := (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F))

end Galois

private theorem x_rep_eq_point_x {K : Type} [Field K] {W : WeierstrassCurve K}
    {Q : W.toAffine.Point} (hQ : Q ≠ 0) : Q.xRep 0 = point_x_coord Q := by
  rcases Q with _ | ⟨x, y, h⟩
  · exact absurd rfl hQ
  · rw [Point.xRep_some]
    rfl

theorem local_condition_of_sharp_szpiro (hU : sharp_szpiro_conjecture_4) (hF : sharp_szpiro_conjecture_3) :
    weierstrass_relation_implication := by
  classical
  intro F _ _ W₁ W₂ hΔ₁ h_loc_5479 ⟨σ, L₁, L₂, α, hL₁, hL₂, hα, hmul⟩
  obtain ⟨φ, S, hS, h_loc_19729, hx⟩ :=
    period_pair_scaling hU hF W₁ W₂ hΔ₁ σ hL₁ hL₂ hα hmul
  have himage : ∀ g, S.image (galois_action_on_points W₁ g) = S := fun g ↦ by
    refine Finset.eq_of_subset_of_card_le (fun T hT ↦ ?_)
      (Finset.card_image_of_injective S (galois_action_on_points_injective W₁ g)).ge
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨eva_108, hφ⟩ := (hS T').mp hT'
    refine (hS _).mpr ⟨fun h ↦ eva_108 ?_, by rw [h_loc_19729, hφ, map_zero]⟩
    exact galois_action_on_points_injective W₁ g (h.trans (map_zero _).symm)
  have h_loc_2606 : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (linear_factor_product S).map (g : AlgebraicClosure F →+* AlgebraicClosure F) = linear_factor_product S := fun g ↦ by
    rw [← linear_factor_product_map _ (galois_action_on_points W₁ g) (galois_action_on_points_injective W₁ g) (x_coord_galois_action W₁ g),
      himage]
  have h_loc_19305 : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (auxiliary_polynomial_of_finset S).map (g : AlgebraicClosure F →+* AlgebraicClosure F) = auxiliary_polynomial_of_finset S := fun g ↦ by
    have hW : (W₁.baseChange (AlgebraicClosure F)).map
        (g : AlgebraicClosure F →+* AlgebraicClosure F) = W₁.baseChange (AlgebraicClosure F) :=
      WeierstrassCurve.map_baseChange W₁ (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)
    rw [← auxiliary_polynomial_map _ hW (galois_action_on_points W₁ g) (galois_action_on_points_injective W₁ g) (x_coord_galois_action W₁ g)
      (point_y_galois_action W₁ g), himage]
  have hcg : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      g (∑ T ∈ S, point_x_coord T) = ∑ T ∈ S, point_x_coord T := fun g ↦ by
    rw [map_sum]
    conv_rhs => rw [← himage g]
    rw [Finset.sum_image fun _ _ _ _ h ↦ galois_action_on_points_injective W₁ g h]
    simp only [x_coord_galois_action]
  let Q : Polynomial (AlgebraicClosure F) :=
    C (algebraMap F _ (α⁻¹ ^ 2)) * ((X + C (algebraMap F _ (W₁.b₂ / 12)) - C (∑ T ∈ S, point_x_coord T)) *
      linear_factor_product S + C (algebraMap F _ (1 / 2)) * auxiliary_polynomial_of_finset S) -
      C (algebraMap F _ (W₂.b₂ / 12)) * linear_factor_product S
  have h_loc_21465 : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      Q.map (g : AlgebraicClosure F →+* AlgebraicClosure F) = Q := fun g ↦ by
    simp only [Q, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, map_X, map_C, h_loc_2606,
      h_loc_19305, RingHom.coe_coe, AlgEquiv.commutes, hcg]
  obtain ⟨g₀, hg₀⟩ := exists_polynomial_descent h_loc_2606
  obtain ⟨f₀, hf₀⟩ := exists_polynomial_descent h_loc_21465
  refine ⟨φ, f₀, g₀, ?_, h_loc_19729, fun P hP ↦ ?_⟩
  · refine Set.Finite.to_subtype ((S.finite_toSet.union (Set.finite_singleton 0)).subset
      fun T hT ↦ ?_)
    by_cases h0 : T = 0
    · exact Or.inr h0
    · exact Or.inl ((hS T).mpr ⟨h0, AddMonoidHom.mem_ker.mp hT⟩)
  obtain ⟨hu, complex_function_pairing⟩ := hx P hP
  rcases P with _ | ⟨u, v, h⟩
  · exact (hP (map_zero φ)).elim
  have h0 : (0 : weierstrass_representation_space W₁) ∉ S := fun h ↦ ((hS 0).mp h).1 rfl
  have hneg : ∀ T ∈ S, -T ∈ S := fun T hT ↦ by
    obtain ⟨eva_108, hφ⟩ := (hS T).mp hT
    exact (hS _).mpr ⟨neg_ne_zero.mpr eva_108, by rw [map_neg, hφ, neg_zero]⟩
  have hsum := sum_translated_x_identity S h0 hneg h hu
  rw [x_rep_eq_point_x hP, Point.xRep_some, Matrix.cons_val_zero, ← eval_map_algebraMap,
    ← eval_map_algebraMap, hg₀, hf₀]
  refine ⟨linear_factor_product_eval_ne_zero S hu, ?_⟩
  rw [complex_function_pairing]
  have hpx : point_x_coord (Point.some u v h : weierstrass_representation_space W₁) = u := rfl
  simp only [Q, hpx, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, Finset.sum_sub_distrib,
    map_pow, map_inv₀, map_div₀, map_ofNat, map_one]
  linear_combination ((algebraMap F (AlgebraicClosure F) α)⁻¹ ^ 2 / 2) * hsum

end Corollaries_1
