import P.NumberFieldCoordinateConditions_M09847

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 Polynomial Val
open scoped NNReal Classical

namespace height_normalization_of_radial_contraction

theorem prod_erase_equiv {s : ℕ} (e : Fin s ≃ Fin s) (h : Fin s → base_field) (i : Fin s) :
    ∏ j ∈ Finset.univ.erase i, h (e j) = ∏ j ∈ Finset.univ.erase (e i), h j := by
  have hm : (Finset.univ.erase i).map e.toEmbedding = Finset.univ.erase (e i) := by
    rw [Finset.map_erase, Finset.map_univ_equiv]; rfl
  rw [← hm, Finset.prod_map]; rfl

end height_normalization_of_radial_contraction

theorem polynomial_absolute_value_normalization : height_normalization_of_radial_contraction := by
  intro hp V hRT F K _ _ _ _ _ _ n C X s N b u hP hu η hη h_mem_1688
  have h_loc_3326 := hRT F K n C X s N b hP
  have h_loc_22492 : C.cartier_image_condition F (η * exists_real_invertible_intertwiner X b) := fun γ h => by rw [map_mul, h_mem_1688 γ h, h_loc_3326.1 γ h]
  have hIs : frame_function_condition X (η * exists_real_invertible_intertwiner X b) := (V.traceForm base_field K X s b hP.branch η hη).1
  apply (hp.plain F).2.2.1
  intro γ
  choose τ hτ using hP.points.der_100 γ
  have hinj : Function.Injective τ := fun i j h => hP.points.inj (γ.injective (by rw [hτ, hτ, h]))
  let e : Fin s ≃ Fin s := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
  have is_unit_of_matrix_base_change := h_loc_3326.2 _ h_loc_22492 hIs γ
  have exi_115 : ∀ c, γ ((trdeg_of_independent_coordinate_polynomials X (η * exists_real_invertible_intertwiner X b)).eval c) = (trdeg_of_independent_coordinate_polynomials X (η * exists_real_invertible_intertwiner X b)).eval (γ c) := fun c => by
    conv_rhs => rw [← is_unit_of_matrix_base_change]
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom (γ : base_field →+* base_field) c).symm
  have hu' : ∀ i, γ (u i) = u (τ i) := fun i => hu γ i (τ i) (hτ i)
  unfold exi_114
  rw [map_sum]
  simp only [map_div₀, map_mul, map_prod, map_sub, exi_115, hτ, hu']
  refine Fintype.sum_bijective τ (Finite.injective_iff_bijective.1 hinj) _ _ (fun i => ?_)
  congr 1
  exact height_normalization_of_radial_contraction.prod_erase_equiv e (fun j => b (τ i) - b j) i

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
