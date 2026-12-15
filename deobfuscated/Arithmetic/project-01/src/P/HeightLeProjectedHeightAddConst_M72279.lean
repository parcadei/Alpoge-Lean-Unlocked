import P.NormKroneckerEqMul_M86950
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.G
open MvPolynomial ValuedFieldExtensions_6 E291425
variable {ι τ : Type} [Fintype ι] [Fintype τ]

theorem height_linear_forms_le (a : τ → MvPolynomial ι base_field) (h : ∀ j, (a j).IsHomogeneous 1) : ∃ C : ℝ, ∀ z, affineHeight_1 (fun j => aeval z (a j)) ≤ affineHeight_1 z + C := by
  simpa only [Nat.cast_one, one_mul] using HomogeneousFieldForms.norm_kernel_descent a h
theorem hei_109 {I : Ideal (MvPolynomial ι base_field)} (hom : Hom I) (e : τ → ι) (nd : ∀ x : ι → base_field, I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field x → x ∘ e = 0 → x = 0) :
    ∃ C : ℝ, ∀ x : ι → base_field, I ≤ eval_eq_zero_of_mapped_theta_vanishing base_field x → affineHeight_1 x ≤ affineHeight_1 (x ∘ e) + C := by
  obtain ⟨t, G, h⟩ := ValuedFieldExtensions_3.CompatibleValuationFamily.homogeneous_system_nonvanishing hom (F := fun j => X (e j)) (δ := 1) (fun j => isHomogeneous_X base_field (e j)) fun x a b =>
    nd x (fun P p => a P p) (funext fun j => by simpa [ValuedFieldExtensions_3.CompatibleValuationFamily.exists_ball_eventually_regular] using congrFun b j)
  obtain ⟨C₁, h₁⟩ := HomogeneousFieldForms.norm_kernel_descent (fun p : ι × τ => G p.1 p.2) fun p => (h p.1).2 p.2
  obtain ⟨C₂, h₂⟩ := height_linear_forms_le (fun i : ι => ∑ j, (X ((i, j), j) : MvPolynomial ((ι × τ) × τ) base_field)) fun i =>
    .sum _ _ _ fun j _ => isHomogeneous_X _ _
  refine ⟨C₁ + C₂, fun x a => ?_⟩
  have b := h₂ fun p => aeval x (G p.1.1 p.1.2) * (x ∘ e) p.2
  have c := affine_height_pow x (t + 1)
  rw [show (fun i => x i ^ (t + 1)) = fun i => ∑ j, aeval x (G i j) * (x ∘ e) j from funext fun i => by
    simpa only [map_sub, map_pow, map_sum, map_mul, aeval_X, sub_eq_zero, Function.comp_apply] using RingHom.mem_ker.1 (a (h i).1)] at c
  simp only [map_sum, aeval_X] at b
  push_cast at c
  linarith [h₁ x, HomogeneousFieldForms.CompatibleValuationFamily.affine_height_outer_product_le (fun p : ι × τ => aeval x (G p.1 p.2)) (x ∘ e)]

end ValuedPolynomialAlgebra.G
