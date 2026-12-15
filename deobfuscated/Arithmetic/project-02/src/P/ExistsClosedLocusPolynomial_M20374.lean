import P.GeneratingPointFieldExtensionCondition_M99338
import P.EvalHomogeneousMul_M91153

namespace AbelianSetting_1

namespace analytic_derivative_bound

open CategoryTheory AlgebraicGeometry MvPolynomial AbelianVariety_1

variable {K : Ground_1} {A : AbelianVariety_1 K} {r : ℕ}

theorem exists_closed_locus_polynomial (c : A.AffineRatioCover (r + 1)) (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ) (hq : q.IsHomogeneous m) :
    ∃ Z : Set A.X.left, IsClosed Z ∧ ∀ P y, c.affine_ratio_cover_point_coordinates P y → (Set.range P.left ⊆ Z ↔ aeval y q = 0) := by
  classical
  let V : A.X.left.Opens := ⨆ j, A.X.left.basicOpen (c.point_value_alg_hom j q)
  refine ⟨(V : Set A.X.left)ᶜ, V.isOpen.isClosed_compl, ?_⟩
  rintro P y ⟨j₀, h₀, h_mem_1062, hy⟩
  obtain ⟨x₀⟩ : Nonempty (Spec (.of Algebraic_1)) := inferInstanceAs (Nonempty (PrimeSpectrum Algebraic_1))
  have hsub : Subsingleton (Spec (.of Algebraic_1)) := inferInstanceAs (Subsingleton (PrimeSpectrum Algebraic_1))
  have htop : ∀ W : A.X.left.Opens, ⊤ ≤ P.left ⁻¹ᵁ W ↔ P.left x₀ ∈ W := fun W =>
    ⟨fun H => H (Set.mem_univ x₀), fun H x _ => Subsingleton.elim x₀ x ▸ H⟩
  have hrange : Set.range P.left ⊆ (V : Set A.X.left)ᶜ ↔ P.left x₀ ∉ V :=
    ⟨fun H => H ⟨x₀, rfl⟩, fun H _ ⟨x, hx⟩ => hx ▸ Subsingleton.elim x₀ x ▸ H⟩
  have com_102 : ∀ j (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j),
      aeval y q = y j ^ m * value_1 P.left _ (c.point_value_alg_hom j q) := by
    intro j h
    have hyw : y = fun i => y j * value_1 P.left _ (c.ratio j i) := funext fun i => by
      rw [hy i, hy j, c.ratio_mul Algebraic_1 P.left j j₀ i h h₀, _root_.mul_assoc]
    rw [c.point_value_eq_eval P h]
    conv_lhs => rw [hyw]
    rw [aeval_def, projective_equation_criterion.eval_homogeneous_mul_1 _ hq]
  rw [hrange]
  simp only [V, TopologicalSpace.Opens.mem_iSup, not_exists]
  constructor
  · intro H
    have hn := H j₀
    rw [← htop, preimage_basic_open_top_iff_unit h₀, isUnit_iff_ne_zero, not_not] at hn
    rw [com_102 j₀ h₀, hn, mul_zero]
  · intro H j hj
    have hdj : ⊤ ≤ P.left ⁻¹ᵁ c.domain j := (htop _).2 (A.X.left.basicOpen_le _ hj)
    have hu := (preimage_basic_open_top_iff_unit hdj _).1 ((htop _).2 hj)
    have h_loc_23498 : y j ≠ 0 := by
      rw [hy j]
      exact mul_ne_zero h_mem_1062.ne_zero ((c.mem_chart_iff_is_unit_ratio h₀ j).1 hdj).ne_zero
    rw [com_102 j hdj] at H
    exact hu.ne_zero ((mul_eq_zero.1 H).resolve_left (pow_ne_zero _ h_loc_23498))

end analytic_derivative_bound

end AbelianSetting_1
