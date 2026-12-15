import P.ModelLiftingPrinciples_M83199

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.PolynomialReduction_7

variable {R : Type} [CommRing R]

private lemma laurent_series_smul_eq_mul (r : R) (f : R⸨X⸩) : r • f = algebraMap R R⸨X⸩ r * f := by
  rw [show algebraMap R R⸨X⸩ r = HahnSeries.single 0 r by simp [HahnSeries.algebraMap_apply'],
    HahnSeries.single_zero_mul_eq_smul]

private def auxiliary_graph_polynomial (l : Fin 3 → R) : CommonFormallyEtaleHypersurfaceChart R := ∑ i, C (l i) * MvPolynomial.X i

private lemma graph_polynomial_homogeneous (l : Fin 3 → R) : (auxiliary_graph_polynomial l).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (l i) i

private lemma aeval_reindexed_sum_variables (X : Fin 3 → R⸨X⸩) (l : Fin 3 → R) :
    aeval X (auxiliary_graph_polynomial l) = ∑ i, l i • X i := by
  simp only [auxiliary_graph_polynomial, map_sum, map_mul, aeval_C, aeval_X, laurent_series_smul_eq_mul]

private def theta_specialization_locus (X : Fin 3 → R⸨X⸩) : Subalgebra R R⸨X⸩ where
  carrier := {y | plane_parametrization_condition X y}
  algebraMap_mem' r := fun l _ => ⟨0, C r, isHomogeneous_C _ _, by simp⟩
  add_mem' := by
    intro a b ha hb l hl
    obtain ⟨n₁, H₁, hH₁, e₁⟩ := ha l hl
    obtain ⟨n₂, H₂, hH₂, e₂⟩ := hb l hl
    refine ⟨n₁ + n₂, H₁ * auxiliary_graph_polynomial l ^ n₂ + H₂ * auxiliary_graph_polynomial l ^ n₁, ?_, ?_⟩
    · refine IsHomogeneous.add ?_ ?_
      · simpa using hH₁.mul ((graph_polynomial_homogeneous l).pow n₂)
      · simpa [add_comm] using hH₂.mul ((graph_polynomial_homogeneous l).pow n₁)
    · simp only [map_add, map_mul, map_pow, aeval_reindexed_sum_variables, ← e₁, ← e₂]
      ring
  mul_mem' := by
    intro a b ha hb l hl
    obtain ⟨n₁, H₁, hH₁, e₁⟩ := ha l hl
    obtain ⟨n₂, H₂, hH₂, e₂⟩ := hb l hl
    refine ⟨n₁ + n₂, H₁ * H₂, hH₁.mul hH₂, ?_⟩
    simp only [map_mul, ← e₁, ← e₂]
    ring

theorem mem_iff_plane_parametrization (X : Fin 3 → R⸨X⸩) (y : R⸨X⸩) : y ∈ exists_lift_of_reduction X ↔ plane_parametrization_condition X y := by
  have : exists_lift_of_reduction X = theta_specialization_locus X := Algebra.adjoin_eq (theta_specialization_locus X)
  rw [this]
  rfl

private lemma plane_parametrization_condition_map {X : Fin 3 → R⸨X⸩} {z : R⸨X⸩} (ψ : R⸨X⸩ →ₐ[R] R⸨X⸩)
    (hc : ∀ l : Fin 3 → R, ∑ i, l i * (ψ (X i)).coeff 0 = 0 → ∑ i, l i * (X i).coeff 0 = 0)
    (hz : plane_parametrization_condition X z) : plane_parametrization_condition (fun i => ψ (X i)) (ψ z) := by
  intro l hl
  obtain ⟨n, H, hH, e⟩ := hz l (hc l hl)
  refine ⟨n, H, hH, ?_⟩
  have h1 := congrArg ψ e
  simp only [laurent_series_smul_eq_mul, map_mul, map_pow, map_sum, AlgHom.commutes, comp_aeval_apply] at h1 ⊢
  exact h1

theorem map_reduction_lift (X : Fin 3 → R⸨X⸩) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩)
    (h : ∀ i, (Φ (X i)).coeff 0 = (X i).coeff 0) :
    (exists_lift_of_reduction X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = exists_lift_of_reduction (Φ ∘ X) := by
  ext y
  rw [Subalgebra.mem_map, mem_iff_plane_parametrization]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_iff_plane_parametrization] at hz
    exact plane_parametrization_condition_map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (fun l hl => by simpa [h] using hl) hz
  · intro hy
    refine ⟨Φ.symm y, ?_, by simp⟩
    rw [mem_iff_plane_parametrization]
    have := plane_parametrization_condition_map (Φ.symm : R⸨X⸩ →ₐ[R] R⸨X⸩) (X := Φ ∘ X)
      (fun l hl => by simpa [h] using hl) hy
    simpa using this

private lemma aeval_scaled_algebra_map_of_homogeneous {n : ℕ} {H : CommonFormallyEtaleHypersurfaceChart R} (hH : H.IsHomogeneous n)
    (X : Fin 3 → R⸨X⸩) (u : R⸨X⸩) : aeval (fun i => u * X i) H = u ^ n * aeval X H := by
  conv_lhs => rw [H.as_sum]
  conv_rhs => rw [H.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation := hH (mem_support_iff.mp hd)
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← exists_weighted_homogeneous_monic_relation, Finsupp.weight_apply]
  simp only [Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum]
  ring

theorem reduction_lift_scale (X : Fin 3 → R⸨X⸩) (u : R⸨X⸩) (hu : IsUnit u)
    (h : ∀ i, (u * X i).coeff 0 = (X i).coeff 0) : exists_lift_of_reduction (fun i => u * X i) = exists_lift_of_reduction X := by
  ext y
  rw [mem_iff_plane_parametrization, mem_iff_plane_parametrization]
  have hs : ∀ l : Fin 3 → R, ∑ i, l i • (u * X i) = u * ∑ i, l i • X i := fun l => by
    simp only [laurent_series_smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  constructor
  · intro hy l hl
    obtain ⟨n, H, hH, e⟩ := hy l (by simpa [h] using hl)
    refine ⟨n, H, hH, ?_⟩
    rw [hs, mul_pow, aeval_scaled_algebra_map_of_homogeneous hH, mul_left_comm] at e
    exact (hu.pow n).mul_left_cancel e
  · intro hy l hl
    obtain ⟨n, H, hH, e⟩ := hy l (by simpa [h] using hl)
    refine ⟨n, H, hH, ?_⟩
    rw [hs, mul_pow, aeval_scaled_algebra_map_of_homogeneous hH, mul_left_comm, e]

private lemma coeff_matrix_mul_vec (A : Matrix (Fin 3) (Fin 3) R) (X : Fin 3 → R⸨X⸩) (i : Fin 3) :
    ((A.map (algebraMap R R⸨X⸩) *ᵥ X) i).coeff 0 = ∑ j, A i j * (X j).coeff 0 := by
  simp only [mulVec, dotProduct, Matrix.map_apply, HahnSeries.coeff_sum, ← laurent_series_smul_eq_mul, HahnSeries.coeff_smul,
    smul_eq_mul]

private lemma plane_parametrization_matrix_mul {X : Fin 3 → R⸨X⸩} {y : R⸨X⸩} (A B : Matrix (Fin 3) (Fin 3) R)
    (hBA : B * A = 1) (hy : plane_parametrization_condition X y) : plane_parametrization_condition (A.map (algebraMap R R⸨X⸩) *ᵥ X) y := by
  intro l hl
  have hl' : ∑ j, (Aᵀ *ᵥ l) j * (X j).coeff 0 = 0 := by
    rw [← hl]
    simp only [coeff_matrix_mul_vec]
    simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨n, H, hH, e⟩ := hy _ hl'
  refine ⟨n, aeval (B.map C *ᵥ MvPolynomial.X) H, ?_, ?_⟩
  · have hg : ∀ i, ((B.map C *ᵥ MvPolynomial.X) i : CommonFormallyEtaleHypersurfaceChart R).IsHomogeneous 1 := fun i => by
      simp only [mulVec, dotProduct, Matrix.map_apply]
      exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (B i j) j
    have := hH.aeval _ hg
    rwa [one_mul] at this
  · have coefficient_linear_map_3 : ∑ i, l i • (A.map (algebraMap R R⸨X⸩) *ᵥ X) i = ∑ j, (Aᵀ *ᵥ l) j • X j := by
      simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply, laurent_series_smul_eq_mul, map_sum,
        map_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [coefficient_linear_map_3, e, comp_aeval_apply]
    refine congrArg (fun g : Fin 3 → R⸨X⸩ => aeval g H) (funext fun i => ?_)
    have h_loc_15481 : (B.map (algebraMap R R⸨X⸩) *ᵥ (A.map (algebraMap R R⸨X⸩) *ᵥ X)) = X := by
      rw [mulVec_mulVec, ← Matrix.map_mul, hBA, Matrix.map_one _ (map_zero _) (map_one _),
        one_mulVec]
    have hi : aeval (A.map (algebraMap R R⸨X⸩) *ᵥ X) ((B.map C *ᵥ MvPolynomial.X) i) =
        (B.map (algebraMap R R⸨X⸩) *ᵥ (A.map (algebraMap R R⸨X⸩) *ᵥ X)) i := by
      simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, aeval_C, aeval_X]
    rw [hi, h_loc_15481]

theorem reduction_lift_gl_invariant (X : Fin 3 → R⸨X⸩) (M : GL (Fin 3) R) :
    exists_lift_of_reduction (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = exists_lift_of_reduction X := by
  ext y
  rw [mem_iff_plane_parametrization, mem_iff_plane_parametrization]
  constructor
  · intro hy
    have h := plane_parametrization_matrix_mul (M⁻¹).1 M.1 (by simp) hy
    rwa [mulVec_mulVec, ← Matrix.map_mul, show (M⁻¹).1 * M.1 = 1 by simp,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec] at h
  · exact plane_parametrization_matrix_mul M.1 (M⁻¹).1 (by simp)

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.PolynomialReduction_7
