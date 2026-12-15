import P.GradedCoefficientSystem_M40050

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical

namespace DerivationMatrix

variable {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}

theorem retract_smul_leibniz (X : Frame k F) (n : ℤ) {d : Derivation ℤ k k} {a : Derivation ℤ F F} (h : CompatibleReductionLift d a)
    (c : k) (f : F) : exists_simple_lie_retract X n a (c • f) = c • exists_simple_lie_retract X n a f + d c • f := by
  rw [exists_simple_lie_retract, exists_simple_lie_retract, Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h, Algebra.smul_def,
    Algebra.smul_def]
  ring

theorem derivation_sum_smul (X : Frame k F) (n : ℤ) {d : Derivation ℤ k k} {a : Derivation ℤ F F} (h : CompatibleReductionLift d a)
    (c : Fin r → k) (q : Fin r → F) : exists_simple_lie_retract X n a (∑ j, c j • q j) = ∑ j, (c j • exists_simple_lie_retract X n a (q j) + d (c j) • q j) := by
  have log_height_add_le_of_finrank_le : ∀ f g, exists_simple_lie_retract X n a (f + g) = exists_simple_lie_retract X n a f + exists_simple_lie_retract X n a g := fun f g => by
    simp only [exists_simple_lie_retract, map_add]; ring
  have hs := map_sum (AddMonoidHom.mk' (exists_simple_lie_retract X n a) log_height_add_le_of_finrank_le) (fun j => c j • q j) Finset.univ
  simp only [AddMonoidHom.mk'_apply] at hs
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => retract_smul_leibniz X n h (c j) (q j)

theorem matrix_smul_sum_comp (M M' : Matrix (Fin r) (Fin r) k) (q : Fin r → F) (i : Fin r) :
    ∑ j, M i j • ∑ l, M' j l • q l = ∑ l, (M * M') i l • q l := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

variable [IsCurveFunctionField k F]

theorem exists_linear_coeff_functional (hC : local_expansion_and_residue_laws) (X : Frame k F) (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (n l : ℤ) :
    ∃ L : F →ₗ[k] k, ∀ f, eval_two_relation_of_algebraic_coefficients X n z P l f = L f := by
  obtain ⟨log_height_add_le_of_finrank_le, aeval_smul_of_homogeneous_2, -⟩ := hC k F X P z hz
  refine ⟨{ toFun := eval_two_relation_of_algebraic_coefficients X n z P l, map_add' := fun f g => ?_, map_smul' := fun c f => ?_ }, fun _ => rfl⟩
  · simp only [eval_two_relation_of_algebraic_coefficients, add_div]
    exact log_height_add_le_of_finrank_le _ _ _
  · simp only [eval_two_relation_of_algebraic_coefficients, smul_div_assoc, RingHom.id_apply, smul_eq_mul]
    exact aeval_smul_of_homogeneous_2 _ _ _

theorem frame_coefficient_vanishes_at_uniformizer (hC : local_expansion_and_residue_laws) (X : Frame k F) (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (n : ℤ) (j : ℕ)
    {f : F} (hf : f ∈ X.R n 0) : eval_two_relation_of_algebraic_coefficients X n z P (polynomial_family_relation_of_det_bound j) f = 0 := by
  obtain ⟨L, hL⟩ := exists_linear_coeff_functional hC X P hz n (polynomial_family_relation_of_det_bound j)
  obtain ⟨-, -, -, -, has_independent_restrictions, -, -, -, hK, -⟩ := hC k F X P z hz
  rw [hL, ← LinearMap.mem_ker]
  refine (Submodule.span_le.mpr fun g hg => ?_) hf
  have h0 : P.finrank_le_sum_local_contributions 0 (g / X.D z ^ n) := (hK n 0 g).mp (by simpa using hg P)
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← hL]
  exact (has_independent_restrictions 0 _).mp h0 _ (by simp [polynomial_family_relation_of_det_bound]; omega)

end DerivationMatrix

open DerivationMatrix

theorem matrix_submodule_polynomial : integral_matrix_condition_2 := by
  intro _ hC blo_104 k F _ _ _ _ X d a D z N n r q g τ hl hz hq hg hH
  obtain ⟨e, he, m, height_bihomogeneous_le, hτ⟩ := hH
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  refine ⟨e, he, (g * m + g.map d) * g⁻¹, fun i => ?_, ?_⟩
  · beta_reduce at height_bihomogeneous_le ⊢
    have hc : ∀ x ∈ D, ∀ j : ℕ, eval_two_relation_of_algebraic_coefficients X n (z x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (∑ l, g i l • q l)) =
        ∑ l, g i l * eval_two_relation_of_algebraic_coefficients X n (z x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (q l)) := by
      intro x hx j
      obtain ⟨L, hL⟩ := exists_linear_coeff_functional hC X x (hz x hx) n (polynomial_family_relation_of_det_bound j)
      have h0 : ∀ l, L (q l) = 0 := fun l => (hL _).symm.trans (frame_coefficient_vanishes_at_uniformizer hC X x (hz x hx) n j (hq l))
      simp only [hL, derivation_sum_smul X n hl, map_sum, map_add, map_smul, h0, smul_eq_mul, mul_zero, add_zero]
    have hp : ∑ x ∈ D, ∑ j ∈ Finset.range N, eval_two_relation_of_algebraic_coefficients X n (z x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (∑ l, g i l • q l)) • e x j =
        ∑ l, g i l • ∑ x ∈ D, ∑ j ∈ Finset.range N, eval_two_relation_of_algebraic_coefficients X n (z x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (q l)) • e x j := by
      rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun j _ => by rw [hc x hx j, Finset.sum_smul]]
      simp only [Finset.smul_sum, smul_smul]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    have hr : ∑ l, g i l • exists_simple_lie_retract X n a (q l) = ∑ l, g i l • (∑ j, m l j • q j +
        ∑ x ∈ D, ∑ j ∈ Finset.range N, eval_two_relation_of_algebraic_coefficients X n (z x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (q l)) • e x j) :=
      Finset.sum_congr rfl fun l _ => congrArg _ (height_bihomogeneous_le l)
    rw [hp, matrix_smul_sum_comp, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, derivation_sum_smul X n hl]
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, Matrix.map_apply]
    rw [← matrix_smul_sum_comp g m, hr]
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  · rw [hτ, Matrix.add_mul, Matrix.trace_add, blo_104 k d r g hg, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    ring

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
