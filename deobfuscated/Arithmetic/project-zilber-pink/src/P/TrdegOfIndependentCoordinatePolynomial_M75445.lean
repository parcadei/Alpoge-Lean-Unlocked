import P.EvenHeightInequalities_M73985
import P.ZeroFreePolydiscIffRingBifiltration_M62294

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.weighted_residue_bound.PolynomialMatrix
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.analytic_matrix_data.MatrixNorms finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A finite_scale_index.is_adjoint_weight_basis finite_scale_index.is_adjoint_weight_basis.Int_101
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation)

theorem measure_estimate_of_continuous_graph {m n : ℕ} {A : transform_compatible m ℚ} {B : transform_compatible n ℚ} {ι : Matrix (Fin m) (Fin n) ℚ} (h : A * ι = ι * B) (P : Polynomial ℤ) :
    Polynomial.aeval A P * ι = ι * Polynomial.aeval B P := by
  induction P using Polynomial.induction_on with
  | C a => simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  | add p q a b => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, a, b]
  | monomial k a e => rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ Polynomial.X, Polynomial.aeval_X, Polynomial.aeval_X,
      Matrix.mul_assoc, h, ← Matrix.mul_assoc, e, Matrix.mul_assoc]
theorem valuation_matrix_aeval {n : ℕ} (T : transform_compatible n ℚ) (P : Polynomial ℤ) : Polynomial.aeval (bifiltration_and_deriv_compatibility_of_over T) P = bifiltration_and_deriv_compatibility_of_over (Polynomial.aeval T P) :=
  let φ : transform_compatible n ℚ →+* transform_compatible n ℝ := (Rat.castHom ℝ).mapMatrix
  Polynomial.aeval_algHom_apply (⟨φ, fun a => by simp⟩ : transform_compatible n ℚ →ₐ[ℤ] transform_compatible n ℝ) T P
theorem embedding_comparison_of_general_type : valued_extension_condition_7 := fun _ _ _ _ _ _ _ T b h c a => a.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, by
  rw [valuation_matrix_aeval, lift_unique_of_jacobian b (t := 0) (fun ω w => (measure_estimate_of_continuous_graph (c ω w).symm P).symm) (fun _ _ => by simp)
    (by rw [measure_estimate_of_continuous_graph h, k.2.2.2, Matrix.mul_zero, Matrix.zero_mul])]
  exact Matrix.map_zero _ Rat.cast_zero⟩

theorem trdeg_of_independent_coordinate_polynomials {D₀ D : IsHypersurfacePresentation} {b y y' t t' P P'} {π : Matrix (Fin D.n) (Fin D₀.n) ℝ} {s : Matrix (Fin D₀.n) (Fin D.n) ℝ}
    (h1 : ∀ x, P' *ᵥ x = x → π *ᵥ s *ᵥ x = x ∧ P *ᵥ s *ᵥ x = s *ᵥ x ∧ (x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x = 0 → (s *ᵥ x) ⬝ᵥ scaled_mul_mem_filtration D₀.L ℝ *ᵥ s *ᵥ x = 0))
    (h2 : ∀ v, ad D.L ℝ (π *ᵥ v) = π * ad D₀.L ℝ v * s) (h3 : ad D.L ℝ y' * π = π * ad D₀.L ℝ y) (h4 : t' * π = π * t)
    (h5 : ∀ u, quadratic_forms_eq_sum_embeddings D y' (π *ᵥ u) ≤ quadratic_forms_eq_sum_embeddings D₀ y u) (abv_100 : ∀ v x z, quadratic_forms_eq_sum_embeddings D y' (π *ᵥ (ad D₀.L ℝ v *ᵥ s *ᵥ x - s *ᵥ z)) = quadratic_forms_eq_sum_embeddings D₀ y (ad D₀.L ℝ v *ᵥ s *ᵥ x - s *ᵥ z))
    (h : polynomial_level_ideal b D₀ y t P) : polynomial_level_ideal b D y' t' P' := fun W n w => by
  obtain ⟨_, ⟨u, rfl⟩, a1, a2, _, ⟨x, m, rfl⟩, a3, le_one_sub_inv_mul⟩ := h (W.map s.mulVecLin)
    (fun z => n ((Submodule.eq_bot_iff _).2 fun x o => by rw [← (h1 x (w x o).1).1, show s *ᵥ x = 0 from z.le ⟨x, o, rfl⟩, mulVec_zero]))
    (by rintro _ ⟨x, o, rfl⟩; exact ⟨(h1 x (w x o).1).2.1, (h1 x (w x o).1).2.2 (w x o).2⟩)
  simp only [mulVecLin_apply] at a1 a2 a3 le_one_sub_inv_mul
  refine ⟨π *ᵥ ad D₀.L ℝ y *ᵥ u, ⟨π *ᵥ u, by rw [mulVecLin_apply, mulVec_mulVec, h3, mulVec_mulVec]⟩,
    by rw [mulVec_mulVec _ t', h4, ← mulVec_mulVec, a1], (h5 _).trans a2, x, m, ((h1 x (w x m).1).1 ▸ h5 (s *ᵥ x) :).trans a3, fun z o => ?_⟩
  have := le_one_sub_inv_mul (s *ᵥ z) ⟨z, o, rfl⟩
  rwa [← abv_100, mulVec_sub, (h1 z (w z o).1).1, mulVec_mulVec _ π, mulVec_mulVec x, ← h2] at this

theorem differential_measure_condition_17 : differential_measure_condition_1 := fun D b y t l P α a c p h => by
  have i : Is D.L D.L α α⁻¹ := ⟨mul_nonsing_inv _ a.1, a.2⟩
  have e : ∀ A, α⁻¹ * (α * A) = A := fun A => by rw [← mul_assoc, i.e', one_mul]
  have q := fun u => i.quadratic_forms_eq_sum_embeddings (m := D.mem) (m' := D.mem) y u
  refine ⟨⟨fun z => p.1 ?_, by rw [mul_assoc, mul_assoc α P α⁻¹, e, mul_assoc, ← mul_assoc P, p.2.1], fun x => ?_⟩,
    trdeg_of_independent_coordinate_polynomials (fun x k => ⟨i.symm.matrix_evaluations_eq_on_domain x, ?_, fun z => ?_⟩) i.ad (i.h y).symm c (fun u => (q u).le) (fun _ _ _ => q _) h⟩
  · rw [← e P, ← mul_one (α * P), ← i.e', ← mul_assoc (α * P), z, zero_mul, mul_zero]
  · rw [← i.symm.matrix_evaluations_eq_on_domain x, i.ad]
    simp only [mul_assoc, e]
    rw [← mul_assoc P, p.2.2, mul_assoc]
  · conv_rhs => rw [← k, mulVec_mulVec, mul_assoc, e, ← mulVec_mulVec]
  · rwa [← i.symm.scaled_mul_mem_filtration, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose] at z

theorem uniform_points_polynomial_condition_1 : subfield_generation_condition := fun D₀ D ι N Y c y t₀ t P s₀ s₁ b m E _ E' ⟨p2, projection_eq_of_bracket_eq_zero, p1⟩ h => by
  obtain ⟨r, e, s, p, -, -, S, k⟩ := lifted_constraint_subspace s₀ s₁ b
  obtain ⟨r₀, f, q, f1, -⟩ := exists_hypersurface_presentation D₀
  obtain ⟨j, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun j => P * f j)
    (by rwa [← Finset.mul_sum, f1, mul_one])
  obtain ⟨a, u⟩ := (q j).2.2.2 P fun x => (p1 x).symm
  have u' : P * f j = f j := smul_right_injective _ (fun o : a = 0 => z (by rw [u, o, zero_smul]))
    (show a • (P * f j) = a • f j by rw [← mul_smul_comm, ← u, ← mul_assoc, projection_eq_of_bracket_eq_zero])
  obtain ⟨⟨i, g⟩⟩ := (Nat.card_ne_zero.1 (left_ne_zero_of_mul ((k _ (q j)).trans_ne (valuation_eq_uniformizer_pow_2 s₁).ne'))).1
  have exists_local_orthogonal_decomposition := zero_free_polydisc_iff_ring_bifiltration (S i)
  refine ⟨e i, ⟨(p i).2.2.1, (p i).2.1, fun x => ((p i).1 x).symm⟩, trdeg_of_independent_coordinate_polynomials (π := e i * exists_positive_trace_ratio ι) (s := s i) (fun x tez_100 =>
    ⟨by rw [mulVec_mulVec, (S i).zero_free_polydisc_iff_ring_bifiltration, tez_100], by rw [mulVec_mulVec, ← exists_local_orthogonal_decomposition, g, ← Matrix.mul_assoc, u'], fun twm_100 => ?_⟩) (S i).ad ?_ ?_
    (fun v => (MinimalPolynomial_2.quadratic_form_transform_eq (p i) (S i) y v).trans_le (MinimalPolynomial_2.quadratic_form_nonincreasing m (S i).pm.1 (S i).pm.2.1 v)) (fun v x w => ?_) h⟩
  · rw [dot_killing_mul_vec_eq_trace_2, ← tez_100, ← (S i).zero_free_polydisc_iff_ring_bifiltration, ← mulVec_mulVec, (S i).ad, ← Matrix.mul_assoc, trace_mul_comm] at twm_100
    have A := (S i).pm.1.ad (s i *ᵥ x)
    rw [mulVec_mulVec, exists_local_orthogonal_decomposition] at A
    exact (dot_killing_mul_vec_eq_trace_2 _ _).trans ((congrArg trace (congrArg₂ (· * ·) A A)).trans (by simpa only [Matrix.mul_assoc] using twm_100))
  · rw [← Matrix.mul_assoc, (p i).1, Matrix.mul_assoc, Matrix.mul_assoc, hom_intertwines_ad (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩]; rfl
  · change exists_positive_trace_ratio t * _ = _ * exists_positive_trace_ratio t₀
    rw [← Matrix.mul_assoc, ← commutes_of_sequence_commutes E' (p i).1, Matrix.mul_assoc, Matrix.mul_assoc, ← matrix_transform_mul_1, E, matrix_transform_mul_1]
  · rw [MinimalPolynomial_2.quadratic_form_transform_eq (p i) (S i), mulVec_sub, mulVec_mulVec _ (_ * _) (ad _ _ _), ← (S i).pm.1, ← mulVec_mulVec _ (ad _ _ _),
      mulVec_mulVec x (_ * _), mulVec_mulVec w, exists_local_orthogonal_decomposition]

end PolynomialMethods.weighted_residue_bound.PolynomialMatrix
