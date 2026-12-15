import P.IsTranscendenceBasisSumElim_M75183

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
open Matrix MvPolynomial finite_scale_index.L finite_scale_index.fib_100
variable {D : IsHypersurfacePresentation} {V : RootCorootAxioms D.n} {y : complex_coordinate_condition D.n ℝ}

theorem mem_span_of_bounded_multiple (o : D.lie_subspace_compatible V y) {N B : ℕ} (is_compatible_lie_extension : 0 < N) {v : transform_compatible D.n ℤ} (b : ∀ i j, |v i j| ≤ B)
    (h : ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ a) ∈ V ∧ ∀ x ∈ V, ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ a)) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x = 0) : finite_index_span_condition V B := fun a ha => by
  have e1 : (N : ℚ) • a = ∑ j, a j • (N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single j 1) :=
    ((congrArg ((N : ℚ) • ·) (pi_eq_sum_univ' a)).trans Finset.smul_sum).trans
      (Finset.sum_congr rfl fun j _ => by rw [residue_operator_single_one, smul_comm])
  have z := local_approximation_bound.eq_zero_of_residue_pairings o (sub_mem (V.smul_mem (N : ℚ) ha) (sum_mem fun j (_ : j ∈ Finset.univ) =>
    V.smul_mem (a j) (h (Pi.single j 1)).1)) fun x hx => by
      rw [e1, ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [← smul_sub, smul_dotProduct, (h _).2 x hx, smul_zero]
  rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne' : (N : ℚ) ≠ 0) a, sub_eq_zero.1 z]
  exact Submodule.smul_mem _ _ (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(h _).1, _, rfl, fun i => by
    rw [mulVec_single_one]; exact b i j⟩))

theorem exists_bounded_integral_vectors (number_field_property_of_siegel : hypersurface_size_condition_1) : ∃ c₁ c₂ : ℕ, ∀ (V : RootCorootAxioms D.n) y (B : ℕ), D.lie_subspace_compatible V y → finite_index_span_condition V B → ∃ (m : ℕ) (a : Fin m → complex_coordinate_condition D.n ℤ), m ≤ D.n ∧
    (∀ l, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a l) ∈ V ∧ (∀ i, |a l i| ≤ ((B + 3) ^ c₁ : ℕ)) ∧ ∃ G q μ, BoundedPolynomialMatrixData D (a l) (((B + 3) ^ c₁ + 2) ^ c₂) G q μ) ∧
    LinearIndependent ℚ (fun l => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a l)) ∧ V ≤ Submodule.span ℚ (Set.range fun l => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a l)) := by
  obtain ⟨c₁, h1⟩ := exists_bounded_coordinate_translates D
  obtain ⟨c₂, h2⟩ := number_field_property_of_siegel D
  refine ⟨c₁, c₂, fun V y B o sp => is_transcendence_basis_sum_elim (fun t => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t ∈ V ∧ (∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ)) ∧
    ∃ G q μ, BoundedPolynomialMatrixData D t (((B + 3) ^ c₁ + 2) ^ c₂) G q μ) fun x hx => by_contra fun n => ?_⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  have e : ∀ w, eval w (vanishing_of_homogeneous_saturation (0 : Unit → ℚ) (fun i _ => f fun j => if i = j then 1 else 0) (X ())) = f w := fun w => by
    rw [eval_affine_substitution_1, eval_X, zero_add, Finset.sum_apply]
    exact (f.pi_apply_eq_sum_univ w).symm
  obtain ⟨t, p, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := h1 V y B 1 _ o sp ((total_degree_transform_le_1 _ _ _).trans (totalDegree_X _).le) ⟨x, hx, (e x).trans_ne f1⟩
  have s : ∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ) := fun i => (transpose_mul_form_eq_form_mul i).trans_eq (by push_cast; ring)
  exact projection_eq_of_bracket_eq_zero ((e _).trans (f2.le (Submodule.mem_map_of_mem (Submodule.subset_span
    ⟨t, ⟨p2.1, s, (h2 p p1.1 t _ (p2.2 _ p2.1 (ad_mul_vec_self_1 _))).1 s⟩, rfl⟩))))

end finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
