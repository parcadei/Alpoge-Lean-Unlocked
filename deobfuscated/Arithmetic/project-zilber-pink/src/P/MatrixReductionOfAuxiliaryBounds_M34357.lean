import P.UniformBoundOfProjectiveGenerators_M55092
import P.ExistsBoundedDegreeMap_M84066
import P.ValuationExtensionEstimate_M21490

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.NumberFieldPolynomials_5
open finite_scale_index Matrix Module NumberField L integral_polynomial_hypothesis indexed_polynomial_row.R
open indexed_polynomial_row (satisfies_hypersurface_equations)
open scoped IntermediateField
variable {D : IsHypersurfacePresentation} {ε : transform_compatible D.n ℂ} {R : ℕ} {z : ℂ}
theorem matrix_reduction_of_auxiliary_bounds (a : complex_coordinate_condition D.n ℂ) : a ∈ exists_uniform_bound_of_small_sq_integral ⊤ := mem_cell_iff_scaled_bounds.2 fun _ => trivial
theorem top_invariant_lie_subalgebra (D : IsHypersurfacePresentation) : InvariantLieSubalgebra D.L (exists_uniform_bound_of_small_sq_integral ⊤) := ⟨fun _ _ _ _ => matrix_reduction_of_auxiliary_bounds _, fun x h a _ => by
  rw [killing_pairing_ne_zero, dot_killing_mul_vec_eq_trace_2, (ext_iff_mulVec.2 fun b => by rw [ad_mul_vec_eq_neg_swap, zero_mulVec]; exact neg_eq_zero.2 (h b (matrix_reduction_of_auxiliary_bounds b)) : finite_scale_index.ad D.L ℂ x = 0), zero_mul,
    trace_zero], (invariant_lie_subalgebra_of_derivation (local_approximation_bound.bot_lie_subspace_properties (mem_connectedComponentIn D.mem)) bot_le).inv.imp fun _ h => ⟨h.1, fun _ _ => matrix_reduction_of_auxiliary_bounds _, h.2.2⟩⟩
theorem top_auxiliary_hypotheses (h : satisfies_hypersurface_equations D ε) : AuxiliaryHypotheses D.L (exists_uniform_bound_of_small_sq_integral ⊤) ε := by
  have i : ∀ a b, ε *ᵥ b = b → ε *ᵥ exists_integral_commutator_expansion D.L a b = exists_integral_commutator_expansion D.L a b := fun a b u => by rw [exists_integral_commutator_expansion, mulVec_mulVec, h.2.1, ← mulVec_mulVec, u]
  refine ⟨h.1, adjoint_iff_pairing_eq.1 (finitary_prime_condition.MatrixAction.transpose_form_eq_form_mul h.2.1), fun z => h.2.2.prop.1 (by rw [z]; simp), fun _ => matrix_reduction_of_auxiliary_bounds _, fun a _ => i a, fun W w x m u z b =>
    (h.2.2.le_of_le (y := W ⊓ LinearMap.range ε.mulVecLin) ⟨(Submodule.ne_bot_iff _).2 ⟨x, ⟨m, x, u⟩, z⟩, eq_top_iff.2 fun a _ =>
      B.mem_normalizer_iff_1.2 ?_⟩ inf_le_right ⟨b, rfl⟩).1⟩
  rintro _ ⟨v, c, rfl⟩
  have : ε *ᵥ ε *ᵥ c = ε *ᵥ c := by rw [mulVec_mulVec, h.1]
  exact ⟨w a (matrix_reduction_of_auxiliary_bounds a) _ v this, _, i a _ this⟩
theorem card_hypersurface_solutions_le {s : Finset (transform_compatible D.n ℂ)} (h : ∀ ε, ε ∈ s ↔ satisfies_hypersurface_equations D ε) : s.card ≤ D.n :=
  let ⟨_, a, b, _⟩ := (top_invariant_lie_subalgebra D).exists_approx_of_decomposition_invariant
  (Finset.card_le_card fun ε m => (b ε).2 (top_auxiliary_hypotheses ((h ε).1 m))).trans a
theorem det_matrix_valuation_condition (h : satisfies_hypersurface_equations D ε) : finitary_prime_condition.inv_smul_labelled_row_array (scaled_mul_mem_filtration D.L ℤ).det.natAbs ε := by
  simpa using finitary_prime_condition.subspace_weight.integral_invariant_subalgebra_bound (q := 1) (q' := 1) (N := 1) (finitary_prime_condition.subspace_weight.zero_free_of_weighted_irreducibility (finitary_prime_condition.subspace_weight.analytic_bound_of_valuation_estimates (top_auxiliary_hypotheses h) (top_invariant_lie_subalgebra D))) (top_auxiliary_hypotheses h) (top_invariant_lie_subalgebra D)
    ⟨one_pos, fun a => ⟨a, trivial, fun x _ => by simp⟩⟩ (fun a b => by
      rw [dot_killing_mul_vec_eq_trace_2, mul_assoc (finite_scale_index.ad _ _ _), finitary_prime_condition.MatrixAction.ad_mul_vec_of_commute h.2.1 b, mul_assoc ε, ← h.2.1, ← mul_assoc ε, h.1]) (one_mul _).dvd
theorem killing_det_nat_abs_pos (D : IsHypersurfacePresentation) : 0 < (scaled_mul_mem_filtration D.L ℤ).det.natAbs :=
  Int.natAbs_pos.2 fun z => killing_det_ne_zero (R := ℚ) D.mem ((Int.cast_det (scaled_mul_mem_filtration D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
theorem nat_abs_det_le_2 (h : ∀ i j k, (D.L.c i j k).natAbs ≤ R) :
    (scaled_mul_mem_filtration D.L ℤ).det.natAbs ≤ D.n.factorial * (D.n * (D.n * (R * R))) ^ D.n := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h i j k)
  have s : ∀ (f : Fin D.n → ℤ) (x : ℕ), (∀ i, |f i| ≤ x) → |∑ i, f i| ≤ (D.n * x : ℕ) := fun f x p =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp))
  have := det_le (A := scaled_mul_mem_filtration D.L ℤ) (abv := AbsoluteValue.abs) fun i j => s _ _ fun a => s _ (R * R) fun b =>
    (abs_mul _ _).trans_le ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))
  rw [AbsoluteValue.abs_apply, ← Int.natCast_natAbs, Fintype.card_fin, nsmul_eq_mul] at this
  exact_mod_cast this
variable (h : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval z P = 0)
include h
theorem exists_bounded_integral_multiple_1 : ∃ m : ℤ, ∃ c ≤ R * (R + 1), m ≠ 0 ∧ W.BoundedAlgebraicInteger c (m * z) := by
  obtain ⟨P, p0, -, pc, dependent_pair_germ_bound⟩ := h
  have b : ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ R + 1 := fun σ => by
    have := Polynomial.IsRoot.norm_lt_cauchyBound (a := σ z) ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℂ) Int.cast_injective).2 p0)
      ((Polynomial.eval_map_algebraMap P _).trans ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom z P).trans (by rw [dependent_pair_germ_bound, map_zero])))
    exact_mod_cast this.le.trans (add_le_add_left (b := _) (c := (R : NNReal)) ((div_le_self zero_le (by
      rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective, ← NNReal.coe_le_coe]
      simpa [Int.norm_eq_abs] using Int.cast_le (R := ℝ).2 (Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.2 p0)))).trans (Finset.sup_le fun i _ => by
        rw [Polynomial.coeff_map, ← NNReal.coe_le_coe]
        simpa [Int.norm_eq_abs] using Int.cast_le (R := ℝ).2 (pc i))) 1)
  refine ⟨P.leadingCoeff, _, le_rfl, Polynomial.leadingCoeff_ne_zero.2 p0, zsmul_eq_mul z _ ▸ isIntegral_leadingCoeff_smul P z dependent_pair_germ_bound, fun σ => ?_⟩
  rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast]
  refine (mul_le_mul (b := (R : ℝ)) (by exact_mod_cast pc _) (b σ) (norm_nonneg _) (by positivity)).trans (le_trans ?_ (Real.add_one_le_exp _))
  push_cast
  linarith
theorem exists_log_height_bound (h_loc_9632 : chart_index_and_discriminant_condition) : IsAlgebraic ℚ z ∧ finrank ℚ ℚ⟮z⟯ ≤ R ∧
    ∃ r : ℕ, 0 < r ∧ mem_and_fixed_by_compatible_automorphisms r (integral_polynomial_hypothesis.BoundedAnalyticChart ℚ⟮z⟯) ∧ Real.log r ≤ (2 * (R * (R * (R * (R + 1)) + R)) : ℕ) := by
  obtain ⟨m, c, cl, m0, hm⟩ := exists_bounded_integral_multiple_1 h
  obtain ⟨P, p0, pd, -, dependent_pair_germ_bound⟩ := h
  have q0 := (Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℚ) Int.cast_injective).2 p0
  have integral_matrix_cast_eq := (Polynomial.aeval_map_algebraMap ℚ z P).trans dependent_pair_germ_bound
  have a : IsAlgebraic ℚ z := ⟨_, q0, integral_matrix_cast_eq⟩
  have f := (IntermediateField.adjoin.finrank a.isIntegral).trans_le ((Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z integral_matrix_cast_eq) q0).trans
    (Polynomial.natDegree_map_le.trans pd))
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  have := IntermediateField.adjoin.finiteDimensional (K := ℚ) hm.1.tower_top
  have := B.exists_extension_matrix_data ℚ⟮m * z⟯
  have f' : (finrank ℚ ℚ⟮m * z⟯ : ℝ) ≤ R := by
    exact_mod_cast (IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem (intCast_mem _ m) (IntermediateField.mem_adjoin_simple_self ℚ z)))).trans f
  refine ⟨a, f, _, Int.natAbs_pos.2 (discr_ne_zero ℚ⟮m * z⟯), fun q O σ p n v i => B.bounded_analytic_chart_antitone (IntermediateField.adjoin_simple_le_iff.2 ?_)
    ((h_loc_9632 _).2 q O σ p n v i), ?_⟩
  · simpa [m0] using mul_mem (inv_mem (intCast_mem ℚ⟮m * z⟯ m)) (IntermediateField.mem_adjoin_simple_self ℚ (m * z))
  rw [Nat.cast_natAbs, Int.cast_abs]
  refine (E.bivariate_degree_condition.discriminant_le_factorial_bound (E.bivariate_degree_condition.valuation_extension_estimate (G := {m * z}) c.cast_nonneg fun x u => Set.mem_singleton_iff.1 u ▸ hm)).trans ?_
  have : (c : ℝ) ≤ R * (R + 1) := by exact_mod_cast cl
  push_cast
  gcongr
end PolynomialMethods.NumberFieldPolynomials_5
