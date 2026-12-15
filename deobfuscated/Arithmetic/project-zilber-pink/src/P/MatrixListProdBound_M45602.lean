import P.ContDiffClmApplyOfContDiff_M70629
import P.FieldRangeLeOfRatiosGenerate_M97992
import P.ExistsEventualAffineExponent_M47473
import P.CoefficientBoundOfAlgebraicIndependenc_M48058
import P.ExistsIntertwiningCongruenceElement_M34576
import P.ExistsBoundedIndexSpanningFamily_M80325

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M.special_linear_polynomial_differential_condition
open finite_scale_index finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations Matrix PolynomialMethods.K PolynomialMethods.AckermannBounds_1 finite_scale_index.analytic_index_list_1.PeriodGrowthBounds
open integral_matrix_polynomial_bound (WeightedPullbackData Gal_100 pairing_condition_of_abs_det_le trdeg_of_independent_coordinate_polynomials)
open scoped Classical

theorem matrix_list_prod_bound {s : Sc} {n b i : ℕ} (w : List (transform_compatible n ℚ)) (h : ∀ α ∈ w, IteratedIdealBounds b α) [K.ScaleDominates s n i] [K.ScaleDominates s b i] [K.ScaleDominates s w.length i] : IteratedIdealBounds (s.arithmetic_function_family_of_intertwining (i + 7)) w.prod := by
  let A : transform_compatible n ℚ → transform_compatible n ℤ := fun α => if IteratedIdealBounds b α then of fun x y => ((b.factorial : ℚ) * α x y).num else 0
  have a : ∀ α, IteratedIdealBounds b α → pairing_condition_of_abs_det_le (A α) = (b.factorial : ℚ) • α := fun α u => Matrix.ext fun x y => by
    simp only [A, if_pos u]
    exact Rat.coe_int_num_of_den_eq_one (factorial_clears_denominator (u x y))
  have c := W.abs_entry_list_prod_le (A := A) (H := b.factorial * (b + 1)) (fun α x y => by
    by_cases u : IteratedIdealBounds b α
    · have e : (A α x y : ℚ) = b.factorial * α x y := congrFun (congrFun (a α u) x) y
      have := (box_parametrization_principle.arithmetic_valuation_condition_holds b _ (exists_bounded_annihilator_rat (u x y))).1
      rw [Complex.norm_ratCast] at this
      have : |α x y| ≤ b + 1 := by exact_mod_cast this
      have : |(A α x y : ℚ)| ≤ b.factorial * (b + 1) := by rw [e, abs_mul, Nat.abs_cast]; gcongr
      exact_mod_cast this
    · simp only [A, if_neg u]
      exact abs_zero.trans_le (by positivity)) w
  have e : ∀ w : List (transform_compatible n ℚ), (∀ α ∈ w, IteratedIdealBounds b α) → pairing_condition_of_abs_det_le (w.map A).prod = ((b.factorial ^ w.length : ℕ) : ℚ) • w.prod := fun w h => by
    induction w with
    | nil => simpa using det_bound_one
    | cons α w k =>
      rw [List.map_cons, List.prod_cons, List.prod_cons, coordinate_map_mul_vec, a α (h α List.mem_cons_self), k fun β u => h β (List.mem_cons_of_mem _ u),
        smul_mul_smul_comm, List.length_cons, pow_succ', Nat.cast_mul]
  intro x y
  have q : w.prod x y = ((w.map A).prod x y : ℚ) * (((b.factorial ^ w.length : ℕ) : ℤ) : ℚ)⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ (by positivity)).2 ((mul_comm _ _).trans (congrFun (congrFun (e w h) x) y).symm)
  have t := K.P.exists_rescaled_parameter_bounds (k := 2) (s.definable_vector_combination (i + 6))
  rw [q]
  refine is_dependent_over_set_mono_1 (dependent_mul (exists_int_eq_coordinate ((c x y).trans ?_) (by omega)) (dependent_inv (exists_int_eq_coordinate ?_ (by omega))) t) (s.optional_place_transition _ 4)
  · exact_mod_cast K.o097893 s ((n * (b.factorial * (b + 1)) + 1) ^ w.length) (i + 6)
  · exact (Nat.abs_cast _).trans_le (Int.ofNat_le.2 (K.o097893 s _ (i + 6)))

theorem subring_contains_differential_values (map_ring_bifiltration_exp_mul_exp : fib_100.binary_cubic_value_1) (partial_derivative_relations : ValuationLinearAlgebra.repeated_block_matrix) (exi_145 : number_field_valuation_bounds) {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (G : GradedFractionGenerators F) (ch : orbit_vanishing_of_bounded_words F) (galois_compatibility_of_surjective_hom : differential_integrality_condition_3 F S) (coordinate_bound_of_growth : parametrization_local_height_condition F) (tor : rational_box_arithmetic_condition F)
    (exists_uniform_correspondence_bound_1 : mul_pair_matrix_eq_mul_single F) (residue_approximation_of_discrete_norm : number_field_valuation_compatibility_1 F) (pow_100 : valuation_reduction_principle F) : scale_intermediate_field_valuation_condition (mem_succ_of_bounded_iteration F) S := by
  intro D M T o m R z 𝔱 ρ derivation_residue_set
  obtain ⟨sd, -, lv, ms, -⟩ := z.sz
  have B := sd.1
  have := G.exi_103 B
  have nR : D.n ≤ R := sd.2.1.1
  obtain ⟨x, base_bound_of_witness, xs⟩ := (galois_compatibility_of_surjective_hom R T D D o 1 M m z).2 _ (partial_derivative_relations D _ 𝔱 derivation_residue_set.1.1).1 sd.2.2
  rw [trace_one_ne_zero_of_finite_extension] at base_bound_of_witness
  refine ⟨x, base_bound_of_witness, sequence_index_bound.up xs (G.homogeneous_relation_matrix 1), fun d hypersurface_presentation_inr f fx dg h => ?_⟩
  obtain ⟨r, w, hr, -, eval_extra_variable_mul, t, u⟩ := parametrization_local_height_condition.ex coordinate_bound_of_growth (analytic_parametrization_and (tor D _ 𝔱 M R (RationalSymplecticTransport.definable_vector_combination derivation_residue_set sd) lv.1 lv.2.2) (eventually_after_finite_extension (exists_uniform_correspondence_bound_1 D 𝔱 ρ M R sd derivation_residue_set lv))) (F R)
  choose δ t using fun σ => t _ (valued_number_field_extension_property.X.scaled_denominators_of_embedding ρ σ)
  replace u : ∀ σ, δ σ ∈ ρ.H w.V r M σ := fun σ => by
    simpa using (u σ).2 w.lt 1 1 1 (δ σ) (Nat.coprime_one_left r) (weighted_pullback_self one_pos) (mul_one 1) (.one_left _) (by simpa using t σ)
  have norm_kronecker_eq_mul : ∀ g, g ∈ m.Γ ↔ ∃ γ ∈ D.norm_kronecker_eq_mul M, o.mat g = pairing_condition_of_abs_det_le γ.1 := fun g => by simpa using z.is.norm_kronecker_eq_mul g
  have exists_uniform_adjoint_residual_bound : ∀ g, o.mat g⁻¹ * o.mat g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  let E := {g | Commute (o.mat g) (pairing_condition_of_abs_det_le ρ.ω) ∧ IteratedIdealBounds (F (F (F (F R)))) (o.mat g) ∧ IteratedIdealBounds (F (F (F (F R)))) (o.mat g⁻¹)}
  have e1 : ∀ g, Commute (o.mat g) (pairing_condition_of_abs_det_le ρ.ω) → IteratedIdealBounds (F (F (F R))) (o.mat g) → g ∈ E := fun g c q =>
    ⟨c, sq_le_sq_add_error q, G.inst_matrix_inverse_regularity q (exists_uniform_adjoint_residual_bound g) ((Fintype.card_fin _).trans_le (by omega))⟩
  have e2 : ∀ γ ∈ D.norm_kronecker_eq_mul M, Adj_101 (F R) γ → ∀ g, o.mat g = pairing_condition_of_abs_det_le γ.1 → g ∈ E ∩ m.Γ := fun γ a c g e => ⟨e1 g (e ▸ (coordinate_map_mul_vec ..).symm.trans
    ((congrArg pairing_condition_of_abs_det_le (commute_of_commute_ad map_ring_bifiltration_exp_mul_exp lv.2.1 a ρ.exists_common_valuation_denominator.2.1)).trans (coordinate_map_mul_vec ..))) (e ▸ sq_le_sq_add_error fun i j => exists_int_eq_coordinate (c i j).1 (by omega)), (norm_kronecker_eq_mul g).2 ⟨γ, a, e⟩⟩
  have l : m.Γ ≤ .closure (E ∩ m.Γ) := fun g a => by
    obtain ⟨γ, a, e⟩ := (norm_kronecker_eq_mul g).1 a
    obtain ⟨g', a', e'⟩ : ∃ g' ∈ Subgroup.closure (E ∩ m.Γ), o.mat g' = pairing_condition_of_abs_det_le γ.1 := by
      have := ((pow_100 D R sd).2.2 M lv.1 lv.2.2).1 a
      clear a e
      induction this using Subgroup.closure_induction with
      | mem γ a => exact ((o.inj.2 _).2 ⟨1, IntegralValuations.P.exists_intertwining_congruence_element a.1⟩).imp fun g e => ⟨Subgroup.subset_closure (e2 γ a.1 a.2 g e), e⟩
      | one => exact ⟨1, one_mem _, (map_one _).trans det_bound_one.symm⟩
      | mul _ _ _ _ p q => exact p.elim fun a p => q.elim fun c q => ⟨_, mul_mem p.1 q.1, by rw [map_mul, p.2, q.2, ← coordinate_map_mul_vec]; rfl⟩
      | inv γ _ p => exact p.elim fun a p => ⟨_, inv_mem p.1, left_inv_eq_right_inv (p.2 ▸ exists_uniform_adjoint_residual_bound a) (by rw [← coordinate_map_mul_vec, γ.mul_inv, det_bound_one])⟩
    exact o.inj.1 (e'.trans e.symm) ▸ a'
  have z' := GeneratedFunctionAlgebra.up z (R' := F (F (F (F R))))
  have k := ch T m (F (F (F (F (F R))))) (integer_exponent_data.up ms.1) E x (sequence_index_bound.exists_intermediate_field_with_indep_generators xs) (e2 1 (one_mem _) (fun i j => by
      simp only [inv_one, Units.val_one, one_apply, and_self]; split_ifs <;> simp; omega) 1 ((map_one _).trans det_bound_one.symm)).1
    (fun g a => ⟨⟨(Commute.units_inv_left (u := o.mat.toHomUnits g) a.1 :), a.2.2, (inv_inv g).symm ▸ a.2.1⟩,
      (galois_compatibility_of_surjective_hom _ T D D o 1 M m z').1 D 1 M m g _ z' a.2.1 (by simp)⟩) l d (by omega) f fx dg fun w a c => h _ (by
      have : K.ScaleDominates (product_coordinate_model_of_automorphic_norm G B) D.n 6 := ⟨nR.trans ((product_coordinate_model_of_automorphic_norm G B).up (i := 0))⟩
      have : K.ScaleDominates (product_coordinate_model_of_automorphic_norm G B) (F (F (F (F R)))) 6 := ⟨(product_coordinate_model_of_automorphic_norm G B).up (i := 4)⟩
      have : K.ScaleDominates (product_coordinate_model_of_automorphic_norm G B) (w.map o.mat).length 6 := ⟨(List.length_map _).trans_le a⟩
      rw [map_list_prod]
      exact sq_le_sq_add_error (matrix_list_prod_bound (s := product_coordinate_model_of_automorphic_norm G B) _ (List.forall_mem_map.2 fun g e => (c g e).2.1)) (G.homogeneous_relation_matrix 13)) (by
      rw [map_list_prod]
      exact Commute.list_prod_left _ _ (List.forall_mem_map.2 fun g e => (c g e).1))
  have v : ∀ y, T.ev y f = 0 ↔ T.ev (o.sec (o.pr y)) f = 0 := fun y => by
    obtain ⟨s, e⟩ := MatrixDifferentiation_3.analytic_regularity_of_matrix_identities o y
    conv_lhs => rw [e, MatrixDifferentiation_3.coefficient_bound_of_algebraic_independence dg, mul_eq_zero, or_iff_right (pow_ne_zero _ s.ne_zero)]
  refine hypersurface_adjoint_relation fun y => (v y).2 (exi_145 D 𝔱 ρ M r w δ _ derivation_residue_set.1 lv.1 lv.2.1 hr t (MatrixDifferentiation_3.differentiable_sub_of_equal_dbar o dg) (fun τ a γ c => ?_) _ (MatrixDifferentiation_3.lie_action_mem o y))
  obtain ⟨g, a', rfl⟩ : ∃ g ∈ Subgroup.closure E, o.mat g = τ := by
    induction a using Submonoid.closure_induction with
    | mem _ a =>
      obtain ⟨σ, rfl⟩ := a
      obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨r, (u σ).1⟩
      refine ⟨g, Subgroup.subset_closure (e1 g ?_ ?_), e⟩ <;> rw [e]
      exacts [(u σ).2.2.1, residue_approximation_of_discrete_norm D _ 𝔱 (F (F R)) r w M _ _ (TorsionUniformization_1.up (RationalSymplecticTransport.definable_vector_combination derivation_residue_set sd)) hr eval_extra_variable_mul (u σ).1 (t σ)]
    | one => exact ⟨1, one_mem _, map_one _⟩
    | mul _ _ _ _ p q => exact p.elim fun a p => q.elim fun c q => ⟨_, mul_mem p.1 q.1, by rw [map_mul, p.2, q.2]⟩
  obtain ⟨g', e⟩ := (o.inj.2 _).2 ⟨1, IntegralValuations.P.exists_intertwining_congruence_element c⟩
  have := (v _).1 (k _ (mul_mem a' (Subgroup.closure_mono Set.inter_subset_left (l ((norm_kronecker_eq_mul g').2 ⟨γ, c, e⟩)))))
  rwa [mul_smul, o.eqv, o.eqv, base_bound_of_witness, e, matrix_action_eq_arithmetic_action_2] at this

end PolynomialMethods.M.special_linear_polynomial_differential_condition
