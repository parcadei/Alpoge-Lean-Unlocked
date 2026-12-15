import P.ReductionBounds_M55320
import P.TransferInvariantValuationPredicate_M34189
import P.BilinearZeroAndSelf_M19667

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix finite_scale_index.L LieModule LieAlgebra
open finite_scale_index Polynomial
theorem number_field_matrix_dimension_bound (D : IsHypersurfacePresentation) (hS : W.valuative_differential_condition D) : PolynomialMethods.number_field_polynomial_bound.finite_matrix_family_8 D (2 * D.n ^ 2 + 1) := by
  intro y U t E x 𝔱 δ hT
  obtain ⟨⟨hadm, center_eq_comap_1, h_arg_12750⟩, ⟨hhom, ⟨N, h_loc_24907, h_exists_127⟩, hsep, hreg⟩, -⟩ := hT
  have hn : 0 < D.n := Nat.pos_of_ne_zero fun h => hS.1 (funext fun i => absurd i.2 (by omega))
  have hk : (scaled_mul_mem_filtration D.L ℚ).det ≠ 0 := killing_det_ne_zero D.mem
  have det_ne_zero_1 : (scaled_mul_mem_filtration D.L ℂ).det ≠ 0 := killing_det_ne_zero D.mem
  obtain ⟨lie_103, dif_105, A, -, hA, -⟩ := h_exists_127
  have hs : FinitelyGeneratedRelAlgClosedBase.RationalBoxApproximation D.L δ 𝔱 := ⟨hk, hhom.1, dif_105, h_arg_12750, center_eq_comap_1, hsep, hreg, hn⟩
  have hxp : x ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ hadm.1
  have hfix := FinitelyGeneratedRelAlgClosedBase.exists_base_coordinates_of_galois_stable_line h_arg_12750 hadm.2.2
  have hu : ∀ l ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, ‖l‖ = 1 := fun l hl => by
    obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := FinitelyGeneratedRelAlgClosedBase.exists_eigenvector_of_left_eigenmatrix δ hl
    exact FinitelyGeneratedRelAlgClosedBase.eigenvalue_norm_eq_one hs x hxp hfix height_cons_one_le_sum wed_100
  have hy : FinitelyGeneratedRelAlgClosedBase.IrreducibleChartCriterion D.L δ 𝔱 := ⟨hs, det_ne_zero_1, hu⟩
  obtain ⟨r, hr0, h_le_7653, h_loc_790⟩ := FinitelyGeneratedRelAlgClosedBase.exists_residue_specialization hA lie_103 hsep hn hu
  have exists_weighted_homogeneous_monic_relation : (minpoly ℚ δ).natDegree ≤ D.n := by
    have hd := minpoly.dvd ℚ δ (Matrix.aeval_self_charpoly δ)
    have := natDegree_le_of_dvd hd (Matrix.charpoly_monic δ).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have hK : ∀ μ ∈ FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ, μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
    fun μ h => FinitelyGeneratedRelAlgClosedBase.mem_adjoin_minpoly_roots μ h
  have hst : ∀ i, (FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ i)).map star =
      FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ (FinitelyGeneratedRelAlgClosedBase.polynomial_family_relation_of_det_bound δ i)) := by
    intro i
    rw [show (FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ i)).map star =
      (FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ i)).map (starRingAut : ℂ ≃+* ℂ) from rfl, FinitelyGeneratedRelAlgClosedBase.linearized_chart_projection_compatibility hs _ (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i),
      FinitelyGeneratedRelAlgClosedBase.lambda_paired_index_eq_star hy]
    rfl
  refine ⟨FinitelyGeneratedRelAlgClosedBase.R hy, N * r, ?_, ⟨⟨hadm, Nat.mul_pos lie_103 hr0, FinitelyGeneratedRelAlgClosedBase.smooth_mollifier_commutator_deriv_bound hy D.mem⟩, fun i => ?_, ?_⟩, exists_weighted_homogeneous_monic_relation, ?_⟩
  · have hr' : r ≤ (2 * N) ^ ((FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card * (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card) := by exact_mod_cast h_le_7653
    have hd : (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card ≤ D.n := by rw [FinitelyGeneratedRelAlgClosedBase.card_chart_eq_minpoly_degree δ hsep]; exact     exists_weighted_homogeneous_monic_relation
    have h2 : 2 * N ≤ (E + 2) ^ 2 := by nlinarith
    have h3 : (2 * N) ^ ((FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card * (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ).card) ≤ ((E + 2) ^ 2) ^ (D.n * D.n) :=
      le_trans (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_right (by positivity)           (Nat.mul_le_mul hd hd))
    calc N * r ≤ (E + 2) * ((E + 2) ^ 2) ^ (D.n * D.n) := Nat.mul_le_mul                  (by omega) (hr'.trans h3)
      _ = (E + 2) ^ (2 * D.n ^ 2 + 1) := by rw [← pow_mul, pow_succ'];                    ring_nf
  · refine ⟨FinitelyGeneratedRelAlgClosedBase.weighted_derivative_mem_adjoin _, fun p j => ?_, fun p j => FinitelyGeneratedRelAlgClosedBase.chart_coefficient_mem _ hK (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i) p j, fun j => FinitelyGeneratedRelAlgClosedBase.coordinate_mem_field _ hK i j, hst i,
      fun σ => ?_⟩
    · show IsIntegral ℤ ((((N * r : ℕ) : ℂ) • FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ i)) p j)
      rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
      have h_loc_11437 : IsIntegral ℤ (N : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (N : ℤ)))
      exact h_loc_11437.mul (h_loc_790 _ (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i) p j)
    · have hσ : σ (FinitelyGeneratedRelAlgClosedBase.lam δ i) ∈ FinitelyGeneratedRelAlgClosedBase.coordinate_degree_condition δ := by
        refine Finset.mem_erase.2 ⟨fun h => FinitelyGeneratedRelAlgClosedBase.lambda_ne_one_1 i (σ.injective (h.trans (map_one σ).symm)), ?_⟩
        exact FinitelyGeneratedRelAlgClosedBase.smul_mem_linearized_chart σ.toRingHom (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i)
      obtain ⟨j, hj⟩ := FinitelyGeneratedRelAlgClosedBase.exists_index_of_eigenvalue hσ
      refine ⟨j, ?_⟩
      show (FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ i)).map σ = FinitelyGeneratedRelAlgClosedBase.weighted_derivative_sequence (FinitelyGeneratedRelAlgClosedBase.bounded_polynomial_projection δ) (FinitelyGeneratedRelAlgClosedBase.map_aeval_eq_zero_of_ker_le δ) (FinitelyGeneratedRelAlgClosedBase.lam δ j)
      rw [FinitelyGeneratedRelAlgClosedBase.linearized_chart_projection_compatibility hs σ (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i), ← hj]
  · intro c a ha hz
    exact FinitelyGeneratedRelAlgClosedBase.transfer_invariant_valuation_predicate (FinitelyGeneratedRelAlgClosedBase.R hy) D.mem (fun i => FinitelyGeneratedRelAlgClosedBase.index_involution hy i) hst _ (fun i p j => FinitelyGeneratedRelAlgClosedBase.chart_coefficient_mem _ hK (FinitelyGeneratedRelAlgClosedBase.lam_mem_chart i) p j) c a ha hz
  · intro χ hχ
    rw [FinitelyGeneratedRelAlgClosedBase.minpoly_root_set_eq_chart, Finset.mem_coe] at hχ
    refine ⟨?_, hu χ hχ⟩
    rw [Nat.cast_mul, mul_comm (N : ℂ), mul_assoc]
    have hri : IsIntegral ℤ (r : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (r : ℤ)))
    exact hri.mul (FinitelyGeneratedRelAlgClosedBase.is_integral_of_root_integral_coeffs hA hχ)
end finite_scale_index.finitary_prime_condition
namespace finite_scale_index.finitary_prime_condition.Adj_101
open Matrix NumberField
open E (Equ_100)
open W (valuative_differential_condition bounded_presentation_embedding)
open polynomial_differentiation_condition_1 (com_124)
theorem number_field_matrix_estimate_6 (hA : SiegelGeometry.F.zilber_pink_height_bound_13) (hB : trace_decomposition_and_discriminant_integrality) : ∀ D, valuative_differential_condition D → ∀ f, ∃ c ≤ ((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 1) * (D.n * f + 1), PolynomialMethods.number_field_polynomial_bound.finite_matrix_transform_1 D f c := by
  classical
  refine fun D h_loc_14320 f => ⟨((scaled_mul_mem_filtration D.L ℤ).det.natAbs + 1) * (D.n * f + 1), le_rfl, fun F _ ε tr hf exists_matrix_lift_1 id ε0 hε sc => ?_⟩
  choose x hx using fun φ : F →+* ℂ => (hA F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ
  haveI : IsTotallyReal F := ⟨fun v => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun z =>
    (tr.2 _ (hx v.embedding z ▸ (tr.2 z z.2 _).1) (.refl ℂ)).2))⟩
  obtain ⟨ε, rfl⟩ : ∃ ε₀ : transform_compatible D.n F, ε₀.map (algebraMap F ℂ) = ε := ⟨of fun i j => ⟨_, exists_matrix_lift_1 i j⟩, rfl⟩
  obtain ⟨D₁, P, ι, m, O, X, ⟨s1, n1, eval_eq_zero_of_aeval_eq_zero_of_indep, dt, ci⟩, one, e1, e2, lie_hom_of_commutator, om, kl, exi_145⟩ := hB F D ε h_loc_14320
    (fun y => matrix_map_injective (algebraMap F ℂ) (by rw [local_number_field_estimate, local_number_field_estimate, valuation_bound_of_canonical_data, hε])) (matrix_map_injective (algebraMap F ℂ) (by rw [local_number_field_estimate, id])) (fun z => ε0 (by rw [z, local_matrix_mul_vec_mem]))
    fun Y y => by
      obtain ⟨z, e⟩ := sc _ (valuation_compatible_homogeneous (algebraMap F ℂ) y)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ε0
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
      rw [← local_number_field_estimate] at e
      have : algebraMap F ℂ ((ε * Y) i j / ε i j) = z := by
        rw [map_div₀]; exact (div_eq_iff hj).2 (congrFun (congrFun e i) j)
      exact ⟨(ε * Y) i j / ε i j, matrix_map_injective (algebraMap F ℂ) (e.trans (Matrix.ext fun a b => by
        rw [← this]; exact (map_mul (algebraMap F ℂ) _ _).symm))⟩
  have shifted_commutator_sandwich_eq_zero : (scaled_mul_mem_filtration D₁.L ℂ).det ≠ 0 := finite_scale_index.L.killing_det_ne_zero D₁.mem
  obtain ⟨J, h_loc_25182, h_loc_17283⟩ : ∃ J, matrix_defined_over_coordinates F J ∧ scaled_mul_mem_filtration D₁.L ℂ * J = (P.map (algebraMap F ℂ))ᵀ * scaled_mul_mem_filtration D.L ℂ :=
    ⟨((scaled_mul_mem_filtration D₁.L F)⁻¹ * (Pᵀ * scaled_mul_mem_filtration D.L F)).map (algebraMap F ℂ), fun i j => Subtype.prop _, by
      rw [← map_scaled_filtration (algebraMap F ℂ), ← local_number_field_estimate, mul_nonsing_inv_cancel_left _ _ (finite_scale_index.L.killing_det_ne_zero D₁.mem).isUnit, local_number_field_estimate, map_scaled_filtration]; rfl⟩
  have h_loc_9411 : matrix_defined_over_coordinates F (P.map (algebraMap F ℂ)) := fun i j => Subtype.prop _
  have S : ∑ σ ∈ Finset.univ.image x, (J * P.map (algebraMap F ℂ)).map σ = 1 := compressed_linear_combination shifted_commutator_sandwich_eq_zero <| by
    rw [Finset.sum_image fun a _ b _ e => RingHom.ext fun z => by rw [← hx, ← hx, e], mul_one, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) kl.symm
    rw [← map_scaled_filtration (x τ), ← local_number_field_estimate, ← Matrix.mul_assoc, h_loc_17283, ← map_scaled_filtration (algebraMap F ℂ), ← transpose_map, ← local_number_field_estimate, ← local_number_field_estimate]
    exact Matrix.ext fun i j => hx τ _
  have U (σ : InvariantTensorStabilizer) : ∃! τ, τ ∈ Finset.univ.image x ∧ characters_agree_on_domain F σ τ := ⟨x ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)),
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun z m => (hx ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)) ⟨z, m⟩).symm⟩, fun τ ⟨p, r⟩ => by
      obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 p
      exact congrArg x (RingHom.ext fun z => (hx φ z).symm.trans (r z z.2).symm)⟩
  have lift_residue_coordinates_2 : ∀ i k, IsIntegral ℤ ((discr F : ℂ) * (scaled_mul_mem_filtration D.L ℂ * P.map (algebraMap F ℂ)) i k) := fun i k => by
    rw [← map_scaled_filtration (algebraMap F ℂ), ← local_number_field_estimate, ← map_intCast (algebraMap F ℂ), map_apply, ← map_mul]
    exact (exi_145 i k).map (algebraMap F ℂ).toIntAlgHom
  have number_field_measure_constant (z) (m : z ∈ F) : ∃ ω ∈ exists_common_valuation_denominator D₁.L ℚ, P.map (algebraMap F ℂ) * com_124 ω = z • P.map (algebraMap F ℂ) :=
    (om ⟨z, m⟩).imp fun ω h => ⟨h.1, by
      rw [show com_124 ω = (ω.map (Rat.cast : ℚ → F)).map (algebraMap F ℂ) from Matrix.ext fun _ _ => (map_ratCast (algebraMap F ℂ) _).symm, ← local_number_field_estimate, h.2]; rfl⟩
  replace lie_hom_of_commutator := map_ad_intertwiner (algebraMap F ℂ) lie_hom_of_commutator
  replace e1 := (local_number_field_estimate (algebraMap F ℂ) _ _).symm.trans (congrArg (Matrix.map · (algebraMap F ℂ)) e1)
  replace e2 : P.map (algebraMap F ℂ) * finite_type_countable_fibre_relations ℂ ι = ε.map (algebraMap F ℂ) := by
    rw [← e2, local_number_field_estimate]; exact congrArg _ (Matrix.ext fun _ _ => (map_intCast (algebraMap F ℂ) _).symm)
  generalize P.map (algebraMap F ℂ) = J' at *
  generalize ε.map (algebraMap F ℂ) = ε' at *
  have map_mul_epsilon_eq : J * ε' = J := (integral_form_similarity_bound shifted_commutator_sandwich_eq_zero h_loc_17283 (A := 1) (A' := 1) (by rw [e1, Matrix.mul_one]) (by simp) (transpose_mul_eq_form_mul hε)).symm.trans J.one_mul
  have ja (y) : ad D₁.L ℂ y * J = J * ad D.L ℂ (J' *ᵥ y) := by
    simpa using integral_form_similarity_bound shifted_commutator_sandwich_eq_zero h_loc_17283 (lie_hom_of_commutator y) ((finite_scale_index.L.transpose_ad_mul_eq_neg_mul_ad y).trans (mul_neg _ _).symm) ((finite_scale_index.L.transpose_ad_mul_eq_neg_mul_ad _).trans (mul_neg _ _).symm)
  have or (σ : InvariantTensorStabilizer) (n : ¬ characters_agree_on_domain F σ (.refl ℂ)) : J' * J.map σ = 0 := by
    obtain ⟨z, n⟩ := not_forall.1 n
    obtain ⟨m, n⟩ := Classical.not_imp.1 n
    obtain ⟨ω, c, e⟩ := number_field_measure_constant z m
    have p : com_124 ω * J = z • J := by
      simpa using integral_form_similarity_bound shifted_commutator_sandwich_eq_zero h_loc_17283 (A := com_124 ω) (A' := com_124 ω) (B := z • 1) (B' := z • 1) (by simpa using e) (transpose_mul_eq_form_mul (valuation_compatible_homogeneous (Rat.castHom ℂ) c)) (by simp)
    have p' : com_124 ω * J.map σ = σ z • J.map σ := by
      rw [← complexify_map_aut σ, ← local_number_field_estimate, p]; exact Matrix.ext fun _ _ => map_mul σ _ _
    refine (smul_eq_zero_iff_right (sub_ne_zero.2 n)).1 ?_
    rw [sub_smul, ← Matrix.mul_smul, ← p', ← Matrix.mul_assoc, e, Matrix.smul_mul]; exact sub_self _
  have sec_103 : J' * J = ε' := by
    obtain ⟨τ, ⟨p, r⟩, u⟩ := U (.refl ℂ)
    have := congrArg (J' * · * finite_type_countable_fibre_relations ℂ ι) S
    simp only [Matrix.mul_sum, Matrix.mul_one] at this
    rw [Finset.sum_eq_single_of_mem τ p fun μ p' n => by
      rw [local_number_field_estimate, ← Matrix.mul_assoc, or μ fun e => n (u μ ⟨p', characters_agree_symm e⟩), Matrix.zero_mul], ← map_eq_of_agree_on_coordinates (matrix_condition_mul_3 h_loc_25182 h_loc_9411) r] at this
    change J' * (J * J') * _ = _ at this
    rwa [Matrix.mul_assoc, Matrix.mul_assoc, e2, map_mul_epsilon_eq] at this
  have eval_complexity_bound : J * J' ∈ exists_common_valuation_denominator D₁.L ℂ := fun y => by rw [Matrix.mul_assoc, lie_hom_of_commutator, ← Matrix.mul_assoc, ← ja, Matrix.mul_assoc]
  have tensor_valuation_bound : J * J' * J = J := by rw [Matrix.mul_assoc, sec_103, map_mul_epsilon_eq]
  have a1 (y) : J' * ad D₁.L ℂ (J *ᵥ y) = ad D.L ℂ y * J' := by rw [lie_hom_of_commutator, mulVec_mulVec, sec_103, transport_operator_add hε, hε, Matrix.mul_assoc, e1]
  have a2 (y) : ad D₁.L ℂ (J *ᵥ y) * J = J * ad D.L ℂ y := by rw [ja, mulVec_mulVec, sec_103, transport_operator_add hε, ← Matrix.mul_assoc, map_mul_epsilon_eq]
  have z0 (D : IsHypersurfacePresentation) : 0 < (scaled_mul_mem_filtration D.L ℤ).det.natAbs := Int.natAbs_pos.2 fun z => finite_scale_index.L.killing_det_ne_zero (R := ℚ) D.mem
    ((Int.cast_det (scaled_mul_mem_filtration D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  have p0 : 0 < (discr F).natAbs * (scaled_mul_mem_filtration D.L ℤ).det.natAbs := Nat.mul_pos (Int.natAbs_pos.2 (discr_ne_zero F)) (z0 D)
  replace n1 : D₁.n + 1 ≤ D.n * f + 1 := Nat.succ_le_succ (n1.trans (Nat.mul_le_mul_left _ (by convert hf)))
  refine ⟨D₁, (scaled_mul_mem_filtration D₁.L ℤ).det.natAbs * ((discr F).natAbs * (scaled_mul_mem_filtration D.L ℤ).det.natAbs),
    (Nat.le_succ _).trans (n1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))), (Nat.mul_le_mul_right _ dt).trans ?_,
    ⟨⟨ι, J, J', m, O, X, _, ⟨s1, Nat.mul_pos (z0 D₁) p0, ⟨eval_eq_zero_of_aeval_eq_zero_of_indep.1, eval_eq_zero_of_aeval_eq_zero_of_indep.2.1, eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1, eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.1, eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.1.trans
      (Int.ofNat_le.2 (Nat.le_mul_of_pos_right _ p0)), eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.2⟩, Int.natAbs_dvd_natAbs.1 (dvd_mul_right _ _), ci⟩, one,
      ⟨sec_103, map_mul_epsilon_eq, e1, by rw [Matrix.mul_assoc, e2, map_mul_epsilon_eq], eval_complexity_bound, fun ω c => ?_, fun y => ?_⟩, h_loc_25182, h_loc_9411,
      matrix_valuation_of_dvd ?_ (matrix_valuation_det_bound (L := D₁.L) (d := discr F) fun i j => ?_), matrix_valuation_of_dvd ?_ (matrix_valuation_det_bound lift_residue_coordinates_2), fun σ => ⟨or σ, U σ⟩, S⟩⟩⟩
  · rw [← pow_succ, pow_mul, pow_succ' _ (scaled_mul_mem_filtration D.L ℤ).det.natAbs]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_add_right _ 2) (Nat.lt_pow_self (by omega)).le) _).trans
      (Nat.pow_le_pow_right (by positivity) n1)
  · obtain ⟨z, e⟩ := sc (J' * ω * J) fun y => by
      rw [Matrix.mul_assoc, ← a2, ← Matrix.mul_assoc, Matrix.mul_assoc J', c, ← Matrix.mul_assoc, a1]
      simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1] at e
    refine ⟨z, ?_⟩
    conv_lhs => rw [← tensor_valuation_bound, ← Matrix.mul_assoc, denominator_matrices_commute D₁ c eval_complexity_bound, Matrix.mul_assoc J, Matrix.mul_assoc J, e, Matrix.mul_smul, map_mul_epsilon_eq]
  · rw [Matrix.mul_assoc, ← a1, ← Matrix.mul_assoc, ← transport_operator_add eval_complexity_bound, mulVec_mulVec, tensor_valuation_bound]
  · rw [Int.natAbs_mul, ← mul_assoc]; exact dvd_mul_right _ _
  · rw [h_loc_17283, ← finite_scale_index.L.scaled_mul_mem_filtration_transpose, ← transpose_mul]; exact lift_residue_coordinates_2 j i
  · rw [Int.natAbs_mul, mul_comm]; exact dvd_mul_left _ _
end finite_scale_index.finitary_prime_condition.Adj_101
