import P.ModelLiftingPrinciples_M94494

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm w_arith.E.RationalUltrascale
open w_arith.G (FilteredNilpotentGenerators NormalizedWeightCoordinates)
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound list_prod_bound_map)

open PrimeListAlgorithms in
def lattice_pair_list_condition (T : FiniteVariableData) (s : Pri_101.RationalUltrascale) (m Q : ℕ) (J : ℝ) (𝒲 : List (BoundedLatticePairs (EtaleSolution T))) : Prop :=
  ∀ M : ℤ, M ≠ 0 → w_arith.derivation_finset_prod M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, w_arith.E.AdmissibleExponentData T Q J q y e →
    ∃ L : ValuedLatticeRealization T s m (fun v l => w_arith.derivation_finset_prod (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : PrimeLocalAnalysis.prime_measure_space_2 p) (ζ : number_field_zeta_condition.IndependentSum W T.n) (σ : ℝ)
          (E : G.NormalizedWeightCoordinates T.dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ Pri_101.BlockNormalForm ζ (σ ^ 2) ∧
          PrimeLocalAnalysis.siegel_uniformization_1 (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, w_arith.E.weighted_congruence_relation q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.local_prime_weight_3 T 𝒲 ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {T : FiniteVariableData} {s : Pri_101.RationalUltrascale} {m Q' : ℕ} {𝒲 : List (BoundedLatticePairs (PrimeListAlgorithms.EtaleSolution T))}

theorem prime_congruence_of_matrix_sum_bound (K : BlockMatrixModel d T.n) (hK : K.Std) (hT : PrimeListAlgorithms.CubicSplittingHeightData T s m) (hQ : K.Q = 100 * m ^ 3)
    (hQ' : K.Q ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.box_parametrization_principle (PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m)) (hsum : (𝒲.map matrix_list_prod_bound).sum ≤ 35 * m ^ 3) :
    lattice_pair_list_condition T s m Q' K.J 𝒲 := by
  have nnreal_estimate : prime_index_condition := model_lifting_principles_1.nnreal_estimate logarithmic_bound_data
  have measure_independence_eq : finite_prime_condition_6 := model_lifting_principles_1.measure_independence_eq logarithmic_bound_data nnreal_estimate
  have log_scale_condition : prime_finite_family_condition_1 := model_lifting_principles_1.log_scale_condition logarithmic_bound_data
  have real_identity : lie_representation_approximation_bounds := model_lifting_principles_1.real_identity logarithmic_bound_data nnreal_estimate
  have logarithmic_bound : finite_prime_family_condition_1 := model_lifting_principles_1.logarithmic_bound logarithmic_bound_data
  have log_estimate_4 : finite_prime_index_condition := model_lifting_principles_1.log_estimate_4 logarithmic_bound_data
  have finite_set_identity : finite_prime_condition_1 := model_lifting_principles_1.finite_set_identity logarithmic_bound_data log_estimate_4
  have finite_norm_bound_7 : finite_prime_projector_condition := model_lifting_principles_1.finite_norm_bound_7 logarithmic_bound_data
  have prime_weight_estimate_2 : finite_type_prime_condition := model_lifting_principles_1.prime_weight_estimate_2 logarithmic_bound_data measure_independence_eq log_scale_condition real_identity
  have upperBound : polynomial_parameter_bound := model_lifting_principles_1.upperBound logarithmic_bound_data
  have matrix_norm_cutoff : projector_finite_prime_condition := model_lifting_principles_1.matrix_norm_cutoff logarithmic_bound_data
  have finite_family_eq : scaled_rounding_of_valuative_rank_one_bounds := model_lifting_principles_1.finite_family_eq logarithmic_bound_data
  have finite_index_identity : valuation_adapted_coordinate_condition := model_lifting_principles_1.finite_index_identity logarithmic_bound_data finite_family_eq
  have finset_card_eq : finite_prime_family_condition_3 := model_lifting_principles_1.finset_card_eq logarithmic_bound_data finite_family_eq
  have fin_spec : prime_avoidance_and_weight_condition := model_lifting_principles_1.fin_spec logarithmic_bound_data finite_family_eq finset_card_eq
  have finset_identity_1 : finite_prime_family_condition_2 := model_lifting_principles_1.finset_identity_1 logarithmic_bound_data finite_family_eq measure_independence_eq
  have number_field_valuation_spec_1 : prime_cardinality_condition := model_lifting_principles_1.number_field_valuation_spec_1 logarithmic_bound_data finite_family_eq nnreal_estimate prime_weight_estimate_2
  have finset_spec_1 : finite_prime_bound := model_lifting_principles_1.finset_spec_1 logarithmic_bound_data finite_family_eq finite_norm_bound_7
  have number_field_prime_criterion_3 : prime_family_finiteness_condition := model_lifting_principles_1.number_field_prime_criterion_3 logarithmic_bound_data finite_family_eq finset_card_eq measure_independence_eq log_scale_condition real_identity finite_norm_bound_7 finset_spec_1
  have prime_measure_spec : finite_nilpotence_condition := model_lifting_principles_1.prime_measure_spec logarithmic_bound_data finite_family_eq finite_index_identity log_scale_condition
  have nnreal_log_spec : finite_prime_condition_11 := model_lifting_principles_1.nnreal_log_spec logarithmic_bound_data number_field_prime_criterion_3
  have nnreal_log_bound : finite_type_prime_condition_1 := model_lifting_principles_1.nnreal_log_bound logarithmic_bound_data nnreal_estimate number_field_prime_criterion_3 prime_measure_spec nnreal_log_spec
  have real_log_identity_1 : prime_counting_hypothesis := model_lifting_principles_1.real_log_identity_1 logarithmic_bound_data finite_family_eq finset_card_eq fin_spec measure_independence_eq log_scale_condition real_identity
  have number_field_norm_bound_2 : finite_prime_family_estimate_1 := model_lifting_principles_1.number_field_norm_bound_2 logarithmic_bound_data finite_family_eq finite_index_identity logarithmic_bound number_field_prime_criterion_3
  have nnreal_log_estimate : prime_family_condition := model_lifting_principles_1.nnreal_log_estimate logarithmic_bound_data finite_family_eq finset_card_eq measure_independence_eq log_scale_condition real_identity
  have finite_family_bound_11 : prime_average_bound := model_lifting_principles_1.finite_family_bound_11 logarithmic_bound_data finite_family_eq measure_independence_eq log_scale_condition real_identity log_estimate_4
  have prime_cardinality_bound_1 : prime_density_hypothesis := model_lifting_principles_1.prime_cardinality_bound_1 logarithmic_bound_data finite_family_eq finite_index_identity logarithmic_bound
  have logarithmic_comparison : nonempty_weighted_representative_family := model_lifting_principles_1.logarithmic_comparison logarithmic_bound_data
  have residue_identity_1 : arithmetic_matrix_specialization_condition := model_lifting_principles_1.residue_identity_1 logarithmic_bound_data
  have prime_residue_identity : place_system_condition_under_eval := model_lifting_principles_1.prime_residue_identity logarithmic_bound_data residue_identity_1
  have nnreal_real_spec : arithmetic_matrix_rank_condition := model_lifting_principles_1.nnreal_real_spec logarithmic_bound_data finite_family_eq finset_card_eq nnreal_estimate measure_independence_eq log_scale_condition real_identity
  have nnreal_coe_relation : arithmetic_matrix_lifting_condition := model_lifting_principles_1.nnreal_coe_relation logarithmic_bound_data nnreal_estimate measure_independence_eq
  have finite_nnreal_bound : arithmetic_matrix_periodicity := model_lifting_principles_1.finite_nnreal_bound logarithmic_bound_data finite_family_eq finset_card_eq measure_independence_eq log_scale_condition real_identity nnreal_estimate nnreal_coe_relation
  have residue_finset_identity : arithmetic_matrix_condition_7 := model_lifting_principles_1.residue_finset_identity logarithmic_bound_data finset_card_eq nnreal_estimate residue_identity_1
  have prime_finset_spec : number_field_matrix_specialization_condition := model_lifting_principles_1.prime_finset_spec logarithmic_bound_data
  have nat_bound_1 : specialization_number_field_matrix_condition := model_lifting_principles_1.nat_bound_1 logarithmic_bound_data finite_family_eq log_scale_condition prime_finset_spec
  have number_field_card_bound_1 : arithmetic_matrix_condition_2 := model_lifting_principles_1.number_field_card_bound_1 logarithmic_bound_data measure_independence_eq finite_set_identity residue_finset_identity prime_finset_spec
  have real_bound_identity : arithmetic_matrix_condition_1 := model_lifting_principles_1.real_bound_identity logarithmic_bound_data prime_residue_identity nat_bound_1 number_field_card_bound_1
  have log_bound_spec : arithmetic_matrix_reduction := model_lifting_principles_1.log_bound_spec logarithmic_bound_data nnreal_estimate measure_independence_eq real_bound_identity upperBound
  have corner : residue_specialization_field_condition := model_lifting_principles_1.corner logarithmic_bound_data finite_family_eq measure_independence_eq log_scale_condition real_identity
  have finite_nnreal_condition : arithmetic_matrix_bound_2 := model_lifting_principles_1.finite_nnreal_condition logarithmic_bound_data nnreal_estimate logarithmic_comparison real_bound_identity
  have prime_fintype_spec : arithmetic_matrix_comparison := model_lifting_principles_1.prime_fintype_spec logarithmic_bound_data nat_bound_1 number_field_card_bound_1
  have congruence : matrix_subgroup_condition := model_lifting_principles_1.congruence logarithmic_bound_data finite_family_eq finset_card_eq nnreal_estimate measure_independence_eq finite_set_identity nnreal_real_spec residue_finset_identity nat_bound_1 number_field_card_bound_1
  have liouville : Liouville := model_lifting_principles_1.liouville logarithmic_bound_data finite_family_eq measure_independence_eq finite_set_identity log_scale_condition real_identity matrix_norm_cutoff real_bound_identity log_bound_spec corner
  have reduction : ResidueFieldSpecialization := model_lifting_principles_1.reduction logarithmic_bound_data finite_family_eq log_scale_condition nat_bound_1 number_field_card_bound_1
  have natural_number_estimate_2 : number_field_matrix_condition_9 := model_lifting_principles_1.natural_number_estimate_2 logarithmic_bound_data
  have polynomial_parts : masked_coefficient_condition := model_lifting_principles_1.polynomial_parts logarithmic_bound_data
  have number_field_finset_spec : prime_bound_of_matrix_estimate := model_lifting_principles_1.number_field_finset_spec logarithmic_bound_data natural_number_estimate_2 polynomial_parts
  have h_loc_15081 : finite_prime_condition_2 := finite_prime_of_descent finite_family_eq finset_identity_1 number_field_valuation_spec_1 number_field_prime_criterion_3 nnreal_log_bound real_log_identity_1
    number_field_norm_bound_2 nnreal_log_estimate finite_family_bound_11 prime_cardinality_bound_1
  have hN : K.ScaleSeparationBounds_1 := hK.num
  obtain ⟨h_loc_20222, hlen, -⟩ := natural_number_estimate_2 T K s m hT hQ
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have h := hT.index_mem
      rw [h0] at h
      norm_num at h
    · exact h0
  have h_loc_17958 : m ≤ K.Q := by
    rw [hQ]
    calc m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
      _ ≤ 100 * m ^ 3 := Nat.le_mul_of_pos_left _ (by norm_num)
  intro M hM mul_map_div_of_fixed
  have h_le_2281 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J) :=
    (abs_le_exp_of_log_bound mul_map_div_of_fixed).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_17958) hN.scale_j_pos.le))
  obtain ⟨a, haM, h_lt_44⟩ := h_loc_15081 K T.dep T.τ hK h_loc_20222 (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM h_le_2281
  refine ⟨a.q, a.q.2, haM, (hN.exists_group_factorization a.q a.mem).2, ?_⟩
  intro y e hy
  obtain ⟨hle, hadm, -, -⟩ := polynomial_parts T a Q' y e hN hQ' hy
  obtain ⟨V⟩ := finite_nnreal_bound a hK h_loc_20222
  have exists_bounded_automorphy_factor_1 : ∀ r ∈ T.rules, a.admissible_prime_weights r.ω := fun r hr =>
    h_lt_44 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left
  obtain ⟨L, hL⟩ := number_field_finset_spec T a V s m Q' y e hN hT hQ hQ' hy exists_bounded_automorphy_factor_1 (finite_nnreal_condition a hN h_loc_20222 V)
    (prime_fintype_spec a hN h_loc_20222 V) (congruence a hK h_loc_20222 V) (liouville a hN h_loc_20222 V)
  refine ⟨L, ?_⟩
  let g : PrimeListAlgorithms.EtaleSolution T → G.WeightedResidueData T.dep (T.ι → ℤ) :=
    G.WeightedResidueData.map fun v : PrimeListAlgorithms.WittCoordinateLift T => auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e v.1
  have h_loc_2816 : ∀ x ∈ 𝒲.map (fun x => x.map g), x.box_parametrization_principle a.AffineRelationSystem := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact BoundedLatticePairs.box_parametrization_principle.is_homogeneous_bind_bihomogeneous (q := fun i => a.AffineRelationSystem (g i)) (fun i hi => (BoundedLatticePairs.atom_satisfies_iff _ _).2 hi)
      ((hw x₀ hx₀).mono fun i hi => ⟨hadm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have log_height_le_of_size_bound : ((𝒲.map fun x => x.map g).map matrix_list_prod_bound).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (matrix_list_prod_bound ∘ fun x : BoundedLatticePairs (PrimeListAlgorithms.EtaleSolution T) => x.map g) = matrix_list_prod_bound := funext fun x => list_prod_bound_map g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, h_loc_19122, h_loc_3991, h_loc_14038, E', hle_121, h_loc_10644⟩ :=
    reduction a hN h_loc_20222 V (𝒲.map fun x => x.map g) M h_loc_2816 log_height_le_of_size_bound hM h_le_2281
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  haveI : NeZero ((P : ℕ) ^ T.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hunit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) := by
    have hcop : Nat.Coprime (a.q : ℕ) ((P : ℕ) ^ T.n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes a.q.2 P.2).2 fun h => h_loc_3991 (Subtype.ext h.symm))
    exact (ZMod.isUnit_iff_coprime _ _).2 hcop
  have hσ := hN.sigma_bounds_in_terms_of_lambda
  refine ⟨(P : ℕ), inferInstance, inferInstance, A.res P, K.S.ζ' P, K.sig, shear_residue_pair a.q a.InvolutionPreservingRepresentation 0 E',
    ?_, ?_, (residue_identity_1 ((P : ℕ) ^ T.n) a.q a.InvolutionPreservingRepresentation 0 E' hunit).1 hle_121, ?_, ?_, ?_⟩
  · intro hdvd
    have hPp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 P.2
    rcases hPp.dvd_or_dvd hdvd with h | h
    · exact h_loc_3991 (Subtype.ext ((Nat.prime_dvd_prime_iff_eq P.2 a.q.2).1 (Int.natCast_dvd_natCast.1 h)))
    · exact h_loc_14038 h
  · rw [hN.sigma_sq_eq_kappa]
    exact K.S.exact P h_loc_19122
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast h_loc_17958
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.mul_pow_le_of_mul_le (i :=   1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.scale_product_le_lambda
    linarith [hσ.1, hN.re_quadratic_form_pos]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.one_le_signature.le (by linarith [hσ.2, hN.eventually_lambda_pos]) 3
      _ ≤ _ := (hN.exists_group_factorization P h_loc_19122).1
  · intro y' hy'
    have hfr : ∀ v, G.exists_fraction_of_adjoin_eq T.dep (fun l => ((y' v l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (shear_residue_pair a.q a.InvolutionPreservingRepresentation 0 E') =
        shear_residue_pair a.q a.InvolutionPreservingRepresentation (auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e v) E' := fun v =>
      (residue_identity_1 ((P : ℕ) ^ T.n) a.q a.InvolutionPreservingRepresentation (auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e v) E' hunit).2 _ fun l =>
        zmod_pow_mul_cancel (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have h_loc_16921 : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have h_loc_20933 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.prime_pow_pos 4) (by positivity), h_loc_16921]
      have finite_prime_condition_of_max_valuation_diff : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [finite_prime_condition_of_max_valuation_diff]
      nlinarith [mul_le_mul_of_nonneg_left h_loc_20933 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    intro x hx
    have h1 := h_loc_10644 _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [list_prod_bound_map] at h1
    have h2 : (x.map g).eval (fun i => a.specializes_of_normalized_monomials i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.WeightedResidueData.map fun v : PrimeListAlgorithms.WittCoordinateLift T => fun l => ((y' v.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n)))).eval
          (G.independent_residue_weight (K.S.ζ' P) (shear_residue_pair a.q a.InvolutionPreservingRepresentation 0 E') K.sig) := by
      rw [BoundedLatticePairs.ring_expr_eval_map, BoundedLatticePairs.ring_expr_eval_map]
      congr 1
      funext i
      show (K.S.ζ' P (shear_residue_pair a.q a.InvolutionPreservingRepresentation (auxiliary_variable_polynomial_transform a.q a.InvolutionPreservingRepresentation y e i.y.1) E') (G.wt T.dep i.s i.t)).step (i.β * K.sig) =
        (K.S.ζ' P (G.exists_fraction_of_adjoin_eq T.dep (fun l => ((y' i.y.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (shear_residue_pair a.q a.InvolutionPreservingRepresentation 0 E'))
          (G.wt T.dep i.s i.t)).step (i.β * K.sig)
      rw [hfr]
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb

theorem backward_orbit_bound_of_splitting {S : ThresholdIndexedPath d T.n} {b C : ℕ} {J t : ℝ} (pre : FermionicVacuumRelations S b C J t (100 * m ^ 3))
    (hT : PrimeListAlgorithms.CubicSplittingHeightData T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.box_parametrization_principle (PrimeListAlgorithms.EtaleSolution.AffineRelationSystem T m))
    (hsum : (𝒲.map matrix_list_prod_bound).sum ≤ 35 * m ^ 3) : lattice_pair_list_condition T s m Q' J 𝒲 :=
  have absolute_value_extension_estimate : block_model_weight_bound := model_lifting_principles_1.log_exp_identity logarithmic_bound_data
  have scale_separation_estimates_1 : scale_separation_for_quotient_block := model_lifting_principles_1.log_condition_1 logarithmic_bound_data absolute_value_extension_estimate
  prime_congruence_of_matrix_sum_bound (block_model_of_quotient S b J t (100 * m ^ 3)) ⟨scale_separation_estimates_1 _ _ _ _ _ _ pre, model_lifting_principles_1.log_condition logarithmic_bound_data absolute_value_extension_estimate scale_separation_estimates_1 _ _ _ _ _ _ pre,
    model_lifting_principles_1.log_comparison logarithmic_bound_data absolute_value_extension_estimate scale_separation_estimates_1 _ _ _ _ _ _ pre, model_lifting_principles_1.log_estimate_3 logarithmic_bound_data absolute_value_extension_estimate scale_separation_estimates_1 _ _ _ _ _ _ pre⟩
    hT rfl tol hw hsum

end w_arith.PrimeSumEstimates
