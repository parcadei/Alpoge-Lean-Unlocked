module
public import P.FieldRangeLeOfRatiosGenerate_M31020
public import P.FactorialBoundUniformization_M57454
public import P.PairingResidueWeights_M05742
public import P.DenMulMatrixEqOne_M29024
public import P.LieEquationsUniformization_M95453

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale.PrimeLinearIndependence
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

variable {γ : ℝ → ℝ≥0}

omit [W.IsDense] in
private theorem exists_unit_smul_mod_prime {c c' : weighted_polynomial_submodule_of_lattice_pairs p 0} (hc : matrix_absolute_value_condition_1 c) (hc' : matrix_absolute_value_condition_1 c')
    (h : ¬ LinearIndependent (ZMod p) ![reduce_finsupp_mod_prime c, reduce_finsupp_mod_prime c']) :
    ∃ β : (ZMod (p ^ (0 + 1)))ˣ, c' = (β : ZMod (p ^ (0 + 1))) • c := by
  have hx := primitive_iff_reduction_ne_zero.1 hc
  have hy := primitive_iff_reduction_ne_zero.1 hc'
  rw [LinearIndependent.pair_iff] at h
  push Not at h
  obtain ⟨s, t, hst, eva_108⟩ := h
  have ht : t ≠ 0 := by
    intro ht
    subst ht
    have hs : s ≠ 0 := fun h => eva_108 h rfl
    simp only [_root_.zero_smul, add_zero] at hst
    exact hx ((smul_eq_zero.1 hst).resolve_left hs)
  set b : ZMod p := -s / t with hb
  have hyb : reduce_finsupp_mod_prime c' = b • reduce_finsupp_mod_prime c := by
    have : t • reduce_finsupp_mod_prime c' = -(s • reduce_finsupp_mod_prime c) := eq_neg_of_add_eq_zero_right hst
    rw [hb, div_eq_mul_inv, mul_comm, mul_smul, neg_smul, ← this, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by
    intro h0
    rw [h0, _root_.zero_smul] at hyb
    exact hy hyb
  have hbij := residue_digits_bijective (p := p) (0 + 1)
  obtain ⟨h_ne_zero_720, h_ne_zero_1056⟩ := hbij.2 fun _ => b
  have hd : admissible_ray_of_local_bounds p 0 h_ne_zero_720 = b := congrFun h_ne_zero_1056 0
  have hinj : ∀ x y : ZMod (p ^ (0 + 1)), admissible_ray_of_local_bounds p 0 x = admissible_ray_of_local_bounds p 0 y → x = y := by
    intro x y hxy
    refine hbij.1 (funext fun i => ?_)
    have : i = 0 := Fin.ext (by omega)
    subst this
    exact hxy
  have hu : IsUnit h_ne_zero_720 := (is_unit_iff_reduction_ne_zero (p := p) (n := 0) h_ne_zero_720).2 (by rw [hd]; exact analytic_polynomial_condition_of_special_linear)
  refine ⟨hu.unit, ?_⟩
  ext l
  apply hinj
  have e1 := congrArg (fun v => v l) hyb
  simp only [reduce_finsupp_mod_prime, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul] at e1
  rw [e1, IsUnit.unit_spec, Finsupp.smul_apply, smul_eq_mul, residue_zero_mul, hd]

omit [W.IsDense] in
private theorem valuation_families_independent {c c' : weighted_polynomial_submodule_of_lattice_pairs p 0} (h : LinearIndependent (ZMod p) ![reduce_finsupp_mod_prime c, reduce_finsupp_mod_prime c']) :
    Indep (exists_valuation_comparison_family ι c) (exists_valuation_comparison_family ι c') := by
  have hu := siegel_uniformization_of_reduction (p := p) (n := 0) (ι := ι) ![c, c'] (by
    convert h using 1
    funext i
    fin_cases i <;> rfl)
  have hu2 := FiniteMeasureModels.siegel_uniformization_comp_equiv hu (piFinTwoEquiv fun _ => ZMod (p ^ (0 + 1)))
  exact (uniform_pair_iff.1 hu2).2.2

omit [W.IsDense] in
private theorem pairing_nonnegative_profile {f : ℝ → ℝ≥0} (hf : InseparableResidueComparison p f) : pri_101 p f (nonnegative_profile p) = prime_profile_value p f := by
  unfold pri_101 prime_profile_value
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ ima_100 p
  · simp [nonnegative_profile, Set.indicator_of_mem hμ]
  · simp [nonnegative_profile, Set.indicator_of_notMem hμ, hf.2 μ hμ]

private theorem comparison_family_pairing_zero {c c' : weighted_polynomial_submodule_of_lattice_pairs p 0} (hc : matrix_absolute_value_condition_1 c) (hc' : matrix_absolute_value_condition_1 c') {f f' : ℝ → ℝ≥0} (hf : InseparableResidueComparison p f)
    (hf' : InseparableResidueComparison p f') (hff : pri_101 p f f' = 0) :
    matrix_family_bilinear_form (S.G f 1 1 (exists_valuation_comparison_family ι c)) (S.G f' 1 1 (exists_valuation_comparison_family ι c')) = 0 := by
  have hE : siegel_uniformization_1 (exists_valuation_comparison_family ι c) := uniformization_of_residue_condition hc
  have hle_121 : siegel_uniformization_1 (exists_valuation_comparison_family ι c') := uniformization_of_residue_condition hc'
  by_cases hli : LinearIndependent (ZMod p) ![reduce_finsupp_mod_prime c, reduce_finsupp_mod_prime c']
  · have hi := valuation_families_independent (ι := ι) hli
    have hx := (S.cone_additive_and_bounded (n := 1) hE).2 _ (Cone.gen (Or.inl ⟨f, 1, hf, le_rfl, rfl⟩))
    have hy := (S.cone_additive_and_bounded (n := 1) hle_121).2 _ (Cone.gen (Or.inl ⟨f', 1, hf', le_rfl, rfl⟩))
    exact bilinear_form_eq_zero_of_indep hi hx.1 hx.2 hy.2
  · obtain ⟨β, rfl⟩ := exists_unit_smul_mod_prime hc hc' hli
    have e : exists_valuation_comparison_family ι ((β : ZMod (p ^ (0 + 1))) • c) = fun ω => (β : ZMod (p ^ 1)) * exists_valuation_comparison_family ι c ω := gram_form_smul ι _ _
    rw [e, S.unit_mul_invariant hf' le_rfl β hE, S.gram f f' 1 1 1 _ hf hf' le_rfl le_rfl hE, hff, mul_zero]

private theorem valuation_comparison_comap {c c' : weighted_polynomial_submodule_of_lattice_pairs p 0} (hc : matrix_absolute_value_condition_1 c) (hc' : matrix_absolute_value_condition_1 c') {f : ℝ → ℝ≥0} (hf : InseparableResidueComparison p f) :
    0 ≤ matrix_family_bilinear_form (S.G f 1 1 (exists_valuation_comparison_family ι c)) (com_108 D 1 (exists_valuation_comparison_family ι c')) := by
  have hE : siegel_uniformization_1 (exists_valuation_comparison_family ι c) := uniformization_of_residue_condition hc
  have hle_121 : siegel_uniformization_1 (exists_valuation_comparison_family ι c') := uniformization_of_residue_condition hc'
  by_cases hli : LinearIndependent (ZMod p) ![reduce_finsupp_mod_prime c, reduce_finsupp_mod_prime c']
  · have hi := valuation_families_independent (ι := ι) hli
    have hx := (S.cone_additive_and_bounded (n := 1) hE).2 _ (Cone.gen (Or.inl ⟨f, 1, hf, le_rfl, rfl⟩))
    have hy := (S.cone_additive_and_bounded (n := 1) hle_121).2 _ (Cone.gen (Or.inr (Or.inl rfl)))
    exact (bilinear_form_eq_zero_of_indep hi hx.1 hx.2 hy.2).ge
  · obtain ⟨β, rfl⟩ := exists_unit_smul_mod_prime hc hc' hli
    have e : exists_valuation_comparison_family ι c = fun ω => ((β⁻¹ : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)) * exists_valuation_comparison_family ι ((β : ZMod (p ^ (0 + 1))) • c) ω := by
      funext ω
      have h0 := congrFun (gram_form_smul ι (β : ZMod (p ^ (0 + 1))) c) ω
      show gram_form_eq_quadratic_of_sum _ ι c ω = _ * gram_form_eq_quadratic_of_sum _ ι ((β : ZMod (p ^ (0 + 1))) • c) ω
      rw [h0, ← mul_assoc, Units.inv_mul, one_mul]
    rw [e, S.unit_mul_invariant hf le_rfl _ hle_121]
    have hK := (S.cone_additive_and_bounded (n := 1) hle_121).1
    have hGf : S.G f 1 1 (exists_valuation_comparison_family ι ((β : ZMod (p ^ (0 + 1))) • c)) ∈ {x | Cone (S.exists_finite_bihomogeneous_relations 1 (exists_valuation_comparison_family ι ((β : ZMod (p ^ (0 + 1))) • c))) x} :=
      Cone.gen (Or.inl ⟨f, 1, hf, le_rfl, rfl⟩)
    have continuous_matrix_eq : S.G (nonnegative_profile p) 1 1 (exists_valuation_comparison_family ι ((β : ZMod (p ^ (0 + 1))) • c)) ∈ {x | Cone (S.exists_finite_bihomogeneous_relations 1 (exists_valuation_comparison_family ι ((β : ZMod (p ^ (0 + 1))) • c))) x} :=
      Cone.gen (Or.inl ⟨nonnegative_profile p, 1, inseparable_residue_comparison, le_rfl, rfl⟩)
    have hR : com_108 D 1 (exists_valuation_comparison_family ι ((β : ZMod (p ^ (0 + 1))) • c)) ∈ {x | Cone (S.exists_finite_bihomogeneous_relations 1 (exists_valuation_comparison_family ι ((β : ZMod (p ^ (0 + 1))) • c))) x} :=
      Cone.gen (Or.inr (Or.inl rfl))
    have e2 := hK.add _ continuous_matrix_eq _ hR _ hGf
    rw [S.profile_sum_eq_valuation_matrix hle_121, matrix_family_pairing_comm, S.pairing_eq_index_mul hf le_rfl hle_121, S.gram f (nonnegative_profile p) 1 1 1 _ hf inseparable_residue_comparison le_rfl le_rfl hle_121,
      pairing_nonnegative_profile hf] at e2
    norm_num at e2
    linarith

private theorem low_profile_decomposition (h_loc_2816 : AffineRelationSystem p γ lam) (d : ℕ) :
    (prime_power_fiber_scaling_finset_sum (Finset.range d) fun l => S.co γ lam 1 (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p 0))) =
      S.irreducibility_scalar (lam • nonnegative_profile p - γ) ι (low p 0 d) ⊞₂ lam • prime_power_fiber_scaling_finset_sum (Finset.range d) fun l => com_108 D 1 (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p 0)) := by
  have hγ' : InseparableResidueComparison p (lam • nonnegative_profile p - γ) := (InseparableResidueComparison.smul inseparable_residue_comparison lam).fg_adjoin_and_is_transcendence_basis h_loc_2816.pf.1.1
  have hU : siegel_uniformization_1 fun ω (l : Fin d) => exists_valuation_comparison_family ι (lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p 0) ω := by
    have h := uniformization_of_basis_images (ι := ι) (1 : fib_100 p 0) d
    have e : (fun ω (l : Fin d) => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p 0) l) ω) =
        fun ω (l : Fin d) => exists_valuation_comparison_family ι (lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p 0) ω := by
      funext ω l
      rw [PrimeLinearIndependence_1.is_algebraic_of_polynomial_relation]
    rwa [e] at h
  obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ := S.exists_additive_pairing_cone_2 (E := fun (l : Fin d) => exists_valuation_comparison_family ι (lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p 0)) hU
  have int_109 : ∀ l ∈ Finset.range d, S.Z (lam • nonnegative_profile p - γ) 1 (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p 0)) ∈ ℒ := by
    intro l hl
    have hl' : l < d := Finset.mem_range.1 hl
    refine hmem ⟨l, hl'⟩ _ (Cone.gen ?_)
    left
    exact ⟨lam • nonnegative_profile p - γ, 1, hγ', le_rfl, (congrFun (S.diagonal_eq_partition (lam • nonnegative_profile p - γ) 1) _).symm⟩
  have hR : ∀ l ∈ Finset.range d, lam • com_108 D 1 (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p 0)) ∈ ℒ := by
    intro l hl
    have hl' : l < d := Finset.mem_range.1 hl
    refine hmem ⟨l, hl'⟩ _ (Cone.smul lam (Cone.gen ?_))
    right; left; rfl
  have e1 : (prime_power_fiber_scaling_finset_sum (Finset.range d) fun l => S.co γ lam 1 (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p 0))) =
      prime_power_fiber_scaling_finset_sum (Finset.range d) fun l =>
        S.Z (lam • nonnegative_profile p - γ) 1 (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p 0)) ⊞₂ lam • com_108 D 1 (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p 0)) := rfl
  rw [e1, h_arg_13434.pair_finset_sum int_109 hR, smul_finset_sum_character, Ari_102.Pri_101.PrimeMass_5.scalar_low_eq_sum S hγ' d]
  congr 1
  refine finset_sum_character_congr_1 fun l _ => ?_
  exact (congrFun (S.diagonal_eq_partition (lam • nonnegative_profile p - γ) 1) _).symm

omit [Fact p.Prime] in
private theorem zero_mem_low {l d : ℕ} (h : l < d) : (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p 0) ∈ Ari_102.Pri_101.low p 0 d :=
  Finsupp.single_mem_supported _ _ h

private theorem weighted_integer_admissible (l : ℕ) : matrix_absolute_value_condition_1 (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p 0) := by
  rw [primitive_iff_reduction_ne_zero]
  intro h
  have h1 := congrArg (fun b => b l) h
  simp [reduce_finsupp_mod_prime, admissible_ray_of_local_bounds] at h1

private def weighted_basis_element_1 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : weighted_polynomial_submodule_of_lattice_pairs p 0 :=
  ∑ l : Fin (r + 1), (scalar_step_matrix r (v : ZMod (p ^ (0 + 1))) α l) • (lie_preservation_equations (l : ℕ) : weighted_polynomial_submodule_of_lattice_pairs p 0)

omit [Fact p.Prime] in
private theorem weighted_basis_element_apply (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : (weighted_basis_element_1 (p := p) r v α) (α : ℕ) = 1 := by
  unfold weighted_basis_element_1
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [scalar_step_matrix]
  · intro l _ hl
    have : (l : ℕ) ≠ α := fun h => hl (Fin.ext h)
    simp [this]
  · simp

private theorem weighted_basis_absolute_value (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : matrix_absolute_value_condition_1 (weighted_basis_element_1 (p := p) r v α) := by
  rw [primitive_iff_reduction_ne_zero]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [reduce_finsupp_mod_prime, Finsupp.mapRange_apply, weighted_basis_element_apply, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [admissible_ray_of_local_bounds] at h1

omit [Fact p.Prime] in
private theorem weighted_basis_element_eq (r : ℕ) (v : ℤ) (α : Fin (r + 1)) :
    weighted_basis_element_1 (p := p) r v α ∈ Ari_102.Pri_101.low p 0 (r + 1) := by
  unfold weighted_basis_element_1
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (zero_mem_low l.2)

omit [Fact p.Prime] in
private theorem factorial_weighted_basis_comparison (v : ℤ) (α : Fin (r + 1)) :
    (fun ω => exists_unique_power_series_lift (v : ZMod (p ^ 1)) (sum_sq_norm_inner_matrix_mul_vec_eq ι r ω) α) = exists_valuation_comparison_family ι (weighted_basis_element_1 (p := p) r v α) := by
  funext ω
  unfold weighted_basis_element_1 exists_valuation_comparison_family
  rw [PrimeMeasureTheory_1.transpose_mul_block_diagonal]
  simp [polynomial_expression_bound_map_of_monomials, exists_unique_power_series_lift, Matrix.mulVec, dotProduct, PrimeUltrascale.sum_sq_norm_inner_matrix_mul_vec_eq]

omit [W.IsDense] in
private theorem sum_filtration_increments_one {b : ℕ → ℝ → ℝ≥0} (hb : com_125.nonnegative_function_family_bound 1 b) (E : characteristic_locus → ZMod (p ^ 1)) :
    com_125.sum_filtration_increments S 1 b E = S.G (com_125.mat_100 p (b 0)) 1 1 E := by
  unfold com_125.sum_filtration_increments
  rw [Finset.range_one, finset_sum_character_singleton]
  have h1 : b 1 = 0 := hb.2.2.2 1 le_rfl
  simp [h1]

omit [W.IsDense] in
private theorem exists_residue_weight_permutation {a : SignOrderData r} (ha : sign_order_condition_1 1 a) (w : marked_geometric_fiber) :
    ∃ (c : Fin (r + 1) → weighted_polynomial_submodule_of_lattice_pairs p 0) (σ : Fin (r + 1) → Fin (r + 1)), (∀ α, matrix_absolute_value_condition_1 (c α)) ∧
      (∀ α, c α ∈ low p 0 (r + 1)) ∧ Function.Bijective σ ∧
      optional_residue_weight S 1 a (sum_sq_norm_inner_matrix_mul_vec_eq ι r) w = prime_power_fiber_scaling_finset_sum Finset.univ fun α => S.G (com_125.mat_100 p (a (σ α) 0)) 1 1 (exists_valuation_comparison_family ι (c α)) := by
  cases w with
  | none =>
    refine ⟨fun α => lie_preservation_equations (α : ℕ), Fin.rev, fun α => weighted_integer_admissible α, fun α => zero_mem_low α.2,
      Fin.rev_bijective, ?_⟩
    show com_125.Cone.homogeneous_mem_span_of_degree_gt S 1 (a ∘ Fin.rev) (sum_sq_norm_inner_matrix_mul_vec_eq ι r) = _
    unfold com_125.Cone.homogeneous_mem_span_of_degree_gt
    congr 1
    funext α
    simp only [Function.comp_apply]
    rw [sum_filtration_increments_one S (ha (Fin.rev α))]
    rfl
  | some v =>
    refine ⟨weighted_basis_element_1 r v, id, weighted_basis_absolute_value r v, weighted_basis_element_eq r v, Function.bijective_id, ?_⟩
    show com_125.Cone.homogeneous_mem_span_of_degree_gt S 1 a (fun ω => exists_unique_power_series_lift (v : ZMod (p ^ 1)) (sum_sq_norm_inner_matrix_mul_vec_eq ι r ω)) = _
    unfold com_125.Cone.homogeneous_mem_span_of_degree_gt
    congr 1
    funext α
    rw [sum_filtration_increments_one S (ha α), factorial_weighted_basis_comparison v α]
    rfl

private theorem lie_equations_absolute_bound (l : ℕ) : matrix_absolute_value_condition_1 (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p 0) := by
  rw [primitive_iff_reduction_ne_zero]
  intro h
  have h1 := congrArg (fun b => b l) h
  simp [reduce_finsupp_mod_prime, admissible_ray_of_local_bounds] at h1

omit [Fact p.Prime] in
private theorem gluing_base_le_low {a : weighted_polynomial_submodule_of_lattice_pairs p 0} {d : ℕ} (ha : a ∈ Ari_102.Pri_101.low p 0 d) :
    Ari_102.Pri_101.homogeneous_gluing_base_change a 1 ≤ Ari_102.Pri_101.low p 0 d := by
  unfold Ari_102.Pri_101.homogeneous_gluing_base_change
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact Submodule.smul_mem _ _ ha

omit [W.IsDense] in
private theorem sum_bilinear_le_bilinear_sum {σ τ : Type} (s : Finset σ) (t : Finset τ) (u : σ → W.M.F) (v : τ → W.M.F) :
    ∑ i ∈ s, ∑ j ∈ t, matrix_family_bilinear_form (u i) (v j) ≤ matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum t v) := by
  calc ∑ i ∈ s, ∑ j ∈ t, matrix_family_bilinear_form (u i) (v j) ≤ ∑ i ∈ s, matrix_family_bilinear_form (u i) (prime_power_fiber_scaling_finset_sum t v) :=
        Finset.sum_le_sum fun i _ => Ari_102.PrimeLocalAnalysis.sum_bilinear_form_le (u i) t v
    _ = ∑ i ∈ s, matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum t v) (u i) := Finset.sum_congr rfl fun i _ => matrix_family_pairing_comm _ _
    _ ≤ matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum t v) (prime_power_fiber_scaling_finset_sum s u) := Ari_102.PrimeLocalAnalysis.sum_bilinear_form_le _ s u
    _ = matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum t v) := matrix_family_pairing_comm _ _

omit [W.IsDense] in
private theorem profile_pairing_eq_zero_of_disjoint {f g : ℝ → ℝ≥0} (hf : ∀ μ ∈ U, f μ = 0) (hg : ∀ μ ∉ U, g μ = 0) :
    pri_101 p f g = 0 := by
  have h : ∀ μ, ((f μ : ℝ) * (g μ : ℝ)) = 0 := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp [hf μ hμ]
    · simp [hg μ hμ]
  unfold pri_101
  simp [h]

omit [W.IsDense] in
private theorem pairing_sub_recursive_weight {f : ℝ → ℝ≥0} (hf : InseparableResidueComparison p f) (hfU : ∀ μ ∈ U, f μ = 0) :
    pri_101 p f (lam • nonnegative_profile p - recursive_weight_bound U) = lam * prime_profile_value p f := by
  have h : ∀ μ, ((f μ : ℝ) * ((lam • nonnegative_profile p - recursive_weight_bound U) μ : ℝ)) = (lam : ℝ) * (f μ : ℝ) := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp [hfU μ hμ]
    · by_cases hI : μ ∈ ima_100 p
      · simp [recursive_weight_bound, Set.indicator_of_notMem hμ, nonnegative_profile, Set.indicator_of_mem hI, mul_comm]
      · simp [hf.2 μ hI]
  unfold pri_101 prime_profile_value
  simp_rw [h]
  exact integral_const_mul _ _

private theorem optional_residue_weight_pairing (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p)
    {a : SignOrderData r} (ha : sign_order_condition_1 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w u : marked_geometric_fiber) :
    0 ≤ matrix_family_bilinear_form (optional_residue_weight S 1 a (sum_sq_norm_inner_matrix_mul_vec_eq ι r) w) (optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (sum_sq_norm_inner_matrix_mul_vec_eq ι r) u) := by
  have hUT : sign_order_condition_1 1 (sign_order_data r 1 (recursive_weight_bound U)) := sign_order_of_open hW hUo hUI
  obtain ⟨c, σ, hc, -, -, hz⟩ := exists_residue_weight_permutation S (ι := ι) ha w
  obtain ⟨c', σ', hc', -, -, hT⟩ := exists_residue_weight_permutation S (ι := ι) hUT u
  rw [hz, hT]
  refine le_trans (le_of_eq ?_) (sum_bilinear_le_bilinear_sum _ _ _ _)
  refine (Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_).symm
  refine comparison_family_pairing_zero S (hc α) (hc' β) (com_125.Cone.residue_comparison_of_bound (ha _) 0) (com_125.Cone.residue_comparison_of_bound (hUT _) 0)
    (profile_pairing_eq_zero_of_disjoint (U := U) (fun μ hμ => ?_) (fun μ hμ => ?_))
  · simp [com_125.mat_100, haU _ 0 μ hμ]
  · simp [com_125.mat_100, sign_order_zero_outside _ 0 μ hμ]

private theorem prime_model_comparison
    (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam) {a : SignOrderData r} (ha : sign_order_condition_1 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : marked_geometric_fiber) :
    0 ≤ matrix_family_bilinear_form (optional_residue_weight S 1 a (sum_sq_norm_inner_matrix_mul_vec_eq ι r) w) (S.prime_model_element (recursive_weight_bound U) lam ι 0 (r + 1)) := by
  obtain ⟨c, σ, hc, nonvanishing_on_closed_ball_of_frequently, hσ, hz⟩ := exists_residue_weight_permutation S (ι := ι) ha w
  have hneg := residue_pairing_base S ha (factorial_bound_uniformization (ι := ι)) w (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (0 + 1)) ι (r + 1)))
  have h_loc_19710 : (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (0 + 1)) ι (r + 1))).exi_106 W = finite_coordinate_element W (prime_measure_indices (p ^ (0 + 1)) ι (r + 1)) := by
    simp [FilteredNilpotentGenerators.exi_106, FilteredNilpotentGenerators.extract_weighted_indices]
  rw [h_loc_19710] at hneg
  set z := optional_residue_weight S 1 a (sum_sq_norm_inner_matrix_mul_vec_eq ι r) w with h_arg_1171
  have h_loc_709 : InseparableResidueComparison p (lam • nonnegative_profile p - recursive_weight_bound U) := InseparableResidueComparison.fg_adjoin_and_is_transcendence_basis (InseparableResidueComparison.smul (inseparable_residue_comparison (p := p)) lam) h_loc_2816.pf.1.1
  set R := prime_power_fiber_scaling_finset_sum (Finset.range (r + 1)) fun l => com_108 D 1 (exists_valuation_comparison_family ι (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p 0)) with h_loc_18331
  have hR : 0 ≤ matrix_family_bilinear_form z R := by
    rw [hz]
    refine le_trans (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun l _ => ?_) (sum_bilinear_le_bilinear_sum _ _ _ _)
    exact valuation_comparison_comap S (hc α) (lie_equations_absolute_bound l) (com_125.Cone.residue_comparison_of_bound (ha _) 0)
  set Z' := S.irreducibility_scalar (lam • nonnegative_profile p - recursive_weight_bound U) ι (low p 0 (r + 1)) with h_arg_8169
  have int_109 : (lam : ℝ) * sign_weight p 1 a ≤ matrix_family_bilinear_form z Z' := by
    rw [hz, matrix_family_pairing_comm]
    refine le_trans (le_of_eq ?_) (Ari_102.PrimeLocalAnalysis.sum_bilinear_form_le _ _ _)
    have e : ∀ α, matrix_family_bilinear_form Z' (S.G (com_125.mat_100 p (a (σ α) 0)) 1 1 (exists_valuation_comparison_family ι (c α))) =
        (lam : ℝ) * prime_profile_value p (com_125.mat_100 p (a (σ α) 0)) := by
      intro α
      have hf : InseparableResidueComparison p (com_125.mat_100 p (a (σ α) 0)) := com_125.Cone.residue_comparison_of_bound (ha (σ α)) 0
      rw [matrix_family_pairing_comm, ← S.gluing_component_eq_comparison hf (hc α) le_rfl, S.irreducibility_pairing_low hf h_loc_709 (gluing_base_le_low (nonvanishing_on_closed_ball_of_frequently α)),
        weighted_pair_bound_eq_level (hc α) le_rfl, pairing_sub_recursive_weight hf (fun μ hμ => by simp [com_125.mat_100, haU _ 0 μ hμ])]
      simp
    simp_rw [e, ← Finset.mul_sum]
    congr 1
    unfold sign_weight com_125.Cone.paired_integrals_eq_diagonal
    simp only [Finset.range_one, Finset.sum_singleton]
    exact (hσ.sum_comp fun i => prime_profile_value p (com_125.mat_100 p (a i 0))).symm
  have hsplit := low_profile_decomposition S (ι := ι) h_loc_2816 (r + 1)
  unfold DerivationEmbeddingInvariance.prime_model_element
  erw [hsplit]
  have h1 := pairing_box_add_of_opposite z (Z' ⊞₂ lam • R) (lam • finite_coordinate_element W (prime_measure_indices (p ^ (0 + 1)) ι (r + 1)))
  have h2 := pairing_box_add_of_opposite z Z' (lam • R)
  rw [matrix_family_bilinear_form_smul_right] at h1 h2
  have hl : (0 : ℝ) ≤ lam := NNReal.coe_nonneg _
  nlinarith [mul_nonneg hl hR, mul_nonneg hl (by linarith : (0:ℝ) ≤ matrix_family_bilinear_form z (finite_coordinate_element W (prime_measure_indices (p ^ (0 + 1)) ι (r + 1))) + sign_weight p 1 a)]

theorem optional_residue_pairing_nonneg (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam)
    {a : SignOrderData r} (ha : sign_order_condition_1 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w u : marked_geometric_fiber) :
    0 ≤ matrix_family_bilinear_form (optional_residue_weight S 1 a (sum_sq_norm_inner_matrix_mul_vec_eq ι r) w) (field_range_le_of_ratios_generate S U lam ι r u) := by
  have hT := optional_residue_weight_pairing S (ι := ι) hW hUo hUI ha haU w u
  have hV := prime_model_comparison S (ι := ι) h_loc_2816 ha haU w
  unfold field_range_le_of_ratios_generate
  refine le_trans ?_ (pairing_box_add_of_opposite _ _ _)
  rw [matrix_family_bilinear_form_smul_right]
  have : (0 : ℝ) ≤ (((r : ℝ≥0) / 2 : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  nlinarith

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale.PrimeLinearIndependence
