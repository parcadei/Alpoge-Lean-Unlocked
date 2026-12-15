module
public import P.ExistsHomogeneousChartSystem_M74491
public import P.ExistsChartDenominatorOutsidePrime_M11417
public import P.DerivationNeZeroOfTranscendental_M98546
public import P.DerivationDimensionEq_M52652

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial

namespace ResidueFieldSpecialization

variable {k L : Type} [Field k] [Field L] [Algebra k L] {ι : Type} [Fintype ι] {x : L} {y : ι → L}

theorem specialization_of_separating_element [IsAlgClosed k] [Mie_100 k L] {analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type} [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
    [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility] {R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility} (hP : R.SeparatingIntegralElement x) {t : L} (ht : R.DegreePreservingParameter t) {n : ℕ}
    {a b : Fin n → L} (ha : ∀ i, a i ∈ valuation_subalgebra k t) (hb : ∀ i, b i ∈ valuation_subalgebra k t)
    (h_loc_11090 : ∀ i, a i ∈ R.W) (h_loc_25122 : ∀ i, b i ∈ R.W) {Q : PadicComplexValuation analytic_growth_bound_of_local_estimates ArithmeticCompatibility} (hQ : Q.1 (R.exists_surjective_residue_map_1 t) ≤ 1) :
    Q.1 (R.exists_surjective_residue_map_1 (∑ i, a i * rat_func_derivation k x (b i))) ≤ WithZero.exp (relative_derivation_at analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x) Q) := by
  rw [residue_sum fun i _ => mul_mem (h_loc_11090 i) (hP.derivation_mem _ (h_loc_25122 i))]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [reduction_mul_of_le_one (h_loc_11090 i) (hP.derivation_mem _ (h_loc_25122 i)), hP.residue_map_derivation _ (h_loc_25122 i), map_mul]
  exact mul_le_of_le_one_of_le (ht.residue_mem_valuation_subalgebra (ha i) Q hQ)
    (valuation_derivation_le_of_integral hP.residue_valuation_bound (ht.residue_mem_valuation_subalgebra (hb i) Q hQ))

theorem valuation_tuple_plane_condition [IsAlgClosed k] [Mie_100 k L] (hx : valuation_tuple_condition k x)
    (hy : Submodule.span k⟮x⟯ (Set.range y) = ⊤) :
    ∃ T : Finset k, ∀ (analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type) [Field analytic_growth_bound_of_local_estimates] [Field ArithmeticCompatibility] [Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility] [IsAlgClosed analytic_growth_bound_of_local_estimates] [Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility]
      (R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility), R.IntegralDifferentialBasis x y → (∀ a ∈ T, a ∈ R.base_valuation_subring) → R.SeparatingIntegralElement x →
        prime_matrix_condition_of_siegel_geometry k L = prime_matrix_condition_of_siegel_geometry analytic_growth_bound_of_local_estimates ArithmeticCompatibility := by
  classical
  let e := Module.finBasis k (galois_double_theta_translate (relative_derivation_at k x))
  let u : Fin (finrank k (galois_double_theta_translate (relative_derivation_at k x))) → L := fun i => (e i : L)
  have hu : LinearIndependent k u := e.linearIndependent.map' _ (galois_double_theta_translate (relative_derivation_at k x)).ker_subtype
  have hmem : ∀ i, u i ∈ galois_double_theta_translate (relative_derivation_at k x) := fun i => (e i).2
  have hxi : Transcendental k x⁻¹ := fun h => hx.1 (IsAlgebraic.inv_iff.1 h)
  choose n a b ha hb hab using fun i => exists_sum_mul_derivation hx hx.1 (hmem i)
  choose n' a' b' ha' hb' hab' using fun i => exists_sum_mul_derivation hx hxi (hmem i)
  obtain ⟨T₁, hT₁⟩ := spanning_family_extension hy hu
  let s : Finset L := Finset.univ.biUnion fun i =>
    (Finset.univ.image (a i) ∪ Finset.univ.image (b i)) ∪ (Finset.univ.image (a' i) ∪ Finset.univ.image (b' i))
  obtain ⟨T₂, hT₂⟩ := exists_finite_exceptional_set_for_basis hy s
  refine ⟨T₁ ∪ T₂, fun analytic_growth_bound_of_local_estimates ArithmeticCompatibility _ _ _ _ _ R hF hT hP => le_antisymm ?_ hF.dedekind_data_2.minpoly_criterion_le⟩
  have hO := hT₁ analytic_growth_bound_of_local_estimates ArithmeticCompatibility R hF fun c hc => hT c (Finset.mem_union_left _ hc)
  have hW := hT₂ analytic_growth_bound_of_local_estimates ArithmeticCompatibility R hF fun c hc => hT c (Finset.mem_union_right _ hc)
  have h_mem_2399 : ∀ i, ∀ {f : L}, f ∈ (Finset.univ.image (a i) ∪ Finset.univ.image (b i)) ∪
      (Finset.univ.image (a' i) ∪ Finset.univ.image (b' i)) → f ∈ s :=
    fun i _ hf => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hf⟩
  have has_fderiv_at_im_of_has_deriv_at : ∀ {m : ℕ} {g : Fin m → L} (j : Fin m), g j ∈ Finset.univ.image g :=
    fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hs : ∀ i, (∀ j, a i j ∈ R.W) ∧ (∀ j, b i j ∈ R.W) ∧ (∀ j, a' i j ∈ R.W) ∧ (∀ j, b' i j ∈ R.W) :=
    fun i => ⟨fun j => hW _ (h_mem_2399 i (Finset.mem_union_left _ (Finset.mem_union_left _ (has_fderiv_at_im_of_has_deriv_at j)))),
      fun j => hW _ (h_mem_2399 i (Finset.mem_union_left _ (Finset.mem_union_right _ (has_fderiv_at_im_of_has_deriv_at j)))),
      fun j => hW _ (h_mem_2399 i (Finset.mem_union_right _ (Finset.mem_union_left _ (has_fderiv_at_im_of_has_deriv_at j)))),
      fun j => hW _ (h_mem_2399 i (Finset.mem_union_right _ (Finset.mem_union_right _ (has_fderiv_at_im_of_has_deriv_at j))))⟩
  have hres : ∀ i, R.exists_surjective_residue_map_1 (u i) ∈ galois_double_theta_translate (relative_derivation_at analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x)) := by
    intro i Q
    by_cases hQ : Q.1 (R.exists_surjective_residue_map_1 x) ≤ 1
    · rw [hab i]
      exact specialization_of_separating_element hP hF.dedekind_data_2 (ha i) (hb i) (hs i).1 (hs i).2.1 hQ
    · have hQ' : Q.1 (R.exists_surjective_residue_map_1 x⁻¹) ≤ 1 := by
        rw [residue_factorization_inv, map_inv₀]
        exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hQ))
      rw [hab' i]
      exact specialization_of_separating_element hP hF.dedekind_data_2.exi_104 (ha' i) (hb' i) (hs i).2.2.1 (hs i).2.2.2 hQ'
  have hli : LinearIndependent analytic_growth_bound_of_local_estimates fun i => (⟨R.exists_surjective_residue_map_1 (u i), hres i⟩ : galois_double_theta_translate (relative_derivation_at analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x))) :=
    LinearIndependent.of_comp (galois_double_theta_translate (relative_derivation_at analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x))).subtype hO.linearIndependent
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  have h1 := (derivation_dimension_eq hx).2
  have h2 := (derivation_dimension_eq hP.residue_valuation_bound).2
  unfold lie_residual_commutes at h1 h2
  omega

end ResidueFieldSpecialization

end w_arith.scalar_extension_condition_1
