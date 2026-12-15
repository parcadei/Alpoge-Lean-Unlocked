module
public import P.SpecializationOfSeparatingElement_M58599
public import P.ExistsBivariateAevalOfMemAdjoin_M78543
public import P.MapCoeffCoeff_M00263
public import P.InterField_Integral_M37463
public import P.ExistsEventualResidueBound_M21218
public import P.ExistsPlanePresentation_M91231
public import P.IsAlgClosedResidueFieldOfValuation_M98188
public import P.ExistsSeparatingIntegralElement_M17597

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic IntermediateField Module Polynomial
open scoped Polynomial.Bivariate
open NumberField IsDedekindDomain

section
variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [Mie_100 k L] [CharZero k]

omit [IsAlgClosed k] [Mie_100 k L] [CharZero k] in
private theorem PlaneFunctionFieldPresentation.span_powers_eq_top {x y : L} {G : k[X][Y]} (h : PlaneFunctionFieldPresentation x y G) :
    Submodule.span k⟮x⟯ (Set.range fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ)) = ⊤ := by
  obtain ⟨pb, hgen, hdim⟩ := h.exists_power_basis_bounded_generator
  have e : pb.dim = finrank k⟮x⟯ L := hdim.trans h.natDegree_eq
  have hs := pb.basis.span_eq
  rw [PowerBasis.coe_basis, hgen] at hs
  rw [← hs]
  congr 1
  ext f
  simp only [Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.cast e.symm j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.cast e j, rfl⟩

theorem PlaneFunctionFieldPresentation.exists_finite_plane_exceptional_set {x y : L} {G : k[X][Y]} (h : PlaneFunctionFieldPresentation x y G) :
    ∃ T : Finset k, ∀ V : ValuationSubring k, (∀ a ∈ T, a ∈ V) →
      ∃ (analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type) (_ : Field analytic_growth_bound_of_local_estimates) (_ : Field ArithmeticCompatibility) (_ : Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility) (_ : IsAlgClosed analytic_growth_bound_of_local_estimates) (_ : Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility)
        (R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility), R.base_valuation_subring = V ∧
        (R.IntegralDifferentialBasis x fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ)) ∧ R.SeparatingIntegralElement x ∧
        adjoin analytic_growth_bound_of_local_estimates {R.exists_surjective_residue_map_1 x, R.exists_surjective_residue_map_1 y} = ⊤ ∧ prime_matrix_condition_of_siegel_geometry k L = prime_matrix_condition_of_siegel_geometry analytic_growth_bound_of_local_estimates ArithmeticCompatibility := by
  classical
  have form_nonneg_of_mem : 0 < G.natDegree := h.nat_degree_pos_of_irreducible_dvd_monic
  have hnk : (G.natDegree : k) ≠ 0 := Nat.cast_ne_zero.2 form_nonneg_of_mem.ne'
  have hxs : valuation_tuple_condition k x :=
    valuation_tuple_of_transcendental_generator h.transcendental h.adjoin_eq_top_of_consecutive_orders (by rw [← h.natDegree_eq]; exact hnk)
  have hlo_136 := h.span_powers_eq_top
  obtain ⟨T₁, hT₁⟩ := irreducible_specialization h.monic h.irreducible
  obtain ⟨T₂, hT₂⟩ := ResidueFieldSpecialization.valuation_tuple_plane_condition hxs hlo_136
  let T₀ : Finset k := G.support.biUnion fun j => (G.coeff j).support.image (G.coeff j).coeff
  refine ⟨T₀ ∪ T₁ ∪ T₂ ∪ {(G.natDegree : k)⁻¹}, fun V hV => ?_⟩
  have hc : ∀ j i, (G.coeff j).coeff i ∈ V := by
    intro j i
    by_cases hj : j ∈ G.support
    · by_cases hi : i ∈ (G.coeff j).support
      · exact hV _ (by simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl
          (Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_image_of_mem _ hi⟩))))
      · rw [Polynomial.notMem_support_iff.1 hi]
        exact V.zero_mem
    · rw [Polynomial.notMem_support_iff.1 hj, Polynomial.coeff_zero]
      exact V.zero_mem
  have hinv : (G.natDegree : k)⁻¹ ∈ V := hV _ (by simp)
  let analytic_growth_bound_of_local_estimates := IsLocalRing.ResidueField V
  have residue_matrix_finset_property : IsAlgClosed analytic_growth_bound_of_local_estimates := is_alg_closed_residue_field_of_valuation V
  let r : V →+* analytic_growth_bound_of_local_estimates := IsLocalRing.residue V
  have hr₀ : ∀ a : V, r a = 0 ↔ V.valuation (a : k) < 1 := fun a => by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have hl : G ∈ lifts (mapRingHom (algebraMap V k)) := (lifts_iff_coeff_lifts G).2 fun j => by
    obtain ⟨q, hq⟩ := (mem_lifts (G.coeff j)).1 ((lifts_iff_coeff_lifts (f := algebraMap V k) _).2 fun i => ⟨⟨_, hc j i⟩, rfl⟩)
    exact ⟨q, by rw [coe_mapRingHom, hq]⟩
  obtain ⟨G', hG', h_le_5580, h_monic_32⟩ := lifts_and_natDegree_eq_and_monic hl h.monic
  have hirr : Irreducible (G'.map (mapRingHom r)) :=
    hT₁ V.toSubring (fun a ha => hV a (by simp [ha])) G' hG' analytic_growth_bound_of_local_estimates r
  obtain ⟨ArithmeticCompatibility, _, _, _, ξ, υ, hb⟩ := exists_plane_function_field_presentation (h_monic_32.map (mapRingHom r)) hirr
  have h' : PlaneFunctionFieldPresentation x y (G'.map (mapRingHom (algebraMap V k))) := by rw [hG']; exact h
  obtain ⟨R, h_subset_63, -, h_loc_1835, hxr, hyr, entry_bound_and_exists_pullback⟩ :=
    plane_presentation_base_change V r IsLocalRing.residue_surjective hr₀ h' hb
  have hgen : adjoin analytic_growth_bound_of_local_estimates {R.exists_surjective_residue_map_1 x, R.exists_surjective_residue_map_1 y} = ⊤ := by
    rw [hxr, hyr]
    exact hb.adjoin_eq_top_of_consecutive_orders
  have hfr := entry_bound_and_exists_pullback.lifted_power_basis h_loc_1835 hgen
  have hnb : (G.natDegree : analytic_growth_bound_of_local_estimates) ≠ 0 := by
    intro h0
    have hu : (G.natDegree : V) * ⟨_, hinv⟩ = 1 :=
      Subtype.ext (by push_cast; exact mul_inv_cancel₀ hnk)
    have := congrArg r hu
    rw [map_mul, map_natCast, map_one] at this
    change (G.natDegree : analytic_growth_bound_of_local_estimates) * _ = 1 at this
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have qua_113 : valuation_tuple_condition analytic_growth_bound_of_local_estimates (R.exists_surjective_residue_map_1 x) := by
    rw [hxr]
    refine valuation_tuple_of_transcendental_generator hb.transcendental hb.adjoin_eq_top_of_consecutive_orders ?_
    rw [← hb.natDegree_eq, h_monic_32.natDegree_map, h_le_5580]
    exact hnb
  have hprim := entry_bound_and_exists_pullback.separating_integral_element hxs qua_113
  have h_loc_17065 : prime_matrix_condition_of_siegel_geometry k L = prime_matrix_condition_of_siegel_geometry analytic_growth_bound_of_local_estimates ArithmeticCompatibility :=
    hT₂ analytic_growth_bound_of_local_estimates ArithmeticCompatibility R hfr (fun a ha => by rw [h_subset_63]; exact hV a (by simp [ha])) hprim
  exact ⟨analytic_growth_bound_of_local_estimates, ArithmeticCompatibility, inferInstance, inferInstance, inferInstance, residue_matrix_finset_property, inferInstance, R, h_subset_63, hfr, hprim, hgen,
    h_loc_17065⟩

end

variable {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L] [IsAlgClosed k] [Mie_100 k L] [IsGalois F k]

variable (k L) in
theorem exists_model_outside_finite_set {x : K} (hx : Transcendental F x) {I : Type} [Finite I] {κ : I → Type}
    [∀ i, Finite (κ i)] {u : ∀ i, κ i → K} (hu : ∀ i, LinearIndependent F (u i)) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ l ∉ S,
      ∃ (analytic_growth_bound_of_local_estimates ArithmeticCompatibility : Type) (_ : Field analytic_growth_bound_of_local_estimates) (_ : Field ArithmeticCompatibility) (_ : Algebra analytic_growth_bound_of_local_estimates ArithmeticCompatibility) (_ : IsAlgClosed analytic_growth_bound_of_local_estimates) (_ : Mie_100 analytic_growth_bound_of_local_estimates ArithmeticCompatibility)
        (R : ResidueFieldSpecialization k L analytic_growth_bound_of_local_estimates ArithmeticCompatibility), R.height_one_prime_extension_condition l ∧ R.ResidueFieldGeneration K ∧ R.SeparatingIntegralElement (algebraMap K L x) ∧
        ∀ i, R.ResidueIndependentFamily fun a => algebraMap K L (u i a) := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have : Fintype I := Fintype.ofFinite I
  obtain ⟨y, G, hG⟩ := exists_plane_presentation k L hx
  obtain ⟨T, hT⟩ := hG.exists_finite_plane_exceptional_set
  have hlo_136 := hG.span_powers_eq_top
  choose coordinate_comparison h_loc_23 using fun i =>
    ResidueFieldSpecialization.spanning_family_extension hlo_136 (linear_independent_algebra_map k L (hu i))
  obtain ⟨S, hS⟩ := integral_at_almost_all_extensions F (T ∪ Finset.univ.biUnion coordinate_comparison)
  refine ⟨S, fun l hl => ?_⟩
  obtain ⟨V, hV⟩ := exists_extending_valuation_subring k l
  have hmem := hS l hl V hV
  obtain ⟨analytic_growth_bound_of_local_estimates, ArithmeticCompatibility, _, _, _, residue_matrix_finset_property, _, R, h_subset_63, hfr, hprim, hgen, h_loc_17065⟩ :=
    hT V fun a ha => hmem a (Finset.mem_union_left _ ha)
  refine ⟨analytic_growth_bound_of_local_estimates, ArithmeticCompatibility, inferInstance, inferInstance, inferInstance, residue_matrix_finset_property, inferInstance, R, fun a => ?_,
    ⟨⟨x, hfr.dedekind_data_2⟩, h_loc_17065, ?_⟩, hprim, fun i => ?_⟩
  · rw [IsScalarTower.algebraMap_apply F k L, ← hV, ← h_subset_63]
    rfl
  · rw [eq_top_iff, ← hgen]
    refine adjoin.mono _ _ _ ?_
    rintro _ (rfl | rfl)
    · exact ⟨x, rfl⟩
    · exact ⟨y, rfl⟩
  · refine h_loc_23 i analytic_growth_bound_of_local_estimates ArithmeticCompatibility R hfr fun a ha => ?_
    rw [h_subset_63]
    exact hmem a (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩))

end w_arith.scalar_extension_condition_1
