module
public import P.IntermediateFieldHypothesis_M26425

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry

attribute [-instance] ProperIntegralSchemeData.witt_vector_char_zero

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma polynomial_hom_eq_eval {R : Type*} [CommRing R] (φ : Polynomial ℚ →+* R)
    (p : Polynomial ℚ) : φ p = p.eval₂ (φ.comp Polynomial.C) (φ Polynomial.X) := by
  have h : φ = Polynomial.eval₂RingHom (φ.comp Polynomial.C) (φ Polynomial.X) :=
    Polynomial.ringHom_ext (fun a => by simp) (by simp)
  exact congrArg (fun ψ : Polynomial ℚ →+* R => ψ p) h

private lemma generic_point_not_mem_proper_closed (Z : TopologicalSpace.Closeds base_scheme_1) (int_109 : Z ≠ ⊤) :
    genericPoint base_scheme_1 ∉ Z := by
  intro h
  apply int_109
  ext x
  simp only [TopologicalSpace.Closeds.coe_top, Set.mem_univ, iff_true]
  exact (genericPoint_specializes x).mem_closed Z.isClosed h

private lemma exists_basic_open_disjoint_from_closed (Z : TopologicalSpace.Closeds base_scheme_1)
    (int_109 : Z ≠ ⊤) : ∃ g : Γ(base_scheme_1, standard_chart 0), g ≠ 0 ∧
      ∀ x ∈ standard_chart 0, x ∈ Z → x ∉ base_scheme_1.basicOpen g := by
  have hU : IsAffineOpen (standard_chart 0) :=
    Proj.isAffineOpen_basicOpen _ _ (variable_mem_degree_one 0) one_pos
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
    (Z.isClosed.preimage hU.fromSpec.continuous)
  have hη : genericPoint base_scheme_1 ∈ standard_chart 0 := by
    obtain ⟨y⟩ := (inferInstance : Nonempty (standard_chart 0))
    exact (genericPoint_specializes y.1).mem_open (standard_chart 0).isOpen y.2
  have hmem : ∀ x (hx : x ∈ standard_chart 0), x ∈ Z →
      I ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro x hx h_loc_21712
    have hq : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹' (Z : Set base_scheme_1) := by
      change hU.fromSpec _ ∈ (Z : Set base_scheme_1)
      rw [hU.fromSpec_primeIdealOf]
      exact h_loc_21712
    rw [hI] at hq
    exact (PrimeSpectrum.mem_zeroLocus _ _).1 hq
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    apply generic_point_not_mem_proper_closed Z int_109
    have hq : hU.primeIdealOf ⟨_, hη⟩ ∈ hU.fromSpec ⁻¹' (Z : Set base_scheme_1) := by
      rw [hI]
      simp only [Submodule.bot_coe, PrimeSpectrum.zeroLocus_singleton_zero]
      exact Set.mem_univ _
    have h2 : hU.fromSpec (hU.primeIdealOf ⟨_, hη⟩) ∈ Z := hq
    rwa [hU.fromSpec_primeIdealOf] at h2
  obtain ⟨g, h_loc_6318, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  refine ⟨g, hg0, fun x hx h_loc_21712 hxg => ?_⟩
  have hb : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹ᵁ base_scheme_1.basicOpen g := by
    change hU.fromSpec _ ∈ base_scheme_1.basicOpen g
    rw [hU.fromSpec_primeIdealOf]
    exact hxg
  rw [hU.fromSpec_preimage_basicOpen] at hb
  exact (PrimeSpectrum.mem_basicOpen _ _).1 hb (hmem x hx h_loc_21712 h_loc_6318)

private lemma generic_coordinate_eq_ratio (e : Γ(base_scheme_1, standard_chart 0) ≃+* Polynomial ℚ)
    (he : ∀ (x : base_scheme_1) (hx : x ∈ standard_chart 0),
      algebraMap _ base_scheme_1.functionField
          (base_scheme_1.presheaf.germ (standard_chart 0) x hx (e.symm Polynomial.X)) =
        function_field_coordinates (0 + 1) / function_field_coordinates 0)
    (g : Γ(base_scheme_1, standard_chart 0)) (x : base_scheme_1) (hx : x ∈ standard_chart 0)
    (hxg : x ∉ base_scheme_1.basicOpen g) (s : base_scheme_1.presheaf.stalk x)
    (hs : algebraMap _ base_scheme_1.functionField s = generic_rational_function)
    (F : Type) [Field F] [Algebra ℚ F] (ι : base_scheme_1.residueField x ≃+* F) :
    Polynomial.aeval (ι ((base_scheme_1.residue x).hom s)) (e g) = 0 := by
  have hX : base_scheme_1.presheaf.germ (standard_chart 0) x hx (e.symm Polynomial.X) = s := by
    apply IsFractionRing.injective (base_scheme_1.presheaf.stalk x)
      base_scheme_1.functionField
    rw [he x hx, hs]
    simp [function_field_coordinates]
  let φ : Polynomial ℚ →+* base_scheme_1.presheaf.stalk x :=
    (base_scheme_1.presheaf.germ (standard_chart 0) x hx).hom.comp e.symm.toRingHom
  let ψ : base_scheme_1.presheaf.stalk x →+* F :=
    ι.toRingHom.comp (base_scheme_1.residue x).hom
  have hφ : φ (e g) = base_scheme_1.presheaf.germ (standard_chart 0) x hx g := by
    simp [φ]
  have h_loc_6260 : ¬ IsUnit (base_scheme_1.presheaf.germ (standard_chart 0) x hx g) :=
    fun h => hxg ((Scheme.mem_basicOpen _ _ _ hx).2 h)
  have hres : ψ (φ (e g)) = 0 := by
    have h0 : IsLocalRing.residue _ (base_scheme_1.presheaf.germ (standard_chart 0) x hx g) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 h_loc_6260
    simp only [ψ, RingHom.coe_comp, Function.comp_apply, hφ]
    exact (congrArg ι h0).trans (map_zero _)
  have hC : (ψ.comp φ).comp Polynomial.C = algebraMap ℚ F :=
    RingHom.ext fun q => by rw [eq_ratCast, eq_ratCast]
  have exi_115 : (ψ.comp φ) Polynomial.X = ι ((base_scheme_1.residue x).hom s) := by
    simp only [RingHom.coe_comp, Function.comp_apply, ψ, φ, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, hX]
  rw [Polynomial.aeval_def, ← hC, ← exi_115, ← polynomial_hom_eq_eval]
  exact hres

theorem number_field_coordinate_reduction : intermediate_number_field_adjoin_condition := by
  intro exists_mvpolynomial_of_bivariate Z int_109
  obtain ⟨e, he⟩ := exists_mvpolynomial_of_bivariate 0
  obtain ⟨g, hg0, h_lt_599⟩ := exists_basic_open_disjoint_from_closed Z int_109
  have eq_zero_of_rat_mul_integral : e g ≠ 0 := (map_ne_zero_iff e e.injective).2 hg0
  refine ⟨e g * Polynomial.C (e g).leadingCoeff⁻¹, Polynomial.monic_mul_leadingCoeff_inv eq_zero_of_rat_mul_integral, ?_⟩
  intro F _ _ P s hs h_loc_3635
  let x : base_scheme_1 := P.pt
  let s' : base_scheme_1.presheaf.stalk x := s
  have hs' : algebraMap _ base_scheme_1.functionField s' = generic_rational_function := hs
  have hx : x ∈ standard_chart 0 := (integrality_criterion x).1.2 ⟨s', hs'⟩
  have scaled_root_bound :
      Polynomial.aeval (P.iso ((rational_proper_integral_scheme.X.residue P.pt).hom s)) (e g) = 0 :=
    generic_coordinate_eq_ratio e he g x hx (h_lt_599 x hx h_loc_3635) s' hs' F P.iso
  simp [scaled_root_bound]

end w_arith.V.SchemeSetting_1
