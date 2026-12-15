import P.ContDiffClmApplyOfContDiff_M49665

noncomputable section
namespace w_arith.UniformTestBounds.AffineCoordinates
open has_bounded_polynomial_representation.V SmoothCurve_1 CategoryTheory AlgebraicGeometry KaehlerDifferential witt_homogeneous_certificate

section
variable {F : Type} [Field F] {M : ProperIntegralVariety F} {U : M.X.Opens} {A : Subring F}

theorem mem_weighted_polynomial_filtration_1 (h : M.AnalyticGroupCoordinatesAtOne U A) (a : Γ(M.X, U)) : M.ι (M.X.presheaf.germ U _ h.2.1 a) ∈ A :=
  h.2.2.1.subset ⟨_, ⟨h.2.1, a, rfl⟩, rfl⟩

theorem exists_section_ring_equiv (h : M.AnalyticGroupCoordinatesAtOne U A) :
    ∃ e : Γ(M.X, U) ≃+* A, ∀ a, (e a : F) = M.ι (M.X.presheaf.germ U _ h.2.1 a) := by
  refine ⟨.ofBijective ((M.ι.comp (M.X.presheaf.germ U _ h.2.1).hom).codRestrict A (mem_weighted_polynomial_filtration_1 h))
    ⟨fun a b e => ?_, fun x => ?_⟩, fun _ => rfl⟩
  · exact germ_injective_of_isIntegral M.X _ h.2.1 (M.ι.injective (congrArg Subtype.val e))
  · have : x.1 ∈ M.ι '' exists_polynomial_of_independent_ratios U := h.2.2.1 ▸ x.2
    obtain ⟨_, ⟨_, a, rfl⟩, e⟩ := this
    exact ⟨a, Subtype.ext e⟩

theorem valuation_base_change_of_order_one {y : M.X} {f : M.X.functionField} : M.ι f ∈ M.Pol_101 y ↔ f ∈ localRing_1 y :=
  ⟨fun ⟨_, h, e⟩ => M.ι.injective e ▸ h, fun h => ⟨f, h, rfl⟩⟩

theorem is_unit_at_iff_valuation_eq_one {y : M.X} {f : M.X.functionField} : subring_element_condition (M.Pol_101 y) (M.ι f) ↔ is_unit_at y f := by
  rw [subring_element_condition, is_unit_at, ← map_inv₀, valuation_base_change_of_order_one, valuation_base_change_of_order_one, map_ne_zero]

theorem atlas_condition_of_smooth_coordinates (h : M.AnalyticGroupCoordinatesAtOne U A) {y : M.X} (hy : y ∈ U) : subring_pair_condition A (M.Pol_101 y) := by
  refine ⟨(h.2.2.2 y).1 hy, ?_⟩
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  let _ := M.X.presheaf.algebra_section_stalk ⟨y, hy⟩
  have := h.1.isLocalization_stalk ⟨y, hy⟩
  obtain ⟨⟨b, s⟩, e⟩ := IsLocalization.surj (h.1.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl a
  have u : IsUnit (M.X.presheaf.germ U y hy s.1) := IsLocalization.map_units (M.X.presheaf.stalk y) s
  change a * M.X.presheaf.germ U y hy s.1 = M.X.presheaf.germ U y hy b at e
  refine ⟨_, mem_weighted_polynomial_filtration_1 h s.1, ?_, ?_⟩
  · rwa [is_unit_at_iff_valuation_eq_one, ← SchemeConstruction.algebra_map_germ_eq_generic_germ hy, SchemeConstruction.is_unit_at_algebra_map_iff]
  · rw [← map_mul, ← SchemeConstruction.algebra_map_germ_eq_generic_germ hy, ← map_mul, mul_comm, e, SchemeConstruction.algebra_map_germ_eq_generic_germ hy h.2.1]
    exact mem_weighted_polynomial_filtration_1 h b

theorem generic_stalk_map_eq (X : Scheme.{0}) [IsIntegral X] (a : X.functionField) :
    @algebraMap _ _ _ _ (stalkFunctionFieldAlgebra X (genericPoint X)) a = a := by
  obtain ⟨U, h, a, rfl⟩ := X.presheaf.exists_germ_eq a
  exact SchemeConstruction.algebra_map_germ_eq_generic_germ h h a

end

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → PadicComplexValuation K L} {d : Derivation K L L} {k : ℕ}
  {A : PolynomialReconstructionConditions Q d k} (S : Space_1 A)

theorem exists_valuation_adapted_coordinates (a : S.T.X.presheaf.stalk (S.π (genericPoint S.X.X))) :
    S.X.ι (algebraMap (Base S.π) S.X.X.functionField a) = algebraMap K L (S.T.ι (algebraMap _ _ a)) := by
  rw [← S.compat, generic_stalk_map_eq]
  rfl

theorem exists_common_number_field : ∃ l : Ω[S.X.X.functionField⁄Base S.π] → L, (∀ f ω, l (f • ω) = S.X.ι f * l ω) ∧
    ∀ f, l (D _ _ f) = d (S.X.ι f) := by
  let _ : Algebra S.X.X.functionField L := S.X.ι.toAlgebra
  let _ : Algebra (Base S.π) L := (S.X.ι.comp (algebraMap _ _)).toAlgebra
  have : IsScalarTower (Base S.π) S.X.X.functionField L := .of_algebraMap_eq fun _ => rfl
  let l : S.X.X.functionField →ₗ[Base S.π] L :=
    { toFun f := d (S.X.ι f)
      map_add' a b := by simp
      map_smul' a b := by
        change _ = S.X.ι (algebraMap _ _ a) * _
        rw [Algebra.smul_def, map_mul, d.leibniz, (congrArg d (exists_valuation_adapted_coordinates S a)).trans (d.map_algebraMap _), smul_zero,
          add_zero, smul_eq_mul] }
  let δ := Derivation.mk' l fun a b => by
    change d (S.X.ι (a * b)) = S.X.ι a * d (S.X.ι b) + S.X.ι b * d (S.X.ι a)
    rw [map_mul, d.leibniz, smul_eq_mul, smul_eq_mul]
  exact ⟨δ.liftKaehlerDifferential, fun f ω => map_smul _ f ω, δ.liftKaehlerDifferential_comp_D⟩

theorem derivation_in_smooth_local_coordinates {R : Subring K} {s : Set L} {V : S.T.X.Opens} {O : S.X.X.Opens} (hV : S.T.AnalyticGroupCoordinatesAtOne V R)
    (hO : S.X.AnalyticGroupCoordinatesAtOne O (gen R s)) (le : O ≤ S.π ⁻¹ᵁ V) {δ : Derivation R (gen R s) (gen R s)} (h₁ : relative_derivation_condition_1 δ)
    (h₂ : mordell_derivation_hypothesis δ) (x : gen R s) (ne : (δ x).1 ≠ 0) (f : S.X.X.functionField) (ne' : d (S.X.ι f) ≠ 0) :
    ∃ e, regular_differential_on S.π O (e • D _ _ f) ∧ d (S.X.ι f) * S.X.ι e = d x / δ x := by
  obtain ⟨e, he⟩ := exists_section_ring_equiv hV
  obtain ⟨g, hg⟩ := exists_section_ring_equiv hO
  obtain ⟨l, l₁, l₂⟩ := exists_common_number_field S
  let _ := (S.π.appLE V O le).hom.toAlgebra
  let ρ : Γ(S.X.X, O) →+* S.X.X.functionField := (S.X.X.presheaf.germ O _ hO.2.1).hom
  have hg' : ∀ a, (g a : L) = S.X.ι (ρ a) := hg
  have const : ∀ a : Γ(S.T.X, V), ρ (algebraMap _ _ a) =
      algebraMap (Base S.π) S.X.X.functionField (S.T.X.presheaf.germ V _ (le hO.2.1) a) := fun a =>
    (S.X.X.presheaf.germ_res_apply (homOfLE le) _ hO.2.1 (S.π.app V a)).trans
      (S.π.germ_stalkMap_apply V _ (le hO.2.1) a).symm
  obtain ⟨δ', d₁, d₂, d₃⟩ := eventually_siegel_family_estimate e.symm g.symm (fun a => by
    obtain ⟨a, rfl⟩ := e.surjective a
    rw [RingEquiv.symm_apply_eq, e.symm_apply_apply, Subtype.ext_iff, hg', const, coe_algebra_map_gen, he]
    exact ((exists_valuation_adapted_coordinates S _).trans (congrArg (fun z => algebraMap K L (S.T.ι z))
      (SchemeConstruction.algebra_map_germ_eq_generic_germ (U := V) (z := S.π (genericPoint _)) (le hO.2.1) hV.2.1 a))).symm) h₁ h₂
  obtain ⟨x, rfl⟩ := g.surjective x
  have ex : (δ (g x)).1 = S.X.ι (ρ (δ' x)) := by rw [← hg', ← g.symm_apply_apply x, d₃]; simp
  rw [ex, map_ne_zero] at ne
  have cr : ∀ a, D (Base S.π) _ (ρ a) = (ρ (δ' a) / ρ (δ' x)) • D (Base S.π) _ (ρ x) := fun a => by
    rw [div_eq_inv_mul, mul_smul, ← derivation_cross_mul d₁ (D (Base S.π) _) ρ
      (fun a => (congrArg _ (const a)).trans (Derivation.map_algebraMap _ _)), inv_smul_smul₀ ne]
  obtain ⟨κ, hκ⟩ : ∃ κ : S.X.X.functionField, D (Base S.π) _ f = κ • D (Base S.π) _ (ρ x) := by
    obtain ⟨t, t₁, t₂, t₃⟩ := (atlas_condition_of_smooth_coordinates hO hO.2.1).2 (S.X.ι f) (valuation_base_change_of_order_one.2 ⟨f, generic_stalk_map_eq _ f⟩)
    obtain ⟨a, complex_linear_part_basis⟩ := g.surjective ⟨_, t₁⟩
    obtain ⟨b, antilinear_part_eq⟩ := g.surjective ⟨_, t₃⟩
    obtain rfl : S.X.ι (ρ a) = t := (hg' a).symm.trans (congrArg Subtype.val complex_linear_part_basis)
    have eb' : ρ b = ρ a * f :=
      S.X.ι.injective (((hg' b).symm.trans (congrArg Subtype.val antilinear_part_eq)).trans (map_mul ..).symm)
    have := cr b
    rw [eb', Derivation.leibniz, cr a, ← eq_sub_iff_add_eq, ← eq_inv_smul_iff₀ ((map_ne_zero _).1 t₂.1), smul_smul,
      ← sub_smul, smul_smul] at this
    exact ⟨_, this⟩
  have el := congrArg l hκ
  rw [l₁, l₂, l₂] at el
  have h_ne_zero_319 : κ ≠ 0 := fun z => ne' (by rw [el, z, map_zero, zero_mul])
  refine ⟨(ρ (δ' x) * κ)⁻¹, ⟨V, le, hO.2.1, hO.1, hV.1, δ', d₁, d₂, fun a => ?_⟩, ?_⟩
  · refine (cr a).trans ?_
    change _ = ρ (δ' a) • _
    rw [hκ, smul_smul, smul_smul]
    congr 1
    field_simp
  · rw [el, ex, hg', map_inv₀, map_mul]
    have := (map_ne_zero S.X.ι).2 h_ne_zero_319
    field_simp

end w_arith.UniformTestBounds.AffineCoordinates
