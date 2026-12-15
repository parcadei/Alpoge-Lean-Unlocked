import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace adjoin_degree_preservation
open IntermediateField Polynomial

theorem inv_mem_of_is_unit {L : Type} [Field L] (W : ValuationSubring L) (y : W) (h : IsUnit y) :
    (y : L)⁻¹ ∈ W := by
  obtain ⟨z, hz⟩ := h.exists_right_inv
  have : (y : L) * z = 1 := by simpa using congrArg Subtype.val hz
  rw [inv_eq_of_mul_eq_one_right this]; exact z.2

theorem is_unit_of_inv_mem {L : Type} [Field L] (W : ValuationSubring L) (y : W)
    (h0 : (y : L) ≠ 0) (h : (y : L)⁻¹ ∈ W) : IsUnit y :=
  IsUnit.of_mul_eq_one (a := y) ⟨_, h⟩ (Subtype.ext (by simp [mul_inv_cancel₀ h0]))

theorem is_alg_closed_of_surjective {k E : Type} [Field k] [IsAlgClosed k] [Field E]
    (A : ValuationSubring k) (τ : A →+* E) (hτ : Function.Surjective τ) : IsAlgClosed E := by
  refine IsAlgClosed.of_exists_root _ fun p h_monic_17 hirr => ?_
  obtain ⟨q, hq, exists_weighted_homogeneous_monic_relation, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => hτ _) h_monic_17
  have hp1 : p.natDegree ≠ 0 := fun h =>
    hirr.not_isUnit (by rw [h_monic_17.natDegree_eq_zero.1 h]; exact isUnit_one)
  have hd : (q.map A.subtype).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective Subtype.val_injective]
    exact Polynomial.degree_ne_of_natDegree_ne (exists_weighted_homogeneous_monic_relation ▸ hp1)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
  have hx0 : Polynomial.eval₂ A.subtype x q = 0 := by
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hx; exact hx
  have hint : IsIntegral A x := ⟨q, hqm, hx0⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨τ y, ?_⟩
  rw [← hq, Polynomial.eval_map, Polynomial.eval₂_hom]
  have : Polynomial.eval y q = 0 := by
    apply Subtype.val_injective
    have := Polynomial.eval₂_hom A.subtype y (p := q)
    simp only [ValuationSubring.coe_subtype] at this
    rw [← this]; simpa using hx0
  rw [this, map_zero]

theorem exists_primitive_polynomial_relation {F k : Type} [Field F] [Field k] [Algebra F k] (B : ValuationSubring k)
    (a : k) (ha : IsAlgebraic F a) : ∃ p : F[X], (∀ i, algebraMap F k (p.coeff i) ∈ B) ∧
      (∃ i, B.valuation (algebraMap F k (p.coeff i)) = 1) ∧ aeval a p = 0 := by
  obtain ⟨p, hp0, hpa⟩ := ha
  obtain ⟨i, hi, hmax⟩ := p.support.exists_max_image
    (fun j => B.valuation (algebraMap F k (p.coeff j))) (Polynomial.nonempty_support_iff.2 hp0)
  have hc : p.coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
  have wed_100 : B.valuation (algebraMap F k (p.coeff i)) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).2 hc
  refine ⟨Polynomial.C (p.coeff i)⁻¹ * p, fun j => ?_, ⟨i, ?_⟩, ?_⟩
  · rw [Polynomial.coeff_C_mul, ← B.valuation_le_one_iff, map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hj : j ∈ p.support
    · exact (inv_mul_le_one₀ (zero_lt_iff.2 wed_100)).2 (hmax j hj)
    · rw [Polynomial.notMem_support_iff.1 hj]; simp
  · rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hc]; simp
  · simp [hpa]

theorem exists_compatible_valuation {K L : Type} [Field K] [Field L] [Algebra K L] (V : ValuationSubring K) :
    ∃ W : ValuationSubring L, (∀ f ∈ V, algebraMap K L f ∈ W) ∧
      ∀ f ∈ V, (algebraMap K L f)⁻¹ ∈ W → f⁻¹ ∈ V := by
  obtain ⟨W, hle, hloc⟩ := LocalSubring.exists_le_valuationSubring
    (LocalSubring.map (algebraMap K L) V.toLocalSubring)
  refine ⟨W, fun f hf => hle ⟨f, hf, rfl⟩, fun f hf hinv => ?_⟩
  by_cases h0 : f = 0
  · simp [h0]
  let y : (LocalSubring.map (algebraMap K L) V.toLocalSubring).toSubring :=
    ⟨algebraMap K L f, ⟨f, hf, rfl⟩⟩
  have hu : IsUnit (Subring.inclusion hle y) :=
    IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (by simp [y, h0]))
  have hy : IsUnit y := isUnit_of_map_unit _ _ hu
  obtain ⟨z, hz⟩ := hy.exists_right_inv
  obtain ⟨g, hg, h_ne_zero_105⟩ := z.2
  have hfg : algebraMap K L (f * g) = 1 := by
    rw [map_mul, h_ne_zero_105]; simpa [y] using congrArg Subtype.val hz
  have : f * g = 1 := (algebraMap K L).injective (by rw [hfg, map_one])
  rw [inv_eq_of_mul_eq_one_right this]; exact hg

end adjoin_degree_preservation

theorem field_specialization : field_descent_hypothesis := by
  intro hE hFG hEF h_lt_1275 hDL _
  intro F K k L _ _ _ _ _ _ _ _ _ _ _ _ _ g w hadj hgen h_loc_10644
  obtain ⟨V, κ, h_loc_19327, _, _, _, family_projection_1, φ, hV, h_lt_505, hcon, h_loc_12276, hφ, exists_weighted_homogeneous_monic_relation⟩ := h_loc_10644
  have hfin : Finite κ := by
    let D : PolynomialLinearAlgebra_1.Field.ResidueFieldSpecialization F K g :=
      { w := w, O := (V.comap (algebraMap F K)).toSubring, V := V, κ := κ, L := h_loc_19327, ρ := family_projection_1,
        φ := φ, mem := fun a => ⟨hV a, hV a⟩, exists_theta_mem_mul_with_smul_identity := h_lt_505, constants := hcon,
        prime_matrix_condition_of_siegel_geometry := ⟨hgen, h_loc_12276⟩, regular := ⟨hφ, exists_weighted_homogeneous_monic_relation⟩ }
    exact (hE.regular F K g D).1
  have : PerfectField κ := PerfectField.ofFinite
  have h_loc_17288 : IsFunctionField_1 F K := (((hFG F K).1 g).1 hgen).1
  have h_loc_7859 : IsFunctionField_1 κ h_loc_19327 := (((hFG κ h_loc_19327).1 g).1 h_loc_12276).1
  have h_loc_4991 : φ.1 ∉ (algebraMap F K).range := by
    rintro ⟨a, ha⟩
    apply hφ
    have : family_projection_1 φ ∈ ((algebraMap κ h_loc_19327).range : Set h_loc_19327) := by
      rw [← hcon]; exact ⟨φ, ⟨a, ha⟩, rfl⟩
    exact this
  have h_loc_8752 := hgen.2 φ.1 h_loc_4991
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed F
  have : Algebra.IsAlgebraic F k := IsAlgClosure.isAlgebraic
  obtain ⟨h_loc_16151, h_loc_24809⟩ := (hEF F K k L h_loc_17288 inferInstance hadj).2.2 φ.1 h_loc_8752.1
  obtain ⟨W, hWV, h_le_4685⟩ := adjoin_degree_preservation.exists_compatible_valuation (L := L) V
  let ι : V →+* W := (algebraMap K L).restrict V W hWV
  have h_ne_zero_432 : ∀ y : W, IsLocalRing.residue W y = 0 ↔ ¬ IsUnit y := fun y => by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have h_le_1248 : ∀ a, algebraMap F L a ∈ W ↔ w a ≤ 1 := by
    intro a
    rw [IsScalarTower.algebraMap_apply F K L]
    refine ⟨fun h => ?_, fun h => hWV _ ((hV a).2 h)⟩
    by_contra hw
    have h_subset_126 : algebraMap F K a ∉ V := fun h' => hw ((hV a).1 h')
    have hinv : (algebraMap F K a)⁻¹ ∈ V := (V.mem_or_inv_mem _).resolve_left h_subset_126
    exact h_subset_126 (by simpa using h_le_4685 _ hinv (by simpa using h))
  have exists_det_difference_representation : RingHom.ker family_projection_1 ≤ RingHom.ker ((IsLocalRing.residue W).comp ι) := by
    intro v wed_100
    rw [RingHom.mem_ker] at wed_100 ⊢
    rw [RingHom.comp_apply, h_ne_zero_432]
    intro hu
    have h0 : (v : K) ≠ 0 := by
      intro h0
      have : ι v = 0 := Subtype.ext (by simp [ι, h0])
      exact not_isUnit_zero (this ▸ hu)
    have hvu : IsUnit v := adjoin_degree_preservation.is_unit_of_inv_mem V v h0
      (h_le_4685 v v.2 (adjoin_degree_preservation.inv_mem_of_is_unit W (ι v) hu))
    exact (hvu.map family_projection_1).ne_zero wed_100
  let ψ : h_loc_19327 →+* IsLocalRing.ResidueField W := family_projection_1.liftOfSurjective h_lt_505 ⟨_, exists_det_difference_representation⟩
  have hψ : ∀ v, ψ (family_projection_1 v) = IsLocalRing.residue W (ι v) := fun v =>
    RingHom.liftOfSurjective_comp_apply family_projection_1 h_lt_505 ⟨_, exists_det_difference_representation⟩ v
  letI : Algebra h_loc_19327 (IsLocalRing.ResidueField W) := ψ.toAlgebra
  letI : Algebra κ (IsLocalRing.ResidueField W) := (ψ.comp (algebraMap κ h_loc_19327)).toAlgebra
  have : IsScalarTower κ h_loc_19327 (IsLocalRing.ResidueField W) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let FourierJacobiConditions := W.comap (algebraMap k L)
  let r : FourierJacobiConditions →+* W := (algebraMap k L).restrict FourierJacobiConditions W fun _ h => h
  let θ : FourierJacobiConditions →+* IsLocalRing.ResidueField W := (IsLocalRing.residue W).comp r
  have h_loc_17084 : ∀ c : κ, algebraMap κ (IsLocalRing.ResidueField W) c ∈ θ.range := by
    intro c
    have hc : algebraMap κ h_loc_19327 c ∈ family_projection_1 '' {f | f.1 ∈ (algebraMap F K).range} := by
      rw [hcon]; exact ⟨c, rfl⟩
    obtain ⟨v, ⟨a, ha⟩, wed_100⟩ := hc
    have hka : algebraMap k L (algebraMap F k a) = algebraMap K L v := by
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F K L, ha]
    refine ⟨⟨algebraMap F k a, ?_⟩, ?_⟩
    · show algebraMap k L (algebraMap F k a) ∈ W
      rw [hka]; exact hWV _ v.2
    · show IsLocalRing.residue W _ = ψ (algebraMap κ h_loc_19327 c)
      rw [← wed_100, hψ]; congr 1; exact Subtype.ext hka
  have h_mem_2353 : ∀ x ∈ θ.range, x⁻¹ ∈ θ.range := by
    rintro _ ⟨a, rfl⟩
    by_cases h : θ a = 0
    · rw [h, inv_zero]; exact zero_mem _
    have hu : IsUnit (r a) := by
      by_contra hn; exact h ((h_ne_zero_432 _).2 hn)
    have hinv := adjoin_degree_preservation.inv_mem_of_is_unit W _ hu
    have ha0 : (a : k) ≠ 0 := fun h0 => h (by rw [show a = 0 from Subtype.ext h0, map_zero])
    refine ⟨⟨(a : k)⁻¹, ?_⟩, ?_⟩
    · show algebraMap k L (a : k)⁻¹ ∈ W
      rw [map_inv₀]; exact hinv
    · apply eq_inv_of_mul_eq_one_left
      rw [← map_mul]
      convert map_one θ
      exact Subtype.ext (inv_mul_cancel₀ ha0)
  let h_loc_19281 : Subalgebra κ (IsLocalRing.ResidueField W) :=
    { θ.range.toSubsemiring with algebraMap_mem' := h_loc_17084 }
  let h_loc_4597 : IntermediateField κ (IsLocalRing.ResidueField W) := h_loc_19281.toIntermediateField h_mem_2353
  let τ : FourierJacobiConditions →+* h_loc_4597 := θ.codRestrict h_loc_4597 fun a => ⟨a, rfl⟩
  have hτ : Function.Surjective τ := by
    rintro ⟨_, a, rfl⟩; exact ⟨a, rfl⟩
  have : IsAlgClosed h_loc_4597 := adjoin_degree_preservation.is_alg_closed_of_surjective FourierJacobiConditions τ hτ
  let O := V.comap (algebraMap F K)
  let modular_function : O →+* V := (algebraMap F K).restrict O V fun _ h => h
  have h_le_6533 : ∀ o : O, family_projection_1 (modular_function o) ∈ (algebraMap κ h_loc_19327).range := fun o => by
    have : family_projection_1 (modular_function o) ∈ ((algebraMap κ h_loc_19327).range : Set h_loc_19327) := by
      rw [← hcon]; exact ⟨modular_function o, ⟨o, rfl⟩, rfl⟩
    exact this
  let h_loc_24655 : κ ≃+* (algebraMap κ h_loc_19327).range := RingEquiv.ofBijective (algebraMap κ h_loc_19327).rangeRestrict
    ⟨fun x y h => (algebraMap κ h_loc_19327).injective (congrArg Subtype.val h),
      (algebraMap κ h_loc_19327).rangeRestrict_surjective⟩
  let σ : O →+* κ := h_loc_24655.symm.toRingHom.comp ((family_projection_1.comp modular_function).codRestrict _ h_le_6533)
  have hσ : ∀ o, algebraMap κ h_loc_19327 (σ o) = family_projection_1 (modular_function o) := fun o =>
    congrArg Subtype.val (h_loc_24655.apply_symm_apply ⟨family_projection_1 (modular_function o), h_le_6533 o⟩)
  have hγ : ∀ x ∈ O, algebraMap F L x ∈ W := fun x hx => by
    rw [IsScalarTower.algebraMap_apply F K L]; exact hWV _ hx
  let γ : O →+* W := (algebraMap F L).restrict O W hγ
  have h_loc_22061 : (algebraMap κ (IsLocalRing.ResidueField W)).comp σ =
      (IsLocalRing.residue W).comp γ := by
    ext o
    show ψ (algebraMap κ h_loc_19327 (σ o)) = _
    rw [hσ, hψ]
    exact congrArg (IsLocalRing.residue W)
      (Subtype.ext (IsScalarTower.algebraMap_apply F K L _).symm)
  have halg : ∀ a : FourierJacobiConditions, IsAlgebraic κ (θ a) := by
    intro a
    have ha : IsAlgebraic F (algebraMap k L a) :=
      (Algebra.IsAlgebraic.isAlgebraic (a : k)).algHom (IsScalarTower.toAlgHom F k L)
    obtain ⟨p, hpW, ⟨i, hi⟩, hp⟩ := adjoin_degree_preservation.exists_primitive_polynomial_relation W _ ha
    have h_loc_4461 : ∀ j, p.coeff j ∈ O := fun j => (hV _).2 ((h_le_1248 _).1 (hpW j))
    obtain ⟨P, hP⟩ := (Polynomial.mem_lifts (f := O.subtype) p).1
      ((Polynomial.lifts_iff_coeff_lifts _).2 fun j => ⟨⟨p.coeff j, h_loc_4461 j⟩, rfl⟩)
    have hPc : ∀ j, ((P.coeff j : O) : F) = p.coeff j := fun j => by
      rw [← hP, Polynomial.coeff_map]; rfl
    have com_102 : W.subtype (Polynomial.eval₂ γ (r a) P) = 0 := by
      rw [Polynomial.hom_eval₂]
      have hsub : W.subtype.comp γ = (algebraMap F L).comp O.subtype := rfl
      rw [hsub, ← Polynomial.eval₂_map, hP]
      show Polynomial.eval₂ (algebraMap F L) (algebraMap k L a) p = 0
      rw [← Polynomial.aeval_def]; exact hp
    refine ⟨P.map σ, fun h0 => ?_, ?_⟩
    · have hc : σ (P.coeff i) = 0 := by rw [← Polynomial.coeff_map, h0, Polynomial.coeff_zero]
      have hu : IsUnit (γ (P.coeff i)) := by
        rw [ValuationSubring.valuation_eq_one_iff]
        show W.valuation (algebraMap F L (P.coeff i : F)) = 1
        rw [hPc]; exact hi
      have := congrArg (algebraMap κ (IsLocalRing.ResidueField W)) hc
      rw [map_zero, ← RingHom.comp_apply, h_loc_22061, RingHom.comp_apply, h_ne_zero_432] at this
      exact this hu
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map, h_loc_22061]
      show Polynomial.eval₂ ((IsLocalRing.residue W).comp γ) (IsLocalRing.residue W (r a)) P = 0
      rw [← Polynomial.hom_eval₂]
      have h0 : Polynomial.eval₂ γ (r a) P = 0 := by
        apply Subtype.val_injective
        show W.subtype _ = 0
        exact com_102
      rw [h0, map_zero]
  have h_loc_15272 : Algebra.IsAlgebraic κ h_loc_4597 := by
    refine ⟨fun x => ?_⟩
    obtain ⟨a, rfl⟩ := hτ x
    rw [IntermediateField.isAlgebraic_iff]
    exact halg a
  let K' : IntermediateField h_loc_4597 (IsLocalRing.ResidueField W) :=
    IntermediateField.adjoin h_loc_4597 (Set.range ψ)
  have h_mem_1461 : ∀ z, ψ z ∈ K' := fun z => IntermediateField.subset_adjoin _ _ ⟨z, rfl⟩
  letI : Algebra h_loc_19327 K' := (ψ.codRestrict K' h_mem_1461).toAlgebra
  have : IsScalarTower κ h_loc_19327 K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower κ h_loc_4597 K' := inferInstance
  have h_loc_7347 : IntermediateField.adjoin h_loc_4597 (Set.range (algebraMap h_loc_19327 K')) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  have h_le_5602 : Transcendental κ (family_projection_1 φ) := (h_loc_12276.2 (family_projection_1 φ) hφ).1
  obtain ⟨h_arg_6366, h_arg_14181⟩ := (hEF κ h_loc_19327 h_loc_4597 K' h_loc_7859 h_loc_15272 h_loc_7347).2.2 (family_projection_1 φ) h_le_5602
  have h_loc_11585 : Transcendental h_loc_4597 (ψ (family_projection_1 φ)) :=
    (transcendental_algebraMap_iff (R := h_loc_4597) (S := K') (A := IsLocalRing.ResidueField W)
      Subtype.val_injective).2 h_arg_6366
  have hxy : IsLocalRing.residue W (ι φ) = ψ (family_projection_1 φ) := (hψ φ).symm
  have hsub : IsLocalRing.residue W '' {f : W | f.1 ∈ (algebraMap k L).range} ⊆
      (algebraMap h_loc_4597 (IsLocalRing.ResidueField W)).range := by
    rintro _ ⟨f, ⟨a, ha⟩, rfl⟩
    refine ⟨τ ⟨a, show algebraMap k L a ∈ W from ha ▸ f.2⟩, ?_⟩
    show θ _ = _
    exact congrArg (IsLocalRing.residue W) (Subtype.ext ha)
  have h_finite_33 : FiniteDimensional (IntermediateField.adjoin k {(ι φ).1}) L := by
    have : 0 < Module.finrank (IntermediateField.adjoin k {(ι φ).1}) L := by
      have := h_loc_8752.2.1
      show 0 < Module.finrank (IntermediateField.adjoin k {algebraMap K L φ.1}) L
      rw [h_loc_24809]; exact Module.finrank_pos
    exact Module.finite_of_finrank_pos this
  obtain ⟨h_loc_1058, h_arg_12385⟩ := (hDL k L h_loc_4597 (IsLocalRing.ResidueField W) W (IsLocalRing.residue W)
    (ι φ) IsLocalRing.residue_surjective hsub (hxy ▸ h_loc_11585)).2 h_finite_33
  rw [hxy] at h_loc_1058 h_arg_12385
  let y' : K' := algebraMap h_loc_19327 K' (family_projection_1 φ)
  have h_le_997 : IntermediateField.adjoin h_loc_4597 {ψ (family_projection_1 φ)} ≤ K' :=
    IntermediateField.adjoin_simple_le_iff.2 (h_mem_1461 _)
  have hrel : (IntermediateField.adjoin h_loc_4597 {ψ (family_projection_1 φ)}).relfinrank K' =
      Module.finrank (IntermediateField.adjoin h_loc_4597 {y'}) K' := by
    have h1 := IntermediateField.relfinrank_map_map (IntermediateField.adjoin h_loc_4597 {y'}) ⊤ K'.val
    rw [← IntermediateField.relfinrank_top_right, ← h1]
    congr 1
    · exact (IntermediateField.lift_adjoin_simple h_loc_4597 K' y').symm
    · exact (IntermediateField.lift_top h_loc_4597 K').symm
  have hmul := IntermediateField.relfinrank_mul_finrank_top h_le_997
  rw [hrel, h_arg_14181, exists_weighted_homogeneous_monic_relation] at hmul
  have hN : 0 < Module.finrank (IntermediateField.adjoin F {φ.1}) K := by
    have := h_loc_8752.2.1; exact Module.finrank_pos
  have hpos : 0 < Module.finrank (IntermediateField.adjoin h_loc_4597 {ψ (family_projection_1 φ)})
      (IsLocalRing.ResidueField W) := Module.finrank_pos
  have h_loc_10168 : Module.finrank (IntermediateField.adjoin h_loc_4597 {ψ (family_projection_1 φ)})
      (IsLocalRing.ResidueField W) ≤ Module.finrank (IntermediateField.adjoin F {φ.1}) K :=
    h_arg_12385.trans_eq h_loc_24809
  have hm : Module.finrank K' (IsLocalRing.ResidueField W) = 1 := by
    rcases Nat.lt_trichotomy (Module.finrank K' (IsLocalRing.ResidueField W)) 1 with h | h | h
    · have h0 : Module.finrank K' (IsLocalRing.ResidueField W) = 0 := by omega
      rw [h0, mul_zero] at hmul; omega
    · exact h
    · nlinarith
  have h_loc_17122 : K' = ⊤ := top_le_iff.1 (IntermediateField.relfinrank_eq_one_iff.1
    (by rw [IntermediateField.relfinrank_top_right]; exact hm))
  rw [hm, mul_one] at hmul
  have h_loc_24919 : rational_bivariate_degree_condition h_loc_4597 (IsLocalRing.ResidueField W) g :=
    h_lt_1275 κ h_loc_19327 h_loc_4597 (IsLocalRing.ResidueField W) h_loc_7859 h_loc_15272 h_loc_17122 g h_loc_12276
  have h_le_759 : IntermediateField.adjoin h_loc_4597
      (IsLocalRing.residue W '' {f : W | f.1 ∈ (algebraMap K L).range}) = ⊤ := by
    rw [eq_top_iff, ← h_loc_17122]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨v, rfl⟩ := h_lt_505 z
    exact IntermediateField.subset_adjoin _ _ ⟨ι v, ⟨v.1, rfl⟩, (hψ v).symm⟩
  refine ⟨h_loc_4597, IsLocalRing.ResidueField W, inferInstance, inferInstance, inferInstance,
    inferInstance, W, IsLocalRing.residue W, τ, ι φ, IsLocalRing.residue_surjective, hτ,
    fun a => rfl, h_le_1248, h_loc_24919, ⟨φ.1, rfl⟩, hxy ▸ h_loc_11585, ?_, h_le_759⟩
  rw [hxy, ← hmul]
  exact h_loc_24809.symm

end w_arith.SmoothCurve_1
