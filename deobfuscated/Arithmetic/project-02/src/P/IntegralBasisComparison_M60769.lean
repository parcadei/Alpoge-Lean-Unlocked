import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

namespace ValuedFieldEquivalence

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

private def semilinear_symm (φ : SemilinearFieldEquiv k F F') : SemilinearFieldEquiv k F' F where
  σ := φ.σ.symm
  τ := φ.τ.symm
  comm c := by
    apply φ.σ.injective
    rw [RingEquiv.apply_symm_apply, φ.comm, RingEquiv.apply_symm_apply]

private def twisted_field (_φ : SemilinearFieldEquiv k F F') : Type := Ω[F'⁄k]

noncomputable local instance (φ : SemilinearFieldEquiv k F F') : AddCommGroup (twisted_field φ) :=
  inferInstanceAs (AddCommGroup Ω[F'⁄k])

noncomputable local instance (φ : SemilinearFieldEquiv k F F') : Module F (twisted_field φ) :=
  Module.compHom Ω[F'⁄k] φ.σ.toRingHom

noncomputable local instance (φ : SemilinearFieldEquiv k F F') : Module k (twisted_field φ) :=
  Module.compHom Ω[F'⁄k] φ.τ.toRingHom

local instance (φ : SemilinearFieldEquiv k F F') : IsScalarTower k F (twisted_field φ) where
  smul_assoc c a := by
    show ∀ m : Ω[F'⁄k], φ.σ (c • a) • m = φ.τ c • (φ.σ a • m)
    intro m
    rw [Algebra.smul_def, map_mul, φ.comm, mul_smul, algebraMap_smul]

private noncomputable def twisted_derivation (φ : SemilinearFieldEquiv k F F') : Derivation k F (twisted_field φ) where
  toFun a := (KaehlerDifferential.D k F' (φ.σ a) : Ω[F'⁄k])
  map_add' a b := by
    show (KaehlerDifferential.D k F' (φ.σ (a + b)) : Ω[F'⁄k]) =
      KaehlerDifferential.D k F' (φ.σ a) + KaehlerDifferential.D k F' (φ.σ b)
    rw [map_add, map_add]
  map_smul' c a := by
    show (KaehlerDifferential.D k F' (φ.σ (c • a)) : Ω[F'⁄k]) =
      φ.τ c • KaehlerDifferential.D k F' (φ.σ a)
    rw [Algebra.smul_def, map_mul, φ.comm, ← Algebra.smul_def, Derivation.map_smul]
  map_one_eq_zero' := by
    show (KaehlerDifferential.D k F' (φ.σ 1) : Ω[F'⁄k]) = 0
    rw [map_one, Derivation.map_one_eq_zero]
  leibniz' a b := by
    show (KaehlerDifferential.D k F' (φ.σ (a * b)) : Ω[F'⁄k]) =
      φ.σ a • KaehlerDifferential.D k F' (φ.σ b) + φ.σ b • KaehlerDifferential.D k F' (φ.σ a)
    rw [map_mul, Derivation.leibniz]

private noncomputable def transport_differential (φ : SemilinearFieldEquiv k F F') (ω : Ω[F⁄k]) : Ω[F'⁄k] :=
  (twisted_derivation φ).liftKaehlerDifferential ω

private theorem map_kaehler_differential (φ : SemilinearFieldEquiv k F F') (s : F) :
    transport_differential φ (KaehlerDifferential.D k F s) = KaehlerDifferential.D k F' (φ.σ s) :=
  (twisted_derivation φ).liftKaehlerDifferential_comp_D s

private theorem transport_differential_zero (φ : SemilinearFieldEquiv k F F') : transport_differential φ 0 = 0 :=
  map_zero (twisted_derivation φ).liftKaehlerDifferential

private theorem differential_transport_add (φ : SemilinearFieldEquiv k F F') (ω η : Ω[F⁄k]) :
    transport_differential φ (ω + η) = transport_differential φ ω + transport_differential φ η :=
  map_add (twisted_derivation φ).liftKaehlerDifferential ω η

private theorem transport_differential_smul (φ : SemilinearFieldEquiv k F F') (a : F) (ω : Ω[F⁄k]) :
    transport_differential φ (a • ω) = φ.σ a • transport_differential φ ω :=
  (twisted_derivation φ).liftKaehlerDifferential.map_smul a ω

private theorem map_differential_smul (φ : SemilinearFieldEquiv k F F') (c : k) (ω : Ω[F⁄k]) :
    transport_differential φ (c • ω) = φ.τ c • transport_differential φ ω := by
  rw [← algebraMap_smul F c ω, transport_differential_smul, φ.comm, algebraMap_smul]

private theorem map_differential_left_inverse (φ : SemilinearFieldEquiv k F F') (ψ : SemilinearFieldEquiv k F' F)
    (h : ∀ a, ψ.σ (φ.σ a) = a) (ω : Ω[F⁄k]) : transport_differential ψ (transport_differential φ ω) = ω := by
  have hω : ω ∈ Submodule.span F (Set.range (KaehlerDifferential.D k F)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    rw [map_kaehler_differential, map_kaehler_differential, h]
  | zero => rw [transport_differential_zero, transport_differential_zero]
  | add x y _ _ hx hy => rw [differential_transport_add, differential_transport_add, hx, hy]
  | smul a x _ hx => rw [transport_differential_smul, transport_differential_smul, h, hx]

private def theta_specialization_locus (k F : Type) [Field k] [Field F] [Algebra k F] : Set (Ω[F⁄k]) :=
  {ω | ∀ P : Place_1 k F, ω ∈ AddSubmonoid.closure
      {η | ∃ r ∈ P.R, ∃ s ∈ P.R, η = r • KaehlerDifferential.D k F s}}

private theorem map_mem_specialization_locus (φ : SemilinearFieldEquiv k F F') {ω : Ω[F⁄k]}
    (hω : ω ∈ theta_specialization_locus k F) : transport_differential φ ω ∈ theta_specialization_locus k F' := by
  intro P'
  have hR : ∀ r : F, r ∈ (P'.eventually_siegel_family_estimate (semilinear_symm φ)).R → φ.σ r ∈ P'.R := by
    intro r hr
    rw [Place_1.eventually_siegel_family_estimate, ValuationSubring.mem_comap] at hr
    simpa [semilinear_symm] using hr
  refine AddSubmonoid.closure_induction (motive := fun x _ => transport_differential φ x ∈ AddSubmonoid.closure
      {η | ∃ r ∈ P'.R, ∃ s ∈ P'.R, η = r • KaehlerDifferential.D k F' s}) ?_ ?_ ?_
    (hω (P'.eventually_siegel_family_estimate (semilinear_symm φ)))
  · rintro x ⟨r, hr, s, hs, rfl⟩
    rw [transport_differential_smul, map_kaehler_differential]
    exact AddSubmonoid.subset_closure ⟨φ.σ r, hR r hr, φ.σ s, hR s hs, rfl⟩
  · rw [transport_differential_zero]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [differential_transport_add]
    exact add_mem hx hy

private theorem map_regular_differential (φ : SemilinearFieldEquiv k F F') {ω : Ω[F⁄k]}
    (hω : ω ∈ differential_submodule k F) : transport_differential φ ω ∈ differential_submodule k F' := by
  induction hω using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (map_mem_specialization_locus φ hx)
  | zero => rw [transport_differential_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [differential_transport_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_differential_smul]; exact Submodule.smul_mem _ _ hx

private noncomputable def semilinear_differential_equiv (φ : SemilinearFieldEquiv k F F') : differential_submodule k F ≃+ differential_submodule k F' where
  toFun ω := ⟨transport_differential φ ω, map_regular_differential φ ω.2⟩
  invFun η := ⟨transport_differential (semilinear_symm φ) η, map_regular_differential (semilinear_symm φ) η.2⟩
  left_inv ω := Subtype.ext (map_differential_left_inverse φ (semilinear_symm φ) φ.σ.symm_apply_apply ω)
  right_inv η := Subtype.ext (map_differential_left_inverse (semilinear_symm φ) φ φ.σ.apply_symm_apply η)
  map_add' ω η := Subtype.ext (differential_transport_add φ ω η)

private theorem integral_basis_comparison (φ : SemilinearFieldEquiv k F F') : prime_matrix_condition_of_siegel_geometry k F' = prime_matrix_condition_of_siegel_geometry k F := by
  unfold prime_matrix_condition_of_siegel_geometry
  rw [Module.finrank, Module.finrank,
    rank_eq_of_equiv_equiv φ.τ (semilinear_differential_equiv φ) φ.τ.bijective fun c ω => Subtype.ext
      (map_differential_smul φ c ω)]

private theorem algebra_map_mem_adjoin (φ : SemilinearFieldEquiv k F F') (x : F) {a : F}
    (ha : a ∈ IntermediateField.adjoin k {x}) :
    φ.σ a ∈ IntermediateField.adjoin k {φ.σ x} := by
  let L : IntermediateField k F :=
    ((IntermediateField.adjoin k {φ.σ x}).toSubfield.comap φ.σ.toRingHom).toIntermediateField
      fun c => by
        show φ.σ (algebraMap k F c) ∈ IntermediateField.adjoin k {φ.σ x}
        rw [φ.comm]
        exact IntermediateField.algebraMap_mem _ _
  have hle : IntermediateField.adjoin k {x} ≤ L := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.subset_adjoin k {φ.σ x} (Set.mem_singleton _)
  exact hle ha

private theorem transcendental_map (φ : SemilinearFieldEquiv k F F') {x : F} (hx : Transcendental k x) :
    Transcendental k (φ.σ x) := by
  rintro ⟨p, hp, hpx⟩
  apply hx
  refine ⟨p.map φ.τ.symm.toRingHom, (Polynomial.map_ne_zero_iff φ.τ.symm.injective).mpr hp, ?_⟩
  apply φ.σ.injective
  have hcomp : φ.σ.toRingHom.comp ((algebraMap k F).comp φ.τ.symm.toRingHom) = algebraMap k F' := by
    ext c
    simp [φ.comm]
  change φ.σ.toRingHom (Polynomial.aeval x (p.map φ.τ.symm.toRingHom)) = φ.σ 0
  rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, hcomp,
    ← Polynomial.aeval_def]
  exact hpx

private theorem curve_function_field_of_semilinear_equiv [hF : IsCurveFunctionField k F] (φ : SemilinearFieldEquiv k F F') : IsCurveFunctionField k F' := by
  obtain ⟨x, hx, hfin⟩ := hF.group_scheme_of_fiber_conditions
  refine ⟨hF.is_alg_closed, hF.field_identity_eq, φ.σ x, transcendental_map φ hx, ?_⟩
  have hlo_120 : ∀ b ∈ IntermediateField.adjoin k {φ.σ x},
      φ.σ.symm b ∈ IntermediateField.adjoin k {x} := fun b hb => by
    have := algebra_map_mem_adjoin (semilinear_symm φ) (φ.σ x) hb
    simpa [semilinear_symm] using this
  let restr : IntermediateField.adjoin k {x} →+* IntermediateField.adjoin k {φ.σ x} :=
    φ.σ.toRingHom.restrict _ _ fun a ha => algebra_map_mem_adjoin φ x ha
  have hbij : Function.Bijective restr := by
    refine ⟨fun a b hab => Subtype.ext (φ.σ.injective (congrArg Subtype.val hab)), fun b => ?_⟩
    exact ⟨⟨φ.σ.symm b, hlo_120 b b.2⟩, Subtype.ext (φ.σ.apply_symm_apply b)⟩
  have hrank := rank_eq_of_equiv_equiv restr φ.σ.toAddEquiv hbij fun a m => by
    show φ.σ ((a : F) * m) = φ.σ (a : F) * φ.σ m
    exact map_mul φ.σ (a : F) m
  have hlt : Module.rank (IntermediateField.adjoin k {x}) F < Cardinal.aleph0 :=
    Module.rank_lt_aleph0_iff.mpr hfin
  rw [hrank] at hlt
  exact Module.rank_lt_aleph0_iff.mp hlt

end ValuedFieldEquivalence

theorem valuation_intermediate_field_reduction : intermediate_valuation_property_3 := by
  intro _ _ k F F' _ _ _ _ _ _ φ
  exact ⟨ValuedFieldEquivalence.curve_function_field_of_semilinear_equiv φ, ValuedFieldEquivalence.integral_basis_comparison φ⟩

end w_arith.IntermediateFieldIndependence_2
