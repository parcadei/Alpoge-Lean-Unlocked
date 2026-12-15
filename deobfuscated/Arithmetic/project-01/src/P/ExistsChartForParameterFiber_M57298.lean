import P.EtaleSolution_M10272

namespace is_dependent_over_set

open CategoryTheory AlgebraicGeometry Limits MvPolynomial int_106 PairedCoreHypotheses
namespace SchemeGeometry_5

variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme.{0}} {U : Y.Opens} {P Q : Spec (.of R) ⟶ Y}

noncomputable def embedding_evaluation_linear (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem eval_eq_quadratic_remainder (h : ⊤ ≤ P ⁻¹ᵁ U) (s) : ev P U s = embedding_evaluation_linear h s := dif_pos h

theorem map_witt_eval_1 (h : ⊤ ≤ P ⁻¹ᵁ U) (w : R →+* S) :
    ⊤ ≤ (specMap_1 w ≫ P) ⁻¹ᵁ U ∧ ∀ s, ev (specMap_1 w ≫ P) U s = w (ev P U s) := by
  have h' : ⊤ ≤ (specMap_1 w ≫ P) ⁻¹ᵁ U := fun x _ => h (Set.mem_univ (specMap_1 w x))
  refine ⟨h', fun s => ?_⟩
  rw [ev, ev, dif_pos h, dif_pos h', ← Scheme.Hom.appLE_comp_appLE (specMap_1 w) P U ⊤ ⊤ h le_rfl]
  exact congrArg (fun f => f.hom (P.appLE U ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom w))

theorem rep (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) : specMap_1 (embedding_evaluation_linear h) ≫ hU.fromSpec = P := by
  have := IsAffineOpen.SpecMap_appLE_fromSpec P hU (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at this
  change Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, this, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]

theorem ext (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) (h' : ⊤ ≤ Q ⁻¹ᵁ U)
    (e : ∀ s, ev P U s = ev Q U s) : P = Q := by
  rw [← rep hU h, ← rep hU h', show embedding_evaluation_linear h = embedding_evaluation_linear h' from RingHom.ext fun s => by
    rw [← eval_eq_quadratic_remainder, ← eval_eq_quadratic_remainder, e]]

theorem from_spec_eval_of_is_affine_open (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* R) :
    ⊤ ≤ (specMap_1 φ ≫ hU.fromSpec) ⁻¹ᵁ U ∧ ∀ s, ev (specMap_1 φ ≫ hU.fromSpec) U s = φ s := by
  have h : ⊤ ≤ (specMap_1 φ ≫ hU.fromSpec) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self]
    exact le_rfl
  refine ⟨h, fun s => ?_⟩
  have := Spec.map_injective ((cancel_mono hU.fromSpec).1 (rep hU h))
  rw [eval_eq_quadratic_remainder h]
  exact congrArg (fun f => f.hom s) this

theorem is_unit_at_iff_valuation_eq_one (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s ↔ IsUnit (ev P U s) := by
  have := Scheme.basicOpen_appLE P ⊤ U h s
  rw [top_inf_eq, basicOpen_eq_of_affine'] at this
  rw [← this, ev, dif_pos h]
  generalize (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) = r
  refine ⟨fun k => by_contra fun n => ?_,
    fun k p _ m => p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ m k)⟩
  obtain ⟨I, hI, m⟩ := exists_max_ideal_of_mem_nonunits n
  exact k (Set.mem_univ (⟨I, hI.isPrime⟩ : PrimeSpectrum R)) m

end SchemeGeometry_5

open SchemeGeometry_5
variable {K : Type} [Field K] {X : Over (Spec (.of K))} {ι : Type} (c : SmoothCoordinateFrame X ι)

theorem SmoothCoordinateFrame.exists_etale_solution {R : Type} [CommRing R] [IsLocalRing R] (P : Spec (.of R) ⟶ X.left) :
    ∃ x, c.EtaleSolution P x := by
  have : P (IsLocalRing.closedPoint R) ∈ ⨆ j, c.U j := by rw [c.cover]; trivial
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 this
  have h := (Scheme.preimage_eq_top_of_closedPoint_mem P hj).ge
  have e : ev P (c.U j) (c.t j j) = 1 := by rw [c.one, eval_eq_quadratic_remainder h, map_one]
  exact ⟨fun i => ev P (c.U j) (c.t j i), j, h, by simp [e], fun i => by simp [e]⟩

theorem SmoothCoordinateFrame.EtaleSolution.exists_chart_for_parameter_fiber {R : Type} [CommRing R] {P : Spec (.of R) ⟶ X.left} {x : ι → R}
    (h : c.EtaleSolution P x) (j : ι) : (⊤ ≤ P ⁻¹ᵁ c.U j ↔ IsUnit (x j)) ∧
      (IsUnit (x j) → ∀ i, x i = x j * ev P (c.U j) (c.t j i)) := by
  obtain ⟨k, h1, h2, h3⟩ := h
  have e : ⊤ ≤ P ⁻¹ᵁ c.U j ↔ IsUnit (x j) := by
    rw [h3 j, IsUnit.mul_iff, and_iff_right h2, ← is_unit_at_iff_valuation_eq_one h1, ← c.inf, Scheme.Hom.preimage_inf, le_inf_iff,
      and_iff_right h1]
  refine ⟨e, fun u i => ?_⟩
  rw [h3 i, h3 j, c.mul R P j k i (e.2 u) h1, mul_assoc]

theorem SmoothCoordinateFrame.EtaleSolution.smul {R : Type} [CommRing R] {P : Spec (.of R) ⟶ X.left} {x y : ι → R}
    (h : c.EtaleSolution P x) : c.EtaleSolution P y ↔ ∃ a : Rˣ, y = a • x := by
  constructor
  · rintro ⟨j, h1, ⟨b, hb⟩, h3⟩
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := h.exists_chart_for_parameter_fiber c j
    obtain ⟨a, ha⟩ := shifted_commutator_sandwich_eq_zero.1 h1
    refine ⟨b * a⁻¹, funext fun i => ?_⟩
    rw [h3 i, Pi.smul_apply, mul_106 ⟨a, ha⟩ i, ← ha, ← hb, Units.smul_def, smul_eq_mul, Units.val_mul,
      mul_assoc, Units.inv_mul_cancel_left]
  · rintro ⟨a, rfl⟩
    obtain ⟨j, h1, h2, h3⟩ := h
    refine ⟨j, h1, a.isUnit.mul h2, fun i => ?_⟩
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    rw [h3 i, mul_assoc]

theorem SmoothCoordinateFrame.EtaleSolution.map {R R' : Type} [CommRing R] [CommRing R'] (ψ : R →+* R')
    {P : Spec (.of R) ⟶ X.left} {x : ι → R} (h : c.EtaleSolution P x) :
    c.EtaleSolution (specMap_1 ψ ≫ P) fun i => ψ (x i) := by
  obtain ⟨j, h1, h2, h3⟩ := h
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := map_witt_eval_1 h1 ψ
  exact ⟨j, shifted_commutator_sandwich_eq_zero, h2.map ψ, fun i => by rw [mul_106, ← map_mul, ← h3]⟩

theorem SmoothCoordinateFrame.EtaleSolution.ext {R : Type} [CommRing R] {e : K →+* R} {P Q : spec e ⟶ X} {x : ι → R}
    (h : c.EtaleSolution P.left x) (k : c.EtaleSolution Q.left x) : P = Q := by
  obtain ⟨j, h1, h2, h3⟩ := h
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := k.exists_chart_for_parameter_fiber c j
  refine Over.OverMorphism.ext (SchemeGeometry_5.ext (c.vanishing_of_homogeneous_saturation j) h1 (shifted_commutator_sandwich_eq_zero.2 h2) fun s => ?_)
  obtain ⟨p, hp⟩ := c.gen j s
  rw [hp R e P h1, hp R e Q (shifted_commutator_sandwich_eq_zero.2 h2)]
  exact congrArg (eval₂ e · p) (funext fun i => h2.mul_left_cancel ((h3 i).symm.trans (mul_106 h2 i)))

theorem SmoothCoordinateFrame.EtaleSolution.ten_variable_degree_induction {F Ω : Type} [Field F] [Field Ω] (e : K →+* F) (ψ : F →+* Ω)
    {P : spec (ψ.comp e) ⟶ X} {x : ι → F} (h : c.EtaleSolution P.left fun i => ψ (x i)) :
    ∃ Q : spec e ⟶ X, c.EtaleSolution Q.left x ∧ specMap_1 ψ ≫ Q.left = P.left := by
  obtain ⟨j, h1, h2, h3⟩ := h
  have e1 : ∀ s, ∃ y, ψ y = embedding_evaluation_linear h1 s := fun s => by
    obtain ⟨p, hp⟩ := c.gen j s
    refine ⟨eval₂ e (fun i => x i / x j) p, ?_⟩
    rw [← eval_eq_quadratic_remainder, hp Ω _ P h1, eval₂_comp_left]
    refine congrArg (eval₂ _ · p) (funext fun i => ?_)
    rw [Function.comp_apply, map_div₀, div_eq_iff h2.ne_zero, mul_comm]
    exact h3 i
  choose f hf using e1
  let φ : Γ(X.left, c.U j) →+* F :=
    { toFun := f
      map_one' := ψ.injective (by simp [hf])
      map_mul' a b := ψ.injective (by simp [hf])
      map_zero' := ψ.injective (by simp [hf])
      map_add' a b := ψ.injective (by simp [hf]) }
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := from_spec_eval_of_is_affine_open (c.vanishing_of_homogeneous_saturation j) φ
  have e2 : specMap_1 ψ ≫ specMap_1 φ ≫ (c.vanishing_of_homogeneous_saturation j).fromSpec = P.left := by
    rw [← rep (c.vanishing_of_homogeneous_saturation j) h1, show embedding_evaluation_linear h1 = ψ.comp φ from RingHom.ext fun s => (hf s).symm,
      ← Category.assoc]
    exact congrArg (· ≫ _) (Spec.map_comp (CommRingCat.ofHom φ) (CommRingCat.ofHom ψ)).symm
  refine ⟨Over.homMk (specMap_1 φ ≫ (c.vanishing_of_homogeneous_saturation j).fromSpec) ?_, ⟨j, shifted_commutator_sandwich_eq_zero, ?_, fun i => ψ.injective ?_⟩, e2⟩
  · obtain ⟨g, hg⟩ := Spec.map_surjective ((specMap_1 φ ≫ (c.vanishing_of_homogeneous_saturation j).fromSpec) ≫ X.hom)
    have spe_100 : Spec.map (g ≫ CommRingCat.ofHom ψ) = specMap_1 (ψ.comp e) := by
      rw [Spec.map_comp, hg, ← Category.assoc]
      exact (congrArg (· ≫ X.hom) e2).trans (Over.w P)
    have finite_prime_condition_of_max_valuation_diff : g = CommRingCat.ofHom e := CommRingCat.hom_ext (RingHom.ext fun a =>
      ψ.injective (congrArg (fun f => f.hom a) (Spec.map_injective spe_100)))
    exact hg.symm.trans (congrArg Spec.map finite_prime_condition_of_max_valuation_diff)
  · exact Ne.isUnit fun m => h2.ne_zero (by simp [m])
  · refine (h3 i).trans ?_
    rw [map_mul, eval_eq_quadratic_remainder h1, ← hf]
    exact congrArg (fun a => ψ (x j) * ψ a) (mul_106 _).symm

theorem homogeneous_mem_span_of_degree_gt {Ω : Type} [Field Ω] [IsAlgClosed Ω] (e : K →+* Ω) (T : Over (Spec (.of K)))
    [LocallyOfFiniteType T.hom] : residue_polynomial_condition (Set.range fun P : spec e ⟶ T => P.left) := by
  intro C V hC hV h
  have : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace T.hom
  obtain ⟨x, h1, hx⟩ := nonempty_inter_closedPoints h (hC.isLocallyClosed.inter hV.isLocallyClosed)
  have : IsFinite (T.left.fromSpecResidueField x ≫ T.hom) := by
    have := isClosed_singleton_iff_isClosedImmersion.1 hx
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  obtain ⟨g, hg⟩ := Spec.map_surjective (T.left.fromSpecResidueField x ≫ T.hom)
  have i : g.hom.IsIntegral := by
    rw [← IsIntegralHom.SpecMap_iff, hg]
    infer_instance
  let _ := g.hom.toAlgebra
  let _ := e.toAlgebra
  have : Algebra.IsIntegral K (T.left.residueField x) := ⟨i⟩
  let l : T.left.residueField x →ₐ[K] Ω := IsAlgClosed.lift
  refine ⟨_, ⟨Over.homMk (specMap_1 l.toRingHom ≫ T.left.fromSpecResidueField x) ?_, rfl⟩, ?_⟩
  · rw [Category.assoc, ← hg]
    exact (Spec.map_comp _ _).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext l.commutes)))
  · rintro _ ⟨y, rfl⟩
    change T.left.fromSpecResidueField x (specMap_1 l.toRingHom y) ∈ _
    rwa [Scheme.fromSpecResidueField_apply]

end is_dependent_over_set
