import P.ArithmeticGeometryCondition_M56513

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MvPolynomial

noncomputable section

variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme} {U : Y.Opens} {P Q : Spec (.of R) ⟶ Y}

def affine_point_eval (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem value_eq_affine_point_eval (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : value_1 P U s = affine_point_eval h s :=
  dite_eq_left h

theorem value_spec_map_comp (h : ⊤ ≤ P ⁻¹ᵁ U) (f : R →+* S) :
    ⊤ ≤ (specMap_1 f ≫ P) ⁻¹ᵁ U ∧ ∀ s, value_1 (specMap_1 f ≫ P) U s = f (value_1 P U s) := by
  have h' : ⊤ ≤ (specMap_1 f ≫ P) ⁻¹ᵁ U := fun x _ => h (Set.mem_univ (specMap_1 f x))
  refine ⟨h', fun s => ?_⟩
  rw [value_1, value_1, dite_eq_left h, dite_eq_left h',
    ← Scheme.Hom.appLE_comp_appLE (specMap_1 f) P U ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (P.appLE U ⊤ h s)) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f))

theorem affine_eval_recovers_point (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) :
    specMap_1 (affine_point_eval h) ≫ hU.fromSpec = P := by
  have := IsAffineOpen.SpecMap_appLE_fromSpec P hU (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at this
  change Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, this, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]

theorem value_from_affine_spec (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* R) :
    ⊤ ≤ (specMap_1 φ ≫ hU.fromSpec) ⁻¹ᵁ U ∧ ∀ s, value_1 (specMap_1 φ ≫ hU.fromSpec) U s = φ s := by
  have h : ⊤ ≤ (specMap_1 φ ≫ hU.fromSpec) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self]
    exact le_rfl
  refine ⟨h, fun s => ?_⟩
  have := Spec.map_injective ((cancel_mono hU.fromSpec).1 (affine_eval_recovers_point hU h))
  rw [value_eq_affine_point_eval h]
  exact congrArg (fun f => f.hom s) this

theorem gap_basis_polynomial_identity (hU : IsAffineOpen U) (hP : ⊤ ≤ P ⁻¹ᵁ U) (hQ : ⊤ ≤ Q ⁻¹ᵁ U)
    (e : ∀ s, value_1 P U s = value_1 Q U s) : P = Q := by
  rw [← affine_eval_recovers_point hU hP, ← affine_eval_recovers_point hU hQ,
    show affine_point_eval hP = affine_point_eval hQ from RingHom.ext fun s => by
    rw [← value_eq_affine_point_eval, ← value_eq_affine_point_eval, e]]

theorem preimage_basic_open_top_iff_unit (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s ↔ IsUnit (value_1 P U s) := by
  have := Scheme.basicOpen_appLE P ⊤ U h s
  rw [top_inf_eq, basicOpen_eq_of_affine'] at this
  rw [← this, value_1, dite_eq_left h]
  generalize (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) = r
  refine ⟨fun k => by_contra fun n => ?_,
    fun k p _ m => p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ m k)⟩
  obtain ⟨I, hI, m⟩ := exists_max_ideal_of_mem_nonunits n
  exact k (Set.mem_univ (⟨I, hI.isPrime⟩ : PrimeSpectrum R)) m

namespace AbelianVariety_1

variable {K : Ground_1} {A : AbelianVariety_1 K} {m : ℕ} (c : A.AffineRatioCover m)

namespace AffineRatioCover

def const (j : Fin m) : K →+* Γ(A.X.left, c.domain j) :=
  (Spec.preimage ((c.affine j).fromSpec ≫ A.X.hom)).hom

theorem spec_map_const (j : Fin m) : specMap_1 (c.const j) = (c.affine j).fromSpec ≫ A.X.hom :=
  Spec.map_preimage _

def point_value_alg_hom (j : Fin m) : MvPolynomial (Fin m) K →+* Γ(A.X.left, c.domain j) :=
  eval₂Hom (c.const j) (c.ratio j)

variable {c} {e : K →+* R} {j : Fin m}

theorem affine_point_eval_comp_const (P : A.FieldValuedPoint e) (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j) :
    (affine_point_eval h).comp (c.const j) = e := by
  have w : P.left ≫ A.X.hom = specMap_1 e := Over.w P
  rw [← affine_eval_recovers_point (c.affine j) h, Category.assoc, ← spec_map_const] at w
  simp only [specMap_1] at w
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at w
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective w)

theorem point_value_eq_eval (P : A.FieldValuedPoint e) (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j) (p : MvPolynomial (Fin m) K) :
    value_1 P.left _ (c.point_value_alg_hom j p) = p.eval₂ e fun i => value_1 P.left _ (c.ratio j i) := by
  simp only [value_eq_affine_point_eval h, point_value_alg_hom, coe_eval₂Hom, eval₂_comp_left, affine_point_eval_comp_const P h]
  rfl

theorem point_value_surjective (j : Fin m) : Function.Surjective (c.point_value_alg_hom j) := by
  intro s
  obtain ⟨p, hp⟩ := c.generate j s
  let P : A.FieldValuedPoint (c.const j) := Over.homMk (c.affine j).fromSpec (c.spec_map_const j).symm
  have key := value_from_affine_spec (c.affine j) (RingHom.id _)
  simp only [specMap_1, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp] at key
  refine ⟨p, ?_⟩
  have := hp _ (c.const j) P key.1
  simp only [P, Over.homMk_left, key.2, RingHom.id_apply] at this
  rw [this]
  rfl

theorem value_ratio_self {P : Spec (.of R) ⟶ A.X.left} (h : ⊤ ≤ P ⁻¹ᵁ c.domain j) : value_1 P _ (c.ratio j j) = 1 := by
  rw [c.tangent_minor_self_eq_one, value_eq_affine_point_eval h, map_one]

theorem mem_chart_iff_is_unit_ratio {P : Spec (.of R) ⟶ A.X.left} (h : ⊤ ≤ P ⁻¹ᵁ c.domain j) (i : Fin m) :
    ⊤ ≤ P ⁻¹ᵁ c.domain i ↔ IsUnit (value_1 P _ (c.ratio j i)) := by
  rw [← preimage_basic_open_top_iff_unit h, ← c.inf_eq]
  exact ⟨fun hi x hx => ⟨h hx, hi hx⟩, fun hu x hx => (hu hx).2⟩

theorem point_ext_of_affine_germs {P Q : A.FieldValuedPoint e} (hP : ⊤ ≤ P.left ⁻¹ᵁ c.domain j) (hQ : ⊤ ≤ Q.left ⁻¹ᵁ c.domain j)
    (wed_100 : ∀ i, value_1 P.left _ (c.ratio j i) = value_1 Q.left _ (c.ratio j i)) : P = Q := by
  refine Over.OverMorphism.ext (gap_basis_polynomial_identity (c.affine j) hP hQ fun s => ?_)
  obtain ⟨p, rfl⟩ := c.point_value_surjective j s
  rw [point_value_eq_eval P hP, point_value_eq_eval Q hQ]
  exact congrArg (fun g => eval₂ e g p) (funext wed_100)

theorem cone_condition_of_prime_windows (φ : Γ(A.X.left, c.domain j) →+* R) (hφ : φ.comp (c.const j) = e) :
    ∃ P : A.FieldValuedPoint e, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ ∀ s, value_1 P.left _ s = φ s := by
  refine ⟨Over.homMk (specMap_1 φ ≫ (c.affine j).fromSpec) ?_, value_from_affine_spec (c.affine j) φ⟩
  change (specMap_1 φ ≫ (c.affine j).fromSpec) ≫ A.X.hom = specMap_1 e
  rw [Category.assoc, ← spec_map_const, ← hφ]
  simp [specMap_1, Spec.map_comp]

end AffineRatioCover

end AbelianVariety_1

end

end AbelianSetting_1
