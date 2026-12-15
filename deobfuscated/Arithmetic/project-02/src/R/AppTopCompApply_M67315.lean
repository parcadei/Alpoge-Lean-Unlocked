import Mathlib
import R.ExistsGeometricBoundOfGenerators_M86160
import R.ExistsGeometricBoundOfGenerators_M88175
import R.ExistsAlgebraicallyClosedLift_M73645
import R.EtaleCoordinateChart_M97060
import R.OpenLePreimageTop_M26590
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

theorem affine_preimage_subscheme {X : Scheme.{u}} (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) : IsAffineOpen (Z.subschemeι ⁻¹ᵁ U) :=
  hU.preimage Z.subschemeι

private theorem card_fin_compl (m : ℕ) (S : Finset (Fin m)) : Sᶜ.card = m - S.card := by
  rw [Finset.card_compl, Fintype.card_fin]

def complement_order_embedding (m : ℕ) (S : Finset (Fin m)) : Fin (m - S.card) ↪o Fin m :=
  Sᶜ.orderEmbOfFin (card_fin_compl m S)

theorem complement_embedding_not_mem (m : ℕ) (S : Finset (Fin m)) (i : Fin (m - S.card)) :
    complement_order_embedding m S i ∉ S :=
  Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ (card_fin_compl m S) i)

theorem exists_complement_index (m : ℕ) (S : Finset (Fin m)) {j : Fin m} (hj : j ∉ S) :
    ∃ i : Fin (m - S.card), complement_order_embedding m S i = j := by
  have hmem : j ∈ (↑(Sᶜ) : Set (Fin m)) := Finset.mem_coe.mpr (Finset.mem_compl.mpr hj)
  rw [← Finset.range_orderEmbOfFin Sᶜ (card_fin_compl m S)] at hmem
  obtain ⟨i, hi⟩ := hmem
  exact ⟨i, hi⟩

def coordinate_ideal_of_finset (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    Ideal (MvPolynomial (ULift.{u} (Fin m)) k) :=
  Ideal.span ((fun j : Fin m => MvPolynomial.X (ULift.up.{u} j)) '' (S : Set (Fin m)))

theorem coordinate_ideal_eq_span (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    coordinate_ideal_of_finset k m S =
      Ideal.span ((fun j : Fin m => MvPolynomial.X (ULift.up.{u} j)) '' (S : Set (Fin m))) :=
  rfl

theorem variable_mem_coordinate_ideal (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) {j : Fin m}
    (hj : j ∈ S) :
    MvPolynomial.X (ULift.up.{u} j) ∈ coordinate_ideal_of_finset k m S :=
  Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩

def remaining_coordinate_inclusion (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    MvPolynomial (ULift.{u} (Fin (m - S.card))) k →ₐ[k] MvPolynomial (ULift.{u} (Fin m)) k :=
  MvPolynomial.aeval fun i : ULift.{u} (Fin (m - S.card)) =>
    MvPolynomial.X (ULift.up.{u} (complement_order_embedding m S i.down))

@[simp] theorem rename_complement_variable (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (i : Fin (m - S.card)) :
    remaining_coordinate_inclusion k m S (MvPolynomial.X (ULift.up.{u} i)) =
      MvPolynomial.X (ULift.up.{u} (complement_order_embedding m S i)) :=
  MvPolynomial.aeval_X _ _

theorem coordinate_inclusion_constant (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (a : k) :
    remaining_coordinate_inclusion k m S (MvPolynomial.C a) = MvPolynomial.C a := by
  show MvPolynomial.aeval
      (fun i : ULift.{u} (Fin (m - S.card)) => MvPolynomial.X (ULift.up.{u} (complement_order_embedding m S i.down)))
      (MvPolynomial.C a) = MvPolynomial.C a
  simp

private def complement_variable (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (j : ULift.{u} (Fin m)) : MvPolynomial (ULift.{u} (Fin (m - S.card))) k :=
  if h : j.down ∈ S then 0
  else MvPolynomial.X (ULift.up.{u} (Classical.choose (exists_complement_index m S h)))

def restrict_coordinates (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] MvPolynomial (ULift.{u} (Fin (m - S.card))) k :=
  MvPolynomial.aeval (complement_variable k m S)

theorem coordinate_projection_variable_of_mem (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) {j : Fin m}
    (hj : j ∈ S) : restrict_coordinates k m S (MvPolynomial.X (ULift.up.{u} j)) = 0 := by
  have h1 : restrict_coordinates k m S (MvPolynomial.X (ULift.up.{u} j)) = complement_variable k m S (ULift.up.{u} j) :=
    MvPolynomial.aeval_X _ _
  rw [h1]
  exact dif_pos hj

theorem coordinate_projection_complement_variable (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (i : Fin (m - S.card)) :
    restrict_coordinates k m S (MvPolynomial.X (ULift.up.{u} (complement_order_embedding m S i))) =
      MvPolynomial.X (ULift.up.{u} i) := by
  have hnot : complement_order_embedding m S i ∉ S := complement_embedding_not_mem m S i
  have h1 : restrict_coordinates k m S (MvPolynomial.X (ULift.up.{u} (complement_order_embedding m S i)))
      = complement_variable k m S (ULift.up.{u} (complement_order_embedding m S i)) := MvPolynomial.aeval_X _ _
  have h2 : complement_variable k m S (ULift.up.{u} (complement_order_embedding m S i))
      = MvPolynomial.X (ULift.up.{u} (Classical.choose (exists_complement_index m S hnot))) :=
    dif_neg hnot
  have h3 : Classical.choose (exists_complement_index m S hnot) = i :=
    (complement_order_embedding m S).injective (Classical.choose_spec (exists_complement_index m S hnot))
  rw [h1, h2, h3]

theorem coordinate_substitution_constant (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (a : k) :
    restrict_coordinates k m S (MvPolynomial.C a) = MvPolynomial.C a := by
  show MvPolynomial.aeval (complement_variable k m S) (MvPolynomial.C a) = MvPolynomial.C a
  simp

theorem coordinate_projection_eq_zero_of_mem (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    {q : MvPolynomial (ULift.{u} (Fin m)) k} (hq : q ∈ coordinate_ideal_of_finset k m S) :
    restrict_coordinates k m S q = 0 := by
  have exists_det_difference_representation : coordinate_ideal_of_finset k m S ≤ RingHom.ker ((restrict_coordinates k m S).toRingHom) := by
    rw [coordinate_ideal_eq_span, Ideal.span_le]
    rintro x ⟨j, hj, rfl⟩
    have hx : (restrict_coordinates k m S).toRingHom (MvPolynomial.X (ULift.up.{u} j)) = 0 :=
      coordinate_projection_variable_of_mem k m S (Finset.mem_coe.mp hj)
    exact RingHom.mem_ker.mpr hx
  have h : q ∈ RingHom.ker ((restrict_coordinates k m S).toRingHom) := exists_det_difference_representation hq
  have h2 : (restrict_coordinates k m S).toRingHom q = 0 := RingHom.mem_ker.mp h
  exact h2

open scoped TensorProduct in
theorem etale_quotient_map {P A : Type u} [CommRing P] [CommRing A] {f : P →+* A}
    (hf : f.Etale) (I : Ideal P) :
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).Etale := by
  let h_loc_17414 : Algebra P A := f.toAlgebra
  have hfA : Algebra.Etale P A := hf
  let instQuot : Algebra (P ⧸ I) (A ⧸ Ideal.map f I) :=
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).toAlgebra
  have hqm : ∀ x : P, algebraMap (P ⧸ I) (A ⧸ Ideal.map f I) (Ideal.Quotient.mk I x)
      = Ideal.Quotient.mk (Ideal.map f I) (f x) := by
    intro x
    show Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map (Ideal.Quotient.mk I x) = _
    rw [Ideal.quotientMap_mk]
  have hst : IsScalarTower P (P ⧸ I) (A ⧸ Ideal.map f I) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    show Ideal.Quotient.mk (Ideal.map f I) (f x)
      = algebraMap (P ⧸ I) (A ⧸ Ideal.map f I) (algebraMap P (P ⧸ I) x)
    rw [Ideal.Quotient.algebraMap_eq, hqm x]
  have hcomm : ∀ x : P, (1 : P ⧸ I) ⊗ₜ[P] (f x) = (Ideal.Quotient.mk I x) ⊗ₜ[P] (1 : A) := by
    intro x
    have h1 : (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)) (f x)
        = algebraMap P ((P ⧸ I) ⊗[P] A) x :=
      AlgHom.commutes (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)) x
    have h2 : (Algebra.TensorProduct.includeLeft : (P ⧸ I) →ₐ[P] ((P ⧸ I) ⊗[P] A))
        (Ideal.Quotient.mk I x) = algebraMap P ((P ⧸ I) ⊗[P] A) x :=
      AlgHom.commutes (Algebra.TensorProduct.includeLeft : (P ⧸ I) →ₐ[P] ((P ⧸ I) ⊗[P] A)) x
    have h3 : (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)) (f x)
        = (1 : P ⧸ I) ⊗ₜ[P] (f x) := rfl
    have h4 : (Algebra.TensorProduct.includeLeft : (P ⧸ I) →ₐ[P] ((P ⧸ I) ⊗[P] A))
        (Ideal.Quotient.mk I x) = (Ideal.Quotient.mk I x) ⊗ₜ[P] (1 : A) := rfl
    rw [← h3, ← h4, h1, h2]
  have hb : ∀ (x : P) (a : A),
      (1 : P ⧸ I) ⊗ₜ[P] (f x * a) = (Ideal.Quotient.mk I x) ⊗ₜ[P] a := by
    intro x a
    have e1 : ((1 : P ⧸ I) ⊗ₜ[P] (f x)) * ((1 : P ⧸ I) ⊗ₜ[P] a)
        = (1 : P ⧸ I) ⊗ₜ[P] (f x * a) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have e2 : ((Ideal.Quotient.mk I x) ⊗ₜ[P] (1 : A)) * ((1 : P ⧸ I) ⊗ₜ[P] a)
        = (Ideal.Quotient.mk I x) ⊗ₜ[P] a := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [← e1, ← e2, hcomm]
  obtain ⟨φ, hφ⟩ : ∃ φ : ((P ⧸ I) ⊗[P] A) →ₐ[P ⧸ I] (A ⧸ Ideal.map f I),
      ∀ (q : P ⧸ I) (a : A), φ (q ⊗ₜ[P] a)
        = algebraMap (P ⧸ I) (A ⧸ Ideal.map f I) q * Ideal.Quotient.mk (Ideal.map f I) a :=
    ⟨Algebra.TensorProduct.lift (Algebra.ofId (P ⧸ I) (A ⧸ Ideal.map f I))
        (Ideal.Quotient.mkₐ P (Ideal.map f I)) (fun _ _ => Commute.all _ _),
      fun q a => by
        simp [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk]⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (A ⧸ Ideal.map f I) →+* ((P ⧸ I) ⊗[P] A),
      ∀ a : A, ψ (Ideal.Quotient.mk (Ideal.map f I) a) = (1 : P ⧸ I) ⊗ₜ[P] a := by
    have house_zero_2 : ∀ a ∈ Ideal.map f I,
        (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)).toRingHom a = 0 := by
      have hle : Ideal.map f I ≤ RingHom.ker
          (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)).toRingHom := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        rw [Ideal.mem_comap, RingHom.mem_ker]
        show (1 : P ⧸ I) ⊗ₜ[P] (f x) = 0
        rw [hcomm, Ideal.Quotient.eq_zero_iff_mem.mpr hx, TensorProduct.zero_tmul]
      intro a ha
      exact RingHom.mem_ker.mp (hle ha)
    exact ⟨Ideal.Quotient.lift (Ideal.map f I)
      (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)).toRingHom house_zero_2,
      fun _ => rfl⟩
  have hleft : ∀ t : ((P ⧸ I) ⊗[P] A), ψ (φ t) = t := by
    intro t
    refine TensorProduct.induction_on (motive := fun t => ψ (φ t) = t) t ?_ ?_ ?_
    · simp
    · intro q a
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [hφ, hqm, ← map_mul (Ideal.Quotient.mk (Ideal.map f I)), hψ]
      exact hb x a
    · intro u v hu wed_100
      rw [map_add, map_add, hu, wed_100]
  have hsurj : Function.Surjective φ := by
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨(1 : P ⧸ I) ⊗ₜ[P] a, by rw [hφ, map_one, one_mul]⟩
  have e : ((P ⧸ I) ⊗[P] A) ≃ₐ[P ⧸ I] (A ⧸ Ideal.map f I) :=
    AlgEquiv.ofBijective φ ⟨Function.LeftInverse.injective hleft, hsurj⟩
  have hbc : Algebra.Etale (P ⧸ I) ((P ⧸ I) ⊗[P] A) := inferInstance
  have hfe : Algebra.FormallyEtale (P ⧸ I) ((P ⧸ I) ⊗[P] A) := hbc.formallyEtale
  have hfp : Algebra.FinitePresentation (P ⧸ I) ((P ⧸ I) ⊗[P] A) := hbc.finitePresentation
  show Algebra.Etale (P ⧸ I) (A ⧸ Ideal.map f I)
  exact ⟨Algebra.FormallyEtale.of_equiv e, hfp.equiv e⟩

private theorem coordinate_projection_section (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (q : MvPolynomial (ULift.{u} (Fin (m - S.card))) k) :
    restrict_coordinates k m S (remaining_coordinate_inclusion k m S q) = q := by
  have h : (restrict_coordinates k m S).comp (remaining_coordinate_inclusion k m S) = AlgHom.id k _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    obtain ⟨i⟩ := i
    rw [AlgHom.comp_apply, rename_complement_variable, coordinate_projection_complement_variable, AlgHom.id_apply]
  exact DFunLike.congr_fun h q

private theorem quotient_section_projection_eq (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (p : MvPolynomial (ULift.{u} (Fin m)) k) :
    Ideal.Quotient.mk (coordinate_ideal_of_finset k m S) (remaining_coordinate_inclusion k m S (restrict_coordinates k m S p))
      = Ideal.Quotient.mk (coordinate_ideal_of_finset k m S) p := by
  have h : (Ideal.Quotient.mkₐ k (coordinate_ideal_of_finset k m S)).comp
        ((remaining_coordinate_inclusion k m S).comp (restrict_coordinates k m S))
      = Ideal.Quotient.mkₐ k (coordinate_ideal_of_finset k m S) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    obtain ⟨j⟩ := j
    by_cases hj : j ∈ S
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, coordinate_projection_variable_of_mem k m S hj, map_zero, map_zero]
      symm
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact variable_mem_coordinate_ideal k m S hj
    · obtain ⟨i, rfl⟩ := exists_complement_index m S hj
      rw [AlgHom.comp_apply, AlgHom.comp_apply, coordinate_projection_complement_variable, rename_complement_variable]
  exact DFunLike.congr_fun h p

private theorem bijective_coordinate_quotient_map (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) :
    Function.Bijective
      ((Ideal.Quotient.mk (coordinate_ideal_of_finset k m S)).comp (remaining_coordinate_inclusion k m S).toRingHom) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    have hq' : remaining_coordinate_inclusion k m S q ∈ coordinate_ideal_of_finset k m S :=
      (Ideal.Quotient.eq_zero_iff_mem).1 hq
    have h0 := coordinate_projection_eq_zero_of_mem k m S hq'
    rwa [coordinate_projection_section] at h0
  · intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨restrict_coordinates k m S p, ?_⟩
    show Ideal.Quotient.mk (coordinate_ideal_of_finset k m S) (remaining_coordinate_inclusion k m S (restrict_coordinates k m S p))
        = Ideal.Quotient.mk (coordinate_ideal_of_finset k m S) p
    exact quotient_section_projection_eq k m S p

theorem coordinate_ideal_quotient_map (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    {A : Type u} [CommRing A] (f : MvPolynomial (ULift.{u} (Fin m)) k →+* A)
    (hf : f.Etale) (J : Ideal A) (blo_104 : J = Ideal.map f (coordinate_ideal_of_finset k m S)) :
    (((Ideal.Quotient.mk J).comp f).comp (remaining_coordinate_inclusion k m S).toRingHom).Etale := by
  subst blo_104
  have hcomp : ((Ideal.Quotient.mk (Ideal.map f (coordinate_ideal_of_finset k m S))).comp f).comp
        (remaining_coordinate_inclusion k m S).toRingHom
      = (Ideal.quotientMap (Ideal.map f (coordinate_ideal_of_finset k m S)) f Ideal.le_comap_map).comp
        ((Ideal.Quotient.mk (coordinate_ideal_of_finset k m S)).comp (remaining_coordinate_inclusion k m S).toRingHom) :=
    RingHom.ext fun q => by
      simp only [RingHom.comp_apply, Ideal.quotientMap_mk]
  rw [hcomp]
  apply RingHom.Etale.stableUnderComposition
  · apply RingHom.Etale.of_bijective
    exact bijective_coordinate_quotient_map k m S
  · exact etale_quotient_map hf (coordinate_ideal_of_finset k m S)

private theorem formally_etale_polynomial_map_comparison {k : Type u} [Field k] {n : ℕ}
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : MvPolynomial (ULift.{u} (Fin n)) k →+* A)
    (hfe : @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) A _ _ f.toAlgebra)
    (ρ : A →+* B) (D : Derivation k A A) (D' : Derivation k B B)
    (hC : ∀ a : k, f (MvPolynomial.C a) = algebraMap k A a)
    (h_loc_18951 : ∀ a : k, ρ (algebraMap k A a) = algebraMap k B a)
    (hX : ∀ j : ULift.{u} (Fin n),
      ρ (D (f (MvPolynomial.X j))) = D' (ρ (f (MvPolynomial.X j))))
    (x : A) : ρ (D x) = D' (ρ x) := by
  let h_loc_17414 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) A := f.toAlgebra
  let h_loc_9468 : Algebra A B := ρ.toAlgebra
  let h_loc_23958 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) B := (ρ.comp f).toAlgebra
  have hst : IsScalarTower (MvPolynomial (ULift.{u} (Fin n)) k) A B :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_loc_7854 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) A := hfe
  have hfu : Algebra.FormallyUnramified (MvPolynomial (ULift.{u} (Fin n)) k) A := inferInstance
  have hsub : Subsingleton (KaehlerDifferential (MvPolynomial (ULift.{u} (Fin n)) k) A) :=
    Algebra.FormallyUnramified.subsingleton_kaehlerDifferential ..
  have key : ∀ a y : A, ρ (D (a * y)) - D' (ρ (a * y))
      = ρ a * (ρ (D y) - D' (ρ y)) + ρ y * (ρ (D a) - D' (ρ a)) := by
    intro a y
    simp only [Derivation.leibniz, map_mul, map_add, smul_eq_mul]
    ring
  have hP : ∀ q : MvPolynomial (ULift.{u} (Fin n)) k, ρ (D (f q)) = D' (ρ (f q)) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [hC a, h_loc_18951 a]
    | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X q j hq =>
        have hk := key (f q) (f (MvPolynomial.X j))
        rw [hq, hX j, sub_self, sub_self, mul_zero, mul_zero, add_zero, ← map_mul f] at hk
        exact sub_eq_zero.mp hk
  let G : Derivation (MvPolynomial (ULift.{u} (Fin n)) k) A B :=
    { toFun := fun y => ρ (D y) - D' (ρ y)
      map_add' := by
        intro a b
        show ρ (D (a + b)) - D' (ρ (a + b))
            = (ρ (D a) - D' (ρ a)) + (ρ (D b) - D' (ρ b))
        simp only [map_add]
        ring
      map_smul' := by
        intro r y
        show ρ (D (r • y)) - D' (ρ (r • y)) = r • (ρ (D y) - D' (ρ y))
        have hsA : r • y = f r * y := rfl
        have hsB : ∀ b : B, r • b = ρ (f r) * b := fun _ => rfl
        rw [hsA, hsB, key, hP r]
        ring
      map_one_eq_zero' := by
        show ρ (D 1) - D' (ρ 1) = 0
        simp
      leibniz' := by
        intro a b
        show ρ (D (a * b)) - D' (ρ (a * b))
            = a • (ρ (D b) - D' (ρ b)) + b • (ρ (D a) - D' (ρ a))
        have hsA : ∀ (a : A) (b : B), a • b = ρ a * b := fun _ _ => rfl
        rw [hsA, hsA]
        exact key a b }
  have hfin : ρ (D x) - D' (ρ x) = 0 := by
    have h_loc_1569 : (KaehlerDifferential.D (MvPolynomial (ULift.{u} (Fin n)) k) A) x = 0 :=
      Subsingleton.elim _ _
    have h2 : G.liftKaehlerDifferential
        ((KaehlerDifferential.D (MvPolynomial (ULift.{u} (Fin n)) k) A) x) = G x :=
      Derivation.liftKaehlerDifferential_comp_D G x
    rw [h_loc_1569, map_zero] at h2
    exact h2.symm
  exact sub_eq_zero.mp hfin

theorem EtaleCoordinateChart.restricted_chart_coordinate_1 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U V : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (hVU : V ≤ U) (j : Fin m) :
    (c.exists_algebraically_closed_lift hVU).exists_geometric_bound_of_generators j = (X.presheaf.map (homOfLE hVU).op).hom (c.exists_geometric_bound_of_generators j) := by
  have key : ∀ {A B C D : (Opens ↥X)ᵒᵖ} {R : CommRingCat.{u}} (f : R ⟶ X.presheaf.obj A)
      (α : A ⟶ B) (β : B ⟶ D) (γ : A ⟶ C) (δ : C ⟶ D) (z : R),
      (X.presheaf.map β).hom ((f ≫ X.presheaf.map α).hom z)
        = (X.presheaf.map δ).hom ((X.presheaf.map γ).hom (f.hom z)) := by
    intro A B C D R f α β γ δ z
    have h : X.presheaf.map α ≫ X.presheaf.map β = X.presheaf.map γ ≫ X.presheaf.map δ :=
      (X.presheaf.map_comp α β).symm.trans
        ((congrArg X.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans
          (X.presheaf.map_comp γ δ))
    exact congrArg (fun g : X.presheaf.obj A ⟶ X.presheaf.obj D => g.hom (f.hom z)) h
  simp [EtaleCoordinateChart.exists_algebraically_closed_lift, EtaleCoordinateChart.exists_geometric_bound_of_generators]
  all_goals
    first
      | rfl
      | exact key _ _ _ _ _ _

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

theorem EtaleCoordinateChart.map_coordinate_ideal_1 (c : EtaleCoordinateChart p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) :
    Ideal.map c.blowup_chart_map (coordinate_ideal_of_finset k m S) = Z.ideal ⟨U, hU⟩ := by
  have h_loc_24996 : (fun j : Fin m => c.blowup_chart_map (MvPolynomial.X (ULift.up.{u} j))) = c.exists_geometric_bound_of_generators :=
    funext fun j => c.chart_eval_variable j
  rw [c.ideal_eq_span_coordinates hU Z S h, coordinate_ideal_eq_span, Ideal.map_span]
  congr 1
  rw [Set.image_image]
  exact congrArg (fun g => g '' (S : Set (Fin m))) h_loc_24996

def EtaleCoordinateChart.restricted_coordinate_section (c : EtaleCoordinateChart p U m) (Z : X.IdealSheafData)
    (S : Finset (Fin m)) (i : ULift.{u} (Fin (m - S.card))) :
    Γ((Z.subschemeι ⁻¹ᵁ U).toScheme, ⊤) :=
  (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
    ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.exists_geometric_bound_of_generators (complement_order_embedding m S i.down)))

private theorem app_top_comp_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : Γ(C, ⊤)) :
    ((f ≫ g).appTop).hom x = (f.appTop).hom ((g.appTop).hom x) := rfl

private theorem iso_inv_hom_apply {A B : CommRingCat.{u}} (e : A ≅ B) (x : A) :
    e.inv.hom (e.hom.hom x) = x := by
  simp

private theorem ring_iso_hom_inv_apply {A B : CommRingCat.{u}} (e : A ≅ B) (x : B) :
    e.hom.hom (e.inv.hom x) = x := by
  simp

private theorem bijective_iso_inv {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Bijective e.inv.hom := by
  constructor
  · intro x y hxy
    have h := congrArg e.hom.hom hxy
    rwa [ring_iso_hom_inv_apply, ring_iso_hom_inv_apply] at h
  · intro x
    exact ⟨e.hom.hom x, iso_inv_hom_apply e x⟩

private theorem iso_app_top_hom_inv_apply {A B : Scheme.{u}} (e : A ≅ B) (x : Γ(A, ⊤)) :
    (e.hom.appTop).hom ((e.inv.appTop).hom x) = x := by
  have h1 : ((e.hom ≫ e.inv).appTop).hom x
      = ((CategoryTheory.CategoryStruct.id A : A ⟶ A).appTop).hom x := by rw [e.hom_inv_id]
  rw [app_top_comp_apply] at h1
  rw [h1]
  simp

private theorem affine_coordinate_app_top (K : Type u) [Field K] (n : ℕ)
    (x : MvPolynomial (ULift.{u} (Fin n)) K) :
    polynomial_to_global_sections K n x =
      ((AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom.appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv.hom x) :=
  rfl

private theorem polynomial_variable_eq_affine_coordinate (K : Type u) [Field K] (n : ℕ) (i : ULift.{u} (Fin n)) :
    polynomial_to_global_sections K n (MvPolynomial.X i) =
      AffineSpace.coord (Spec (CommRingCat.of K)) i := by
  have h := AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of K) i
  rw [affine_coordinate_app_top, ← h]
  exact iso_app_top_hom_inv_apply
    (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)) _

private theorem affine_space_constant_eq_pullback (K : Type u) [Field K] (n : ℕ) (a : K) :
    polynomial_to_global_sections K n (MvPolynomial.C a) =
      ((structure_morphism K n).appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a) := by
  have h_loc_8341 : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).inv ≫
      structure_morphism K n =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) :=
    AffineSpace.SpecIso_inv_over ..
  have h_loc_13633 : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom ≫
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))
      = structure_morphism K n := by
    rw [← h_loc_8341, Iso.hom_inv_id_assoc]
  have h1 : ((Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv).hom (MvPolynomial.C a)
      = ((Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))).appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a) := by
    have log_height_nat_cast_le_finrank_mul := Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))
    show ((CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv).hom a = _
    conv_lhs => rw [log_height_nat_cast_le_finrank_mul]
    rfl
  rw [affine_coordinate_app_top, h1, ← app_top_comp_apply, h_loc_13633]

private theorem etale_spec_map_of_etale {R T : CommRingCat.{u}} (φ : R ⟶ T) (hφ : φ.hom.Etale) :
    Etale (Spec.map φ) := by
  rw [AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @Etale)]
  exact hφ

private theorem affine_coordinate_section_condition {h_arg_2768 : Scheme.{u}} [IsAffine h_arg_2768]
    {K : Type u} [Field K]
    {n : ℕ} (q : h_arg_2768 ⟶ Spec (CommRingCat.of K)) (v : ULift.{u} (Fin n) → Γ(h_arg_2768, ⊤))
    (wed_100 : (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
      (AffineSpace.homOfVector q v ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom).Etale) :
    Etale (AffineSpace.homOfVector q v) := by
  set f := AffineSpace.homOfVector q v
  set e := AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)
  set φ := (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
      (f ≫ e.hom).appTop with hφ
  have h_loc_1601 : φ.hom.Etale := wed_100
  have nat : (f ≫ e.hom) ≫
      (Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).toSpecΓ
      = h_arg_2768.toSpecΓ ≫ Spec.map (f ≫ e.hom).appTop := Scheme.toSpecΓ_naturality _
  have key : f = h_arg_2768.toSpecΓ ≫ Spec.map φ ≫ e.inv := by
    rw [hφ, Spec.map_comp]
    calc f = ((f ≫ e.hom) ≫
        (Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).toSpecΓ) ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫ e.inv := by simp
      _ = (h_arg_2768.toSpecΓ ≫ Spec.map (f ≫ e.hom).appTop) ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫ e.inv := by rw [nat]
      _ = h_arg_2768.toSpecΓ ≫ (Spec.map (f ≫ e.hom).appTop ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv) ≫ e.inv := by
            simp [Category.assoc]
  have : Etale (Spec.map φ) := etale_spec_map_of_etale φ h_loc_1601
  rw [key]
  infer_instance

private theorem affine_morphism_coordinates {h_arg_2768 : Scheme.{u}} {K : Type u} [Field K] {n : ℕ}
    (F : h_arg_2768 ⟶ coordinate_space K n) (x : MvPolynomial (ULift.{u} (Fin n)) K) :
    (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
        (F ≫ (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom) x
      = (F.appTop).hom (polynomial_to_global_sections K n x) := by
  rw [affine_coordinate_app_top]
  show ((F ≫ (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv.hom x) = _
  rw [app_top_comp_apply]

private theorem subscheme_obj_iso_apply (IntegralMatrixRealization : X.IdealSheafData) (polynomial_differential_expression : X.Opens)
    (hUo : IsAffineOpen polynomial_differential_expression) (z : Γ(X, polynomial_differential_expression)) :
    (IntegralMatrixRealization.subschemeι.appLE polynomial_differential_expression (IntegralMatrixRealization.subschemeι ⁻¹ᵁ polynomial_differential_expression) le_rfl).hom z
      = (IntegralMatrixRealization.subschemeObjIso ⟨polynomial_differential_expression, hUo⟩).inv.hom
          (Ideal.Quotient.mk (IntegralMatrixRealization.ideal ⟨polynomial_differential_expression, hUo⟩) z) := by
  have hh : IntegralMatrixRealization.subschemeι.app polynomial_differential_expression
      = CommRingCat.ofHom (Ideal.Quotient.mk (IntegralMatrixRealization.ideal ⟨polynomial_differential_expression, hUo⟩)) ≫
        (IntegralMatrixRealization.subschemeObjIso ⟨polynomial_differential_expression, hUo⟩).inv :=
    Scheme.IdealSheafData.subschemeι_app IntegralMatrixRealization ⟨polynomial_differential_expression, hUo⟩
  have h2 : IntegralMatrixRealization.subschemeι.appLE polynomial_differential_expression (IntegralMatrixRealization.subschemeι ⁻¹ᵁ polynomial_differential_expression) le_rfl = IntegralMatrixRealization.subschemeι.app polynomial_differential_expression := by
    simp [Scheme.Hom.appLE]
  rw [h2]
  conv_lhs => rw [hh]
  rfl

private theorem blowup_chart_map_apply_1 (c : EtaleCoordinateChart p U m)
    (x : MvPolynomial (ULift.{u} (Fin m)) k) :
    c.blowup_chart_map x = U.topIso.hom.hom (c.map.appTop.hom (polynomial_to_global_sections k m x)) :=
  rfl

private theorem subscheme_sections_top_iso_formula {h_arg_2768 h_arg_8908 : Scheme.{u}} (q : h_arg_2768 ⟶ h_arg_8908)
    (IntegralMatrixRealization : h_arg_2768.IdealSheafData) (polynomial_differential_expression : h_arg_2768.Opens) (x : Γ(h_arg_8908, ⊤)) :
    (IntegralMatrixRealization.subschemeι ⁻¹ᵁ polynomial_differential_expression).topIso.inv.hom
        ((IntegralMatrixRealization.subschemeι.appLE polynomial_differential_expression (IntegralMatrixRealization.subschemeι ⁻¹ᵁ polynomial_differential_expression) le_rfl).hom
          (polynomial_differential_expression.topIso.hom.hom (((polynomial_differential_expression.ι ≫ q).appTop).hom x)))
      = (((IntegralMatrixRealization.subschemeι ⁻¹ᵁ polynomial_differential_expression).ι ≫ (IntegralMatrixRealization.subschemeι ≫ q)).appTop).hom x := by
  have h_loc_8640 : q ⁻¹ᵁ (⊤ : h_arg_8908.Opens) = ⊤ := by simp
  have h_loc_21247 : (IntegralMatrixRealization.subschemeι ≫ q) ⁻¹ᵁ (⊤ : h_arg_8908.Opens) = ⊤ := by simp
  have e1 : polynomial_differential_expression ≤ q ⁻¹ᵁ (⊤ : h_arg_8908.Opens) := le_top.trans h_loc_8640.ge
  have e2 : (IntegralMatrixRealization.subschemeι ⁻¹ᵁ polynomial_differential_expression) ≤ (IntegralMatrixRealization.subschemeι ≫ q) ⁻¹ᵁ (⊤ : h_arg_8908.Opens) :=
    le_top.trans h_loc_21247.ge
  have hq : (polynomial_differential_expression.ι ≫ q).appTop = q.appLE ⊤ polynomial_differential_expression e1 ≫ polynomial_differential_expression.topIso.inv :=
    (app_le_comp_top_iso q polynomial_differential_expression e1).symm
  have rat_norm_inv_two_le_one : (IntegralMatrixRealization.subschemeι ≫ q).appLE ⊤ (IntegralMatrixRealization.subschemeι ⁻¹ᵁ polynomial_differential_expression) e2 ≫
        (IntegralMatrixRealization.subschemeι ⁻¹ᵁ polynomial_differential_expression).topIso.inv
      = ((IntegralMatrixRealization.subschemeι ⁻¹ᵁ polynomial_differential_expression).ι ≫ (IntegralMatrixRealization.subschemeι ≫ q)).appTop :=
    app_le_comp_top_iso (IntegralMatrixRealization.subschemeι ≫ q) (IntegralMatrixRealization.subschemeι ⁻¹ᵁ polynomial_differential_expression) e2
  have key : (polynomial_differential_expression.ι ≫ q).appTop ≫ polynomial_differential_expression.topIso.hom ≫
        IntegralMatrixRealization.subschemeι.appLE polynomial_differential_expression (IntegralMatrixRealization.subschemeι ⁻¹ᵁ polynomial_differential_expression) le_rfl ≫
          (IntegralMatrixRealization.subschemeι ⁻¹ᵁ polynomial_differential_expression).topIso.inv
      = ((IntegralMatrixRealization.subschemeι ⁻¹ᵁ polynomial_differential_expression).ι ≫ (IntegralMatrixRealization.subschemeι ≫ q)).appTop := by
    rw [hq, ← rat_norm_inv_two_le_one, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
      Scheme.Hom.appLE_comp_appLE]
  show ((polynomial_differential_expression.ι ≫ q).appTop ≫ polynomial_differential_expression.topIso.hom ≫
      IntegralMatrixRealization.subschemeι.appLE polynomial_differential_expression (IntegralMatrixRealization.subschemeι ⁻¹ᵁ polynomial_differential_expression) le_rfl ≫
        (IntegralMatrixRealization.subschemeι ⁻¹ᵁ polynomial_differential_expression).topIso.inv).hom x = _
  rw [key]

private theorem coordinate_stratum_chart_map (c : EtaleCoordinateChart p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m)) :
    (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin (m - S.card))) k))).inv ≫
        (AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
            (c.restricted_coordinate_section Z S) ≫
          (AffineSpace.SpecIso (ULift.{u} (Fin (m - S.card)))
            (CommRingCat.of k)).hom).appTop).hom)
      = ((((Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom).comp
            ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom)).comp
          (((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)).comp c.blowup_chart_map).comp
            (remaining_coordinate_inclusion k m S).toRingHom)) := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · have over_object : AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.restricted_coordinate_section Z S) ≫ structure_morphism k (m - S.card)
        = (Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p) := AffineSpace.homOfVector_over ..
    rw [affine_morphism_coordinates, affine_space_constant_eq_pullback, ← app_top_comp_apply, over_object]
    show _ = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
      ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom
        (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)
          (c.blowup_chart_map (remaining_coordinate_inclusion k m S (MvPolynomial.C a)))))
    rw [coordinate_inclusion_constant, blowup_chart_map_apply_1, affine_space_constant_eq_pullback, ← app_top_comp_apply,
      c.scheme_relation, ← subscheme_obj_iso_apply Z U hU, subscheme_sections_top_iso_formula]
  · obtain ⟨i⟩ := i
    rw [affine_morphism_coordinates, polynomial_variable_eq_affine_coordinate, AffineSpace.homOfVector_appTop_coord]
    show (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.exists_geometric_bound_of_generators (complement_order_embedding m S i)))
      = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom
          (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)
            (c.blowup_chart_map (remaining_coordinate_inclusion k m S (MvPolynomial.X (ULift.up.{u} i))))))
    rw [rename_complement_variable, EtaleCoordinateChart.chart_eval_variable, ← subscheme_obj_iso_apply Z U hU]

theorem EtaleCoordinateChart.subscheme_chart_is_etale (c : EtaleCoordinateChart p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) :
    Etale (AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
      (c.restricted_coordinate_section Z S)) := by
  have polynomial_degree_condition_holds_11 : IsAffine (Z.subschemeι ⁻¹ᵁ U).toScheme := affine_preimage_subscheme Z hU
  refine affine_coordinate_section_condition _ _ ?_
  rw [coordinate_stratum_chart_map c hU Z S]
  apply RingHom.Etale.stableUnderComposition
  · exact coordinate_ideal_quotient_map k m S c.blowup_chart_map (c.blowup_chart_map_etale hU) (Z.ideal ⟨U, hU⟩)
      (c.map_coordinate_ideal_1 hU Z S h).symm
  · apply RingHom.Etale.of_bijective
    exact (bijective_iso_inv (Z.subschemeι ⁻¹ᵁ U).topIso).comp
      (bijective_iso_inv (Z.subschemeObjIso ⟨U, hU⟩))

def EtaleCoordinateChart.restrict_etale_chart (c : EtaleCoordinateChart p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) :
    EtaleCoordinateChart (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U) (m - S.card) :=
  EtaleCoordinateChart.etale_chart_of_vector (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U) (c.restricted_coordinate_section Z S)
    (c.subscheme_chart_is_etale hU Z S h)

theorem EtaleCoordinateChart.restricted_chart_coordinate (c : EtaleCoordinateChart p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (i : Fin (m - S.card)) :
    (c.restrict_etale_chart hU Z S h).exists_geometric_bound_of_generators i =
      (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.exists_geometric_bound_of_generators (complement_order_embedding m S i)) := by
  have h_loc_22978 : (c.restrict_etale_chart hU Z S h).map =
      AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.restricted_coordinate_section Z S) :=
    EtaleCoordinateChart.etale_chart_of_vector_map (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U)
      (c.restricted_coordinate_section Z S) (c.subscheme_chart_is_etale hU Z S h)
  have h_loc_18213 : ((c.restrict_etale_chart hU Z S h).map.appTop).hom
      (AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up i : ULift.{u} (Fin (m - S.card))))
      = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
          ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
            (c.exists_geometric_bound_of_generators (complement_order_embedding m S i))) := by
    rw [h_loc_22978]
    apply AffineSpace.homOfVector_appTop_coord
  rw [EtaleCoordinateChart.chart_coordinate_eq_pullback (c.restrict_etale_chart hU Z S h) i, h_loc_18213]
  exact ring_iso_hom_inv_apply _ _

private theorem restricted_chart_polynomial_map_apply (c : EtaleCoordinateChart p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (x : MvPolynomial (ULift.{u} (Fin (m - S.card))) k) :
    (c.restrict_etale_chart hU Z S h).blowup_chart_map x
      = (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (c.blowup_chart_map (remaining_coordinate_inclusion k m S x)) := by
  have h_loc_22978 : (c.restrict_etale_chart hU Z S h).map =
      AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.restricted_coordinate_section Z S) :=
    EtaleCoordinateChart.etale_chart_of_vector_map (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U)
      (c.restricted_coordinate_section Z S) (c.subscheme_chart_is_etale hU Z S h)
  have hψ := DFunLike.congr_fun (coordinate_stratum_chart_map c hU Z S) x
  simp only [RingHom.comp_apply] at hψ
  rw [blowup_chart_map_apply_1 (c.restrict_etale_chart hU Z S h) x, h_loc_22978, ← affine_morphism_coordinates, hψ,
    ring_iso_hom_inv_apply]
  exact (subscheme_obj_iso_apply Z U hU _).symm

private theorem map_comp_eq_map {W : Scheme.{u}} {A B C : (Opens ↥W)ᵒᵖ}
    (α : A ⟶ B) (β : B ⟶ C) (γ : A ⟶ C) :
    W.presheaf.map α ≫ W.presheaf.map β = W.presheaf.map γ :=
  (W.presheaf.map_comp α β).symm.trans
    (congrArg W.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

private theorem open_inclusion_app_le_eq_top_iso_inv {W : Scheme.{u}} (V : W.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp [Scheme.Hom.appLE]
  exact map_comp_eq_map _ _ _

private theorem restricted_chart_coordinate_apply (c : EtaleCoordinateChart p U m)
    (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (i : Fin (m - S.card)) :
    ((c.restrict_etale_chart hU Z S h).map.appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) =
      (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.exists_geometric_bound_of_generators (complement_order_embedding m S i))) := by
  simp [EtaleCoordinateChart.restrict_etale_chart, EtaleCoordinateChart.etale_chart_of_vector_map,
    EtaleCoordinateChart.restricted_coordinate_section]

theorem EtaleCoordinateChart.restrict_coordinate_to_stratum (c : EtaleCoordinateChart p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) (i : Fin (m - S.card)) (E : X.IdealSheafData)
    (hE : restrict_ideal_sheaf E U = c.coordinate_stratum_ideal_1 {complement_order_embedding m S i}) :
    restrict_ideal_sheaf (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U) =
      (c.restrict_etale_chart hU Z S h).coordinate_stratum_ideal_1 {i} := by
  have h_loc_11180 : IsAffineOpen (Z.subschemeι ⁻¹ᵁ U) := affine_preimage_subscheme Z hU
  have polynomial_degree_condition_holds_11 : IsAffine (Z.subschemeι ⁻¹ᵁ U).toScheme := h_loc_11180
  have hAa : IsAffine (coordinate_space k (m - S.card)) := inferInstance
  have e1 : (⊤ : ((Z.subschemeι ⁻¹ᵁ U).toScheme).Opens) ≤
      (Z.subschemeι ⁻¹ᵁ U).ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U) := by simp
  have coefficient_norm_4 : (restrict_ideal_sheaf (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)).ideal
        ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map ((Z.subschemeι ⁻¹ᵁ U).ι.appLE (Z.subschemeι ⁻¹ᵁ U) ⊤ e1).hom
        ((E.comap Z.subschemeι).ideal ⟨Z.subschemeι ⁻¹ᵁ U, h_loc_11180⟩) :=
    Scheme.IdealSheafData.comap_ideal_affine (E.comap Z.subschemeι)
      (Z.subschemeι ⁻¹ᵁ U).ι ⟨Z.subschemeι ⁻¹ᵁ U, h_loc_11180⟩ ⟨⊤, isAffineOpen_top _⟩ e1
  have hL2 : (E.comap Z.subschemeι).ideal ⟨Z.subschemeι ⁻¹ᵁ U, h_loc_11180⟩ =
      Ideal.map (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (E.ideal ⟨U, hU⟩) :=
    Scheme.IdealSheafData.comap_ideal_affine E Z.subschemeι ⟨U, hU⟩
      ⟨Z.subschemeι ⁻¹ᵁ U, h_loc_11180⟩ le_rfl
  have period_coordinates_2 : E.ideal ⟨U, hU⟩ = Ideal.span {c.exists_geometric_bound_of_generators (complement_order_embedding m S i)} := by
    rw [c.ideal_eq_span_coordinates hU E {complement_order_embedding m S i} hE, Finset.coe_singleton,
      Set.image_singleton]
  have hR1 : ((c.restrict_etale_chart hU Z S h).coordinate_stratum_ideal_1 {i}).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map ((c.restrict_etale_chart hU Z S h).map.appTop).hom
        ((coordinate_ideal_sheaf k (m - S.card) {i}).ideal ⟨⊤, isAffineOpen_top _⟩) := by
    rw [EtaleCoordinateChart.coordinate_ideal_eq_comap]
    exact Scheme.IdealSheafData.comap_ideal_top_affine _ _
  have h_le_389 : (coordinate_ideal_sheaf k (m - S.card) {i}).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)} := by
    rw [affine_coordinate_span, Scheme.IdealSheafData.ideal_of_top_sections, Finset.coe_singleton,
      Set.image_singleton]
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  show (restrict_ideal_sheaf (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)).ideal
      ⟨⊤, isAffineOpen_top _⟩ =
    ((c.restrict_etale_chart hU Z S h).coordinate_stratum_ideal_1 {i}).ideal ⟨⊤, isAffineOpen_top _⟩
  rw [coefficient_norm_4, hL2, period_coordinates_2, hR1, h_le_389]
  simp only [Ideal.map_span, Set.image_singleton]
  rw [restricted_chart_coordinate_apply, open_inclusion_app_le_eq_top_iso_inv]

theorem restrict_comap_top_of_restrict_top {X : Scheme.{u}} (Z : X.IdealSheafData)
    (U : X.Opens) (E : X.IdealSheafData) (hE : restrict_ideal_sheaf E U = ⊤) :
    restrict_ideal_sheaf (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U) = ⊤ := by
  rw [restrict_ideal_sheaf_eq_comap_1] at hE
  rw [restrict_ideal_sheaf_eq_comap_1, ← Scheme.IdealSheafData.comap_comp,
    ← morphismRestrict_ι Z.subschemeι U, Scheme.IdealSheafData.comap_comp, hE,
    Scheme.IdealSheafData.comap_top]

theorem subscheme_inclusion_app_le_surjective {X : Scheme.{u}} (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) :
    Function.Surjective (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom := by
  intro y
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (I := Z.ideal ⟨U, hU⟩)
    ((Z.subschemeObjIso ⟨U, hU⟩).hom.hom y)
  refine ⟨z, ?_⟩
  rw [subscheme_obj_iso_apply Z U hU, hz]
  exact iso_inv_hom_apply _ y

theorem EtaleCoordinateChart.exists_dual_coordinate_derivations [Algebra k Γ(X, U)]
    (halg : (algebraMap k Γ(X, U)) = base_to_sections_map_1 k p U)
    (c : EtaleCoordinateChart p U m) (hU : IsAffineOpen U) :
    ∃ B : Module.Basis (Fin m) Γ(X, U) (Derivation k Γ(X, U) Γ(X, U)),
      ∀ i j : Fin m, B i (c.exists_geometric_bound_of_generators j) = if j = i then 1 else 0 := by
  classical
  let h_loc_4465 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  have hst : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    rw [halg, MvPolynomial.algebraMap_eq]
    exact (EtaleCoordinateChart.blowup_chart_map_constant c x).symm
  have hfe : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.formally_etale_of_affine_chart hU
  refine ⟨(PolynomialGeometry.derivation_basis k (ULift.{u} (Fin m)) Γ(X, U)).reindex
      (Equiv.ulift), fun i j => ?_⟩
  have hB : ((PolynomialGeometry.derivation_basis k (ULift.{u} (Fin m)) Γ(X, U)).reindex
        (Equiv.ulift)) i
      = PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up i) := by
    rw [Module.Basis.reindex_apply, PolynomialGeometry.coordinate_derivation_eq]
    rfl
  have h_loc_18213 : c.exists_geometric_bound_of_generators j
      = PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) :=
    (EtaleCoordinateChart.etale_coordinate_ulift c j).symm
  rw [hB, h_loc_18213, PolynomialGeometry.coordinate_derivation_generator]
  by_cases hij : j = i
  · subst hij
    simp
  · rw [if_neg (fun hh : (ULift.up i : ULift.{u} (Fin m)) = ULift.up j =>
      hij (congrArg ULift.down hh).symm), if_neg hij]

theorem EtaleCoordinateChart.subscheme_sections_algebra_compatibility (c : EtaleCoordinateChart p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S) [Algebra k Γ(X, U)]
    [Algebra k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)]
    (halg : (algebraMap k Γ(X, U)) = base_to_sections_map_1 k p U)
    (h_loc_1699 : (algebraMap k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)) =
      base_to_sections_map_1 k (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U))
    (i : Fin (m - S.card))
    (D : Derivation k Γ(X, U) Γ(X, U))
    (D' : Derivation k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)
      Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U))
    (hD : ∀ j : Fin m, D (c.exists_geometric_bound_of_generators j) = if j = complement_order_embedding m S i then 1 else 0)
    (hD' : ∀ j : Fin (m - S.card),
      D' ((c.restrict_etale_chart hU Z S h).exists_geometric_bound_of_generators j) = if j = i then 1 else 0)
    (x : Γ(X, U)) :
    (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (D x) =
      D' ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom x) := by
  classical
  have h_loc_18213 : ∀ j : Fin m,
      (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (D (c.exists_geometric_bound_of_generators j))
        = D' ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.exists_geometric_bound_of_generators j)) := by
    intro j
    by_cases hj : j ∈ S
    · have h_loc_17787 : c.exists_geometric_bound_of_generators j ∈ Z.ideal ⟨U, hU⟩ := by
        rw [c.ideal_eq_span_coordinates hU Z S h]
        exact Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
      have house_zero_2 : (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.exists_geometric_bound_of_generators j) = 0 := by
        rw [subscheme_obj_iso_apply Z U hU, Ideal.Quotient.eq_zero_iff_mem.mpr h_loc_17787, map_zero]
      have eva_108 : j ≠ complement_order_embedding m S i := fun hh => complement_embedding_not_mem m S i (hh ▸ hj)
      rw [hD j, if_neg eva_108, house_zero_2]
      simp
    · obtain ⟨l, rfl⟩ := exists_complement_index m S hj
      have nonvanishing_on_closed_ball_of_frequently : (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (c.exists_geometric_bound_of_generators (complement_order_embedding m S l)) = (c.restrict_etale_chart hU Z S h).exists_geometric_bound_of_generators l :=
        (EtaleCoordinateChart.restricted_chart_coordinate c hU Z S h l).symm
      rw [hD (complement_order_embedding m S l), nonvanishing_on_closed_ball_of_frequently, hD' l]
      by_cases hli : l = i
      · subst hli
        simp
      · rw [if_neg hli, if_neg (fun hh : complement_order_embedding m S l = complement_order_embedding m S i =>
          hli ((complement_order_embedding m S).injective hh))]
        exact map_zero _
  refine formally_etale_polynomial_map_comparison c.blowup_chart_map (c.formally_etale_of_affine_chart hU)
    (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom D D' ?_ ?_ ?_ x
  · intro a
    rw [halg]
    exact c.blowup_chart_map_constant a
  · intro a
    rw [halg, h_loc_1699, ← EtaleCoordinateChart.blowup_chart_map_constant c a,
      ← EtaleCoordinateChart.blowup_chart_map_constant (c.restrict_etale_chart hU Z S h) a,
      restricted_chart_polynomial_map_apply c hU Z S h, coordinate_inclusion_constant]
  · rintro ⟨j⟩
    rw [EtaleCoordinateChart.chart_eval_variable]
    exact h_loc_18213 j

end SchemeGeometry_7
