import Mathlib

section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

def ideal_sheaf_condition_3 {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (f : Γ(X, U.1)),
    x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧ I.ideal U = Ideal.span {f}

def ideal_morphism_condition {X X' : Scheme.{u}} (π : X' ⟶ X) (I : X.IdealSheafData) : Prop :=
  ideal_sheaf_condition_3 (I.comap π) ∧
    ∀ (W : Scheme.{u}) (g : W ⟶ X), ideal_sheaf_condition_3 (I.comap g) →
      ∃! h : W ⟶ X', h ≫ π = g

structure BlowupSequence_1 (X : Scheme.{u}) : Type (u + 1) where
  length : ℕ
  tower_1 : ℕᵒᵖ ⥤ Scheme.{u}
  isoZero : tower_1.obj (op 0) ≅ X
  center : ∀ i : ℕ, (tower_1.obj (op i)).IdealSheafData
  boundary_lt_eq : ∀ i : ℕ, i < length →
    ideal_morphism_condition (tower_1.map (homOfLE (Nat.le_succ i)).op) (center i)

namespace BlowupSequence_1

variable {X : Scheme.{u}}

abbrev extend_by_product (s : BlowupSequence_1 X) (i : ℕ) : Scheme.{u} := s.tower_1.obj (op i)

def exists_prime_le_of_derivative_det_not_mem (s : BlowupSequence_1 X) {i i' : ℕ} (h : i ≤ i') : s.extend_by_product i' ⟶ s.extend_by_product i :=
  s.tower_1.map (homOfLE h).op

def transition_map (s : BlowupSequence_1 X) (i : ℕ) : s.extend_by_product (i + 1) ⟶ s.extend_by_product i :=
  s.exists_prime_le_of_derivative_det_not_mem (Nat.le_succ i)

def structure_morphism_to_spec (s : BlowupSequence_1 X) (i : ℕ) : s.extend_by_product i ⟶ X :=
  s.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le i) ≫ s.isoZero.hom

abbrev top (s : BlowupSequence_1 X) : Scheme.{u} := s.extend_by_product s.length

def terminal_tower_map (s : BlowupSequence_1 X) : s.top ⟶ X := s.structure_morphism_to_spec s.length

theorem transition_comp_structure_morphism (s : BlowupSequence_1 X) {i i' : ℕ} (h : i ≤ i') :
    s.exists_prime_le_of_derivative_det_not_mem h ≫ s.structure_morphism_to_spec i = s.structure_morphism_to_spec i' :=
  Eq.trans (Category.assoc (s.exists_prime_le_of_derivative_det_not_mem h) (s.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le i)) s.isoZero.hom).symm
    (congrArg (fun g => g ≫ s.isoZero.hom)
      (show s.exists_prime_le_of_derivative_det_not_mem h ≫ s.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le i) = s.exists_prime_le_of_derivative_det_not_mem (Nat.zero_le i') from
        (s.tower_1.map_comp (homOfLE h).op (homOfLE (Nat.zero_le i)).op).symm))

def pullback_transition (s : BlowupSequence_1 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ} (h : i ≤ i') :
    pullback φ (s.structure_morphism_to_spec i') ⟶ pullback φ (s.structure_morphism_to_spec i) :=
  pullback.map φ (s.structure_morphism_to_spec i') φ (s.structure_morphism_to_spec i) (𝟙 X') (s.exists_prime_le_of_derivative_det_not_mem h) (𝟙 X)
    ((Category.comp_id φ).trans (Category.id_comp φ).symm)
    ((Category.comp_id (s.structure_morphism_to_spec i')).trans (s.transition_comp_structure_morphism h).symm)

def blowup_over_subset (s : BlowupSequence_1 X) (S : Set X) : Prop :=
  ∀ i : ℕ, i < s.length → ∀ x ∈ (s.center i).support, (s.structure_morphism_to_spec i).base x ∈ S

end BlowupSequence_1

def nonsmooth_locus {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f] :
    TopologicalSpace.Closeds X :=
  ⟨(f.smoothLocus : Set X)ᶜ, isClosed_compl_iff.mpr f.smoothLocus.isOpen⟩

def preimage_ideal_sheaf {X X' : Scheme.{u}} (f : X' ⟶ X) (S : TopologicalSpace.Closeds X) :
    X'.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨f.base ⁻¹' (S : Set X), IsClosed.preimage f.base.hom.continuous S.2⟩

def local_coordinate_condition (R : Type v) [CommRing R] [IsLocalRing R] (n : ℕ)
    (x : Fin n → R) : Prop :=
  Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R ∧ (n : WithBot ℕ∞) = ringKrullDim R

def ideal_sheaf_condition_2 {Y : Scheme.{u}} (D : Y.IdealSheafData) : Prop :=
  ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) ∧
    ∃ (U : Y.affineOpens) (hy : y ∈ U.1) (n : ℕ) (f : Fin n → Γ(Y, U.1)) (J : Finset (Fin n)),
      local_coordinate_condition (Y.presheaf.stalk y) n
          (fun i => Y.presheaf.germ U.1 y hy (f i)) ∧
        D.ideal U = Ideal.span {∏ i ∈ J, f i}

def compatible_blowup_sequences {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequence_1 X') (s : BlowupSequence_1 X) :
    Prop :=
  ∃ (r : ℕ → ℕ)
    (e : ∀ i, i ≤ s'.length →
      @CategoryTheory.Iso Scheme.{u} _ (s'.extend_by_product i) (pullback φ (s.structure_morphism_to_spec (r i)))),
    (∀ i, i < s'.length → r i < s.length) ∧
    (∀ i j, j ≤ s'.length → i < j → r i < r j) ∧
    r s'.length = s.length ∧
    (∀ i, i < s.length →
      ((∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.structure_morphism_to_spec i))).support) ↔
        ∃ j, j < s'.length ∧ r j = i)) ∧
    (∀ i, ∀ hi : i ≤ s'.length,
      (e i hi).hom ≫ pullback.fst φ (s.structure_morphism_to_spec (r i)) = s'.structure_morphism_to_spec i) ∧
    (∀ i, ∀ hi : i < s'.length, ∀ hr : r i ≤ r (i + 1),
      s'.transition_map i ≫ (e i hi.le).hom = (e (i + 1) hi).hom ≫ s.pullback_transition φ hr) ∧
    (∀ i, ∀ hi : i < s'.length,
      s'.center i
        = (s.center (r i)).comap ((e i hi.le).hom ≫ pullback.snd φ (s.structure_morphism_to_spec (r i))))

abbrev spec_algebra_map (k K : Type u) [Field k] [Field K] [Algebra k K] :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

abbrev stable_under_base_changed_endomorphism {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] : Scheme.{u} :=
  pullback p (spec_algebra_map k K)

abbrev base_change_projection {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] : stable_under_base_changed_endomorphism p K ⟶ X :=
  pullback.fst p (spec_algebra_map k K)

abbrev base_change_projection_2 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (K : Type u) [Field K] [Algebra k K] :
    stable_under_base_changed_endomorphism p K ⟶ Spec (CommRingCat.of K) :=
  pullback.snd p (spec_algebra_map k K)

abbrev scheme_family : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    BlowupSequence_1 X

def scheme_ring_condition_2 (R : scheme_family.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    AlgebraicGeometry.Smooth ((R k X f).terminal_tower_map ≫ f) ∧
    AlgebraicGeometry.IsProper (R k X f).terminal_tower_map ∧
    CategoryTheory.IsIso
      (AlgebraicGeometry.morphismRestrict (R k X f).terminal_tower_map f.smoothLocus) ∧
    Dense ((R k X f).terminal_tower_map.base ⁻¹' (f.smoothLocus : Set X)) ∧
    (R k X f).blowup_over_subset ((nonsmooth_locus f : TopologicalSpace.Closeds X) : Set X) ∧
    ideal_sheaf_condition_2 (preimage_ideal_sheaf (R k X f).terminal_tower_map (nonsmooth_locus f))

def scheme_rule_condition (R : scheme_family.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r φ],
    φ ≫ f = f' → compatible_blowup_sequences φ (R k X' f') (R k X f)

def resolution_condition_3 (R : scheme_family.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X]
    (K : Type u) [Field K] [CharZero K] [Algebra k K]
    [AlgebraicGeometry.IsReduced (stable_under_base_changed_endomorphism f K)],
    compatible_blowup_sequences (base_change_projection f K)
      (R K (stable_under_base_changed_endomorphism f K) (base_change_projection_2 f K)) (R k X f)

def scheme_resolution_condition : Prop :=
  ∃ R : scheme_family.{u},
    scheme_ring_condition_2 R ∧ scheme_rule_condition R ∧ resolution_condition_3 R

def blowup_descent_property : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X),
      AlgebraicGeometry.Smooth (π ≫ f) ∧
      AlgebraicGeometry.IsProper π ∧
      CategoryTheory.IsIso (AlgebraicGeometry.morphismRestrict π f.smoothLocus) ∧
      Dense (π.base ⁻¹' (f.smoothLocus : Set X))

end SchemeGeometry_7

end

end
