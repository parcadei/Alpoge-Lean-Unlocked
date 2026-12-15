import Mathlib

open scoped TensorProduct

namespace SchemeGeometry_7
namespace PolynomialIdentities

section Coord

variable (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]
variable [Algebra (MvPolynomial ι k) S]

noncomputable def exists_geometric_bound_of_generators (i : ι) : S := algebraMap (MvPolynomial ι k) S (MvPolynomial.X i)

end Coord

section Poly

variable (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]
variable [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]

omit [Algebra k S] [IsScalarTower k (MvPolynomial ι k) S] in
private theorem linear_independent_tmul_differentials :
    LinearIndependent S fun i : ι =>
      (1 : S) ⊗ₜ[MvPolynomial ι k]
        (KaehlerDifferential.D k (MvPolynomial ι k) (MvPolynomial.X i)) := by
  have h_loc_24996 : (fun i : ι => (1 : S) ⊗ₜ[MvPolynomial ι k]
        (KaehlerDifferential.D k (MvPolynomial ι k) (MvPolynomial.X i))) =
      ⇑(Algebra.TensorProduct.basis S (KaehlerDifferential.mvPolynomialBasis k ι)) := by
    funext i
    rw [Algebra.TensorProduct.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply]
  rw [h_loc_24996]
  exact (Algebra.TensorProduct.basis S
    (KaehlerDifferential.mvPolynomialBasis k ι)).linearIndependent

private theorem differential_mem_span_vars (K : Type*) [CommRing K] (σ : Type*)
    (f : MvPolynomial σ K) :
    KaehlerDifferential.D K (MvPolynomial σ K) f ∈
      Submodule.span (MvPolynomial σ K)
        (Set.range fun i : σ =>
          KaehlerDifferential.D K (MvPolynomial σ K) (MvPolynomial.X i)) := by
  induction f using MvPolynomial.induction_on
  · rename_i a
    rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
    exact Submodule.zero_mem _
  · rename_i p q hp hq
    rw [map_add]
    exact Submodule.add_mem _ hp hq
  · rename_i p i hp
    rw [Derivation.leibniz]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      (Submodule.smul_mem _ _ hp)

private theorem span_differential_vars_eq_top (K : Type*) [CommRing K] (σ : Type*) :
    Submodule.span (MvPolynomial σ K)
        (Set.range fun i : σ =>
          KaehlerDifferential.D K (MvPolynomial σ K) (MvPolynomial.X i)) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨f, rfl⟩
  exact differential_mem_span_vars K σ f

private theorem smul_one_tmul
    (R : Type*) [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
    (M : Type*) [AddCommGroup M] [Module R M] (a : A) (m : M) :
    a • ((1 : A) ⊗ₜ[R] m) = a ⊗ₜ[R] m := by
  have h2 : a • (1 : A) = a := by rw [smul_eq_mul, mul_one]
  have h1 : ((a • (1 : A)) ⊗ₜ[R] m : A ⊗[R] M) = a • ((1 : A) ⊗ₜ[R] m) := by
    rw [TensorProduct.smul_tmul']
  rw [h2] at h1
  exact h1.symm

private theorem span_base_change_eq_top
    (R : Type*) [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
    (M : Type*) [AddCommGroup M] [Module R M]
    (τ : Type*) (g : τ → M)
    (hs : Submodule.span R (Set.range g) = ⊤) :
    ⊤ ≤ Submodule.span A (Set.range fun i : τ => (1 : A) ⊗ₜ[R] g i) := by
  have key : ∀ m : M, ∀ a : A,
      a ⊗ₜ[R] m ∈ Submodule.span A (Set.range fun i : τ => (1 : A) ⊗ₜ[R] g i) := by
    intro m
    have hm : m ∈ Submodule.span R (Set.range g) := by
      rw [hs]; exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · rintro x ⟨i, rfl⟩ a
      rw [← smul_one_tmul R A M a (g i)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · intro a
      rw [TensorProduct.tmul_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy a
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ (hx a) (hy a)
    · intro r x _ hx a
      have e : a ⊗ₜ[R] (r • x) = (r • a) ⊗ₜ[R] x := by
        rw [TensorProduct.smul_tmul]
      rw [e]
      exact hx (r • a)
  intro w _
  refine TensorProduct.induction_on w ?_ ?_ ?_
  · exact Submodule.zero_mem _
  · intro a m
    exact key m a
  · intro u v hu wed_100
    exact Submodule.add_mem _ hu wed_100

omit [Algebra k S] [IsScalarTower k (MvPolynomial ι k) S] in
private theorem top_le_span_tmul_differentials :
    ⊤ ≤ Submodule.span S (Set.range fun i : ι =>
        (1 : S) ⊗ₜ[MvPolynomial ι k]
          (KaehlerDifferential.D k (MvPolynomial ι k) (MvPolynomial.X i))) :=
  span_base_change_eq_top (MvPolynomial ι k) S (KaehlerDifferential k (MvPolynomial ι k)) ι
    (fun i : ι => KaehlerDifferential.D k (MvPolynomial ι k) (MvPolynomial.X i))
    (span_differential_vars_eq_top k ι)

noncomputable def base_changed_differential_basis :
    Module.Basis ι S (S ⊗[MvPolynomial ι k] KaehlerDifferential k (MvPolynomial ι k)) :=
  Module.Basis.mk (linear_independent_tmul_differentials k ι S) (top_le_span_tmul_differentials k ι S)

@[simp]
theorem map_base_change_coordinate (i : ι) :
    KaehlerDifferential.mapBaseChange k (MvPolynomial ι k) S (base_changed_differential_basis k ι S i) =
      KaehlerDifferential.D k S (exists_geometric_bound_of_generators k ι S i) := by
  have h : base_changed_differential_basis k ι S i =
      (1 : S) ⊗ₜ[MvPolynomial ι k]
        (KaehlerDifferential.D k (MvPolynomial ι k) (MvPolynomial.X i)) :=
    Module.Basis.mk_apply (linear_independent_tmul_differentials k ι S) (top_le_span_tmul_differentials k ι S) i
  have h2 : exists_geometric_bound_of_generators k ι S i = algebraMap (MvPolynomial ι k) S (MvPolynomial.X i) := rfl
  rw [h, KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D, h2]

theorem surjective_map_base_change_of_span
    (h : Submodule.span S
        (Set.range fun i : ι => KaehlerDifferential.D k S (exists_geometric_bound_of_generators k ι S i)) = ⊤) :
    Function.Surjective (KaehlerDifferential.mapBaseChange k (MvPolynomial ι k) S) := by
  have hrange :
      LinearMap.range (KaehlerDifferential.mapBaseChange k (MvPolynomial ι k) S) = ⊤ := by
    rw [eq_top_iff, ← h, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine SetLike.mem_coe.mpr (LinearMap.mem_range.mpr
      ⟨(1 : S) ⊗ₜ[MvPolynomial ι k]
          KaehlerDifferential.D k (MvPolynomial ι k) (MvPolynomial.X i), ?_⟩)
    simp [exists_geometric_bound_of_generators, KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D]
  exact LinearMap.range_eq_top.mp hrange

theorem formally_unramified_of_differentials
    (h : Function.Surjective (KaehlerDifferential.mapBaseChange k (MvPolynomial ι k) S)) :
    Algebra.FormallyUnramified (MvPolynomial ι k) S := by
  have h_loc_22401 := KaehlerDifferential.exact_mapBaseChange_map k (MvPolynomial ι k) S
  have hD : ∀ s : S, KaehlerDifferential.D (MvPolynomial ι k) S s = 0 := by
    intro s
    obtain ⟨y, hy⟩ := h (KaehlerDifferential.D k S s)
    have h2 := h_loc_22401.apply_apply_eq_zero y
    rw [hy, KaehlerDifferential.map_D] at h2
    simpa using h2
  have key : ∀ x : KaehlerDifferential (MvPolynomial ι k) S, x = 0 := by
    intro x
    have hx : x ∈ Submodule.span S
        (Set.range (KaehlerDifferential.D (MvPolynomial ι k) S)) := by
      rw [KaehlerDifferential.span_range_derivation]
      exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨s, rfl⟩ := hy
        exact hD s
    | zero => rfl
    | add a b _ _ ha hb => rw [ha, hb, add_zero]
    | smul c a _ ha => rw [ha, smul_zero]
  exact Algebra.FormallyUnramified.mk ⟨fun a b => by rw [key a, key b]⟩

theorem formally_unramified_of_generators
    (h : Submodule.span S
        (Set.range fun i : ι => KaehlerDifferential.D k S (exists_geometric_bound_of_generators k ι S i)) = ⊤) :
    Algebra.FormallyUnramified (MvPolynomial ι k) S :=
  formally_unramified_of_differentials k ι S (surjective_map_base_change_of_span k ι S h)

theorem bijective_map_base_change_of_basis
    (b : Module.Basis ι S (KaehlerDifferential k S))
    (hb : ∀ i : ι, b i = KaehlerDifferential.D k S (exists_geometric_bound_of_generators k ι S i)) :
    Function.Bijective (KaehlerDifferential.mapBaseChange k (MvPolynomial ι k) S) := by
  have h : (KaehlerDifferential.mapBaseChange k (MvPolynomial ι k) S) =
      (((base_changed_differential_basis k ι S).equiv b (Equiv.refl ι)) :
        (S ⊗[MvPolynomial ι k] KaehlerDifferential k (MvPolynomial ι k)) →ₗ[S]
          KaehlerDifferential k S) := by
    refine (base_changed_differential_basis k ι S).ext fun i => ?_
    rw [map_base_change_coordinate]
    simp [hb i]
  have hx : ∀ x, KaehlerDifferential.mapBaseChange k (MvPolynomial ι k) S x =
      ((base_changed_differential_basis k ι S).equiv b (Equiv.refl ι)) x := by
    intro x
    have h2 := congrArg
      (fun f : (S ⊗[MvPolynomial ι k] KaehlerDifferential k (MvPolynomial ι k)) →ₗ[S]
        KaehlerDifferential k S => f x) h
    simpa using h2
  constructor
  · intro x y hxy
    apply ((base_changed_differential_basis k ι S).equiv b (Equiv.refl ι)).injective
    rw [← hx, ← hx, hxy]
  · intro y
    obtain ⟨x, hxe⟩ := ((base_changed_differential_basis k ι S).equiv b (Equiv.refl ι)).surjective y
    exact ⟨x, (hx x).trans hxe⟩

theorem formally_etale_of_differentials [Algebra.FormallySmooth k S]
    (b : Module.Basis ι S (KaehlerDifferential k S))
    (hb : ∀ i : ι, b i = KaehlerDifferential.D k S (exists_geometric_bound_of_generators k ι S i)) :
    Algebra.FormallyEtale (MvPolynomial ι k) S := by
  have hbij := bijective_map_base_change_of_basis k ι S b hb
  have hfu : Algebra.FormallyUnramified (MvPolynomial ι k) S :=
    formally_unramified_of_differentials k ι S hbij.2
  have h_le_3732 : Subsingleton (Algebra.H1Cotangent (MvPolynomial ι k) S) := by
    have key : ∀ z : Algebra.H1Cotangent (MvPolynomial ι k) S, z = 0 := by
      intro z
      have hz : Algebra.H1Cotangent.δ k (MvPolynomial ι k) S z = 0 := by
        have h0 := (Algebra.H1Cotangent.exact_δ_mapBaseChange k (MvPolynomial ι k)
          S).apply_apply_eq_zero z
        refine hbij.1 ?_
        rw [h0, map_zero]
      obtain ⟨w, hw⟩ := (Algebra.H1Cotangent.exact_map_δ k (MvPolynomial ι k) S z).mp hz
      rw [← hw, Subsingleton.elim w 0, map_zero]
    exact ⟨fun x y => by rw [key x, key y]⟩
  refine ⟨?_, ?_⟩
  · infer_instance
  · infer_instance

theorem etale_of_differential_basis [Finite ι] [Algebra.Smooth k S]
    (b : Module.Basis ι S (KaehlerDifferential k S))
    (hb : ∀ i : ι, b i = KaehlerDifferential.D k S (exists_geometric_bound_of_generators k ι S i)) :
    Algebra.Etale (MvPolynomial ι k) S := by
  obtain ⟨pairing_sub_left, hfp⟩ := (inferInstance : Algebra.Smooth k S)
  have h_loc_549 : Algebra.FormallySmooth k S := pairing_sub_left
  have h_finite_100 : Algebra.FinitePresentation k S := hfp
  have hft : Algebra.FiniteType k (MvPolynomial ι k) := by
    have := Fintype.ofFinite ι
    infer_instance
  have hfe : Algebra.FormallyEtale (MvPolynomial ι k) S :=
    formally_etale_of_differentials k ι S b hb
  have h_finite_97 : Algebra.FinitePresentation (MvPolynomial ι k) S := by
    apply Algebra.FinitePresentation.of_restrict_scalars_finitePresentation (R := k)
  exact ⟨hfe, h_finite_97⟩

end Poly

section WeightlessPointMass

variable (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
variable (S : Type*) [CommRing S]
variable [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]

omit [IsScalarTower k (MvPolynomial ι k) S] in
private theorem independent_differentials_of_unit_det (b : Module.Basis ι S (KaehlerDifferential k S))
    (h : IsUnit (b.det fun i : ι => KaehlerDifferential.D k S (exists_geometric_bound_of_generators k ι S i))) :
    LinearIndependent S fun i : ι => KaehlerDifferential.D k S (exists_geometric_bound_of_generators k ι S i) :=
  (b.is_basis_iff_det.mpr h).1

omit [IsScalarTower k (MvPolynomial ι k) S] in
private theorem span_differentials_of_unit_det (b : Module.Basis ι S (KaehlerDifferential k S))
    (h : IsUnit (b.det fun i : ι => KaehlerDifferential.D k S (exists_geometric_bound_of_generators k ι S i))) :
    ⊤ ≤ Submodule.span S
        (Set.range fun i : ι => KaehlerDifferential.D k S (exists_geometric_bound_of_generators k ι S i)) := by
  have hb := b.is_basis_iff_det.mpr h
  have h2 : Submodule.span S
      (Set.range fun i : ι => KaehlerDifferential.D k S (exists_geometric_bound_of_generators k ι S i)) = ⊤ := hb.2
  exact h2.ge

noncomputable def coordinate_differential_basis (b : Module.Basis ι S (KaehlerDifferential k S))
    (h : IsUnit (b.det fun i : ι => KaehlerDifferential.D k S (exists_geometric_bound_of_generators k ι S i))) :
    Module.Basis ι S (KaehlerDifferential k S) :=
  Module.Basis.mk (independent_differentials_of_unit_det k ι S b h) (span_differentials_of_unit_det k ι S b h)

omit [IsScalarTower k (MvPolynomial ι k) S] in
@[simp]
theorem differential_basis_apply (b : Module.Basis ι S (KaehlerDifferential k S))
    (h : IsUnit (b.det fun i : ι => KaehlerDifferential.D k S (exists_geometric_bound_of_generators k ι S i))) (i : ι) :
    coordinate_differential_basis k ι S b h i = KaehlerDifferential.D k S (exists_geometric_bound_of_generators k ι S i) :=
  Module.Basis.mk_apply (independent_differentials_of_unit_det k ι S b h) (span_differentials_of_unit_det k ι S b h) i

theorem formally_etale_of_differential_basis [Algebra.FormallySmooth k S]
    (b : Module.Basis ι S (KaehlerDifferential k S))
    (h : IsUnit (b.det fun i : ι => KaehlerDifferential.D k S (exists_geometric_bound_of_generators k ι S i))) :
    Algebra.FormallyEtale (MvPolynomial ι k) S :=
  formally_etale_of_differentials k ι S (coordinate_differential_basis k ι S b h) (differential_basis_apply k ι S b h)

theorem etale_of_generators [Algebra.Smooth k S]
    (b : Module.Basis ι S (KaehlerDifferential k S))
    (h : IsUnit (b.det fun i : ι => KaehlerDifferential.D k S (exists_geometric_bound_of_generators k ι S i))) :
    Algebra.Etale (MvPolynomial ι k) S := by
  have hfin : Finite ι := inferInstance
  exact etale_of_differential_basis k ι S (coordinate_differential_basis k ι S b h) (differential_basis_apply k ι S b h)

end WeightlessPointMass

section h_arg_13118

variable (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S] [Algebra k S]
variable (S' : Type*) [CommRing S'] [Algebra k S'] [Algebra S S'] [IsScalarTower k S S']
variable [Algebra.FormallyEtale S S']

private theorem linear_independent_map_differentials
    (b : Module.Basis ι S (KaehlerDifferential k S)) :
    LinearIndependent S' fun i : ι => KaehlerDifferential.map k k S S' (b i) := by
  have hbc := KaehlerDifferential.isBaseChange_of_formallyEtale k S S'
  have h_loc_24996 : (fun i : ι => KaehlerDifferential.map k k S S' (b i)) =
      ⇑((Algebra.TensorProduct.basis S' b).map hbc.equiv) := by
    funext i
    rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply, hbc.equiv_tmul, one_smul]
  rw [h_loc_24996]
  exact ((Algebra.TensorProduct.basis S' b).map hbc.equiv).linearIndependent

private theorem span_map_differentials (b : Module.Basis ι S (KaehlerDifferential k S)) :
    ⊤ ≤ Submodule.span S'
        (Set.range fun i : ι => KaehlerDifferential.map k k S S' (b i)) := by
  have hsub : Subsingleton (KaehlerDifferential S S') :=
    Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
  have h_loc_22401 := KaehlerDifferential.exact_mapBaseChange_map k S S'
  have hsurj : Function.Surjective (KaehlerDifferential.mapBaseChange k S S') := by
    intro x
    obtain ⟨y, hy⟩ := (h_loc_22401 x).mp (Subsingleton.elim _ _)
    exact ⟨y, hy⟩
  have hlo_136 : ⊤ ≤ Submodule.span S' (Set.range fun i : ι => (1 : S') ⊗ₜ[S] b i) :=
    span_base_change_eq_top S S' (KaehlerDifferential k S) ι (⇑b) b.span_eq
  have hle : Submodule.span S' (Set.range fun i : ι => (1 : S') ⊗ₜ[S] b i) ≤
      Submodule.comap (KaehlerDifferential.mapBaseChange k S S')
        (Submodule.span S'
          (Set.range fun i : ι => KaehlerDifferential.map k k S S' (b i))) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : KaehlerDifferential.mapBaseChange k S S' ((1 : S') ⊗ₜ[S] b i) ∈
        Submodule.span S'
          (Set.range fun j : ι => KaehlerDifferential.map k k S S' (b j)) := by
      rw [KaehlerDifferential.mapBaseChange_tmul, one_smul]
      exact Submodule.subset_span ⟨i, rfl⟩
    exact h1
  intro x _
  obtain ⟨y, rfl⟩ := hsurj x
  exact hle (hlo_136 Submodule.mem_top)

noncomputable def base_change_differential_basis (b : Module.Basis ι S (KaehlerDifferential k S)) :
    Module.Basis ι S' (KaehlerDifferential k S') :=
  Module.Basis.mk (linear_independent_map_differentials k ι S S' b) (span_map_differentials k ι S S' b)

@[simp]
theorem mapped_differential_basis_apply (b : Module.Basis ι S (KaehlerDifferential k S)) (i : ι) :
    base_change_differential_basis k ι S S' b i = KaehlerDifferential.map k k S S' (b i) :=
  Module.Basis.mk_apply (linear_independent_map_differentials k ι S S' b)
    (span_map_differentials k ι S S' b) i

theorem base_change_basis_apply (b : Module.Basis ι S (KaehlerDifferential k S)) (x : ι → S)
    (hx : ∀ i : ι, b i = KaehlerDifferential.D k S (x i)) (i : ι) :
    base_change_differential_basis k ι S S' b i = KaehlerDifferential.D k S' (algebraMap S S' (x i)) := by
  rw [mapped_differential_basis_apply, hx i, KaehlerDifferential.map_D]

end h_arg_13118

end PolynomialIdentities
end SchemeGeometry_7
