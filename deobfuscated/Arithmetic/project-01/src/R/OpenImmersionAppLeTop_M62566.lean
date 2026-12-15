import Mathlib
import R.LiftUnique_M92452
import R.SchemeResolutionProperty_M25534
import R.CompBaseApply_M43690
import R.ExistsGeometricBoundOfGenerators_M86160
import R.ExistsGeometricBoundOfGenerators_M88175
import R.EtaleCoordinateChart_M97060
import R.IterateIdealSucc_M70167
import R.OpenLePreimageTop_M26590
import R.MemOrderAtLeastLocus_M29553
import R.IdealOrderAtSmoothComap_M55916
import R.ExistsAffineOpenNeighborhood_M95754
import R.SmoothPullbackDifferentialIdeal_M29073
import R.DerivationSumEqTaylorSum_M32899
import R.TaylorEqLinearOfSecondZero_M25282
import R.MemSupportComapOfMemSupport_M17658
import R.MapComapClosedImmersion_M18840
import R.MatrixMeasureMulLe_M80962
import R.RestrictEqOfStalkEq_M85184

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

theorem sub_mem_maximal_ideal_of_map_eq {R K : Type*} [CommRing R] [IsLocalRing R] [CommRing K]
    (f : R →+* K) (hK : IsField K) [IsLocalHom f] {a b : R} (h : f a = f b) :
    a - b ∈ IsLocalRing.maximalIdeal R := by
  have : Nontrivial K := ⟨hK.exists_pair_ne⟩
  have h0 : f (a - b) = 0 := by rw [map_sub, h, sub_self]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hu' : IsUnit (f (a - b)) := hu.map f
  rw [h0] at hu'
  exact zero_ne_one (isUnit_zero_iff.mp hu')

section AffineRatioCover

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

theorem top_iso_etale_coordinate (c : EtaleCoordinateChart p U m) (j : Fin m) :
    U.topIso.hom.hom (c.etale_coordinate j) = c.exists_geometric_bound_of_generators j :=
  rfl

private theorem open_immersion_app_le_top {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact AlgebraicGeometry.Scheme.presheaf_map_congr_2 ..

private theorem germ_mem_maximal_ideal_open {X₁ : Scheme.{u}} (V : X₁.Opens) (y : ↥X₁)
    (hy : y ∈ V) (htop : point_of_mem_open V y hy ∈ (⊤ : (V.toScheme).Opens)) (s : Γ(X₁, V))
    (hs : (X₁.presheaf.germ V y hy).hom s ∈ IsLocalRing.maximalIdeal ↑(X₁.presheaf.stalk y)) :
    (V.toScheme.presheaf.germ ⊤ (point_of_mem_open V y hy) htop).hom (V.topIso.inv.hom s) ∈
      IsLocalRing.maximalIdeal ↑(V.toScheme.presheaf.stalk (point_of_mem_open V y hy)) := by
  have e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V := fun z _ => z.2
  have hy' : point_of_mem_open V y hy ∈ V.ι ⁻¹ᵁ V := hy
  have h_loc_6260 : ¬ IsUnit ((X₁.presheaf.germ V y hy).hom s) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hs
    exact hs
  have happ : V.topIso.inv = V.ι.app V ≫ V.toScheme.presheaf.map (homOfLE e).op :=
    (open_immersion_app_le_top V e).symm
  have h1 : V.topIso.inv ≫ V.toScheme.presheaf.germ ⊤ (point_of_mem_open V y hy) htop
      = V.ι.app V ≫ V.toScheme.presheaf.germ (V.ι ⁻¹ᵁ V) (point_of_mem_open V y hy) hy' := by
    rw [happ, Category.assoc, TopCat.Presheaf.germ_res]
  have h2 : (V.toScheme.presheaf.germ ⊤ (point_of_mem_open V y hy) htop).hom (V.topIso.inv.hom s)
      = (V.toScheme.presheaf.germ (V.ι ⁻¹ᵁ V) (point_of_mem_open V y hy) hy').hom
          ((V.ι.app V).hom s) := by
    have h := congrArg
      (fun f : Γ(X₁, V) ⟶ V.toScheme.presheaf.stalk (point_of_mem_open V y hy) =>
        CommRingCat.Hom.hom f s) h1
    exact h
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, h2]
  intro hu
  apply h_loc_6260
  have hmem : point_of_mem_open V y hy ∈ V.ι ⁻¹ᵁ (X₁.basicOpen s) := by
    rw [Scheme.preimage_basicOpen]
    exact (V.toScheme.mem_basicOpen ((V.ι.app V).hom s) (point_of_mem_open V y hy) hy').2 hu
  exact (X₁.mem_basicOpen s y hy).1 hmem

theorem coordinate_germ_comparison {n : ℕ} (c₁ c₂ : EtaleCoordinateChart p U n) (j : Fin n)
    (x : X) (hx : x ∈ U)
    (h_loc_18213 : ∀ i : Fin n, i ≠ j → c₁.exists_geometric_bound_of_generators i = c₂.exists_geometric_bound_of_generators i)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x)) :
    etale_charts_compatible_at c₁ c₂ x hx := by
  refine coordinate_difference_mem_maximal_ideal c₁ c₂ x hx ?_
  intro i
  by_cases hij : i = j
  · rw [hij]
    have e1 : U.topIso.inv.hom (c₁.exists_geometric_bound_of_generators j) = c₁.etale_coordinate j :=
      Iso.hom_inv_id_apply U.topIso (c₁.etale_coordinate j)
    have e2 : U.topIso.inv.hom (c₂.exists_geometric_bound_of_generators j) = c₂.etale_coordinate j :=
      Iso.hom_inv_id_apply U.topIso (c₂.etale_coordinate j)
    have h1 := germ_mem_maximal_ideal_open U x hx (by trivial) (c₁.exists_geometric_bound_of_generators j) hg₁
    have h2 := germ_mem_maximal_ideal_open U x hx (by trivial) (c₂.exists_geometric_bound_of_generators j) hg₂
    rw [e1] at h1
    rw [e2] at h2
    rw [map_sub]
    exact Submodule.sub_mem _ h1 h2
  · have hc := h_loc_18213 i hij
    have h' : U.topIso.inv.hom (U.topIso.hom.hom (c₁.etale_coordinate i))
        = U.topIso.inv.hom (U.topIso.hom.hom (c₂.etale_coordinate i)) :=
      congrArg (fun z => U.topIso.inv.hom z) hc
    have h'' : c₁.etale_coordinate i = c₂.etale_coordinate i :=
      (Iso.hom_inv_id_apply U.topIso (c₁.etale_coordinate i)).symm.trans
        (h'.trans (Iso.hom_inv_id_apply U.topIso (c₂.etale_coordinate i)))
    rw [h'', sub_self, map_zero]
    exact Submodule.zero_mem _

theorem stratum_ideal_eq_of_coordinates_eq {n : ℕ} (hU : IsAffineOpen U) (c₁ c₂ : EtaleCoordinateChart p U n)
    (S : Finset (Fin n)) (h : ∀ i ∈ S, c₁.exists_geometric_bound_of_generators i = c₂.exists_geometric_bound_of_generators i) :
    c₁.coordinate_stratum_ideal_1 S = c₂.coordinate_stratum_ideal_1 S := by
  have h_loc_14748 : IsAffine U.toScheme := hU
  have hcf : ∀ i ∈ S,
      (c₁.map.appTop).hom (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up i : ULift.{u} (Fin n)))
        = (c₂.map.appTop).hom (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up i : ULift.{u} (Fin n))) := by
    intro i hi
    have h1 := congrArg (fun z : Γ(X, U) => U.topIso.inv.hom z) (h i hi)
    have key : c₁.etale_coordinate i = c₂.etale_coordinate i :=
      (Iso.hom_inv_id_apply U.topIso (c₁.etale_coordinate i)).symm.trans
        (h1.trans (Iso.hom_inv_id_apply U.topIso (c₂.etale_coordinate i)))
    exact key
  rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.coordinate_ideal_eq_comap, affine_coordinate_span,
    Scheme.IdealSheafData.comap_of_ideal_top, Scheme.IdealSheafData.comap_of_ideal_top,
    Ideal.map_span, Ideal.map_span]
  refine congrArg Scheme.IdealSheafData.ofIdealTop (congrArg Ideal.span ?_)
  refine Set.image_congr ?_
  rintro _ ⟨i, hi, rfl⟩
  exact hcf i (Finset.mem_coe.mp hi)

end AffineRatioCover

private theorem mem_maximal_ideal_of_map_eq_zero {A C : Type*} [CommRing A] [CommRing C]
    [IsLocalRing A] [Nontrivial C] (σ : A →+* C) {a : A} (ha : σ a = 0) :
    a ∈ IsLocalRing.maximalIdeal A := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h1 : IsUnit (σ a) := hu.map σ
  rw [ha] at h1
  exact zero_ne_one (isUnit_zero_iff.mp h1)

private theorem transported_stalk_maps_eq {X W : Scheme.{u}} (f g : W ⟶ X) (hfg : f = g)
    (z : ↥W) (x : ↥X) (hf : f.base z = x) (hg : g.base z = x) :
    eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hf.symm) ≫ f.stalkMap z
      = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hg.symm) ≫ g.stalkMap z := by
  subst hfg
  rfl

private theorem stalk_ideal_transport {X W : Scheme.{u}} (f : W ⟶ X) (I : X.IdealSheafData)
    (z : ↥W) (x : ↥X) (hfz : f.base z = x) :
    Ideal.map ((f.stalkMap z).hom) (ideal_sheaf_stalk I (f.base z))
      = Ideal.map ((eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hfz.symm)
          ≫ f.stalkMap z).hom) (ideal_sheaf_stalk I x) := by
  subst hfz
  rw [eqToHom_refl, Category.id_comp]

private theorem stalk_map_germ_restrict {X W : Scheme.{u}} (f : W ⟶ X) (z : ↥W) (x : ↥X)
    (hfz : f.base z = x) (U : X.Opens) (hxU : x ∈ U) (V : W.Opens) (hzV : z ∈ V)
    (e : V ≤ f ⁻¹ᵁ U) (s : Γ(X, U)) :
    (eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hfz.symm) ≫ f.stalkMap z).hom
        ((X.presheaf.germ U x hxU).hom s)
      = (W.presheaf.germ V z hzV).hom ((f.appLE U V e).hom s) := by
  subst hfz
  have key : X.presheaf.germ U (f.base z) hxU ≫ f.stalkMap z
      = f.appLE U V e ≫ W.presheaf.germ V z hzV := by
    rw [Scheme.Hom.appLE, Category.assoc, W.presheaf.germ_res (homOfLE e) z hzV]
    simp
  have h2 := congrArg (fun t : Γ(X, U) ⟶ W.presheaf.stalk z => CommRingCat.Hom.hom t s) key
  rw [eqToHom_refl, Category.id_comp]
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h2

private theorem stalk_transport_eq {X W : Scheme.{u}} (f : W ⟶ X) (z : ↥W)
    (x : ↥X) (hfz : f.base z = x) {a : ↥(X.presheaf.stalk x)}
    (ha : a ∈ IsLocalRing.maximalIdeal ↥(X.presheaf.stalk x)) :
    (eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hfz.symm) ≫ f.stalkMap z).hom a
      ∈ IsLocalRing.maximalIdeal ↥(W.presheaf.stalk z) := by
  subst hfz
  rw [eqToHom_refl, Category.id_comp]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
  intro hu
  exact ha (isUnit_of_map_unit ((f.stalkMap z).hom) a hu)

private theorem app_le_top_iso {X W : Scheme.{u}} (U : X.Opens) (f : W ⟶ X)
    (g : W ⟶ U.toScheme) (hfg : f = g ≫ U.ι) (e : (⊤ : W.Opens) ≤ f ⁻¹ᵁ U)
    (t : Γ(U.toScheme, ⊤)) :
    (f.appLE U ⊤ e).hom (U.topIso.hom.hom t) = (g.appTop).hom t := by
  subst hfg
  have e₀ : (⊤ : (U.toScheme).Opens) ≤ U.ι ⁻¹ᵁ U := fun z _ => z.2
  have e' : (⊤ : W.Opens) ≤ g ⁻¹ᵁ (⊤ : (U.toScheme).Opens) := fun z _ => trivial
  have hcomp : (g ≫ U.ι).appLE U ⊤ e = U.ι.appLE U ⊤ e₀ ≫ g.appLE ⊤ ⊤ e' :=
    (Scheme.Hom.appLE_comp_appLE ..).symm
  have to_homogeneous_elimination_data : W.presheaf.map (homOfLE e').op
      = W.presheaf.map (𝟙 (Opposite.op (⊤ : W.Opens))) :=
    AlgebraicGeometry.Scheme.presheaf_map_congr_2 ..
  have h_loc_9710 : W.presheaf.map (homOfLE e').op = 𝟙 Γ(W, ⊤) := by
    rw [to_homogeneous_elimination_data, CategoryTheory.Functor.map_id]
  have happ : g.appLE (⊤ : (U.toScheme).Opens) (⊤ : W.Opens) e' = g.appTop := by
    show g.app ⊤ ≫ W.presheaf.map (homOfLE e').op = g.appTop
    rw [h_loc_9710]
    exact Category.comp_id _
  rw [hcomp, open_immersion_app_le_top U e₀, happ]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  exact congrArg ((g.appTop).hom) (Iso.hom_inv_id_apply U.topIso t)

private theorem polynomial_scalar_tower_comparison (transfer_of_algebraic_independent_images : Type u) [Field transfer_of_algebraic_independent_images] {ι : Type u} {R : Type u}
    [CommRing R] {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra ℚ B]
    [Algebra transfer_of_algebraic_independent_images R] [Algebra (MvPolynomial ι transfer_of_algebraic_independent_images) R] [IsScalarTower transfer_of_algebraic_independent_images (MvPolynomial ι transfer_of_algebraic_independent_images) R]
    [Algebra.FormallyEtale (MvPolynomial ι transfer_of_algebraic_independent_images) R]
    (φ φ' : R →+* B) (j : ι) (b : R)
    (hcong : ∀ f : R, φ f - φ' f ∈ IsLocalRing.maximalIdeal B)
    (hβ : φ b ∈ IsLocalRing.maximalIdeal B)
    (hconst : ∀ c : transfer_of_algebraic_independent_images, φ (algebraMap (MvPolynomial ι transfer_of_algebraic_independent_images) R (MvPolynomial.C c))
      = φ' (algebraMap (MvPolynomial ι transfer_of_algebraic_independent_images) R (MvPolynomial.C c)))
    (eva_108 : ∀ i : ι, i ≠ j → φ (PolynomialGeometry.exists_geometric_bound_of_generators transfer_of_algebraic_independent_images ι R i)
      = φ' (PolynomialGeometry.exists_geometric_bound_of_generators transfer_of_algebraic_independent_images ι R i))
    (hj : φ (PolynomialGeometry.exists_geometric_bound_of_generators transfer_of_algebraic_independent_images ι R j) + φ b
      = φ' (PolynomialGeometry.exists_geometric_bound_of_generators transfer_of_algebraic_independent_images ι R j)) :
    (∀ M J : Ideal R, b ∈ M → M * relative_ideal_transform_1 transfer_of_algebraic_independent_images J ≤ J → Ideal.map φ' J ≤ Ideal.map φ J)
      ∧ (∀ FiniteIndexing : Ideal B, φ b ∈ FiniteIndexing → ∀ f : R, φ f - φ' f ∈ FiniteIndexing) := by
  classical
  have hD1 : (PolynomialGeometry.coordinate_derivation_2 transfer_of_algebraic_independent_images ι R j) (PolynomialGeometry.exists_geometric_bound_of_generators transfer_of_algebraic_independent_images ι R j) = 1 :=
    PolynomialGeometry.generator_coordinate_equals_one transfer_of_algebraic_independent_images ι R j
  have hD0 : ∀ i : ι, i ≠ j →
      (PolynomialGeometry.coordinate_derivation_2 transfer_of_algebraic_independent_images ι R j) (PolynomialGeometry.exists_geometric_bound_of_generators transfer_of_algebraic_independent_images ι R i) = 0 :=
    fun i hi => PolynomialGeometry.coordinate_eval_ne transfer_of_algebraic_independent_images ι R j i (Ne.symm hi)
  have h_le_1179 : ∀ c : transfer_of_algebraic_independent_images, (PolynomialGeometry.coordinate_derivation_2 transfer_of_algebraic_independent_images ι R j)
      (algebraMap (MvPolynomial ι transfer_of_algebraic_independent_images) R (MvPolynomial.C c)) = 0 := by
    intro c
    have is_unit_of_matrix_base_change : algebraMap (MvPolynomial ι transfer_of_algebraic_independent_images) R (MvPolynomial.C c) = algebraMap transfer_of_algebraic_independent_images R c := by
      rw [IsScalarTower.algebraMap_apply transfer_of_algebraic_independent_images (MvPolynomial ι transfer_of_algebraic_independent_images) R c]
      simp [MvPolynomial.algebraMap_eq]
    rw [is_unit_of_matrix_base_change]
    exact Derivation.map_algebraMap _ c
  have h_loc_8305 : ∀ (i : ι) (N : ℕ), 1 ≤ N →
      local_taylor_congruence.truncated_derivation_sum φ (PolynomialGeometry.coordinate_derivation_2 transfer_of_algebraic_independent_images ι R j) (φ b) N
          (algebraMap (MvPolynomial ι transfer_of_algebraic_independent_images) R (MvPolynomial.X i)) -
        φ' (algebraMap (MvPolynomial ι transfer_of_algebraic_independent_images) R (MvPolynomial.X i))
          ∈ IsLocalRing.maximalIdeal B ^ N := by
    intro i N hN
    have co_mul_vec_eq_map_of_real_mul_vec : algebraMap (MvPolynomial ι transfer_of_algebraic_independent_images) R (MvPolynomial.X i)
        = PolynomialGeometry.exists_geometric_bound_of_generators transfer_of_algebraic_independent_images ι R i := rfl
    rcases Nat.lt_or_ge N 2 with h2 | h2
    · have hN1 : N = 1 := by omega
      subst hN1
      rw [co_mul_vec_eq_map_of_real_mul_vec, truncated_sum_length_one,   pow_one]
      rcases eq_or_ne i j with hij | hij
      · subst hij
        have hsub : φ (PolynomialGeometry.exists_geometric_bound_of_generators transfer_of_algebraic_independent_images ι R i)
            - φ' (PolynomialGeometry.exists_geometric_bound_of_generators transfer_of_algebraic_independent_images ι R i) = -(φ b) := by
          rw [← hj]; ring
        rw [hsub]
        exact Submodule.neg_mem _ hβ
      · rw [eva_108 i hij, sub_self]
        exact Submodule.zero_mem _
    · rcases eq_or_ne i j with hij | hij
      · subst hij
        rw [co_mul_vec_eq_map_of_real_mul_vec, taylor_eq_linear_of_second_zero φ _ (φ b) N h2 _
            (by rw [hD1]; simp), hD1, map_one, one_mul, hj, sub_self]
        exact Submodule.zero_mem _
      · rw [co_mul_vec_eq_map_of_real_mul_vec, taylor_eq_linear_of_second_zero φ _ (φ b) N h2 _
            (by rw [hD0 i hij]; simp), hD0 i hij, map_zero, zero_mul, add_zero,
          eva_108 i hij, sub_self]
        exact Submodule.zero_mem _
  have hrep := local_taylor_congruence_3 (k := transfer_of_algebraic_independent_images) (ι := ι) φ φ'
    (PolynomialGeometry.coordinate_derivation_2 transfer_of_algebraic_independent_images ι R j) (φ b) hβ hconst h_le_1179 h_loc_8305
  have : Algebra.FormallyUnramified (MvPolynomial ι transfer_of_algebraic_independent_images) R := inferInstance
  refine ⟨fun M J h_le_6898 h_loc_9014 => ?_, fun FiniteIndexing h_loc_14671 f => ?_⟩
  · exact local_taylor_uniqueness (MvPolynomial ι transfer_of_algebraic_independent_images) φ φ'
      (PolynomialGeometry.coordinate_derivation_2 transfer_of_algebraic_independent_images ι R j) (φ b) b J hcong hβ hrep rfl
      (pow_mul_iterate_derivation_mem transfer_of_algebraic_independent_images M J (PolynomialGeometry.coordinate_derivation_2 transfer_of_algebraic_independent_images ι R j) b h_loc_9014 h_le_6898)
  · exact noetherian_taylor_congruence (MvPolynomial ι transfer_of_algebraic_independent_images) φ φ'
      (PolynomialGeometry.coordinate_derivation_2 transfer_of_algebraic_independent_images ι R j) (φ b) hcong hβ hrep FiniteIndexing h_loc_14671 f

private theorem chart_coordinate_germ (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : EtaleCoordinateChart p U n) (j : Fin n)
    (x : X) (hx : x ∈ U) [Algebra k ↥(X.presheaf.stalk x)]
    (halg : ∀ a : k, algebraMap k ↥(X.presheaf.stalk x) a = base_to_stalk k p x a)
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra ℚ B]
    (φ φ' : ↥(X.presheaf.stalk x) →+* B) (b : ↥(X.presheaf.stalk x))
    (hcong : ∀ f : ↥(X.presheaf.stalk x), φ f - φ' f ∈ IsLocalRing.maximalIdeal B)
    (hβ : φ b ∈ IsLocalRing.maximalIdeal B)
    (hconst : ∀ a : k, φ (base_to_stalk k p x a) = φ' (base_to_stalk k p x a))
    (eva_108 : ∀ i : Fin n, i ≠ j → φ ((X.presheaf.germ U x hx).hom (c.exists_geometric_bound_of_generators i))
      = φ' ((X.presheaf.germ U x hx).hom (c.exists_geometric_bound_of_generators i)))
    (hj : φ ((X.presheaf.germ U x hx).hom (c.exists_geometric_bound_of_generators j)) + φ b
      = φ' ((X.presheaf.germ U x hx).hom (c.exists_geometric_bound_of_generators j))) :
    (∀ M J : Ideal ↥(X.presheaf.stalk x), b ∈ M → M * relative_ideal_transform_1 k J ≤ J →
        Ideal.map φ' J ≤ Ideal.map φ J)
      ∧ (∀ FiniteIndexing : Ideal B, φ b ∈ FiniteIndexing → ∀ f : ↥(X.presheaf.stalk x), φ f - φ' f ∈ FiniteIndexing) := by
  classical
  let h_loc_20151 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x) :=
    RingHom.toAlgebra ((X.presheaf.germ U x hx).hom.comp c.blowup_chart_map)
  have h_loc_20112 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k)
      ↥(X.presheaf.stalk x) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    rw [MvPolynomial.algebraMap_eq, halg a]
    show base_to_stalk k p x a
      = (X.presheaf.germ U x hx).hom (c.blowup_chart_map (MvPolynomial.C a))
    rw [EtaleCoordinateChart.blowup_chart_map_constant, germ_base_sections_map]
  have h_loc_15402 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k)
      ↥(X.presheaf.stalk x) := by
    let h_loc_15420 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
    let h_loc_23439 : Algebra Γ(X, U) ↥(X.presheaf.stalk x) :=
      (X.presheaf.germ U x hx).hom.toAlgebra
    have : IsScalarTower (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U)
        ↥(X.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
      c.formally_etale_of_affine_chart hU
    have : IsLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
        ↥(X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hx⟩
    have : Algebra.FormallyEtale Γ(X, U) ↥(X.presheaf.stalk x) :=
      Algebra.FormallyEtale.of_isLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    exact Algebra.FormallyEtale.comp (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U)
      ↥(X.presheaf.stalk x)
  have hcd : ∀ i : Fin n,
      PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x) (ULift.up i)
        = (X.presheaf.germ U x hx).hom (c.exists_geometric_bound_of_generators i) := by
    intro i
    show (X.presheaf.germ U x hx).hom (c.blowup_chart_map (MvPolynomial.X (ULift.up i))) = _
    rw [EtaleCoordinateChart.chart_eval_variable]
  have hconst' : ∀ a : k,
      φ (algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x)
            (MvPolynomial.C a))
        = φ' (algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x)
            (MvPolynomial.C a)) := by
    intro a
    have hA : algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x)
        (MvPolynomial.C a) = base_to_stalk k p x a := by
      show (X.presheaf.germ U x hx).hom (c.blowup_chart_map (MvPolynomial.C a)) = _
      rw [EtaleCoordinateChart.blowup_chart_map_constant, germ_base_sections_map]
    rw [hA, hconst a]
  have hne' : ∀ i : ULift.{u} (Fin n), i ≠ ULift.up j →
      φ (PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x) i)
        = φ' (PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x) i) := by
    rintro ⟨i⟩ hi
    have hij : i ≠ j := fun hc => hi (by rw [hc])
    rw [hcd i]
    exact eva_108 i hij
  have hj' : φ (PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x)
        (ULift.up j)) + φ b
      = φ' (PolynomialGeometry.exists_geometric_bound_of_generators k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x)
        (ULift.up j)) := by
    rw [hcd j]
    exact hj
  exact polynomial_scalar_tower_comparison k φ φ' (ULift.up j) b hcong hβ hconst' hne' hj'

private theorem chart_agreement_at_point (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    {U : X.Opens} {n : ℕ} (c₁ c₂ : EtaleCoordinateChart p U n) (x : X) (hx : x ∈ U)
    (h : etale_charts_compatible_at c₁ c₂ x hx) :
    (∀ i : Fin n,
        (coordinate_change_stalk_map c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators i))
          = (etale_chart_stalk_map c₁ c₂ x hx h).hom
              ((X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators i)))
      ∧ (∀ a : k, (coordinate_change_stalk_map c₁ c₂ x hx h).hom (base_to_stalk k p x a)
          = (etale_chart_stalk_map c₁ c₂ x hx h).hom (base_to_stalk k p x a))
      ∧ (∀ a : ↥(X.presheaf.stalk x),
          (etale_chart_stalk_map c₁ c₂ x hx h).hom a - (coordinate_change_stalk_map c₁ c₂ x hx h).hom a
            ∈ IsLocalRing.maximalIdeal
                ↥((chart_overlap c₁ c₂).presheaf.stalk (chart_overlap_point c₁ c₂ x hx h))) := by
  have hfb : (chart_overlap_to_base c₁ c₂).base (chart_overlap_point c₁ c₂ x hx h) = x :=
    chart_overlap_point_base c₁ c₂ x hx h
  have qua_113 : (chart_overlap_map c₁ c₂).base (chart_overlap_point c₁ c₂ x hx h) = x :=
    chart_overlap_point_maps_to c₁ c₂ x hx h
  have e₁ : (⊤ : (chart_overlap c₁ c₂).Opens) ≤ (chart_overlap_to_base c₁ c₂) ⁻¹ᵁ U :=
    fun z _ => ((pullback.fst c₁.map c₂.map).base z).2
  have e₂ : (⊤ : (chart_overlap c₁ c₂).Opens) ≤ (chart_overlap_map c₁ c₂) ⁻¹ᵁ U :=
    fun z _ => ((pullback.snd c₁.map c₂.map).base z).2
  have constraint_indicator_product : ∀ i : Fin n,
      (coordinate_change_stalk_map c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators i))
        = (etale_chart_stalk_map c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators i)) := by
    intro i
    rw [change_stalk_map_eq, chart_stalk_map_eq,
      stalk_map_germ_restrict (chart_overlap_to_base c₁ c₂) (chart_overlap_point c₁ c₂ x hx h) x hfb U hx ⊤
        trivial e₁ (c₁.exists_geometric_bound_of_generators i),
      stalk_map_germ_restrict (chart_overlap_map c₁ c₂) (chart_overlap_point c₁ c₂ x hx h) x qua_113 U hx ⊤
        trivial e₂ (c₂.exists_geometric_bound_of_generators i)]
    have hc₁ : c₁.exists_geometric_bound_of_generators i = U.topIso.hom.hom (c₁.etale_coordinate i) := rfl
    have hc₂ : c₂.exists_geometric_bound_of_generators i = U.topIso.hom.hom (c₂.etale_coordinate i) := rfl
    rw [hc₁, hc₂,
      app_le_top_iso U (chart_overlap_to_base c₁ c₂) (pullback.fst c₁.map c₂.map) rfl e₁
        (c₁.etale_coordinate i),
      app_le_top_iso U (chart_overlap_map c₁ c₂) (pullback.snd c₁.map c₂.map) rfl e₂
        (c₂.etale_coordinate i)]
    exact congrArg _ (chart_overlap_coordinate_eq c₁ c₂ i)
  have binary_cubic_value_1 : ∀ a : k,
      (coordinate_change_stalk_map c₁ c₂ x hx h).hom (base_to_stalk k p x a)
        = (etale_chart_stalk_map c₁ c₂ x hx h).hom (base_to_stalk k p x a) := by
    intro a
    rw [← germ_base_sections_map k p U x hx a, change_stalk_map_eq,
      chart_stalk_map_eq,
      stalk_map_germ_restrict (chart_overlap_to_base c₁ c₂) (chart_overlap_point c₁ c₂ x hx h) x hfb U hx ⊤
        trivial e₁ (base_to_sections_map_1 k p U a),
      stalk_map_germ_restrict (chart_overlap_map c₁ c₂) (chart_overlap_point c₁ c₂ x hx h) x qua_113 U hx ⊤
        trivial e₂ (base_to_sections_map_1 k p U a),
      map_base_section k p (chart_overlap_to_base c₁ c₂) U ⊤ e₁ a,
      map_base_section k p (chart_overlap_map c₁ c₂) U ⊤ e₂ a,
      chart_overlap_over_base c₁ c₂]
  refine ⟨constraint_indicator_product, binary_cubic_value_1, ?_⟩
  have h_loc_13633 : residue_point_to_overlap c₁ c₂ x hx h ≫ chart_overlap_to_base c₁ c₂
      = residue_point_to_overlap c₁ c₂ x hx h ≫ chart_overlap_map c₁ c₂ := by
    show residue_point_to_overlap c₁ c₂ x hx h ≫ (pullback.fst c₁.map c₂.map ≫ U.ι)
      = residue_point_to_overlap c₁ c₂ x hx h ≫ (pullback.snd c₁.map c₂.map ≫ U.ι)
    rw [overlap_point_comp_snd_assoc, open_residue_field_map_comp]
  have hbf : (residue_point_to_overlap c₁ c₂ x hx h ≫ chart_overlap_to_base c₁ c₂).base
      (residue_field_point (point_of_mem_open U x hx)) = x := hfb
  have hbs : (residue_point_to_overlap c₁ c₂ x hx h ≫ chart_overlap_map c₁ c₂).base
      (residue_field_point (point_of_mem_open U x hx)) = x := qua_113
  have h_loc_19661 := transported_stalk_maps_eq (residue_point_to_overlap c₁ c₂ x hx h ≫ chart_overlap_to_base c₁ c₂)
    (residue_point_to_overlap c₁ c₂ x hx h ≫ chart_overlap_map c₁ c₂) h_loc_13633
    (residue_field_point (point_of_mem_open U x hx)) x hbf hbs
  obtain ⟨σ, hσ⟩ : ∃ σ : (chart_overlap c₁ c₂).presheaf.stalk (chart_overlap_point c₁ c₂ x hx h) ⟶
      (Spec (U.toScheme.residueField (point_of_mem_open U x hx))).presheaf.stalk
        (residue_field_point (point_of_mem_open U x hx)),
      σ = (residue_point_to_overlap c₁ c₂ x hx h).stalkMap (residue_field_point (point_of_mem_open U x hx)) :=
    ⟨_, rfl⟩
  have h_loc_16421 : (residue_point_to_overlap c₁ c₂ x hx h ≫ chart_overlap_to_base c₁ c₂).stalkMap
        (residue_field_point (point_of_mem_open U x hx))
      = (chart_overlap_to_base c₁ c₂).stalkMap (chart_overlap_point c₁ c₂ x hx h) ≫ σ := by
    rw [hσ]
    exact Scheme.Hom.stalkMap_comp _ _ _
  have h_loc_17565 : (residue_point_to_overlap c₁ c₂ x hx h ≫ chart_overlap_map c₁ c₂).stalkMap
        (residue_field_point (point_of_mem_open U x hx))
      = (chart_overlap_map c₁ c₂).stalkMap (chart_overlap_point c₁ c₂ x hx h) ≫ σ := by
    rw [hσ]
    exact Scheme.Hom.stalkMap_comp _ _ _
  have hlo_102 : coordinate_change_stalk_map c₁ c₂ x hx h ≫ σ
      = etale_chart_stalk_map c₁ c₂ x hx h ≫ σ := by
    rw [change_stalk_map_eq, chart_stalk_map_eq, Category.assoc, Category.assoc,
      ← h_loc_16421, ← h_loc_17565]
    exact h_loc_19661
  intro a
  have hc := congrArg CommRingCat.Hom.hom hlo_102
  have h0 : σ.hom ((coordinate_change_stalk_map c₁ c₂ x hx h).hom a)
      = σ.hom ((etale_chart_stalk_map c₁ c₂ x hx h).hom a) := DFunLike.congr_fun hc a
  refine mem_maximal_ideal_of_map_eq_zero σ.hom ?_
  rw [map_sub, ← h0, sub_self]

theorem positive_multiplicity_invariance
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) {m : ℕ} (_hm : 1 ≤ m)
    (hinv : ideal_multiplicity_condition k p I m)
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : EtaleCoordinateChart p U n) (j : Fin n)
    (h_loc_18213 : ∀ i : Fin n, i ≠ j → c₁.exists_geometric_bound_of_generators i = c₂.exists_geometric_bound_of_generators i)
    (x : X) (hx : x ∈ U)
    (h_mem_2471 : c₁.exists_geometric_bound_of_generators j ∈ (ideal_sheaf_transform k p I m).ideal ⟨U, hU⟩)
    (h_arg_14301 : c₂.exists_geometric_bound_of_generators j ∈ (ideal_sheaf_transform k p I m).ideal ⟨U, hU⟩)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    [IsLocallyNoetherian (chart_overlap c₁ c₂)]
    (h : etale_charts_compatible_at c₁ c₂ x hx) :
    ideal_sheaf_stalk (I.comap (chart_overlap_to_base c₁ c₂)) (chart_overlap_point c₁ c₂ x hx h) =
      ideal_sheaf_stalk (I.comap (chart_overlap_map c₁ c₂)) (chart_overlap_point c₁ c₂ x hx h) := by
  classical
  obtain ⟨constraint_indicator_product, binary_cubic_value_1, h_arg_1058⟩ := chart_agreement_at_point k p c₁ c₂ x hx h
  have h_loc_12077 : ∀ a : ↥(X.presheaf.stalk x),
      (coordinate_change_stalk_map c₁ c₂ x hx h).hom a - (etale_chart_stalk_map c₁ c₂ x hx h).hom a
        ∈ IsLocalRing.maximalIdeal
            ↥((chart_overlap c₁ c₂).presheaf.stalk (chart_overlap_point c₁ c₂ x hx h)) := by
    intro a
    have hneg := Submodule.neg_mem _ (h_arg_1058 a)
    rwa [neg_sub] at hneg
  have hfb : (chart_overlap_to_base c₁ c₂).base (chart_overlap_point c₁ c₂ x hx h) = x :=
    chart_overlap_point_base c₁ c₂ x hx h
  have qua_113 : (chart_overlap_map c₁ c₂).base (chart_overlap_point c₁ c₂ x hx h) = x :=
    chart_overlap_point_maps_to c₁ c₂ x hx h
  let h_loc_3769 : Algebra k ↥(X.presheaf.stalk x) := stalk_algebra_of_spec_map k p x
  have h_loc_2880 : IsNoetherianRing
      ↥((chart_overlap c₁ c₂).presheaf.stalk (chart_overlap_point c₁ c₂ x hx h)) := inferInstance
  let h_loc_3834 : Algebra ℚ ↥((chart_overlap c₁ c₂).presheaf.stalk (chart_overlap_point c₁ c₂ x hx h)) :=
    RingHom.toAlgebra
      ((base_to_stalk k (chart_overlap_to_base c₁ c₂ ≫ p) (chart_overlap_point c₁ c₂ x hx h)).comp
        (algebraMap ℚ k))
  have hinv' : ideal_sheaf_transform k p I m * relative_differential_ideal k p I ≤ I := hinv
  have h_loc_9014 : ideal_sheaf_stalk (ideal_sheaf_transform k p I m) x * relative_ideal_transform_1 k (ideal_sheaf_stalk I x)
      ≤ ideal_sheaf_stalk I x := by
    have h0 := ideal_sheaf_stalk_mono hinv' x
    rw [ideal_sheaf_stalk_mul, stalk_relative_ideal_transform k p I x] at h0
    exact h0
  have hM₁ : (X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators j)
      ∈ ideal_sheaf_stalk (ideal_sheaf_transform k p I m) x :=
    germ_mem_ideal_stalk (ideal_sheaf_transform k p I m) x ⟨U, hU⟩ hx h_mem_2471
  have hM₂ : (X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators j)
      ∈ ideal_sheaf_stalk (ideal_sheaf_transform k p I m) x :=
    germ_mem_ideal_stalk (ideal_sheaf_transform k p I m) x ⟨U, hU⟩ hx h_arg_14301
  have dimension_eq_1 : ∀ i : Fin n, i ≠ j →
      (X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators i) = (X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators i) :=
    fun i hi => congrArg _ (h_loc_18213 i hi)
  have h12 : Ideal.map (coordinate_change_stalk_map c₁ c₂ x hx h).hom (ideal_sheaf_stalk I x)
      ≤ Ideal.map (etale_chart_stalk_map c₁ c₂ x hx h).hom (ideal_sheaf_stalk I x) := by
    have eva_108 : ∀ i : Fin n, i ≠ j →
        (etale_chart_stalk_map c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators i))
          = (coordinate_change_stalk_map c₁ c₂ x hx h).hom
              ((X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators i)) := by
      intro i hi
      rw [dimension_eq_1 i hi, ← constraint_indicator_product i, dimension_eq_1 i hi]
    have hj' : (etale_chart_stalk_map c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators j))
        + (etale_chart_stalk_map c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators j)
              - (X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators j))
        = (coordinate_change_stalk_map c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators j)) := by
      rw [map_sub, constraint_indicator_product j]
      ring
    have hβ : (etale_chart_stalk_map c₁ c₂ x hx h).hom
        ((X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators j)
          - (X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators j))
        ∈ IsLocalRing.maximalIdeal
            ↥((chart_overlap c₁ c₂).presheaf.stalk (chart_overlap_point c₁ c₂ x hx h)) :=
      stalk_transport_eq (chart_overlap_map c₁ c₂) (chart_overlap_point c₁ c₂ x hx h) x
        qua_113 (Submodule.sub_mem _ hg₂ hg₁)
    exact (chart_coordinate_germ k p hU c₁ j x hx (fun _ => rfl)
      (etale_chart_stalk_map c₁ c₂ x hx h).hom (coordinate_change_stalk_map c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators j) - (X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators j))
      h_arg_1058 hβ (fun a => (binary_cubic_value_1 a).symm) eva_108 hj').1
      (ideal_sheaf_stalk (ideal_sheaf_transform k p I m) x) (ideal_sheaf_stalk I x)
      (Submodule.sub_mem _ hM₂ hM₁) h_loc_9014
  have h21 : Ideal.map (etale_chart_stalk_map c₁ c₂ x hx h).hom (ideal_sheaf_stalk I x)
      ≤ Ideal.map (coordinate_change_stalk_map c₁ c₂ x hx h).hom (ideal_sheaf_stalk I x) := by
    have eva_108 : ∀ i : Fin n, i ≠ j →
        (coordinate_change_stalk_map c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators i))
          = (etale_chart_stalk_map c₁ c₂ x hx h).hom
              ((X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators i)) := by
      intro i hi
      rw [← dimension_eq_1 i hi, constraint_indicator_product i, dimension_eq_1 i hi]
    have hj' : (coordinate_change_stalk_map c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators j))
        + (coordinate_change_stalk_map c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators j)
              - (X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators j))
        = (etale_chart_stalk_map c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators j)) := by
      rw [map_sub, ← constraint_indicator_product j]
      ring
    have hβ : (coordinate_change_stalk_map c₁ c₂ x hx h).hom
        ((X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators j)
          - (X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators j))
        ∈ IsLocalRing.maximalIdeal
            ↥((chart_overlap c₁ c₂).presheaf.stalk (chart_overlap_point c₁ c₂ x hx h)) :=
      stalk_transport_eq (chart_overlap_to_base c₁ c₂) (chart_overlap_point c₁ c₂ x hx h) x
        hfb (Submodule.sub_mem _ hg₁ hg₂)
    exact (chart_coordinate_germ k p hU c₂ j x hx (fun _ => rfl)
      (coordinate_change_stalk_map c₁ c₂ x hx h).hom (etale_chart_stalk_map c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators j) - (X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators j))
      h_loc_12077 hβ binary_cubic_value_1 eva_108 hj').1
      (ideal_sheaf_stalk (ideal_sheaf_transform k p I m) x) (ideal_sheaf_stalk I x)
      (Submodule.sub_mem _ hM₁ hM₂) h_loc_9014
  have key : Ideal.map (coordinate_change_stalk_map c₁ c₂ x hx h).hom (ideal_sheaf_stalk I x)
      = Ideal.map (etale_chart_stalk_map c₁ c₂ x hx h).hom (ideal_sheaf_stalk I x) :=
    le_antisymm h12 h21
  rw [stalk_comap_eq_map, stalk_comap_eq_map,
    stalk_ideal_transport (chart_overlap_to_base c₁ c₂) I (chart_overlap_point c₁ c₂ x hx h) x hfb,
    stalk_ideal_transport (chart_overlap_map c₁ c₂) I (chart_overlap_point c₁ c₂ x hx h) x qua_113]
  exact key

private theorem stalk_map_transport_congr {X Z : Scheme.{u}} (z : ↥Z) {x₁ x₂ : ↥X}
    (hx : x₁ = x₂) (α : X.presheaf.stalk x₁ ⟶ Z.presheaf.stalk z)
    (β : X.presheaf.stalk x₂ ⟶ Z.presheaf.stalk z)
    (hαβ : α = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hx) ≫ β) :
    Spec.map α ≫ X.fromSpecStalk x₁ = Spec.map β ≫ X.fromSpecStalk x₂ := by
  subst hx
  rw [hαβ, eqToHom_refl, Category.id_comp]

private theorem stalk_maps_eq_of_transport {X Y Z : Scheme.{u}} (h_arg_1831 : Z ⟶ Y) (f g : Y ⟶ X) (z : ↥Z)
    (w : ↥Y) (hw : h_arg_1831.base z = w) (x : ↥X) (hf : f.base w = x) (hg : g.base w = x)
    (φ₁ φ₂ : X.presheaf.stalk x ⟶ Y.presheaf.stalk w)
    (hφ₁ : φ₁ = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hf.symm) ≫ f.stalkMap w)
    (hφ₂ : φ₂ = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hg.symm) ≫ g.stalkMap w)
    (ρ : Y.presheaf.stalk w ⟶ Z.presheaf.stalk z)
    (hρ : ρ = eqToHom (congrArg (fun y : ↥Y => Y.presheaf.stalk y) hw.symm) ≫ h_arg_1831.stalkMap z)
    (exists_det_difference_representation : ∀ a : ↥(X.presheaf.stalk x), ρ.hom (φ₁.hom a) = ρ.hom (φ₂.hom a)) :
    Z.fromSpecStalk z ≫ h_arg_1831 ≫ f = Z.fromSpecStalk z ≫ h_arg_1831 ≫ g := by
  subst hφ₁
  subst hφ₂
  subst hρ
  subst hw
  subst hf
  have h_loc_4605 : f.stalkMap (h_arg_1831.base z) ≫ h_arg_1831.stalkMap z
      = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hg.symm)
          ≫ (g.stalkMap (h_arg_1831.base z) ≫ h_arg_1831.stalkMap z) := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    have ha := exists_det_difference_representation a
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, eqToHom_refl,
      CommRingCat.hom_id, RingHom.id_apply] at ha ⊢
    exact ha
  have key := stalk_map_transport_congr (X := X) z hg.symm
    (f.stalkMap (h_arg_1831.base z) ≫ h_arg_1831.stalkMap z) (g.stalkMap (h_arg_1831.base z) ≫ h_arg_1831.stalkMap z) h_loc_4605
  have L : ∀ u : Y ⟶ X, Z.fromSpecStalk z ≫ h_arg_1831 ≫ u
      = Spec.map (u.stalkMap (h_arg_1831.base z) ≫ h_arg_1831.stalkMap z)
        ≫ X.fromSpecStalk (u.base (h_arg_1831.base z)) := by
    intro u
    rw [← Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk h_arg_1831 (x := z), Category.assoc,
      ← Scheme.SpecMap_stalkMap_fromSpecStalk u (x := h_arg_1831.base z), ← Category.assoc,
      ← Spec.map_comp]
  rw [L f, L g]
  exact key

private theorem subscheme_restriction_eq_zero_of_mem {Y : Scheme.{u}} (J : Y.IdealSheafData)
    (V : Y.affineOpens) {s : Γ(Y, V.1)} (hs : s ∈ J.ideal V) :
    (J.subschemeι.appLE V.1 (J.subschemeι ⁻¹ᵁ V.1) le_rfl).hom s = 0 := by
  have exists_det_difference_representation : J.subschemeι.ker = J := Scheme.IdealSheafData.ker_subschemeι ..
  have h2 : s ∈ (J.subschemeι.ker).ideal V := by rw [exists_det_difference_representation]; exact hs
  have h3 : (J.subschemeι.app V.1).hom s = 0 :=
    RingHom.mem_ker.mp (J.subschemeι.ideal_ker_le V h2)
  rw [Scheme.Hom.appLE]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, h3, map_zero]

private theorem affine_neighborhood_of_lift {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.IdealSheafData)
    (z : ↥((M.comap f).subscheme)) (w : ↥Y)
    (hw : (M.comap f).subschemeι.base z = w)
    (x : ↥X) (hf : f.base w = x) (U : X.Opens) (hU : IsAffineOpen U) (hxU : x ∈ U)
    (V : Y.Opens) (hV : IsAffineOpen V) (hwV : w ∈ V) (polynomial_eval_at_point : V ≤ f ⁻¹ᵁ U)
    (s : Γ(X, U)) (hs : s ∈ M.ideal ⟨U, hU⟩) :
    (eqToHom (congrArg (fun y : ↥Y => Y.presheaf.stalk y) hw.symm)
        ≫ (M.comap f).subschemeι.stalkMap z).hom
      ((eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hf.symm) ≫ f.stalkMap w).hom
        ((X.presheaf.germ U x hxU).hom s)) = 0 := by
  rw [stalk_map_germ_restrict f w x hf U hxU V hwV polynomial_eval_at_point s]
  have hzV : z ∈ (M.comap f).subschemeι ⁻¹ᵁ V := by
    show (M.comap f).subschemeι.base z ∈ V
    rw [hw]
    exact hwV
  rw [stalk_map_germ_restrict (M.comap f).subschemeι z w hw V hwV
      ((M.comap f).subschemeι ⁻¹ᵁ V) hzV le_rfl ((f.appLE U V polynomial_eval_at_point).hom s)]
  have h3 : (f.appLE U V polynomial_eval_at_point).hom s ∈ (M.comap f).ideal ⟨V, hV⟩ :=
    Scheme.IdealSheafData.app_le_mem_comap M f ⟨U, hU⟩ ⟨V, hV⟩ polynomial_eval_at_point hs
  rw [subscheme_restriction_eq_zero_of_mem (M.comap f) ⟨V, hV⟩ h3, map_zero]

private theorem affine_etale_chart_coordinate_comparison
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : EtaleCoordinateChart p U n) (j : Fin n)
    (h_loc_18213 : ∀ i : Fin n, i ≠ j → c₁.exists_geometric_bound_of_generators i = c₂.exists_geometric_bound_of_generators i)
    (x : X) (hx : x ∈ U)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    [IsLocallyNoetherian (chart_overlap c₁ c₂)]
    (h : etale_charts_compatible_at c₁ c₂ x hx)
    (C : CommRingCat.{u})
    (ρ : (chart_overlap c₁ c₂).presheaf.stalk (chart_overlap_point c₁ c₂ x hx h) ⟶ C)
    (hv₁ : ρ.hom ((coordinate_change_stalk_map c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators j))) = 0)
    (hv₂ : ρ.hom ((coordinate_change_stalk_map c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators j))) = 0) :
    ∀ a : ↥(X.presheaf.stalk x),
      ρ.hom ((coordinate_change_stalk_map c₁ c₂ x hx h).hom a)
        = ρ.hom ((etale_chart_stalk_map c₁ c₂ x hx h).hom a) := by
  classical
  obtain ⟨constraint_indicator_product, binary_cubic_value_1, h_arg_1058⟩ := chart_agreement_at_point k p c₁ c₂ x hx h
  have h_loc_12077 : ∀ a : ↥(X.presheaf.stalk x),
      (coordinate_change_stalk_map c₁ c₂ x hx h).hom a - (etale_chart_stalk_map c₁ c₂ x hx h).hom a
        ∈ IsLocalRing.maximalIdeal
            ↥((chart_overlap c₁ c₂).presheaf.stalk (chart_overlap_point c₁ c₂ x hx h)) := by
    intro a
    have hneg := Submodule.neg_mem _ (h_arg_1058 a)
    rwa [neg_sub] at hneg
  have hfb : (chart_overlap_to_base c₁ c₂).base (chart_overlap_point c₁ c₂ x hx h) = x :=
    chart_overlap_point_base c₁ c₂ x hx h
  have dimension_eq_1 : ∀ i : Fin n, i ≠ j →
      (X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators i) = (X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators i) :=
    fun i hi => congrArg _ (h_loc_18213 i hi)
  let h_loc_3769 : Algebra k ↥(X.presheaf.stalk x) := stalk_algebra_of_spec_map k p x
  have h_loc_2880 : IsNoetherianRing
      ↥((chart_overlap c₁ c₂).presheaf.stalk (chart_overlap_point c₁ c₂ x hx h)) := inferInstance
  let h_loc_3834 : Algebra ℚ ↥((chart_overlap c₁ c₂).presheaf.stalk (chart_overlap_point c₁ c₂ x hx h)) :=
    RingHom.toAlgebra
      ((base_to_stalk k (chart_overlap_to_base c₁ c₂ ≫ p) (chart_overlap_point c₁ c₂ x hx h)).comp
        (algebraMap ℚ k))
  have eva_108 : ∀ i : Fin n, i ≠ j →
      (coordinate_change_stalk_map c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators i))
        = (etale_chart_stalk_map c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators i)) := by
    intro i hi
    rw [← dimension_eq_1 i hi, constraint_indicator_product i, dimension_eq_1 i hi]
  have hj' : (coordinate_change_stalk_map c₁ c₂ x hx h).hom
        ((X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators j))
      + (coordinate_change_stalk_map c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators j)
            - (X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators j))
      = (etale_chart_stalk_map c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators j)) := by
    rw [map_sub, ← constraint_indicator_product j]
    ring
  have hβ : (coordinate_change_stalk_map c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators j)
        - (X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators j))
      ∈ IsLocalRing.maximalIdeal
          ↥((chart_overlap c₁ c₂).presheaf.stalk (chart_overlap_point c₁ c₂ x hx h)) :=
    stalk_transport_eq (chart_overlap_to_base c₁ c₂) (chart_overlap_point c₁ c₂ x hx h) x
      hfb (Submodule.sub_mem _ hg₁ hg₂)
  have h_loc_14671 : (coordinate_change_stalk_map c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators j)
        - (X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators j)) ∈ RingHom.ker ρ.hom := by
    rw [RingHom.mem_ker, map_sub, map_sub, hv₁, hv₂, sub_zero]
  have hsub := (chart_coordinate_germ k p hU c₂ j x hx (fun _ => rfl)
    (coordinate_change_stalk_map c₁ c₂ x hx h).hom (etale_chart_stalk_map c₁ c₂ x hx h).hom
    ((X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators j) - (X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators j))
    h_loc_12077 hβ binary_cubic_value_1 eva_108 hj').2 (RingHom.ker ρ.hom) h_loc_14671
  intro a
  have ha := hsub a
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at ha
  exact ha

theorem smooth_ideal_invariance_of_positive_mark
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) {m : ℕ} (_hm : 1 ≤ m)
    (h_arg_6652 : ideal_multiplicity_condition k p I m)
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : EtaleCoordinateChart p U n) (j : Fin n)
    (h_loc_18213 : ∀ i : Fin n, i ≠ j → c₁.exists_geometric_bound_of_generators i = c₂.exists_geometric_bound_of_generators i)
    (x : X) (hx : x ∈ U)
    (h_mem_2471 : c₁.exists_geometric_bound_of_generators j ∈ (ideal_sheaf_transform k p I m).ideal ⟨U, hU⟩)
    (h_arg_14301 : c₂.exists_geometric_bound_of_generators j ∈ (ideal_sheaf_transform k p I m).ideal ⟨U, hU⟩)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (h_arg_13284 : x ∈ (ideal_sheaf_transform k p I m).support)
    [IsLocallyNoetherian (chart_overlap c₁ c₂)]
    [IsLocallyNoetherian ((ideal_sheaf_transform k p I m).comap (chart_overlap_to_base c₁ c₂)).subscheme]
    (h : etale_charts_compatible_at c₁ c₂ x hx)
    (z : ↥(((ideal_sheaf_transform k p I m).comap (chart_overlap_to_base c₁ c₂)).subscheme))
    (hz : ((ideal_sheaf_transform k p I m).comap (chart_overlap_to_base c₁ c₂)).subschemeι.base z =
      chart_overlap_point c₁ c₂ x hx h) :
    (((ideal_sheaf_transform k p I m).comap (chart_overlap_to_base c₁ c₂)).subscheme).fromSpecStalk z ≫
        ((ideal_sheaf_transform k p I m).comap (chart_overlap_to_base c₁ c₂)).subschemeι ≫
          chart_overlap_to_base c₁ c₂ =
      (((ideal_sheaf_transform k p I m).comap (chart_overlap_to_base c₁ c₂)).subscheme).fromSpecStalk z ≫
        ((ideal_sheaf_transform k p I m).comap (chart_overlap_to_base c₁ c₂)).subschemeι ≫
          chart_overlap_map c₁ c₂ := by
  classical
  obtain ⟨V₀, h_arg_6816, h_ne_zero_1096⟩ :=
    AlgebraicGeometry.Scheme.exists_affine_open_neighborhood_1 (chart_overlap_point c₁ c₂ x hx h)
  have h_mem_2109 : chart_overlap_point c₁ c₂ x hx h ∈ (chart_overlap_to_base c₁ c₂) ⁻¹ᵁ U := by
    show (chart_overlap_to_base c₁ c₂).base (chart_overlap_point c₁ c₂ x hx h) ∈ U
    rw [chart_overlap_point_base c₁ c₂ x hx h]
    exact hx
  obtain ⟨t, h_le_5982, hwt⟩ := h_ne_zero_1096.exists_basicOpen_le
    (V := (V₀ ⊓ ((chart_overlap_to_base c₁ c₂) ⁻¹ᵁ U) : (chart_overlap c₁ c₂).Opens))
    ⟨chart_overlap_point c₁ c₂ x hx h, ⟨h_arg_6816, h_mem_2109⟩⟩ h_arg_6816
  have h_loc_11180 : IsAffineOpen ((chart_overlap c₁ c₂).basicOpen t) := h_ne_zero_1096.basicOpen t
  have h_loc_13353 : ((chart_overlap c₁ c₂).basicOpen t) ≤ (chart_overlap_to_base c₁ c₂) ⁻¹ᵁ U :=
    fun y hy => (h_le_5982 hy).2
  refine stalk_maps_eq_of_transport
    ((ideal_sheaf_transform k p I m).comap (chart_overlap_to_base c₁ c₂)).subschemeι
    (chart_overlap_to_base c₁ c₂) (chart_overlap_map c₁ c₂) z (chart_overlap_point c₁ c₂ x hx h) hz x
    (chart_overlap_point_base c₁ c₂ x hx h) (chart_overlap_point_maps_to c₁ c₂ x hx h)
    (coordinate_change_stalk_map c₁ c₂ x hx h) (etale_chart_stalk_map c₁ c₂ x hx h)
    (change_stalk_map_eq c₁ c₂ x hx h) (chart_stalk_map_eq c₁ c₂ x hx h) _ rfl ?_
  refine affine_etale_chart_coordinate_comparison k p hU c₁ c₂ j h_loc_18213 x hx hg₁ hg₂ h _ _ ?_ ?_
  · exact affine_neighborhood_of_lift (chart_overlap_to_base c₁ c₂) (ideal_sheaf_transform k p I m) z
      (chart_overlap_point c₁ c₂ x hx h) hz x (chart_overlap_point_base c₁ c₂ x hx h) U hU hx
      ((chart_overlap c₁ c₂).basicOpen t) h_loc_11180 hwt h_loc_13353 (c₁.exists_geometric_bound_of_generators j) h_mem_2471
  · exact affine_neighborhood_of_lift (chart_overlap_to_base c₁ c₂) (ideal_sheaf_transform k p I m) z
      (chart_overlap_point c₁ c₂ x hx h) hz x (chart_overlap_point_base c₁ c₂ x hx h) U hU hx
      ((chart_overlap c₁ c₂).basicOpen t) h_loc_11180 hwt h_loc_13353 (c₂.exists_geometric_bound_of_generators j) h_arg_14301

private theorem exists_open_preimage_of_closed_immersion {Y Z : Scheme.{u}} (f : Z ⟶ Y) [IsClosedImmersion f]
    (W : Z.Opens) : ∃ V : Y.Opens, f ⁻¹ᵁ V = W := by
  have hind := (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding f).toIsEmbedding.toIsInducing
  obtain ⟨t, ht, h_loc_3433⟩ := hind.isOpen_iff.mp W.2
  exact ⟨⟨t, ht⟩, TopologicalSpace.Opens.ext h_loc_3433⟩

private theorem restrict_eq_of_le {Z Y : Scheme.{u}} {W₀ W' : Z.Opens} (hle : W₀ ≤ W')
    {f g : Z ⟶ Y} (hfg : W'.ι ≫ f = W'.ι ≫ g) : W₀.ι ≫ f = W₀.ι ≫ g := by
  rw [← Scheme.homOfLE_ι _ hle, Category.assoc, hfg, Category.assoc]

theorem marked_ideal_local_invariance
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m)
    (hinv : ideal_multiplicity_condition k p I m)
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : EtaleCoordinateChart p U n) (j : Fin n)
    (h_loc_18213 : ∀ i : Fin n, i ≠ j → c₁.exists_geometric_bound_of_generators i = c₂.exists_geometric_bound_of_generators i)
    (x : X) (hx : x ∈ U)
    (h_mem_2471 : c₁.exists_geometric_bound_of_generators j ∈ (ideal_sheaf_transform k p I m).ideal ⟨U, hU⟩)
    (h_arg_14301 : c₂.exists_geometric_bound_of_generators j ∈ (ideal_sheaf_transform k p I m).ideal ⟨U, hU⟩)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.exists_geometric_bound_of_generators j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.exists_geometric_bound_of_generators j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hsupp : x ∈ (ideal_sheaf_transform k p I m).support)
    [IsLocallyNoetherian (chart_overlap c₁ c₂)]
    [IsLocallyNoetherian ((ideal_sheaf_transform k p I m).comap (chart_overlap_to_base c₁ c₂)).subscheme] :
    ∃ h : etale_charts_compatible_at c₁ c₂ x hx,
      ∃ W : (chart_overlap c₁ c₂).Opens, chart_overlap_point c₁ c₂ x hx h ∈ W ∧
        (∀ y : ↥(chart_overlap c₁ c₂), y ∈ W →
            ideal_sheaf_stalk (I.comap (chart_overlap_to_base c₁ c₂)) y =
              ideal_sheaf_stalk (I.comap (chart_overlap_map c₁ c₂)) y) ∧
        restrict_ideal_sheaf (I.comap (chart_overlap_to_base c₁ c₂)) W =
          restrict_ideal_sheaf (I.comap (chart_overlap_map c₁ c₂)) W ∧
        ((((ideal_sheaf_transform k p I m).comap (chart_overlap_to_base c₁ c₂)).subschemeι ⁻¹ᵁ W).ι ≫
              ((ideal_sheaf_transform k p I m).comap (chart_overlap_to_base c₁ c₂)).subschemeι ≫
                chart_overlap_to_base c₁ c₂ =
            (((ideal_sheaf_transform k p I m).comap (chart_overlap_to_base c₁ c₂)).subschemeι ⁻¹ᵁ W).ι ≫
              ((ideal_sheaf_transform k p I m).comap (chart_overlap_to_base c₁ c₂)).subschemeι ≫
                chart_overlap_map c₁ c₂) ∧
        ((c₁.coordinate_stratum_ideal_1 {j}).comap (pullback.fst c₁.map c₂.map) =
          (c₂.coordinate_stratum_ideal_1 {j}).comap (pullback.snd c₁.map c₂.map)) ∧
        ∀ S : Finset (Fin n), j ∉ S → c₁.coordinate_stratum_ideal_1 S = c₂.coordinate_stratum_ideal_1 S := by
  classical
  have h_loc_19329 : etale_charts_compatible_at c₁ c₂ x hx :=
    coordinate_germ_comparison c₁ c₂ j x hx h_loc_18213 hg₁ hg₂
  have hst : ideal_sheaf_stalk (I.comap (chart_overlap_to_base c₁ c₂)) (chart_overlap_point c₁ c₂ x hx h_loc_19329) =
      ideal_sheaf_stalk (I.comap (chart_overlap_map c₁ c₂)) (chart_overlap_point c₁ c₂ x hx h_loc_19329) :=
    positive_multiplicity_invariance k p I hm hinv hU c₁ c₂ j h_loc_18213 x hx h_mem_2471 h_arg_14301 hg₁ hg₂
      h_loc_19329
  obtain ⟨W₁, h_arg_12983, hW₁⟩ :=
    exists_open_stalk_ideal_eq (I.comap (chart_overlap_to_base c₁ c₂)) (I.comap (chart_overlap_map c₁ c₂))
      (chart_overlap_point c₁ c₂ x hx h_loc_19329) hst
  have h_loc_24556 : chart_overlap_point c₁ c₂ x hx h_loc_19329 ∈
      ((ideal_sheaf_transform k p I m).comap (chart_overlap_to_base c₁ c₂)).support := by
    have hz : (chart_overlap_to_base c₁ c₂).base (chart_overlap_point c₁ c₂ x hx h_loc_19329) ∈
        (ideal_sheaf_transform k p I m).support := by
      rw [chart_overlap_point_base c₁ c₂ x hx h_loc_19329]
      exact hsupp
    rw [Scheme.IdealSheafData.support_comap]
    exact hz
  have hrange : chart_overlap_point c₁ c₂ x hx h_loc_19329 ∈
      Set.range (((ideal_sheaf_transform k p I m).comap (chart_overlap_to_base c₁ c₂)).subschemeι.base) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact h_loc_24556
  obtain ⟨z, hz⟩ := hrange
  have h_loc_13633 := smooth_ideal_invariance_of_positive_mark k p I hm hinv hU c₁ c₂ j h_loc_18213 x hx
    h_mem_2471 h_arg_14301 hg₁ hg₂ hsupp h_loc_19329 z hz
  obtain ⟨W', h_arg_8271, hW'⟩ :=
    AlgebraicGeometry.spread_out_unique_of_isGermInjective'
      (((ideal_sheaf_transform k p I m).comap (chart_overlap_to_base c₁ c₂)).subschemeι ≫ chart_overlap_to_base c₁ c₂)
      (((ideal_sheaf_transform k p I m).comap (chart_overlap_to_base c₁ c₂)).subschemeι ≫ chart_overlap_map c₁ c₂)
      h_loc_13633
  obtain ⟨V, hV⟩ :=
    exists_open_preimage_of_closed_immersion ((ideal_sheaf_transform k p I m).comap (chart_overlap_to_base c₁ c₂)).subschemeι W'
  have h_mem_2227 : chart_overlap_point c₁ c₂ x hx h_loc_19329 ∈ V := by
    have h1 : z ∈ ((ideal_sheaf_transform k p I m).comap (chart_overlap_to_base c₁ c₂)).subschemeι ⁻¹ᵁ V := by
      rw [hV]
      exact h_arg_8271
    have h2 : ((ideal_sheaf_transform k p I m).comap (chart_overlap_to_base c₁ c₂)).subschemeι.base z ∈ V := h1
    rw [hz] at h2
    exact h2
  have h_loc_4605 : ∀ y : ↥(chart_overlap c₁ c₂), y ∈ W₁ ⊓ V →
      ideal_sheaf_stalk (I.comap (chart_overlap_to_base c₁ c₂)) y =
        ideal_sheaf_stalk (I.comap (chart_overlap_map c₁ c₂)) y := fun y hy => hW₁ y hy.1
  have hle : (((ideal_sheaf_transform k p I m).comap (chart_overlap_to_base c₁ c₂)).subschemeι ⁻¹ᵁ (W₁ ⊓ V))
      ≤ W' := by
    rw [← hV]
    intro w hw
    exact hw.2
  exact ⟨h_loc_19329, W₁ ⊓ V, ⟨h_arg_12983, h_mem_2227⟩, h_loc_4605,
    restrict_eq_of_stalk_eq _ _ (W₁ ⊓ V) h_loc_4605,
    restrict_eq_of_le hle hW',
    coordinate_stratum_comap_eq c₁ c₂ {j},
    fun S hS => stratum_ideal_eq_of_coordinates_eq hU c₁ c₂ S (by
      intro i hi
      refine h_loc_18213 i ?_
      rintro rfl
      exact hS hi)⟩

end SchemeGeometry_7
