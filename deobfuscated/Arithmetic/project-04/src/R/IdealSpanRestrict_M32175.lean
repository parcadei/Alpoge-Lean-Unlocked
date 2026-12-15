import Mathlib
import R.FormallySmoothResidueFieldProperty_M03138
import R.RestrictCoordinateIdeal_M86799
import R.ExistsGeometricBoundOfGenerators_M86160
import R.ExistsGeometricBoundOfGenerators_M88175
import R.ExistsAlgebraicallyClosedLift_M73645
import R.DifferentialBasisOfUnitDet_M51147
import R.EtaleCoordinateChart_M97060
import R.CoordinateIdealSpanRestriction_M33473
import R.OpenLePreimageTop_M26590
import R.NotMemSupportOfRestrictTop_M90830
import R.MemOrderAtLeastLocus_M29553
import R.ExistsAffineOpenNeighborhood_M95754
import R.MapComapClosedImmersion_M18840
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

theorem det_update_eq_repr {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι K V) (j : ι) (v : V) :
    e.det (Function.update (⇑e) j v) = e.repr v j := by
  have key : ∀ b : ι → K, (Matrix.updateCol (1 : Matrix ι ι K) j b).det = b j := by
    intro b
    have h : (Matrix.cramer (1 : Matrix ι ι K)) b j
        = (Matrix.updateCol (1 : Matrix ι ι K) j b).det := by
      rw [Matrix.cramer_apply]
    rw [← h]
    simp [Matrix.cramer_one]
  have hm : e.toMatrix (Function.update (⇑e) j v)
      = Matrix.updateCol (1 : Matrix ι ι K) j (fun i => e.repr v i) := by
    ext i l
    rw [Module.Basis.toMatrix_apply, Matrix.updateCol_apply, Function.update_apply]
    by_cases hl : l = j
    · simp [hl]
    · rcases eq_or_ne i l with rfl | intermediate_valuation_condition_holds_2
      · simp [hl, Module.Basis.repr_self]
      · simp [hl, Module.Basis.repr_self, Matrix.one_apply_ne intermediate_valuation_condition_holds_2, Ne.symm intermediate_valuation_condition_holds_2]
  rw [Module.Basis.det_apply, hm]
  exact key _

theorem span_update_linear_combination {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (y : ι → R) (S : Finset ι) (a : ι → R) (j : ι) (hj : j ∈ S) (ha : IsUnit (a j)) :
    Ideal.span (Function.update y j (∑ i ∈ S, a i * y i) '' (S : Set ι)) =
      Ideal.span (y '' (S : Set ι)) := by
  have h_loc_114 : Function.update y j (∑ t ∈ S, a t * y t) j = ∑ t ∈ S, a t * y t := by
    simp
  have h_loc_6599 : ∀ i : ι, i ≠ j →
      Function.update y j (∑ t ∈ S, a t * y t) i = y i := by
    intro i hi
    rw [Function.update_apply, if_neg hi]
  have hsplit : ∑ t ∈ S, a t * y t = a j * y j + ∑ t ∈ S.erase j, a t * y t :=
    (Finset.add_sum_erase S (fun t => a t * y t) hj).symm
  have exists_root_action_scalar : ∀ i ∈ S, Function.update y j (∑ t ∈ S, a t * y t) i
      ∈ Ideal.span (y '' (S : Set ι)) := by
    intro i hi
    by_cases h : i = j
    · rw [h, h_loc_114]
      exact Ideal.sum_mem _ fun t ht =>
        Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_image_of_mem y (Finset.mem_coe.mpr ht)))
    · rw [h_loc_6599 i h]
      exact Ideal.subset_span (Set.mem_image_of_mem y (Finset.mem_coe.mpr hi))
  have h_mem_1378 : a j * y j ∈
      Ideal.span (Function.update y j (∑ t ∈ S, a t * y t) '' (S : Set ι)) := by
    have h1 : a j * y j
        = Function.update y j (∑ t ∈ S, a t * y t) j - ∑ t ∈ S.erase j, a t * y t := by
      rw [h_loc_114, hsplit]; ring
    rw [h1]
    refine Submodule.sub_mem _
      (Ideal.subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hj))) ?_
    refine Ideal.sum_mem _ fun t ht => Ideal.mul_mem_left _ _ ?_
    rw [← h_loc_6599 t (Finset.ne_of_mem_erase ht)]
    exact Ideal.subset_span
      (Set.mem_image_of_mem _ (Finset.mem_coe.mpr (Finset.mem_of_mem_erase ht)))
  have grading_compatibility_of_conjugation : ∀ i ∈ S, y i ∈
      Ideal.span (Function.update y j (∑ t ∈ S, a t * y t) '' (S : Set ι)) := by
    intro i hi
    by_cases h : i = j
    · obtain ⟨u, hu⟩ := ha
      have h_loc_23498 : y j = (↑u⁻¹ : R) * (a j * y j) := by
        rw [← mul_assoc, ← hu, Units.inv_mul, one_mul]
      rw [h, h_loc_23498]
      exact Ideal.mul_mem_left _ _ h_mem_1378
    · rw [← h_loc_6599 i h]
      exact Ideal.subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hi))
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨i, hi, rfl⟩
    exact SetLike.mem_coe.mpr (exists_root_action_scalar i (Finset.mem_coe.mp hi))
  · rintro _ ⟨i, hi, rfl⟩
    exact SetLike.mem_coe.mpr (grading_compatibility_of_conjugation i (Finset.mem_coe.mp hi))

theorem formally_etale_coordinate_change {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Type*} [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    {S' : Type*} [CommRing S'] [Algebra S S'] [Algebra k S'] [IsScalarTower k S S']
    (M : Submonoid S) [IsLocalization M S'] (v : ι → S)
    (h : IsUnit (algebraMap S S'
      ((PolynomialGeometry.kaehler_differential_basis k ι S).det
        fun i : ι => KaehlerDifferential.D k S (v i)))) :
    ∃ e : Module.Basis ι S' (KaehlerDifferential k S'),
      IsUnit (e.det fun i : ι =>
        KaehlerDifferential.D k S' (algebraMap S S' (v i))) := by
  let h_loc_11824 : Algebra (MvPolynomial ι k) S' :=
    ((algebraMap S S').comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have h_loc_15160 : IsScalarTower (MvPolynomial ι k) S S' :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_loc_2023 : IsScalarTower k (MvPolynomial ι k) S' :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k S S' x,
        IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S x]
      rfl
  have h_loc_23883 : Algebra.FormallyEtale S S' :=
    Algebra.FormallyEtale.of_isLocalization (M := M)
  have h_loc_15402 : Algebra.FormallyEtale (MvPolynomial ι k) S' :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S S'
  refine ⟨PolynomialGeometry.kaehler_differential_basis k ι S', ?_⟩
  rw [← PolynomialGeometry.differential_det_base_change k ι S S' v]
  exact h

theorem not_mem_basic_open_of_mem_prime {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (f : Γ(X, U))
    (hf : f ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) : x ∉ X.basicOpen f := by
  intro hmem
  have h1 : hU.fromSpec.base (hU.primeIdealOf ⟨x, hx⟩) = x :=
    hU.fromSpec_primeIdealOf ⟨x, hx⟩
  have h2 : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen f := by
    show hU.fromSpec.base (hU.primeIdealOf ⟨x, hx⟩) ∈ X.basicOpen f
    rw [h1]
    exact hmem
  rw [hU.fromSpec_preimage_basicOpen] at h2
  exact (PrimeSpectrum.mem_basicOpen f _).mp h2 hf

private theorem map_prime_ideal_germ {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    Ideal.map (X.presheaf.germ U x hx).hom (hU.primeIdealOf ⟨x, hx⟩).asIdeal =
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  let h_loc_3130 : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hx).hom.toAlgebra
  have h_prime_19 : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  have h : Ideal.map (algebraMap Γ(X, U) (X.presheaf.stalk x))
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal = IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    IsLocalization.AtPrime.map_eq_maximalIdeal (hU.primeIdealOf ⟨x, hx⟩).asIdeal
      (X.presheaf.stalk x)
  exact h

theorem mem_support_of_ideal_le_prime {X : Scheme.{u}} (D : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U)
    (h : D.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) : x ∈ D.support := by
  rw [mem_support_iff_stalk_le_maximal_ideal, stalk_ideal_eq_map_germ D x ⟨U, hU⟩ hx]
  refine le_trans (Ideal.map_mono h) ?_
  exact le_of_eq (map_prime_ideal_germ hU hx)

private theorem inclusion_app_le_top {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact Scheme.presheaf_map_congr_2 ..

private theorem ideal_eq_of_top_iso_map_eq {X₁ : Scheme.{u}} (V : X₁.Opens)
    {J₁ J₂ : Ideal Γ(X₁, V)}
    (blo_104 : Ideal.map V.topIso.inv.hom J₁ = Ideal.map V.topIso.inv.hom J₂) : J₁ = J₂ := by
  have local_valuation_transfer_of_variable_family : (V.topIso.hom.hom).comp (V.topIso.inv.hom) = RingHom.id _ := by
    ext x
    exact V.topIso.inv_hom_id_apply x
  have key : ∀ J : Ideal Γ(X₁, V),
      Ideal.map V.topIso.hom.hom (Ideal.map V.topIso.inv.hom J) = J := by
    intro J
    rw [Ideal.map_map, local_valuation_transfer_of_variable_family, Ideal.map_id]
  rw [← key J₁, blo_104, key J₂]

theorem ideal_span_restrict {X : Scheme.{u}} (D : X.IdealSheafData) {U U' : X.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (h : U' ≤ U) (s : Set Γ(X, U))
    (hs : D.ideal ⟨U, hU⟩ = Ideal.span s) :
    D.ideal ⟨U', hU'⟩ = Ideal.span ((X.presheaf.map (homOfLE h).op).hom '' s) := by
  have h_loc_16656 : IsAffine U'.toScheme := hU'
  have htop : IsAffineOpen (⊤ : (U'.toScheme).Opens) := isAffineOpen_top U'.toScheme
  have e2 : (⊤ : (U'.toScheme).Opens) ≤ U'.ι ⁻¹ᵁ U' := by
    intro x _
    exact x.2
  have e1 : (⊤ : (U'.toScheme).Opens) ≤ U'.ι ⁻¹ᵁ U := by
    intro x _
    exact h x.2
  have exists_root_action_scalar : (D.comap U'.ι).ideal ⟨⊤, htop⟩
      = Ideal.map (U'.ι.appLE U ⊤ e1).hom (D.ideal ⟨U, hU⟩) :=
    D.comap_ideal_affine U'.ι ⟨U, hU⟩ ⟨⊤, htop⟩ e1
  have grading_compatibility_of_conjugation : (D.comap U'.ι).ideal ⟨⊤, htop⟩
      = Ideal.map (U'.ι.appLE U' ⊤ e2).hom (D.ideal ⟨U', hU'⟩) :=
    D.comap_ideal_affine U'.ι ⟨U', hU'⟩ ⟨⊤, htop⟩ e2
  have happ : U'.ι.appLE U ⊤ e1 = X.presheaf.map (homOfLE h).op ≫ U'.ι.appLE U' ⊤ e2 := by
    rw [Scheme.Hom.map_appLE]
  have h_loc_3471 : D.ideal ⟨U', hU'⟩
      = Ideal.map (X.presheaf.map (homOfLE h).op).hom (D.ideal ⟨U, hU⟩) := by
    refine ideal_eq_of_top_iso_map_eq U' ?_
    rw [← inclusion_app_le_top U' e2, ← grading_compatibility_of_conjugation, exists_root_action_scalar, happ, CommRingCat.hom_comp,
      ← Ideal.map_map]
  rw [h_loc_3471, hs, Ideal.map_span]

def boundary_coordinate_condition {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) (scaled_pair_sum : ℕ → Option (Fin m))
    (N : List X.IdealSheafData) : Prop :=
  ∀ i : ℕ, ∀ hi : i < N.length,
    (scaled_pair_sum i = none → restrict_ideal_sheaf (N[i]'hi) U = ⊤) ∧
    (∀ j : Fin m, scaled_pair_sum i = some j → restrict_ideal_sheaf (N[i]'hi) U = c.coordinate_stratum_ideal_1 {j})

def coordinate_selection_condition {m : ℕ} (scaled_pair_sum : ℕ → Option (Fin m)) (n : ℕ) : Prop :=
  ∀ i i' : ℕ, i < n → i' < n → ∀ j : Fin m, scaled_pair_sum i = some j → scaled_pair_sum i' = some j → i = i'

theorem boundary_chart_of_ideal_le {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z H : X.IdealSheafData) (N : List X.IdealSheafData)
    (hN : ideal_sheaves_over_field p (H :: N)) (int_109 : boundary_resolution_condition p Z N) (h_mem_1333 : H ≤ Z)
    (x : X) (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : x ∈ U) (m : ℕ) (c : EtaleCoordinateChart p U m)
      (scaled_pair_sum : ℕ → Option (Fin m)) (S : Finset (Fin m)) (m' : ℕ) (c' : EtaleCoordinateChart p U m')
      (eventually_eq_of_equal_invariants : Fin m') (extend_pair_index : ℕ → Option (Fin m')),
      restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S ∧
      restrict_ideal_sheaf H U = c'.coordinate_stratum_ideal_1 {eventually_eq_of_equal_invariants} ∧
      boundary_coordinate_condition c scaled_pair_sum N ∧
      coordinate_selection_condition scaled_pair_sum N.length ∧
      boundary_coordinate_condition c' (fun i => extend_pair_index (i + 1)) N ∧
      (∀ i : ℕ, i < N.length → extend_pair_index (i + 1) ≠ some eventually_eq_of_equal_invariants) := by
  obtain ⟨U₁, h_arg_3544, m₁, c₁, a₁, S₁, h_inj_10, h_arg_4178, h_arg_10120, h_arg_1452⟩ := int_109.exists_siegel_combination_matrix hx
  have h_loc_13374 := ((boundary_condition_iff p (H :: N)).mp hN).2 x
  obtain ⟨U₂, h_arg_4441, m₂, c₂, a₂, h_inj_7, h_arg_11374, h_arg_10638⟩ := h_loc_13374.exists_siegel_combination_matrix
  obtain ⟨V, h_loc_11180, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset (U := U₁ ⊓ U₂) ⟨h_arg_3544, h_arg_4441⟩
  have h_le_929 : V ≤ U₁ := le_trans hVW inf_le_left
  have h_le_1931 : V ≤ U₂ := le_trans hVW inf_le_right
  have hlen0 : 0 < (H :: N).length := by simp
  have h_mem_1495 : x ∈ H.support := Scheme.IdealSheafData.support_antitone h_mem_1333 hx
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ : ∃ eventually_eq_of_equal_invariants : Fin m₂, a₂ 0 = some eventually_eq_of_equal_invariants := by
    cases h_mem_2233 : a₂ 0 with
    | none =>
        exfalso
        have h := h_arg_11374 0 hlen0 h_mem_2233
        simp only [List.getElem_cons_zero] at h
        exact not_mem_support_of_restrict_top H U₂ h x h_arg_4441 h_mem_1495
    | some j => exact ⟨j, rfl⟩
  refine ⟨V, h_loc_11180, hxV, m₁, c₁.exists_algebraically_closed_lift h_le_929, a₁, S₁, m₂, c₂.exists_algebraically_closed_lift h_le_1931, eventually_eq_of_equal_invariants, a₂,
    restrict_coordinate_ideal h_le_929 c₁ Z S₁ h_arg_1452, ?_, ?_, ?_, ?_, ?_⟩
  · have h := h_arg_10638 0 hlen0 eventually_eq_of_equal_invariants hj0
    simp only [List.getElem_cons_zero] at h
    exact restrict_coordinate_ideal h_le_1931 c₂ H {eventually_eq_of_equal_invariants} h
  · intro i hi
    refine ⟨fun hn => ?_, fun j hs => ?_⟩
    · exact restrict_eq_top_of_le (N[i]'hi) h_le_929 (h_arg_4178 i hi hn)
    · exact restrict_coordinate_ideal h_le_929 c₁ (N[i]'hi) {j} (h_arg_10120 i hi j hs)
  · intro i i' hi hi' j h h'
    exact h_inj_10 i hi i' hi' j h h'
  · intro i hi
    have hi' : i + 1 < (H :: N).length := by
      simp only [List.length_cons]
      omega
    refine ⟨fun hn => ?_, fun j hs => ?_⟩
    · have h := h_arg_11374 (i + 1) hi' hn
      simp only [List.getElem_cons_succ] at h
      exact restrict_eq_top_of_le (N[i]'hi) h_le_1931 h
    · have h := h_arg_10638 (i + 1) hi' j hs
      simp only [List.getElem_cons_succ] at h
      exact restrict_coordinate_ideal h_le_1931 c₂ (N[i]'hi) {j} h
  · intro i hi hcon
    have hi' : i + 1 < (H :: N).length := by
      simp only [List.length_cons]
      omega
    have house_zero_2 := h_inj_7 (i + 1) hi' 0 hlen0 eventually_eq_of_equal_invariants hcon hj0
    omega

private theorem exists_sum_of_mem_span_image {R : Type*} [CommRing R] {ι : Type*}
    [DecidableEq ι] (y : ι → R) (S : Finset ι) (z : R)
    (hz : z ∈ Ideal.span (y '' (S : Set ι))) :
    ∃ a : ι → R, z = ∑ j ∈ S, a j * y j := by
  classical
  have hle : Ideal.span (y '' (S : Set ι)) ≤
      ({ carrier := {w : R | ∃ a : ι → R, w = ∑ j ∈ S, a j * y j}
         add_mem' := by
           rintro u v ⟨weighted_projectors_mul_inverse, rfl⟩ ⟨measure_estimate_of_continuous_graph, rfl⟩
           refine ⟨fun i => weighted_projectors_mul_inverse i + measure_estimate_of_continuous_graph i, ?_⟩
           rw [← Finset.sum_add_distrib]
           exact Finset.sum_congr rfl fun i _ => by ring
         zero_mem' := ⟨0, by simp⟩
         smul_mem' := by
           rintro r u ⟨weighted_projectors_mul_inverse, rfl⟩
           refine ⟨fun i => r * weighted_projectors_mul_inverse i, ?_⟩
           rw [smul_eq_mul, Finset.mul_sum]
           exact Finset.sum_congr rfl fun i _ => by ring } : Ideal R) := by
    rw [Ideal.span_le]
    rintro w ⟨j, hj, rfl⟩
    have h_mem_2158 : j ∈ S := Finset.mem_coe.mp hj
    refine ⟨fun i => if i = j then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single_of_mem j h_mem_2158]
    · simp
    · intro i _ hij
      simp [hij]
  exact hle hz

private theorem coordinate_ideal_sections {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} (hU : IsAffineOpen U) {m : ℕ}
    (c : EtaleCoordinateChart p U m) (I : X.IdealSheafData) (j : Fin m)
    (h : restrict_ideal_sheaf I U = c.coordinate_stratum_ideal_1 {j}) :
    I.ideal ⟨U, hU⟩ = Ideal.span ({c.exists_geometric_bound_of_generators j} : Set Γ(X, U)) := by
  rw [c.ideal_eq_span_coordinates hU I {j} h, Finset.coe_singleton, Set.image_singleton]

theorem chart_boundary_coordinate_assignment {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) {m : ℕ} (c : EtaleCoordinateChart p U m)
    (scaled_pair_sum : ℕ → Option (Fin m)) (S : Finset (Fin m)) {m' : ℕ} (c' : EtaleCoordinateChart p U m')
    (eventually_eq_of_equal_invariants : Fin m') (extend_pair_index : ℕ → Option (Fin m')) (Z H : X.IdealSheafData)
    (N : List X.IdealSheafData)
    (h_loc_21712 : x ∈ Z.support)
    (outside_exceptional_primes : boundary_coordinate_condition c scaled_pair_sum N)
    (hZU : restrict_ideal_sheaf Z U = c.coordinate_stratum_ideal_1 S)
    (h_le_936 : restrict_ideal_sheaf H U = c'.coordinate_stratum_ideal_1 {eventually_eq_of_equal_invariants})
    (h_loc_4552 : boundary_coordinate_condition c' (fun i => extend_pair_index (i + 1)) N)
    (hj0 : ∀ i : ℕ, i < N.length → extend_pair_index (i + 1) ≠ some eventually_eq_of_equal_invariants)
    (h_mem_1333 : H ≤ Z) :
    ∃ a : Fin m → Γ(X, U),
      c'.exists_geometric_bound_of_generators eventually_eq_of_equal_invariants = ∑ j ∈ S, a j * c.exists_geometric_bound_of_generators j ∧
      ∃ j ∈ S, a j ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal ∧
        ∀ i : ℕ, i < N.length → scaled_pair_sum i ≠ some j := by
  classical
  let h_loc_7290 : Algebra k Γ(X, U) := sections_algebra k p U
  let h_loc_1939 : Algebra (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) := c'.algebra
  have h_loc_3208 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.etale_chart_is_scalar_tower
  have h_loc_15402 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.formally_etale_of_affine_chart hU
  obtain ⟨D, hD1, hD0⟩ : ∃ D : Derivation k Γ(X, U) Γ(X, U),
      D (c'.exists_geometric_bound_of_generators eventually_eq_of_equal_invariants) = 1 ∧ ∀ t : Fin m', t ≠ eventually_eq_of_equal_invariants → D (c'.exists_geometric_bound_of_generators t) = 0 := by
    refine ⟨PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin m')) Γ(X, U) (ULift.up eventually_eq_of_equal_invariants), ?_, ?_⟩
    · rw [← c'.etale_coordinate_ulift eventually_eq_of_equal_invariants]
      exact PolynomialGeometry.generator_coordinate_equals_one k (ULift.{u} (Fin m')) Γ(X, U)
        (ULift.up eventually_eq_of_equal_invariants)
    · intro t ht
      rw [← c'.etale_coordinate_ulift t]
      exact PolynomialGeometry.coordinate_eval_ne k (ULift.{u} (Fin m')) Γ(X, U)
        (ULift.up eventually_eq_of_equal_invariants) (ULift.up t) (fun hcon => ht (congrArg ULift.down hcon).symm)
  have h_loc_17505 : Z.ideal ⟨U, hU⟩ = Ideal.span (c.exists_geometric_bound_of_generators '' (S : Set (Fin m))) :=
    c.ideal_eq_span_coordinates hU Z S hZU
  have h_loc_8148 : Z.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    ideal_le_prime_of_mem_support Z hU hx h_loc_21712
  have h_loc_21733 : ∀ j ∈ S, c.exists_geometric_bound_of_generators j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro j hj
    refine h_loc_8148 ?_
    rw [h_loc_17505]
    exact Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
  have h_loc_6394 : H.ideal ⟨U, hU⟩ = Ideal.span ({c'.exists_geometric_bound_of_generators eventually_eq_of_equal_invariants} : Set Γ(X, U)) :=
    coordinate_ideal_sections hU c' H eventually_eq_of_equal_invariants h_le_936
  obtain ⟨a, ha⟩ : ∃ a : Fin m → Γ(X, U), c'.exists_geometric_bound_of_generators eventually_eq_of_equal_invariants = ∑ j ∈ S, a j * c.exists_geometric_bound_of_generators j := by
    refine exists_sum_of_mem_span_image c.exists_geometric_bound_of_generators S (c'.exists_geometric_bound_of_generators eventually_eq_of_equal_invariants) ?_
    rw [← h_loc_17505]
    refine h_mem_1333 ⟨U, hU⟩ ?_
    rw [h_loc_6394]
    exact Ideal.subset_span rfl
  refine ⟨a, ha, ?_⟩
  by_cases hex : ∃ j ∈ S, a j ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal ∧
      ∀ i : ℕ, i < N.length → scaled_pair_sum i ≠ some j
  · exact hex
  · exfalso
    have h_loc_1476 : ∀ j ∈ S, ∀ i : ℕ, i < N.length → scaled_pair_sum i = some j →
        D (c.exists_geometric_bound_of_generators j) ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
      intro j h_mem_2158 i hi hli
      obtain ⟨-, hsome⟩ := outside_exceptional_primes i hi
      have h_loc_23500 : (N[i]'hi).ideal ⟨U, hU⟩ = Ideal.span ({c.exists_geometric_bound_of_generators j} : Set Γ(X, U)) :=
        coordinate_ideal_sections hU c (N[i]'hi) j (hsome j hli)
      have h_le_6503 : (N[i]'hi).ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
        rw [h_loc_23500, Ideal.span_le, Set.singleton_subset_iff]
        exact h_loc_21733 j h_mem_2158
      obtain ⟨h_loc_18803, h_arg_13223⟩ := h_loc_4552 i hi
      cases hlv : extend_pair_index (i + 1) with
      | none =>
          exact absurd (mem_support_of_ideal_le_prime (N[i]'hi) hU hx h_le_6503)
            (not_mem_support_of_restrict_top (N[i]'hi) U (h_loc_18803 hlv) x hx)
      | some t =>
          have h_ne_56 : t ≠ eventually_eq_of_equal_invariants := fun hcon =>
            hj0 i hi (hlv.trans (congrArg Option.some hcon))
          have h_loc_14294 : (N[i]'hi).ideal ⟨U, hU⟩ = Ideal.span ({c'.exists_geometric_bound_of_generators t} : Set Γ(X, U)) :=
            coordinate_ideal_sections hU c' (N[i]'hi) t (h_arg_13223 t hlv)
          have hct : c'.exists_geometric_bound_of_generators t ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
            refine h_le_6503 ?_
            rw [h_loc_14294]
            exact Ideal.subset_span rfl
          have hmem : c.exists_geometric_bound_of_generators j ∈ Ideal.span ({c'.exists_geometric_bound_of_generators t} : Set Γ(X, U)) := by
            rw [← h_loc_14294, h_loc_23500]
            exact Ideal.subset_span rfl
          obtain ⟨v, wed_100⟩ := Ideal.mem_span_singleton'.mp hmem
          have h_loc_17076 : D (c.exists_geometric_bound_of_generators j) = c'.exists_geometric_bound_of_generators t * D v := by
            rw [← wed_100, Derivation.leibniz, hD0 t h_ne_56, smul_zero, zero_add, smul_eq_mul]
          rw [h_loc_17076]
          exact Ideal.mul_mem_right _ _ hct
    have bounded_field_representation_one : (1 : Γ(X, U)) ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
      have hsum : (1 : Γ(X, U)) = ∑ j ∈ S, (a j * D (c.exists_geometric_bound_of_generators j) + c.exists_geometric_bound_of_generators j * D (a j)) := by
        calc (1 : Γ(X, U)) = D (c'.exists_geometric_bound_of_generators eventually_eq_of_equal_invariants) := hD1.symm
          _ = D (∑ j ∈ S, a j * c.exists_geometric_bound_of_generators j) := by rw [ha]
          _ = ∑ j ∈ S, D (a j * c.exists_geometric_bound_of_generators j) := map_sum D (fun j => a j * c.exists_geometric_bound_of_generators j) S
          _ = ∑ j ∈ S, (a j * D (c.exists_geometric_bound_of_generators j) + c.exists_geometric_bound_of_generators j * D (a j)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Derivation.leibniz, smul_eq_mul]
      rw [hsum]
      refine Ideal.sum_mem _ fun j hj => add_mem ?_ ?_
      · by_cases hlj : ∃ i : ℕ, i < N.length ∧ scaled_pair_sum i = some j
        · obtain ⟨i, hi, hli⟩ := hlj
          exact Ideal.mul_mem_left _ _ (h_loc_1476 j hj i hi hli)
        · have haj : a j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
            by_contra h_arg_10722
            exact hex ⟨j, hj, h_arg_10722, fun i hi hli => hlj ⟨i, hi, hli⟩⟩
          exact Ideal.mul_mem_right _ _ haj
      · exact Ideal.mul_mem_right _ _ (h_loc_21733 j hj)
    exact (hU.primeIdealOf ⟨x, hx⟩).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr bounded_field_representation_one)

theorem etale_chart_scalar_tower {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    [Algebra k Γ(X, U)] [Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)]
    [IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)]
    [Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)]
    (h_arg_9723 : algebraMap k Γ(X, U) = base_to_sections_map_1 k p U)
    (hc : algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) = c.blowup_chart_map)
    (j : Fin m) :
    PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) =
      KaehlerDifferential.D k Γ(X, U) (c.exists_geometric_bound_of_generators j) := by
  rw [PolynomialGeometry.kaehler_basis_eq_differential, PolynomialGeometry.chart_coordinate_eq_pullback, hc,
    EtaleCoordinateChart.chart_eval_variable]

theorem polynomial_map_on_constants {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {V : X.Opens}
    (hV : IsAffineOpen V) {m : ℕ}
    (f : MvPolynomial (ULift.{u} (Fin m)) k →+* Γ(X, V))
    (hC : ∀ a : k, f (MvPolynomial.C a) = base_to_sections_map_1 k p V a)
    (hf : @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) _ _
      f.toAlgebra) :
    f.Etale := by
  let h_loc_20151 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := f.toAlgebra
  let h_loc_6061 : Algebra k Γ(X, V) := sections_algebra k p V
  have hk : (algebraMap k Γ(X, V)) = base_to_sections_map_1 k p V :=
    algebra_map_sections_eq k p V
  have h1 : (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V)) = f := rfl
  have h_loc_3208 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    rw [hk, h1, MvPolynomial.algebraMap_eq, hC]
  have instFT : Algebra.FiniteType k Γ(X, V) := finite_type_affine_sections k p ⟨V, hV⟩ hk
  have h_finite_67 : Algebra.FiniteType (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := by
    obtain ⟨t, ht⟩ := instFT.out
    refine ⟨⟨t, ?_⟩⟩
    rw [Algebra.eq_top_iff]
    intro x
    have hx : x ∈ Algebra.adjoin k (↑t : Set Γ(X, V)) := by
      rw [ht]
      exact Algebra.mem_top
    have hle : Algebra.adjoin k (↑t : Set Γ(X, V)) ≤
        Subalgebra.restrictScalars k
          (Algebra.adjoin (MvPolynomial (ULift.{u} (Fin m)) k) (↑t : Set Γ(X, V))) :=
      Algebra.adjoin_le Algebra.subset_adjoin
    exact hle hx
  have h_loc_4848 : Algebra.FinitePresentation (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := by
    rw [← Algebra.FinitePresentation.of_finiteType]
    exact h_finite_67
  have h_mem_1411 : @Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) _ _ h_loc_20151 :=
    ⟨hf, h_loc_4848⟩
  exact h_mem_1411

theorem coordinate_subset_at_point {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {U : X.Opens}
    (hU : IsAffineOpen U) {m : ℕ} (c : EtaleCoordinateChart p U m) {x : X} (hx : x ∈ U)
    (S : Finset (Fin m)) (a : Fin m → Γ(X, U)) (j : Fin m) (h_mem_2158 : j ∈ S)
    (hS : ∀ i ∈ S, c.exists_geometric_bound_of_generators i ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal)
    (haj : a j ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (hVU : V ≤ U) (_ : x ∈ V) (c' : EtaleCoordinateChart p V m),
      (∀ i : Fin m, i ≠ j →
          c'.exists_geometric_bound_of_generators i = (X.presheaf.map (homOfLE hVU).op).hom (c.exists_geometric_bound_of_generators i)) ∧
      c'.exists_geometric_bound_of_generators j = (X.presheaf.map (homOfLE hVU).op).hom (∑ i ∈ S, a i * c.exists_geometric_bound_of_generators i) ∧
      IsUnit ((X.presheaf.map (homOfLE hVU).op).hom (a j)) := by
  classical
  let h_loc_16024 : Algebra k Γ(X, U) := sections_algebra k p U
  let h_loc_23417 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  have h_loc_5141 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.etale_chart_is_scalar_tower
  have h_loc_22243 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.formally_etale_of_affine_chart hU
  obtain ⟨v, h_loc_9170, h_ne_zero_1148⟩ : ∃ v : ULift.{u} (Fin m) → Γ(X, U),
      v (ULift.up j) = ∑ i ∈ S, a i * c.exists_geometric_bound_of_generators i ∧
        ∀ i : ULift.{u} (Fin m), i ≠ ULift.up j → v i = c.exists_geometric_bound_of_generators i.down := by
    refine ⟨Function.update (fun i : ULift.{u} (Fin m) => c.exists_geometric_bound_of_generators i.down) (ULift.up j)
      (∑ i ∈ S, a i * c.exists_geometric_bound_of_generators i), ?_, fun i hi => ?_⟩
    · rw [Function.update_apply, if_pos rfl]
    · rw [Function.update_apply, if_neg hi]
  have h_loc_12099 : ∀ i : ULift.{u} (Fin m),
      PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin m)) Γ(X, U) i =
        KaehlerDifferential.D k Γ(X, U) (c.exists_geometric_bound_of_generators i.down) := fun i =>
    etale_chart_scalar_tower c (algebra_map_sections_eq k p U)
      (EtaleCoordinateChart.chart_algebra_map_eq c) i.down
  have extended_function_family : (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) =
      Function.update (⇑(PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin m)) Γ(X, U)))
        (ULift.up j) (KaehlerDifferential.D k Γ(X, U) (∑ i ∈ S, a i * c.exists_geometric_bound_of_generators i)) := by
    funext i
    by_cases hi : i = ULift.up j
    · rw [Function.update_apply, if_pos hi, hi, h_loc_9170]
    · rw [Function.update_apply, if_neg hi, h_ne_zero_1148 i hi, h_loc_12099 i]
  have h_loc_1958 : (PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin m)) Γ(X, U)).det
        (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) =
      PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
        (∑ i ∈ S, a i * c.exists_geometric_bound_of_generators i) := by
    rw [extended_function_family, det_update_eq_repr, PolynomialGeometry.partial_eq_differential_coordinate]
  have h_loc_8 : PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
      (c.exists_geometric_bound_of_generators j) = 1 := by
    rw [← c.etale_coordinate_ulift j]
    exact PolynomialGeometry.generator_coordinate_equals_one k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
  have h_loc_14352 : ∀ i : Fin m, i ≠ j →
      PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
        (c.exists_geometric_bound_of_generators i) = 0 := by
    intro i hi
    rw [← c.etale_coordinate_ulift i]
    exact PolynomialGeometry.coordinate_eval_ne k (ULift.{u} (Fin m)) Γ(X, U)
      (ULift.up j) (ULift.up i) (fun h => hi (congrArg ULift.down h).symm)
  have h_mem_1279 : PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
        (∑ i ∈ S, a i * c.exists_geometric_bound_of_generators i) =
      a j + ∑ i ∈ S, c.exists_geometric_bound_of_generators i *
        PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) (a i) := by
    have h3 : ∀ i ∈ S, i ≠ j →
        a i * PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
          (c.exists_geometric_bound_of_generators i) = 0 := by
      intro i _ hij
      rw [h_loc_14352 i hij, mul_zero]
    have h1 : PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
          (∑ i ∈ S, a i * c.exists_geometric_bound_of_generators i) =
        (∑ i ∈ S, a i * PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin m)) Γ(X, U)
          (ULift.up j) (c.exists_geometric_bound_of_generators i)) +
          ∑ i ∈ S, c.exists_geometric_bound_of_generators i * PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin m)) Γ(X, U)
            (ULift.up j) (a i) := by
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Derivation.leibniz, smul_eq_mul]
    rw [h1, Finset.sum_eq_single_of_mem j h_mem_2158 h3, h_loc_8, mul_one]
  have h_loc_23027 : (PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin m)) Γ(X, U)).det
      (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) ∉
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [h_loc_1958]
    intro hmem
    refine haj ?_
    have hrw : a j =
        PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j)
          (∑ i ∈ S, a i * c.exists_geometric_bound_of_generators i) -
          ∑ i ∈ S, c.exists_geometric_bound_of_generators i * PolynomialGeometry.coordinate_derivation_2 k (ULift.{u} (Fin m)) Γ(X, U)
            (ULift.up j) (a i) := by
      rw [h_mem_1279]; ring
    rw [hrw]
    exact Submodule.sub_mem _ hmem
      (Ideal.sum_mem _ fun i hi => Ideal.mul_mem_right _ _ (hS i hi))
  obtain ⟨g, h_arg_11927⟩ : ∃ g : Γ(X, U), g =
      (PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin m)) Γ(X, U)).det
        (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i)) * a j := ⟨_, rfl⟩
  have h_loc_5630 : g ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [h_arg_11927]
    intro hmem
    rcases (hU.primeIdealOf ⟨x, hx⟩).isPrime.mem_or_mem hmem with h | h
    · exact h_loc_23027 h
    · exact haj h
  have h_loc_11180 : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have hVU : X.basicOpen g ≤ U := X.basicOpen_le g
  have hxV : x ∈ X.basicOpen g := mem_basic_open_of_not_mem_prime hU hx g h_loc_5630
  let h_loc_12210 : Algebra k Γ(X, X.basicOpen g) := sections_algebra k p (X.basicOpen g)
  have h_loc_21779 : IsLocalization (Submonoid.powers g) Γ(X, X.basicOpen g) :=
    hU.isLocalization_basicOpen g
  have h_loc_3774 : IsScalarTower k Γ(X, U) Γ(X, X.basicOpen g) :=
    basic_open_algebra_map_compatible k p U g (algebra_map_sections_eq k p U)
      (algebra_map_sections_eq k p (X.basicOpen g)) rfl
  have h_loc_21783 : IsUnit (algebraMap Γ(X, U) Γ(X, X.basicOpen g) g) :=
    IsLocalization.map_units (M := Submonoid.powers g) Γ(X, X.basicOpen g)
      ⟨g, Submonoid.mem_powers g⟩
  have hmul : algebraMap Γ(X, U) Γ(X, X.basicOpen g) g =
      algebraMap Γ(X, U) Γ(X, X.basicOpen g)
        ((PolynomialGeometry.kaehler_differential_basis k (ULift.{u} (Fin m)) Γ(X, U)).det
          (fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, U) (v i))) *
        algebraMap Γ(X, U) Γ(X, X.basicOpen g) (a j) := by
    rw [← map_mul, ← h_arg_11927]
  rw [hmul] at h_loc_21783
  have h_loc_6709 := isUnit_of_mul_isUnit_left h_loc_21783
  have h_loc_5604 := isUnit_of_mul_isUnit_right h_loc_21783
  obtain ⟨e, he⟩ := formally_etale_coordinate_change (Submonoid.powers g) v h_loc_6709
  obtain ⟨w, hw⟩ : ∃ w : ULift.{u} (Fin m) → Γ(X, X.basicOpen g),
      ∀ i : ULift.{u} (Fin m), w i = algebraMap Γ(X, U) Γ(X, X.basicOpen g) (v i) :=
    ⟨_, fun _ => rfl⟩
  have lie_bracket_eq_zero_of_ne : IsUnit (e.det fun i : ULift.{u} (Fin m) =>
      KaehlerDifferential.D k Γ(X, X.basicOpen g) (w i)) := by
    have h_loc_24996 : (fun i : ULift.{u} (Fin m) =>
        KaehlerDifferential.D k Γ(X, X.basicOpen g) (w i)) =
        fun i : ULift.{u} (Fin m) => KaehlerDifferential.D k Γ(X, X.basicOpen g)
          (algebraMap Γ(X, U) Γ(X, X.basicOpen g) (v i)) := by
      funext i
      rw [hw i]
    rw [h_loc_24996]
    exact he
  have h_loc_18520 : Algebra.FormallySmooth k Γ(X, X.basicOpen g) :=
    formally_smooth_affine_sections k p (X.basicOpen g) h_loc_11180
      (algebra_map_sections_eq k p (X.basicOpen g))
  have hFE := PolynomialGeometry.differential_basis_of_unit_det_1 e w lie_bracket_eq_zero_of_ne
  have hC : ∀ b : k,
      ((MvPolynomial.aeval w :
          MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom)
        (MvPolynomial.C b) = base_to_sections_map_1 k p (X.basicOpen g) b := by
    intro b
    have h1 : (MvPolynomial.aeval w :
        MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)) (MvPolynomial.C b) =
        algebraMap k Γ(X, X.basicOpen g) b := MvPolynomial.aeval_C w b
    exact h1.trans (DFunLike.congr_fun (algebra_map_sections_eq k p (X.basicOpen g)) b)
  have h_loc_5661 : ∀ i : ULift.{u} (Fin m),
      ((MvPolynomial.aeval w :
          MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom)
        (MvPolynomial.X i) = w i := fun i => MvPolynomial.aeval_X w i
  have h_loc_11860 : ((MvPolynomial.aeval w :
      MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom).Etale :=
    polynomial_map_on_constants p h_loc_11180
      ((MvPolynomial.aeval w :
        MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom) hC hFE
  obtain ⟨c', hc'⟩ := polynomial_section_map_ext p h_loc_11180 w
    ((MvPolynomial.aeval w :
      MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] Γ(X, X.basicOpen g)).toRingHom)
    hC h_loc_5661 h_loc_11860
  refine ⟨X.basicOpen g, h_loc_11180, hVU, hxV, c', ?_, ?_, h_loc_5604⟩
  · intro i hi
    exact ((hc' i).trans (hw (ULift.up i))).trans
      (congrArg (algebraMap Γ(X, U) Γ(X, X.basicOpen g))
        (h_ne_zero_1148 (ULift.up i) (fun h => hi (congrArg ULift.down h))))
  · exact ((hc' j).trans (hw (ULift.up j))).trans
      (congrArg (algebraMap Γ(X, U) Γ(X, X.basicOpen g)) h_loc_9170)

theorem boundary_resolution_restrict {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z H : X.IdealSheafData)
    (N : List X.IdealSheafData) (hN : ideal_sheaves_over_field p (H :: N)) (int_109 : boundary_resolution_condition p Z N)
    (h_mem_1333 : H ≤ Z) : boundary_resolution_condition p Z (H :: N) := by
  refine exists_etale_chart_on_support ?_
  intro x hx
  obtain ⟨U, hU, hxU, m, c, scaled_pair_sum, S, m', c', eventually_eq_of_equal_invariants, extend_pair_index, hZU, h_le_936, outside_exceptional_primes, h_arg_13928, h_loc_4552, hj0⟩ :=
    boundary_chart_of_ideal_le p Z H N hN int_109 h_mem_1333 x hx
  obtain ⟨a, ha, j, h_mem_2158, h_arg_10722, h_arg_3514⟩ :=
    chart_boundary_coordinate_assignment p hU hxU c scaled_pair_sum S c' eventually_eq_of_equal_invariants extend_pair_index Z H N hx outside_exceptional_primes hZU h_le_936 h_loc_4552 hj0 h_mem_1333
  have h_loc_17505 : Z.ideal ⟨U, hU⟩ = Ideal.span (c.exists_geometric_bound_of_generators '' (S : Set (Fin m))) :=
    c.ideal_eq_span_coordinates hU Z S hZU
  have h_loc_6394 : H.ideal ⟨U, hU⟩ = Ideal.span ({c'.exists_geometric_bound_of_generators eventually_eq_of_equal_invariants} : Set Γ(X, U)) :=
    coordinate_ideal_sections hU c' H eventually_eq_of_equal_invariants h_le_936
  have h_loc_21733 : ∀ i ∈ S, c.exists_geometric_bound_of_generators i ∈ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal := by
    intro i hi
    refine ideal_le_prime_of_mem_support Z hU hxU hx ?_
    rw [h_loc_17505]
    exact Ideal.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩
  obtain ⟨V, hV, hVU, hxV, c2, h_arg_13174, h_arg_11049, h_arg_4973⟩ :=
    coordinate_subset_at_point p hU c hxU S a j h_mem_2158 h_loc_21733 h_arg_10722
  have h_loc_8743 : c2.exists_geometric_bound_of_generators = Function.update
      (fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (c.exists_geometric_bound_of_generators i)) j
      (∑ i ∈ S, (X.presheaf.map (homOfLE hVU).op).hom (a i) *
        (X.presheaf.map (homOfLE hVU).op).hom (c.exists_geometric_bound_of_generators i)) := by
    funext i
    by_cases hij : i = j
    · rw [Function.update_apply, if_pos hij, hij, h_arg_11049, map_sum]
      exact Finset.sum_congr rfl fun t _ => map_mul _ _ _
    · rw [Function.update_apply, if_neg hij]
      exact h_arg_13174 i hij
  have h_loc_12675 : Ideal.span (c2.exists_geometric_bound_of_generators '' (S : Set (Fin m)))
      = Ideal.span ((fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (c.exists_geometric_bound_of_generators i)) ''
        (S : Set (Fin m))) := by
    rw [h_loc_8743]
    exact span_update_linear_combination
      (fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (c.exists_geometric_bound_of_generators i)) S
      (fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (a i)) j h_mem_2158 h_arg_4973
  have h_loc_10548 : Z.ideal ⟨V, hV⟩ = Ideal.span (c2.exists_geometric_bound_of_generators '' (S : Set (Fin m))) := by
    rw [h_loc_12675, ideal_span_restrict Z hU hV hVU (c.exists_geometric_bound_of_generators '' (S : Set (Fin m))) h_loc_17505,
      Set.image_image]
  have h_loc_21418 : restrict_ideal_sheaf Z V = c2.coordinate_stratum_ideal_1 S :=
    coordinate_ideal_span_restriction hV c2 Z S h_loc_10548
  have h_loc_18692 : H.ideal ⟨V, hV⟩
      = Ideal.span (c2.exists_geometric_bound_of_generators '' ((({j} : Finset (Fin m))) : Set (Fin m))) := by
    rw [Finset.coe_singleton, Set.image_singleton,
      ideal_span_restrict H hU hV hVU ({c'.exists_geometric_bound_of_generators eventually_eq_of_equal_invariants} : Set Γ(X, U)) h_loc_6394,
      Set.image_singleton, ha, ← h_arg_11049]
  have h_loc_10903 : restrict_ideal_sheaf H V = c2.coordinate_stratum_ideal_1 {j} :=
    coordinate_ideal_span_restriction hV c2 H {j} h_loc_18692
  have h_loc_12214 : ∀ (i : ℕ) (hi : i < N.length) (t : Fin m), scaled_pair_sum i = some t →
      restrict_ideal_sheaf (N[i]'hi) V = c2.coordinate_stratum_ideal_1 {t} := by
    intro i hi t hlt
    have integral_polynomial_relation_holds : t ≠ j := by
      intro hcon
      exact h_arg_3514 i hi (by rw [hlt, hcon])
    have h_loc_9715 : restrict_ideal_sheaf (N[i]'hi) U = c.coordinate_stratum_ideal_1 {t} := (outside_exceptional_primes i hi).2 t hlt
    have h_loc_13933 : (N[i]'hi).ideal ⟨U, hU⟩ = Ideal.span ({c.exists_geometric_bound_of_generators t} : Set Γ(X, U)) :=
      coordinate_ideal_sections hU c (N[i]'hi) t h_loc_9715
    have h_loc_15923 : (N[i]'hi).ideal ⟨V, hV⟩
        = Ideal.span (c2.exists_geometric_bound_of_generators '' ((({t} : Finset (Fin m))) : Set (Fin m))) := by
      rw [Finset.coe_singleton, Set.image_singleton, h_arg_13174 t integral_polynomial_relation_holds,
        ideal_span_restrict (N[i]'hi) hU hV hVU ({c.exists_geometric_bound_of_generators t} : Set Γ(X, U)) h_loc_13933,
        Set.image_singleton]
    exact coordinate_ideal_span_restriction hV c2 (N[i]'hi) {t} h_loc_15923
  have h_loc_5680 : ∀ (i : ℕ) (hi : i < N.length), scaled_pair_sum i = none →
      restrict_ideal_sheaf (N[i]'hi) V = ⊤ := by
    intro i hi hn
    exact restrict_eq_top_of_le (N[i]'hi) hVU ((outside_exceptional_primes i hi).1 hn)
  obtain ⟨h_arg_12001, h_le_8807, h_arg_4176⟩ :
      ∃ padic_value_prime_zpow : ℕ → Option (Fin m), padic_value_prime_zpow 0 = some j ∧ ∀ i : ℕ, padic_value_prime_zpow (i + 1) = scaled_pair_sum i :=
    ⟨fun i => if i = 0 then some j else scaled_pair_sum (i - 1), by simp, fun i => by simp⟩
  refine ⟨V, hxV, m, c2, h_arg_12001, S, ?_, ?_, ?_, h_loc_21418⟩
  · intro i hi i' hi' t h1 h2
    rcases i with _ | ist_101
    · rcases i' with _ | h_loc_7965
      · rfl
      · exfalso
        rw [h_le_8807] at h1
        rw [h_arg_4176 h_loc_7965] at h2
        have hb : h_loc_7965 < N.length := by
          simp only [List.length_cons] at hi'
          omega
        exact h_arg_3514 h_loc_7965 hb (h2.trans h1.symm)
    · rcases i' with _ | h_loc_7965
      · exfalso
        rw [h_le_8807] at h2
        rw [h_arg_4176 ist_101] at h1
        have hb : ist_101 < N.length := by
          simp only [List.length_cons] at hi
          omega
        exact h_arg_3514 ist_101 hb (h1.trans h2.symm)
      · rw [h_arg_4176 ist_101] at h1
        rw [h_arg_4176 h_loc_7965] at h2
        have hb1 : ist_101 < N.length := by
          simp only [List.length_cons] at hi
          omega
        have hb2 : h_loc_7965 < N.length := by
          simp only [List.length_cons] at hi'
          omega
        have hee := h_arg_13928 ist_101 h_loc_7965 hb1 hb2 t h1 h2
        omega
  · intro i hi hn
    rcases i with _ | ist_101
    · rw [h_le_8807] at hn
      exact absurd hn (Option.some_ne_none j)
    · rw [h_arg_4176 ist_101] at hn
      have hb : ist_101 < N.length := by
        simp only [List.length_cons] at hi
        omega
      exact h_loc_5680 ist_101 hb hn
  · intro i hi t hs
    rcases i with _ | ist_101
    · rw [h_le_8807] at hs
      have integral_polynomial_relation_holds : t = j := (Option.some.inj hs).symm
      subst integral_polynomial_relation_holds
      exact h_loc_10903
    · rw [h_arg_4176 ist_101] at hs
      have hb : ist_101 < N.length := by
        simp only [List.length_cons] at hi
        omega
      exact h_loc_12214 ist_101 hb t hs

end SchemeGeometry_7
