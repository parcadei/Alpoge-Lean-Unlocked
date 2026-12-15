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

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

private theorem exists_common_localization_denominator {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) (hM : IsLocalization M S) (A B : Ideal R)
    (hA : Submodule.FG A)
    (hAB : Ideal.map (algebraMap R S) A ≤ Ideal.map (algebraMap R S) B) :
    ∃ u : R, u ∈ M ∧ ∀ a ∈ A, u * a ∈ B := by
  classical
  have := hM
  obtain ⟨G, hG⟩ := hA
  have key : ∀ a : R, ∃ u : R, u ∈ M ∧ (a ∈ A → u * a ∈ B) := by
    intro a
    by_cases ha : a ∈ A
    · have h1 : algebraMap R S a ∈ Ideal.map (algebraMap R S) B :=
        hAB (Ideal.mem_map_of_mem _ ha)
      rw [IsLocalization.mem_map_algebraMap_iff (M := M) (S := S)] at h1
      obtain ⟨⟨b, s⟩, h_loc_5482⟩ := h1
      rw [← map_mul] at h_loc_5482
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (M := M) (S := S)).mp h_loc_5482
      refine ⟨(c : R) * (s : R), M.mul_mem c.2 s.2, fun _ => ?_⟩
      have h_loc_14243 : (c : R) * (s : R) * a = (c : R) * (b : R) := by linear_combination hc
      rw [h_loc_14243]
      exact Ideal.mul_mem_left B _ b.2
    · exact ⟨1, M.one_mem, fun hmem => absurd hmem ha⟩
  choose u h_mem_1160 huB using key
  refine ⟨∏ g ∈ G, u g, (Submonoid.prod_mem M fun g _ => h_mem_1160 g), ?_⟩
  intro a ha
  rw [← hG] at ha
  induction ha using Submodule.span_induction with
  | mem z hz =>
      have h_loc_9730 : z ∈ G := Finset.mem_coe.mp hz
      have h_analytic_18 : z ∈ A := by rw [← hG]; exact Submodule.subset_span hz
      rw [← Finset.mul_prod_erase G u h_loc_9730]
      have twisted_real_part_cosine_bound : u z * (∏ g ∈ G.erase z, u g) * z
          = (∏ g ∈ G.erase z, u g) * (u z * z) := by ring
      rw [twisted_real_part_cosine_bound]
      exact Ideal.mul_mem_left B _ (huB z h_analytic_18)
  | zero => rw [mul_zero]; exact B.zero_mem
  | add y z _ _ hy hz => rw [mul_add]; exact B.add_mem hy hz
  | smul c y _ hy =>
      rw [smul_eq_mul, mul_left_comm]
      exact Ideal.mul_mem_left B c hy

private theorem map_le_of_unit_mul {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (w : R) (hw : IsUnit (φ w)) (A B : Ideal R)
    (hAB : ∀ a ∈ A, w * a ∈ B) :
    Ideal.map φ A ≤ Ideal.map φ B := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  obtain ⟨t, ht⟩ := hw.exists_right_inv
  have h1 : φ (w * a) ∈ Ideal.map φ B := Ideal.mem_map_of_mem φ (hAB a ha)
  have h4 : t * φ (w * a) ∈ Ideal.map φ B := Ideal.mul_mem_left _ _ h1
  rw [map_mul, ← mul_assoc, mul_comm t (φ w), ht, one_mul] at h4
  exact Ideal.mem_comap.mpr h4

theorem exists_open_stalk_ideal_eq {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I J : X.IdealSheafData) (x : X) (h : ideal_sheaf_stalk I x = ideal_sheaf_stalk J x) :
    ∃ W : X.Opens, x ∈ W ∧ ∀ y : X, y ∈ W → ideal_sheaf_stalk I y = ideal_sheaf_stalk J y := by
  obtain ⟨U, hxU, hU⟩ := Scheme.exists_affine_open_neighborhood_1 x
  have h_loc_14748 : IsAffineOpen U := hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let h_loc_15082 : Algebra Γ(X, U) ↑(X.presheaf.stalk x) :=
    (X.presheaf.germ U x hxU).hom.toAlgebra
  have halg : (algebraMap Γ(X, U) ↑(X.presheaf.stalk x)) = (X.presheaf.germ U x hxU).hom := rfl
  have hloc : IsLocalization (h_loc_14748.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      ↑(X.presheaf.stalk x) := h_loc_14748.isLocalization_stalk ⟨x, hxU⟩
  have h_loc_22978 : Ideal.map (algebraMap Γ(X, U) ↑(X.presheaf.stalk x)) (I.ideal ⟨U, hU⟩)
      = Ideal.map (algebraMap Γ(X, U) ↑(X.presheaf.stalk x)) (J.ideal ⟨U, hU⟩) := by
    have h1 := stalk_ideal_eq_map_germ I x ⟨U, hU⟩ hxU
    have h2 := stalk_ideal_eq_map_germ J x ⟨U, hU⟩ hxU
    rw [h1, h2] at h
    rw [halg]
    exact h
  obtain ⟨u₁, h_arg_7788, hu₁⟩ := exists_common_localization_denominator _ hloc (I.ideal ⟨U, hU⟩)
    (J.ideal ⟨U, hU⟩) (IsNoetherian.noetherian _) (le_of_eq h_loc_22978)
  obtain ⟨finite_index_system_data, h_arg_7270, hu₂⟩ := exists_common_localization_denominator _ hloc (J.ideal ⟨U, hU⟩)
    (I.ideal ⟨U, hU⟩) (IsNoetherian.noetherian _) (le_of_eq h_loc_22978.symm)
  have hmb : ∀ (z : ↥X) (hz : z ∈ U),
      z ∈ X.basicOpen (u₁ * finite_index_system_data) ↔ IsUnit ((X.presheaf.germ U z hz).hom (u₁ * finite_index_system_data)) := by
    intro z hz
    exact X.mem_basicOpen (u₁ * finite_index_system_data) z hz
  have h_loc_16510 : IsUnit ((X.presheaf.germ U x hxU).hom (u₁ * finite_index_system_data)) := by
    have hmem : u₁ * finite_index_system_data ∈ (h_loc_14748.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl :=
      Submonoid.mul_mem _ h_arg_7788 h_arg_7270
    have bounded_field_representation_one := IsLocalization.map_units
      (M := (h_loc_14748.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl)
      (S := ↑(X.presheaf.stalk x)) ⟨u₁ * finite_index_system_data, hmem⟩
    rw [halg] at bounded_field_representation_one
    exact bounded_field_representation_one
  refine ⟨X.basicOpen (u₁ * finite_index_system_data), (hmb x hxU).mpr h_loc_16510, ?_⟩
  intro y hy
  have hyU : y ∈ U := X.basicOpen_le (u₁ * finite_index_system_data) hy
  have h_loc_24507 : IsUnit ((X.presheaf.germ U y hyU).hom (u₁ * finite_index_system_data)) := (hmb y hyU).mp hy
  have hv1 : ∀ a ∈ I.ideal ⟨U, hU⟩, u₁ * finite_index_system_data * a ∈ J.ideal ⟨U, hU⟩ := by
    intro a ha
    have he : u₁ * finite_index_system_data * a = finite_index_system_data * (u₁ * a) := by ring
    rw [he]
    exact Ideal.mul_mem_left _ _ (hu₁ a ha)
  have polynomial_span_condition_holds : ∀ a ∈ J.ideal ⟨U, hU⟩, u₁ * finite_index_system_data * a ∈ I.ideal ⟨U, hU⟩ := by
    intro a ha
    have he : u₁ * finite_index_system_data * a = u₁ * (finite_index_system_data * a) := by ring
    rw [he]
    exact Ideal.mul_mem_left _ _ (hu₂ a ha)
  rw [stalk_ideal_eq_map_germ I y ⟨U, hU⟩ hyU, stalk_ideal_eq_map_germ J y ⟨U, hU⟩ hyU]
  exact le_antisymm
    (map_le_of_unit_mul (X.presheaf.germ U y hyU).hom (u₁ * finite_index_system_data) h_loc_24507 _ _ hv1)
    (map_le_of_unit_mul (X.presheaf.germ U y hyU).hom (u₁ * finite_index_system_data) h_loc_24507 _ _ polynomial_span_condition_holds)

private theorem not_mem_of_mem_prime_compl {R : Type*} [CommRing R] {m : Ideal R} [m.IsPrime]
    {x : R} (hx : x ∈ m.primeCompl) : x ∉ m := hx

private theorem exists_mul_mem_of_localized_le {R : Type*} [CommRing R] (S : Type*) [CommRing S]
    [Algebra R S] (m : Ideal R) [hmp : m.IsPrime] [IsLocalization m.primeCompl S]
    {A B : Ideal R} (hAB : Ideal.map (algebraMap R S) A ≤ Ideal.map (algebraMap R S) B)
    {a : R} (ha : a ∈ A) : ∃ t : R, t ∉ m ∧ t * a ∈ B := by
  have hmem : algebraMap R S a ∈ Ideal.map (algebraMap R S) B :=
    hAB (Ideal.mem_map_of_mem _ ha)
  obtain ⟨⟨b, s⟩, hbs⟩ := (IsLocalization.mem_map_algebraMap_iff m.primeCompl S).mp hmem
  have h_loc_12078 : algebraMap R S (a * (s : R)) = algebraMap R S (b : R) := by
    rw [map_mul]
    exact hbs
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists m.primeCompl S).mp h_loc_12078
  have nor_101 : (c : R) ∉ m := not_mem_of_mem_prime_compl c.2
  have det_eq_weight_two_minor : (s : R) ∉ m := not_mem_of_mem_prime_compl s.2
  refine ⟨(c : R) * (s : R), ?_, ?_⟩
  · intro hcs
    rcases hmp.mem_or_mem hcs with h1 | h1
    · exact nor_101 h1
    · exact det_eq_weight_two_minor h1
  · have h_loc_5482 : ((c : R) * (s : R)) * a = (c : R) * (b : R) := by
      rw [← hc]
      ring
    rw [h_loc_5482]
    exact Ideal.mul_mem_left _ _ b.2

private theorem ideal_le_of_maximal_local {R : Type*} [CommRing R] {A B : Ideal R}
    (h : ∀ m : Ideal R, m.IsMaximal → ∀ a ∈ A, ∃ t : R, t ∉ m ∧ t * a ∈ B) : A ≤ B := by
  intro a ha
  by_contra hab
  obtain ⟨C, h_mem_1238⟩ : ∃ C : Ideal R, ∀ r : R, r ∈ C ↔ r * a ∈ B := by
    refine ⟨{ carrier := {r : R | r * a ∈ B}
              add_mem' := ?_
              zero_mem' := ?_
              smul_mem' := ?_ }, fun r => Iff.rfl⟩
    · intro x y hx hy
      show (x + y) * a ∈ B
      rw [add_mul]
      exact B.add_mem hx hy
    · show (0 : R) * a ∈ B
      rw [zero_mul]
      exact B.zero_mem
    · intro c x hx
      show (c • x) * a ∈ B
      rw [smul_eq_mul, mul_assoc]
      exact Ideal.mul_mem_left _ _ hx
  have h_ne_38 : C ≠ ⊤ := by
    intro h_ne_70
    have h1 : (1 : R) ∈ C := by
      rw [h_ne_70]
      exact Submodule.mem_top
    have h2 := (h_mem_1238 1).mp h1
    rw [one_mul] at h2
    exact hab h2
  obtain ⟨m, hm, mem_of_coeff_mem⟩ := Ideal.exists_le_maximal C h_ne_38
  obtain ⟨t, htm, h_loc_9423⟩ := h m hm a ha
  exact htm (mem_of_coeff_mem ((h_mem_1238 t).mpr h_loc_9423))

private theorem ideal_le_of_stalk_le {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (W : Y.affineOpens) (h : ∀ x : ↥Y, x ∈ W.1 → ideal_sheaf_stalk A x ≤ ideal_sheaf_stalk B x) :
    A.ideal W ≤ B.ideal W := by
  refine ideal_le_of_maximal_local ?_
  intro m hm a ha
  have hmp : m.IsPrime := hm.isPrime
  set y : PrimeSpectrum Γ(Y, W.1) := ⟨m, hmp⟩ with h_arg_2900
  set x : ↥Y := W.2.fromSpec.base y with h_arg_1444
  have hy : x ∈ W.1 := by
    have hmem : x ∈ Set.range (W.2.fromSpec.base) := ⟨y, rfl⟩
    rw [W.2.range_fromSpec] at hmem
    exact hmem
  let prime_dvd_coeff_of_translate_zero : Algebra Γ(Y, W.1) ↑(Y.presheaf.stalk x) :=
    (Y.presheaf.germ W.1 x hy).hom.toAlgebra
  have hloc : IsLocalization m.primeCompl ↑(Y.presheaf.stalk x) :=
    W.2.isLocalization_stalk' y hy
  refine exists_mul_mem_of_localized_le (↑(Y.presheaf.stalk x)) m ?_ ha
  have halg : (algebraMap Γ(Y, W.1) ↑(Y.presheaf.stalk x))
      = (Y.presheaf.germ W.1 x hy).hom := rfl
  rw [halg, ← stalk_ideal_eq_map_germ A x W hy, ← stalk_ideal_eq_map_germ B x W hy]
  exact h x hy

private theorem ideal_eq_of_stalk_eq {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (W : Y.affineOpens) (h : ∀ x : ↥Y, x ∈ W.1 → ideal_sheaf_stalk A x = ideal_sheaf_stalk B x) :
    A.ideal W = B.ideal W :=
  le_antisymm (ideal_le_of_stalk_le A B W fun x hx => le_of_eq (h x hx))
    (ideal_le_of_stalk_le B A W fun x hx => le_of_eq (h x hx).symm)

theorem restrict_eq_of_stalk_eq {X : Scheme.{u}} (I J : X.IdealSheafData) (U : X.Opens)
    (h : ∀ y : X, y ∈ U → ideal_sheaf_stalk I y = ideal_sheaf_stalk J y) :
    restrict_ideal_sheaf I U = restrict_ideal_sheaf J U := by
  have key : ∀ V : U.toScheme.affineOpens,
      (restrict_ideal_sheaf I U).ideal V = (restrict_ideal_sheaf J U).ideal V := by
    intro V
    have h_loc_20194 : IsAffineOpen (U.ι ''ᵁ V.1) := V.2.image_of_isOpenImmersion U.ι
    have hWU : (U.ι ''ᵁ V.1) ≤ U := by
      intro z hz
      have hz' : z ∈ (fun w => U.ι.base w) '' (↑V.1 : Set U.toScheme) := hz
      obtain ⟨v, -, rfl⟩ := hz'
      exact v.2
    have e : V.1 ≤ U.ι ⁻¹ᵁ (U.ι ''ᵁ V.1) := by
      intro v wed_100
      have h2 : U.ι.base v ∈ (fun w => U.ι.base w) '' (↑V.1 : Set U.toScheme) := ⟨v, wed_100, rfl⟩
      exact h2
    have hIJ : I.ideal ⟨U.ι ''ᵁ V.1, h_loc_20194⟩ = J.ideal ⟨U.ι ''ᵁ V.1, h_loc_20194⟩ := by
      refine ideal_eq_of_stalk_eq I J ⟨U.ι ''ᵁ V.1, h_loc_20194⟩ ?_
      intro z hz
      exact h z (hWU hz)
    show (I.comap U.ι).ideal V = (J.comap U.ι).ideal V
    rw [Scheme.IdealSheafData.comap_ideal_affine I U.ι ⟨U.ι ''ᵁ V.1, h_loc_20194⟩ V e,
      Scheme.IdealSheafData.comap_ideal_affine J U.ι ⟨U.ι ''ᵁ V.1, h_loc_20194⟩ V e, hIJ]
  have h1 : ∀ V : U.toScheme.affineOpens,
      (restrict_ideal_sheaf I U).ideal V ≤ (restrict_ideal_sheaf J U).ideal V := fun V => le_of_eq (key V)
  have h2 : ∀ V : U.toScheme.affineOpens,
      (restrict_ideal_sheaf J U).ideal V ≤ (restrict_ideal_sheaf I U).ideal V := fun V => le_of_eq (key V).symm
  exact le_antisymm h1 h2

theorem exists_open_stalk_and_restriction_eq {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I J : X.IdealSheafData) (x : X) (h : ideal_sheaf_stalk I x = ideal_sheaf_stalk J x) :
    ∃ W : X.Opens, x ∈ W ∧ (∀ y : X, y ∈ W → ideal_sheaf_stalk I y = ideal_sheaf_stalk J y) ∧
      restrict_ideal_sheaf I W = restrict_ideal_sheaf J W := by
  obtain ⟨W, hxW, hW⟩ := exists_open_stalk_ideal_eq I J x h
  exact ⟨W, hxW, hW, restrict_eq_of_stalk_eq I J W hW⟩

end SchemeGeometry_7
