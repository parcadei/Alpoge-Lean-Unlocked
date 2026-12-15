import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



open CategoryTheory AlgebraicGeometry KaehlerDifferential

namespace arithmetic_geometry_property_2

lemma geometrically_connected_of_integral {X Y : Scheme.{0}} (f : X ⟶ Y) [GeometricallyIntegral f] :
    GeometricallyConnected f :=
  ⟨fun _ _ y _ fst snd h =>
    haveI := GeometricallyIrreducible.geometrically_irreducibleSpace (f := f) y fst snd h
    inferInstance⟩

lemma is_proper_spec_map_rat (F : Type) [Field F] [NumberField F] :
    IsProper (Spec.map (CommRingCat.ofHom (algebraMap ℚ F))) := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℚ F))) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  infer_instance

lemma finite_number_field_ring_homs (F K : Type) [Field F] [NumberField F] [Field K] : Finite (F →+* K) := by
  by_cases hK : CharZero K
  · exact Finite.of_equiv _ (RingHom.equivRatAlgHom F K).symm
  · have : IsEmpty (F →+* K) :=
      ⟨fun φ => hK ((RingHom.charZero_iff (φ.comp (algebraMap ℚ F)).injective).mp inferInstance)⟩
    infer_instance

lemma exists_homogeneous_denominator (F K : Type) [Field F] [NumberField F] [Field K]
    (S : Set (Spec (.of K) ⟶ Spec (.of F))) : S.Finite := by
  have := finite_number_field_ring_homs F K
  refine (Set.finite_range fun φ : F →+* K => Spec.map (CommRingCat.ofHom φ)).subset ?_
  intro t _
  obtain ⟨φ, rfl⟩ := Spec.map_surjective t
  exact ⟨φ.hom, rfl⟩

abbrev theta_coordinate_products {F : Type} [Field F] [NumberField F] (C : SmoothCurve_1 F) (t : C.field)
    (c : C.X → C.field) (eva_108 : D (Base C.hom) C.field t ≠ 0)
    (h_loc_84 : ∀ y, ∃ U e, y ∈ U ∧ regular_differential_on C.hom U (e • D (Base C.hom) C.field t) ∧
      ∀ z ∈ U, is_unit_at z (e / c z)) : SchemeFamilyOverRationals where
  X := C.X
  T := Spec (.of F)
  π := C.hom
  b := Spec.map (CommRingCat.ofHom (algebraMap ℚ F))
  is_proper_spec_map_rat := is_proper_spec_map_rat F
  connected := geometrically_connected_of_integral C.hom
  θ := D (Base C.hom) C.field t
  ne := eva_108
  c := c
  exists_chart_for_parameter_fiber := h_loc_84

end arithmetic_geometry_property_2

theorem arithmetic_geometry_property_2 : uniform_bound_condition_2 := by
  intro _ cf cc sl gen F _ _ C hg
  obtain ⟨t, c, hcan, eva_108, h_loc_84⟩ := cc F C
  let Φ := arithmetic_geometry_property_2.theta_coordinate_products C t c eva_108 h_loc_84
  have h_loc_20504 : kernel_continuity_condition c := fun y => (sl Φ y).2.1
  have hgen : coordinate_pair_condition C.hom c := fun y => by
    obtain ⟨m, hm, s, hs, hu⟩ := cf F C t c hcan hg y
    exact ⟨m, hm, ⊤, s, trivial, fun z _ => hs z, hu⟩
  have : CompactSpace C.X := QuasiCompact.compactSpace_of_compactSpace C.hom
  obtain ⟨m, hm, ν, W, V, η, hcov, hW⟩ := gen C.X (Spec (.of F)) C.hom c (fun _ => ⊤) h_loc_20504 hgen
    (fun _ => trivial)
  classical
  let s : Fin ν → C.field := fun i => if (V i : Set (Spec (.of F))).Nonempty then η i else 0
  refine ⟨Φ, 𝟙 _, 𝟙 _, ν, s, m, hgen, fun K _ C' => arithmetic_geometry_property_2.exists_homogeneous_denominator F K _,
    IsPullback.of_id_fst, hm, fun (y : C.X) => ?_⟩
  have h_mem_2362 : c y ≠ 0 := (hcan.2 y).1
  have hreg : ∀ i, s i / c y ^ m ∈ localRing_1 y := fun i => by
    by_cases h : (V i : Set (Spec (.of F))).Nonempty
    · obtain ⟨p, hp⟩ := h
      have hy : C.hom y ∈ V i := Subsingleton.elim p (C.hom y) ▸ hp
      rw [show s i = η i from ite_eq_left_iff.mpr fun h => (h ⟨p, hp⟩).elim]
      exact (hW i).2.2.2.1 y hy
    · rw [show s i = 0 from ite_eq_right_iff.mpr fun h' => (h h').elim, zero_div]
      exact (localRing_1 y).zero_mem
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov.symm ▸ trivial : y ∈ ⨆ i, W i)
  have h_ne_5 : C.hom y ∈ V i := (hW i).2.1 hi
  have hinv : (c y ^ m)⁻¹ * c y ^ m = 1 := inv_mul_cancel₀ (pow_ne_zero _ h_mem_2362)
  have h1 : (1 : C.field) ∈ localRing_1 y := (localRing_1 y).one_mem
  refine ⟨(c y ^ m)⁻¹, ⟨fun j => ?_, i, ?_⟩, fun _ => ?_, 0, ?_⟩
  · change (c y ^ m)⁻¹ * s j ∈ localRing_1 (X := C.X) y
    rw [mul_comm, ← div_eq_mul_inv]
    exact hreg j
  · have hs : s i = η i := ite_eq_left_iff.mpr fun h => (h ⟨_, h_ne_5⟩).elim
    change is_unit_at (X := C.X) y ((c y ^ m)⁻¹ * s i)
    rw [mul_comm, ← div_eq_mul_inv, hs]
    exact (hW i).2.2.2.2 y hi
  · change (c y ^ m)⁻¹ * c y ^ m * (![1] : Fin 1 → C.field) _ ∈ localRing_1 (X := C.X) y
    simp [hinv]
  · change is_unit_at (X := C.X) y ((c y ^ m)⁻¹ * c y ^ m * (![1] : Fin 1 → C.field) 0)
    simp only [hinv, Matrix.cons_val_zero, mul_one]
    exact ⟨one_ne_zero, h1, by simp⟩

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
