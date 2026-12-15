import P.VanishingIdealCoordinateRelation_M81012
import P.AffineChartFactorization_M99315

noncomputable section

open CategoryTheory AlgebraicGeometry w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.IdealLocus

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}} {Y : ProjectiveImageCriterion k K}

theorem spec_map_inclusion_comp {A C B : Subalgebra k K} (hAC : A ≤ C) (hCB : C ≤ B) :
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hCB).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hAC).toRingHom) =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hAC.trans hCB)).toRingHom) := by
  rw [← Spec.map_comp]
  rfl

theorem ideal_sheaf_open_cover_criterion {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemeGeometry_7.ideal_morphism_condition π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X) (hopen : ∀ b, IsOpenImmersion (ι b))
    (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.exists_chart_for_parameter_fiber b).val.toRingHom) ≫ ι b = η)
    (h_loc_8341 : ∀ b c (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.exists_chart_for_parameter_fiber b) ∉ q.asIdeal)
    (G : CompatiblePairingCone Y) (hG : ∀ b, chart_vanishing_ideal_1 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j j' : Fin (G.lifted_constraint_subspace.M + 1)) (q : PrimeSpectrum (G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j)) :
    (∃ q', (blowup_chart_coordinate_1 hπ ι G hG j').base q' = (blowup_chart_coordinate_1 hπ ι G hG j).base q) ↔
      (⟨G.lifted_constraint_subspace.x j' / G.lifted_constraint_subspace.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ : G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j) ∉
        q.asIdeal := by
  have exc_101 : G.lifted_constraint_subspace.x j' / G.lifted_constraint_subspace.x j ≠ 0 := div_ne_zero (G.lifted_constraint_subspace.x_ne j') (G.lifted_constraint_subspace.x_ne j)
  constructor
  · rintro ⟨q', hq'⟩
    have := ideal_morphism_chart_criterion hπ ι hopen G hG j'
    let O := (blowup_chart_coordinate_1 hπ ι G hG j) ⁻¹ᵁ (blowup_chart_coordinate_1 hπ ι G hG j').opensRange
    have h_mem_2459 : q ∈ O := ⟨q', hq'⟩
    obtain ⟨_, ⟨s, rfl⟩, hqs, h_loc_7349⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (u := (O : Set (Spec (CommRingCat.of (G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j))))) h_mem_2459 O.2
    have hs : s ∉ q.asIdeal := hqs
    have hs0 : (s : K) ≠ 0 := fun h0 =>
      hs (by rw [show s = 0 from Subtype.ext h0]; exact q.asIdeal.zero_mem)
    let B : Subalgebra k K := G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j ⊔ Algebra.adjoin k {(s : K)⁻¹}
    have h_le_4432 : G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j ≤ B := le_sup_left
    have h_mem_1493 : (s : K)⁻¹ ∈ B := le_sup_right (a := G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j) (Algebra.subset_adjoin rfl)
    have hunit : ∀ P : PrimeSpectrum B, Subalgebra.inclusion h_le_4432 s ∉ P.asIdeal := by
      intro P hP
      apply P.isPrime.ne_top
      refine Ideal.eq_top_of_isUnit_mem _ hP
        (isUnit_iff_exists_inv.mpr ⟨⟨_, h_mem_1493⟩, Subtype.ext ?_⟩)
      simp only [Subalgebra.coe_inclusion, MulMemClass.coe_mul, OneMemClass.coe_one]
      exact mul_inv_cancel₀ hs0
    let h := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_4432).toRingHom) ≫
      blowup_chart_coordinate_1 hπ ι G hG j
    have hh : Spec.map (CommRingCat.ofHom B.val.toRingHom) ≫ h =
        Spec.map (CommRingCat.ofHom (G.lifted_constraint_subspace.exists_chart_for_parameter_fiber 0).val.toRingHom) ≫
          blowup_chart_coordinate_1 hπ ι G hG 0 := by
      rw [← Category.assoc, ← Spec.map_comp]
      exact ideal_morphism_chart_compatibility hπ ι η hη G hG j
    have hr : ∀ Q, ∃ q'', (blowup_chart_coordinate_1 hπ ι G hG j').base q'' = h.base Q := by
      intro Q
      have hP : PrimeSpectrum.comap (Subalgebra.inclusion h_le_4432).toRingHom Q ∈
          (O : Set (Spec (CommRingCat.of (G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j)))) := h_loc_7349 (hunit Q)
      obtain ⟨q'', hq''⟩ := hP
      exact ⟨q'', hq''⟩
    obtain ⟨hAB, -⟩ := generic_point_factorization (A := G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j') (B := B)
      (blowup_chart_coordinate_1 hπ ι G hG j') _ (ideal_morphism_chart_compatibility hπ ι η hη G hG j') h hh hr
    have h_loc_3363 : (G.lifted_constraint_subspace.x j' / G.lifted_constraint_subspace.x j)⁻¹ ∈ B := by
      rw [inv_div]
      exact hAB (Algebra.subset_adjoin ⟨j, rfl⟩)
    obtain ⟨Q, hQ⟩ := exists_prime_comap h_le_4432 s h_mem_1493 (exists_pow_mul_mem_of_adjoin_inv _ s) q hs
    intro ht
    have h_loc_8926 : Subalgebra.inclusion h_le_4432
        (⟨G.lifted_constraint_subspace.x j' / G.lifted_constraint_subspace.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ : G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j) ∈
          Q.asIdeal := by
      have hmem : (⟨G.lifted_constraint_subspace.x j' / G.lifted_constraint_subspace.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ :
          G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j) ∈ Q.asIdeal.comap (Subalgebra.inclusion h_le_4432).toRingHom := hQ ▸ ht
      exact hmem
    apply Q.isPrime.ne_top
    refine Ideal.eq_top_of_isUnit_mem _ h_loc_8926
      (isUnit_iff_exists_inv.mpr ⟨⟨_, h_loc_3363⟩, Subtype.ext ?_⟩)
    simp only [Subalgebra.coe_inclusion, MulMemClass.coe_mul, OneMemClass.coe_one]
    exact mul_inv_cancel₀ exc_101
  · intro ht
    have := hopen (G.ambient_index j)
    let B : Subalgebra k K := G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j ⊔ G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j'
    have h_le_4432 : G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j ≤ B := le_sup_left
    have h_le_6866 : G.lifted_constraint_subspace.exists_chart_for_parameter_fiber j' ≤ B := le_sup_right
    have h_loc_3363 : (G.lifted_constraint_subspace.x j' / G.lifted_constraint_subspace.x j)⁻¹ ∈ B := by
      rw [inv_div]
      exact h_le_6866 (Algebra.subset_adjoin ⟨j, rfl⟩)
    obtain ⟨Q, hQ⟩ := exists_prime_comap h_le_4432
      ⟨G.lifted_constraint_subspace.x j' / G.lifted_constraint_subspace.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ h_loc_3363
      (exists_pow_ratio_mul_mem_chart G.lifted_constraint_subspace j j') q ht
    have h_le_2527 : Y.exists_chart_for_parameter_fiber (G.ambient_index j) ≤ B := (G.ambient_fibre_le_lifted_fibre j).trans h_le_4432
    have h_le_1645 : Y.exists_chart_for_parameter_fiber (G.ambient_index j') ≤ B := (G.ambient_fibre_le_lifted_fibre j').trans h_le_6866
    have h_loc_22259 : Y.exists_chart_for_parameter_fiber (G.ambient_index j) ⊔ Y.exists_chart_for_parameter_fiber (G.ambient_index j') ≤ B := sup_le h_le_2527 h_le_1645
    have h_loc_21380 : SchemeGeometry_7.ideal_sheaf_condition_3 (J.comap
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_2527).toRingHom) ≫
          ι (G.ambient_index j))) := by
      refine chart_generator_localization J (ι (G.ambient_index j)) (G.a (G.ambient_index j)) (hG _) _
        (G.lifted_constraint_index j) ?_ ?_
      · intro h0
        apply G.modular_entry_ne_zero (G.ambient_index j) (G.lifted_constraint_index j)
        have := congrArg Subtype.val h0
        simpa using this
      · intro m
        refine ⟨⟨G.g m / G.g (G.lifted_constraint_index j), h_le_4432 (G.mapped_coordinate_mem_chart j m)⟩, Subtype.ext ?_⟩
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_inclusion,
          MulMemClass.coe_mul]
        rw [mul_comm]
        exact (G.coordinate_mul_eval_eq_eval _ _ _).symm
    have e₁ : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_4432).toRingHom) ≫
        blowup_chart_coordinate_1 hπ ι G hG j) ≫ π =
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_2527).toRingHom) ≫
            ι (G.ambient_index j) := by
      rw [Category.assoc, vanishing_ideal_coordinate_relation, parameter_chart_morphism, ← Category.assoc,
        spec_map_inclusion_comp]
    have e₂ : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_6866).toRingHom) ≫
        blowup_chart_coordinate_1 hπ ι G hG j') ≫ π =
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_2527).toRingHom) ≫
            ι (G.ambient_index j) := by
      rw [Category.assoc, vanishing_ideal_coordinate_relation, parameter_chart_morphism, ← Category.assoc,
        spec_map_inclusion_comp,
        ← spec_map_inclusion_comp (le_sup_right : Y.exists_chart_for_parameter_fiber (G.ambient_index j') ≤
          Y.exists_chart_for_parameter_fiber (G.ambient_index j) ⊔ Y.exists_chart_for_parameter_fiber (G.ambient_index j')) h_loc_22259, Category.assoc,
        ← affine_chart_factorization ι hopen η hη h_loc_8341, ← Category.assoc, spec_map_inclusion_comp]
    have h_loc_5482 := extension_hom_ext hπ h_loc_21380 e₁ e₂
    refine ⟨(Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_6866).toRingHom)).base Q, ?_⟩
    have hq : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_4432).toRingHom)).base Q = q :=
      PrimeSpectrum.ext hQ
    rw [← hq]
    exact (congrArg (fun f => f.base Q) h_loc_5482).symm

end w_arith.Hyperbolic_1.IdealLocus
