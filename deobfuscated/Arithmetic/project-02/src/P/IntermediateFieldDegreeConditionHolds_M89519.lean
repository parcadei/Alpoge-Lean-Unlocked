import P.WittCoordinateLift_M05499

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

namespace intermediate_field_degree_condition_holds

theorem map_smul' {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F base_field]
    [Algebra K₀ K] [Algebra base_field K] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F base_field K]
    (c : F) (x : K₀) : algebraMap K₀ K (c • x) = algebraMap F base_field c • algebraMap K₀ K x := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply F K₀ K,
    ← IsScalarTower.algebraMap_apply F base_field K]

theorem linear_independence_under_base_change {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀]
    [Algebra F base_field] [Algebra K₀ K] [Algebra base_field K] [Algebra F K] [IsScalarTower F K₀ K]
    [IsScalarTower F base_field K]
    (hind : ∀ (N : ℕ) (e : Fin N → K₀), LinearIndependent F e →
      LinearIndependent base_field (algebraMap K₀ K ∘ e))
    (S : Submodule F K₀) :
    finrank base_field (Submodule.span base_field (algebraMap K₀ K '' (S : Set K₀))) = finrank F S := by
  by_cases hfin : FiniteDimensional F S
  · let b := Module.finBasis F S
    have hli : LinearIndependent F (S.subtype ∘ b) :=
      b.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
    have hQ := hind _ _ hli
    have heq : Submodule.span base_field (algebraMap K₀ K '' (S : Set K₀)) =
        Submodule.span base_field (Set.range (algebraMap K₀ K ∘ S.subtype ∘ b)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        have hsum := b.sum_repr ⟨x, hx⟩
        have hx' : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : K₀) := by
          conv_lhs => rw [show x = ((⟨x, hx⟩ : S) : K₀) from rfl, ← hsum]
          simp only [Submodule.coe_sum, Submodule.coe_smul]
        rw [hx', map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [map_smul']
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · apply Submodule.span_mono
        rintro _ ⟨i, rfl⟩
        exact ⟨(b i : K₀), (b i).2, rfl⟩
    rw [heq, finrank_span_eq_card hQ, Fintype.card_fin]
  · rw [Module.finrank_of_not_finite hfin]
    by_contra eva_108
    set T := Submodule.span base_field (algebraMap K₀ K '' (S : Set K₀))
    have : FiniteDimensional base_field T := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero eva_108)
    let B := Basis.ofVectorSpace F S
    have : Infinite (Basis.ofVectorSpaceIndex F S) := by
      by_contra hI
      rw [not_infinite_iff_finite] at hI
      exact hfin (Module.Finite.of_basis B)
    let m := finrank base_field T
    let emb : Fin (m + 1) → Basis.ofVectorSpaceIndex F S :=
      fun i => Infinite.natEmbedding _ i
    have h_loc_6245 : Function.Injective emb := fun i j h =>
      Fin.ext ((Infinite.natEmbedding _).injective h)
    have hli : LinearIndependent F (S.subtype ∘ B ∘ emb) :=
      (B.linearIndependent.comp emb h_loc_6245).map' S.subtype (Submodule.ker_subtype S)
    have hQ := hind _ _ hli
    have hmem : ∀ i, (algebraMap K₀ K ∘ S.subtype ∘ B ∘ emb) i ∈ T := fun i =>
      Submodule.subset_span ⟨_, (B (emb i)).2, rfl⟩
    let g : Fin (m + 1) → T := fun i => ⟨_, hmem i⟩
    have hg : LinearIndependent base_field g := by
      apply LinearIndependent.of_comp T.subtype
      exact hQ
    have := hg.fintype_card_le_finrank
    simp [m] at this

end intermediate_field_degree_condition_holds

theorem intermediate_field_degree_condition_holds : iterate_field_degree_condition := by
  intro exists_map_of_projective_relations place_condition_1 exists_galois_extension_of_solution submodule_independence_1 scheme_polynomial_condition tower_1 F _ _ C n z G hG
  obtain ⟨hff, h_loc_17562, -, -⟩ := exists_map_of_projective_relations.differential_membership_iff F C
  obtain ⟨-, ⟨t, ht⟩, hbij⟩ := exists_map_of_projective_relations.valuation_growth_of_transcendental F C.field hff.1
  obtain ⟨d, hdt, -, -, h_loc_6073, -⟩ := place_condition_1 F C t ht.1
  obtain ⟨K, iK, h_arg_14457, h_arg_1672, h_arg_13419, h_arg_13553, h_arg_11972, h_arg_12606, h_arg_6540, t0, t1, t2, matrix_submodule_bound_combined, h_loc_11649, X, height_linear_forms_le, hi, hadj, hx,
    hD0, hD1⟩ := tower_1 F F C.field C.field (RingHom.id _) t d d hff hff (fun a => rfl)
      (by rw [RingHom.coe_id, Set.range_id, IntermediateField.adjoin_univ]) hdt hdt
  clear hD1 hi height_linear_forms_le t2 matrix_submodule_bound_combined
  clear h_arg_6540 h_arg_11972 h_arg_1672
  have hxr : X.x ∈ Set.range (algebraMap C.field K) := ⟨t, hx.symm⟩
  obtain ⟨P, hH, h_ne_zero_173, log_height_rat_cast_le_1, -⟩ := scheme_polynomial_condition F C.field hff K X d hadj hxr hD0 n z G hG
  obtain ⟨-, -, hind⟩ := exists_galois_extension_of_solution F C.field hff K X d hadj hxr hD0
  obtain ⟨hR, hgen, -⟩ := submodule_independence_1 F C.field hff K X d hadj hxr hD0 1
  refine ⟨K, iK, h_arg_14457, h_arg_13419, h_loc_11649, algebraMap C.field K, P, ⟨fun a => ?_, hadj⟩, ?_, hH, h_ne_zero_173, log_height_rat_cast_le_1⟩
  · rw [← IsScalarTower.algebraMap_apply F C.field K, IsScalarTower.algebraMap_apply F base_field K]
  · let L : C.field →ₗ[F] Ω[C.field⁄F] :=
      (LinearMap.toSpanSingleton C.field _ (KaehlerDifferential.D F C.field t)).restrictScalars F
    have hL : Function.Bijective L := hbij t ht
    have hS : {φ | Scheme.EquivariantDomainMap d 1 φ} = ((C.filtered_piece_le_homogeneous_image.comap L : Submodule F C.field) : Set C.field) := by
      ext φ
      simp [L, h_loc_6073]
    rw [← hgen]
    simp only [Nat.cast_one] at hR
    rw [hR, hS, intermediate_field_degree_condition_holds.linear_independence_under_base_change hind,
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective L hL.1 _),
      Submodule.map_comap_eq_of_surjective hL.2]
    rfl

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem
