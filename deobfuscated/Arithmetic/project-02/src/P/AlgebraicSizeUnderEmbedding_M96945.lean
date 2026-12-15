module
public import P.RationalEvalOfProjectiveValuation_M45519
public import P.AevalSumVariables_M32233
public import P.AlgebraicIndependentIffRat_M57073
public import P.ExistsScalarPreimage_M69894
public import P.BoundedQuotientAlgebraicSize_M56819
public import P.ExistsSumMulOfMemGen_M66818

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.V.EffectiveForm_1 HomogeneousCoefficientSystem

namespace finite_place_condition_of_bounded_valuations

private theorem algebraic_size_under_embedding {τ K : Type} [CommRing K] {e : ℕ} {x : K} (y : τ → K)
    (h : Exceptional_1 e fun _ : Unit => x) : Alg_102 e y x := by
  obtain ⟨p, hp, hb, hz⟩ := h
  refine ⟨rename (fun _ : Unit => (none : Option τ)) p, fun h0 => hp ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h0, map_zero])
  · rw [aeval_rename]
    exact hz

private theorem exceptional_const_of_alg_size {τ Ω : Type} [Field Ω] [CharZero Ω] {y : τ → Ω}
    (hy : AlgebraicIndependent ℚ y) {e : ℕ} {x : Ω} (hx : Alg_102 e y x) (halg : IsAlgebraic ℚ x)
        :
    Exceptional_1 e fun _ : Unit => x := by
  obtain ⟨p, hp, hb, hz⟩ := GeneratedCotangent_1.EffectiveForm_1.IntermediateFieldPolynomials.exists_bounded_annihilating_polynomial hy hx halg
  exact ⟨p, hp, hb, hz⟩

private theorem is_algebraic_map_constant (S : SmoothHomogeneousPresentation) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.E
    Ω] (e : S.E) :
    IsAlgebraic ℚ (algebraMap S.E Ω e) := by
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  exact (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
theorem field_point_growth_bound {G G' : ℕ → ℕ} (hG : Num_100 G) (hT : GrowthDualityHypotheses G) (h_loc_23519 : growth_duality_valuation_comparison
    G G')
    (submodule_integrality : has_bounded_valuations G) (h_ne_zero_522 : is_finite_valuation G) (S : SmoothHomogeneousPresentation) {g : ℕ} {θ : S.k} (hA : S.number_field_parameter_condition g θ)
        {n : ℕ}
    {u : S.G.FieldValuedPoint S.E} {y : Fin (S.r + 1) → S.E} {b : Fin (S.r + 1)} (hn : n ≠ 0) (hng : n ≤ g)
        (h_loc_6260 : n • u = 0)
    (huy : u.BaseChangeCompatibility y) (hyb : y b = 1) (l : Fin (S.r + 1)) : Exceptional_1 (G' g) fun _ : Unit => y l :=
        by
  classical
  have hS := hA.1
  have hR : Pol_100.is_adapted_family G := hT.1.2.1
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have h_loc_21209 : S.r + 1 ≤ g := by obtain ⟨_, hD, -⟩ := hS; exact hD.2.2.2.1
  have hx : S.ω.projective_chart_condition_1 b y := ⟨hA.2.1 b, hyb, fun i => huy.polynomial_window_estimate S.homogeneous i⟩
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, h_le_6811, hξ, -, hbasis, hsize, hspec, h_loc_3318⟩ :=
    growth_duality_local_valuation_bound.sized_polynomial_coordinate_bound hG h_loc_23519 S hS
      (σ := (Empty.elim : Empty → MvPolynomial (Fin (S.r + 1)) S.k))
      (fun i => i.elim) hx (fun i => i.elim) le_rfl
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  have hS' : S.homogeneous_chart_data m θ := hS.mono hgm
  have hy : AlgebraicIndependent ℚ fun t : T => ξ t := (S.algebraic_independent_iff_rat _).1 hbasis.1
  have h_le_4552 : m ≤ G m := (hG.weight_lt_of_boundary_bound m).le
  obtain ⟨P, hP⟩ : ∃ P : S.G.FieldValuedPoint Ω, P.BaseChangeCompatibility ξ :=
    FieldValuedPoint.exists_point_of_homogeneous_zero (ω := S.ω) S.homogeneous hξ.2.2 ⟨b, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have h_loc_25005 : T.card ≤ m := (T.card_le_univ.trans (by simp)).trans (h_loc_21209.trans hgm)
  obtain ⟨o₁, z, -, h_arg_8813, hzs⟩ := submodule_integrality S m θ hS' Ω T (fun t : T => ξ t) 0 (fun _ => P) (fun _ => ξ)
    (fun _ => (n : ℤ)) (by simpa using h_loc_25005)
    hbasis.1 (fun _ => ⟨hP, by simp only [Int.natAbs_natCast]; omega, hsize⟩)
  rw [Fin.sum_univ_one, natCast_zsmul] at h_arg_8813
  obtain ⟨o₂, c, hc, hc0, hcs⟩ := S.chart_pair_size_bound hR hS' hy hP hP hsize hsize
  rw [sub_self] at hc0
  obtain ⟨e, he⟩ := exists_coordinates_of_normalized_tuple S hc0 hc.2.1
  have : IsEmpty (∅ : Finset (Fin (S.r + 1))) := ⟨fun t => Finset.notMem_empty _ t.2⟩
  have h_loc_17504 : S.field_point_coordinate_condition_1 (G m) (0 : S.G.FieldValuedPoint Ω) o₂ c ∅ := by
    refine ⟨hc, hc0, algebraicIndependent_empty_type, fun l => algebraic_size_under_embedding _ ?_⟩
    refine exceptional_const_of_alg_size hy (hcs l) ?_
    rw [← he l]
    exact is_algebraic_map_constant S (e l)
  have h_le_4474 : G (G m) ≤ G^[50] m := hG.iterate_le_size_add_mul (i := 2) (by norm_num) le_rfl
  have hgen : projective_valuation_matrix_condition (G (G m)) ξ T y := by
    refine projective_condition_of_nonvanishing hspec hbasis.1 fun H hH eva_108 => ?_
    have h := h_loc_3318 (rename some H) ((hH.rename _).mono h_le_4474) (by rw [aeval_rename]; exact eva_108)
    rwa [aeval_rename] at h
  obtain ⟨q, hq, hq'⟩ := base_change_polynomial_coordinates S hspec (a := X) (P := P) (p := u) (by simpa using hP)
    (by simpa using huy) n
  have hloc : n • u ∈ S.binary_witt_polynomials (0 : S.G.FieldValuedPoint Ω) := by rw [h_loc_6260]; exact zero_mem_binary_witt_polynomials S
  have hcard : Fintype.card (Fin (S.r + 1)) ≤ G m := by simp only [Fintype.card_fin]; omega
  have h0 := h_ne_zero_522 S (G m) Ω Ω (0 : S.G.FieldValuedPoint Ω) o₂ c ∅ (by omega) h_loc_17504 (Fin (S.r + 1)) ξ T y hcard
    hbasis.1
    hgen (n • P) (n • u) q z hq hq' h_arg_8813 hzs hloc
  have h_le_6114 : n • P = 0 := eq_zero_of_specializes_zero S h0
  have halg := torsion_point_bound_of_szpiro S hP hξ hn h_le_6114 l
  obtain ⟨t, ht⟩ : ∃ t, algebraMap S.E Ω t = ξ l :=
    RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one S.E (ξ l)
    (IsAlgClosed.degree_eq_one_of_irreducible S.E (minpoly.irreducible halg.isIntegral)))
  have field_condition_of_dehomogenization_1 : y l = t := by
    have h := hspec (X l - C t) (by rw [map_sub, aeval_X, aeval_C, ht, sub_self])
    rwa [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
  obtain ⟨p, hp, hpb, hpz⟩ :=
    exceptional_const_of_alg_size hy (hsize l) (by rw [← ht]; exact is_algebraic_map_constant S t)
  refine ⟨p, hp, hpb.mono ((hG.le_iterate_of_growth 50 m).trans h_le_6811), ?_⟩
  rw [field_condition_of_dehomogenization_1]
  apply (algebraMap S.E Ω).injective
  rw [map_zero, ← hpz, ← ht, ← aeval_algebraMap_apply]
  rfl

end finite_place_condition_of_bounded_valuations

open finite_place_condition_of_bounded_valuations in
theorem local_integrality_1 : finite_place_condition_of_bounded_valuations := by
  intro G G' G'' blo_104 hJ' hT h_loc_23519 submodule_integrality h_ne_zero_522 S g θ hA
  have hG' : Num_100 G' := hJ'.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨V, hVc, hV⟩ := exists_finset_exceptional_scalars hG' (G' g) S.E
  have h3 : G'^[3] g ≤ G'' g := by
    have h1 : 3 ≤ G'^[99] g :=
      le_trans (by norm_num) ((hG'.thousand_le_majorant g).trans (hG'.iterate_le_size_add_mul (by norm_num) le_rfl))
    exact (hG'.iterate_le_jump_2 h1).trans (by simpa using hJ'.2 g)
  have h1 : G' g ≤ G'' g := (hG'.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl).trans h3
  refine ⟨V, ⟨hVc.trans h3, fun t ht => ((hV t).1 ht).mono h1⟩, ?_⟩
  intro n u y b hn hng h_loc_6260 huy hyb l
  exact (hV _).2 (field_point_growth_bound blo_104.1 hT h_loc_23519 submodule_integrality h_ne_zero_522 S hA hn hng h_loc_6260 huy hyb l)

end Corollaries_1.LogCotangent_1
