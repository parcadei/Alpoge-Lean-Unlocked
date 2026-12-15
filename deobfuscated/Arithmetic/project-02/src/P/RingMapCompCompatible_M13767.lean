import P.LaurentSeriesSmulEqMul_M45309
import P.ModelLiftingPrinciples_M95348

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.germ_derivation_compatibility

open Genus_1.PowerSeriesIntegralModel
open Genus_1.PowerSeriesIntegralModel Set Cone Genus_1
open scoped LaurentSeries

namespace evaluation_eq_of_intertwining

open Filter Topology Metric

theorem ring_map_comp_compatible {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}
    (C : Genus_1.FixedPairDecomposition R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [Genus_1.FixedPairDecomposition.map, Genus_1.FixedPairDecomposition.mk.injEq, true_and]
  funext j
  ext n
  simp

theorem coordinate_factor_map {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : CyclicInvariantDivisor R g n)
    (ρ : R →+* R') (p : sta_100 n) : (M.map ρ).eval2_pderiv_sum_smul_map p = ρ (M.eval2_pderiv_sum_smul_map p) := by
  rcases p with p | q <;> rfl

theorem is_unit_nat_cast_subalgebra {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ)
    (hn : n ≠ 0) : IsUnit (n : S.toSubring) := by
  have hK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hmem : (n : K)⁻¹ ∈ S.toSubring := by
    rw [Subalgebra.mem_toSubring]
    have h : (n : K)⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
    rw [h]
    exact S.algebraMap_mem _
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  simp [hK]

theorem is_unit_nat_of_small {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ)
    (hn : n ≠ 0) : IsUnit (n : S) := by
  have h := (Ne.isUnit (Nat.cast_ne_zero.2 hn : (n : ℚ) ≠ 0)).map (algebraMap ℚ S)
  simpa using h

theorem eventually_eq_of_germ_eq {f h : ℂ → ℂ}
    (H : (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = (h : Germ (𝓝[≠] (0 : ℂ)) ℂ)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t = h t :=
  Filter.Germ.coe_eq.1 H

theorem exists_punctured_ball_of_eventually {p : ℂ → Prop} (H : ∀ᶠ t in 𝓝[≠] (0 : ℂ), p t) :
    ∃ r > (0 : ℝ), ∀ t ∈ ball (0 : ℂ) r \ {0}, p t := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 H)
  exact ⟨r, hr, fun t ht => h t ht.1 ht.2⟩

theorem ring_hom_ext_of_adjoin_eq_top {R B : Type} [CommRing R] [Algebra ℚ R] [CommRing B] [Algebra ℚ B]
    {t : Set R} (ht : Algebra.adjoin ℚ t = ⊤) (φ₁ φ₂ : R →+* B) (h : ∀ a ∈ t, φ₁ a = φ₂ a) :
    φ₁ = φ₂ := by
  have H := AlgHom.ext_of_adjoin_eq_top ht (φ₁ := φ₁.toRatAlgHom) (φ₂ := φ₂.toRatAlgHom) h
  ext x
  exact DFunLike.congr_fun H x

theorem complex_transform_of_embeddings (G : PuncturedGermField) {R S : Type} [CommRing R] [CommRing S]
    (t : Finset R) (h_loc_16305 : R →+* S) (ιS : S →+* G.K) (E : ℂ → S →+* ℂ) (ρ : ℂ → R →+* ℂ) (N : ℕ)
    (complex_transform : S) (hE : ∀ a, G.ι (ιS a) = (fun s => E s a : ℂ → ℂ))
    (h_loc_3500 : ∀ a, G.ι (ιS (h_loc_16305 a)) = (fun s => ρ (s ^ N) a : ℂ → ℂ))
    (hs : G.ι (ιS complex_transform) = (id : ℂ → ℂ)) :
    ∃ r > (0 : ℝ), ∀ u ∈ ball (0 : ℂ) r \ {0},
      (∀ a ∈ t, E u (h_loc_16305 a) = ρ (u ^ N) a) ∧ E u complex_transform = u := by
  refine exists_punctured_ball_of_eventually (Filter.Eventually.and
    ((Filter.eventually_all_finset t).2 fun a _ => ?_) ?_)
  · refine eventually_eq_of_germ_eq ?_
    rw [← hE (h_loc_16305 a)]
    exact h_loc_3500 a
  · refine eventually_eq_of_germ_eq ?_
    rw [← hE complex_transform]
    exact hs

end evaluation_eq_of_intertwining

theorem evaluation_eq_of_intertwining : basic_bound_condition := by
  intro algebraic_coordinates_of_basis G g n N e R _ _ _ M ρ ρ' D Φ hg hN hM h_loc_3500 hD h_exists_127 hiso
  classical
  have cells := algebraic_coordinates_of_basis.cells
  have ValuationDegreeRules := algebraic_coordinates_of_basis.finite_valuation_data
  have local_basis_condition := cells.specializes_to_endomorphism_polynomial.core_identity_2
  have product_locus_dimension_bound_1 := cells.specializes_to_endomorphism_polynomial.generate
  have intermediate_field_matrix_condition_8 := cells.specializes_to_endomorphism_polynomial.submodule_eq_2
  have h_loc_18716 : small g ≠ 0 := Nat.factorial_ne_zero _
  have h_loc_18421 := (local_basis_condition G.O g D.toFixedPairDecomposition hD.1).2.2.2.2.2.1 G.K G.O.subtype
  have h_loc_7527 : (D.toFixedPairDecomposition.map G.O.subtype).theta_value_entry_nonvanishing := h_loc_18421.1
  have h_loc_4957 : (D.toFixedPairDecomposition.map G.O.subtype).RelatedMatrixImages := h_loc_18421.2.2.1 h_exists_127
  have h_loc_7959 : (M.toFixedPairDecomposition.map ρ').theta_value_entry_nonvanishing := ((local_basis_condition R g M.toFixedPairDecomposition hM.1).2.2.2.2.2.1 G.K ρ').1
  obtain ⟨T, hT⟩ := algebraic_coordinates_of_basis.compatibility_condition_10 G.K g (M.toFixedPairDecomposition.map ρ') (D.toFixedPairDecomposition.map G.O.subtype)
    (G.s ^ e) Φ hg hiso.1 h_loc_4957.1
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℚ R).FG)
  let extra : Finset G.K := T ∪ {(G.s : G.K), ((G.s⁻¹ : G.Kˣ) : G.K)} ∪
    (Genus_1.bounded_standard_monomials g).image (fun p => ((D.c p.1 p.2 : G.O) : G.K))
  let S : Subalgebra ℚ G.K := (⊤ : Subalgebra ℚ R).map ρ'.toRatAlgHom ⊔
    Algebra.adjoin ℚ (extra : Set G.K)
  have h_loc_5273 : S.FG := (Subalgebra.FG.map _ ⟨t, ht⟩).sup (Subalgebra.fg_adjoin_finset _)
  have h_mem_1920 : ∀ a, ρ' a ∈ S := fun a =>
    (le_sup_left : _ ≤ S) (Subalgebra.mem_map.2 ⟨a, Algebra.mem_top, rfl⟩)
  have hex : ∀ x ∈ extra, x ∈ S := fun x hx =>
    (le_sup_right : _ ≤ S) (Algebra.subset_adjoin (Finset.mem_coe.2 hx))
  have hsS : (G.s : G.K) ∈ S := hex _ (by simp [extra])
  have h_loc_20718 : ((G.s⁻¹ : G.Kˣ) : G.K) ∈ S := hex _ (by simp [extra])
  let ιS : S →+* G.K := (S.val : S →+* G.K)
  have h_inj_90 : Function.Injective ιS := Subtype.val_injective
  let h_loc_16305 : R →+* S := ρ'.codRestrict S h_mem_1920
  have h_loc_2492 : ιS.comp h_loc_16305 = ρ' := by ext x; rfl
  let complex_transform : Sˣ := ⟨⟨G.s, hsS⟩, ⟨_, h_loc_20718⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  let μ₀ : Sˣ := complex_transform ^ e
  have h_loc_13615 : Units.map (ιS : S →* G.K) complex_transform = G.s := Units.ext rfl
  have hμ₀ : ιS (μ₀ : S) = ((G.s ^ e : G.Kˣ) : G.K) := by
    rw [← h_loc_13615, ← map_zpow]
    rfl
  let C₀ : Genus_1.FixedPairDecomposition S g := M.toFixedPairDecomposition.map h_loc_16305
  have h_loc_21256 : C₀.theta_value_entry_nonvanishing := ((local_basis_condition R g M.toFixedPairDecomposition hM.1).2.2.2.2.2.1 S h_loc_16305).1
  have h_loc_131 : C₀.map ιS = M.toFixedPairDecomposition.map ρ' := by
    simp only [C₀, evaluation_eq_of_intertwining.ring_map_comp_compatible, h_loc_2492]
  have h_mem_1053 : ∀ j w, (D.toFixedPairDecomposition.map G.O.subtype).c j w ∈ S.toSubring := by
    refine (product_locus_dimension_bound_1 G.K S.toSubring g (D.toFixedPairDecomposition.map G.O.subtype) hg
      (evaluation_eq_of_intertwining.is_unit_nat_cast_subalgebra S _ h_loc_18716) h_loc_7527).2 h_loc_4957 ?_
    intro p hp
    rw [Subalgebra.mem_toSubring]
    exact hex _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, hp, rfl⟩))
  obtain ⟨h_arg_13815, h_arg_11691, h_arg_12450, -, -⟩ :=
    (local_basis_condition G.K g (D.toFixedPairDecomposition.map G.O.subtype) h_loc_7527).2.2.2.2.2.2 S ιS h_inj_90
      (fun j w => ⟨⟨_, h_mem_1053 j w⟩, rfl⟩)
  obtain ⟨Φ₀, h_mem_2415⟩ := hT S ιS C₀ h_arg_13815 μ₀ h_inj_90
    (fun x hx => ⟨⟨x, hex x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))⟩, rfl⟩)
    (evaluation_eq_of_intertwining.is_unit_nat_of_small S _ h_loc_18716) h_loc_21256 h_arg_11691 h_loc_131 h_arg_12450 hμ₀
  obtain ⟨Φ', h_arg_4616, h_arg_10459⟩ := (((intermediate_field_matrix_condition_8 S).2 μ₀).2 Φ₀ h_mem_2415.1).2.2.1 G.K ιS
  have h_loc_14416 : Units.map (ιS : S →* G.K) μ₀ = G.s ^ e := Units.ext hμ₀
  have h_loc_21601 : (M.toFixedPairDecomposition.map ρ').OrderedFamilyIso (D.toFixedPairDecomposition.map G.O.subtype) (G.s ^ e) Φ' := by
    have H := ((local_basis_condition S g C₀ h_loc_21256).2.2.2.2.2.1 G.K ιS).2.2.2.2 h_arg_13815 μ₀ Φ₀ Φ' h_arg_11691 h_mem_2415 h_arg_4616 h_arg_10459
    rw [h_loc_131, h_arg_12450, h_loc_14416] at H
    exact H
  have h_loc_1929 : Φ' = Φ := (cells.finite_integer_condition_3 G.K g (M.toFixedPairDecomposition.map ρ') (G.s ^ e) h_loc_7959).1 _ Φ' Φ hg
    (Nat.cast_ne_zero.2 h_loc_18716) h_loc_21601 hiso.1
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ i, ∃! p' : ℕ → S, valuation_operator_compatibility.DifferentialGenericPoint h_arg_13815 p' ∧
      ∀ j, (h_loc_16305 ∘ M.val i) j = valuation_operator_compatibility.value_1 p' (Φ₀ (C₀.f j)) := by
    intro i
    have hp := (((ValuationDegreeRules R g M.toFixedPairDecomposition hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.1 S h_loc_16305).1
    exact (((ValuationDegreeRules S g C₀ h_loc_21256).2 (h_loc_16305 ∘ M.val i) hp).2.2.2.2.2 h_arg_13815 μ₀ Φ₀ h_arg_11691 h_mem_2415).1
  choose complex_coordinate_components h_loc_17970 _ using exists_ad_nilpotent_eigenvector_of_row_pairings
  let D₀ : CyclicInvariantDivisor S g n := ⟨h_arg_13815, complex_coordinate_components⟩
  have h_ne_126 : ∀ i, ιS ∘ complex_coordinate_components i = G.O.subtype ∘ D.val i := by
    intro i
    have h_loc_21698 := (((ValuationDegreeRules R g M.toFixedPairDecomposition hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.1 G.K ρ').1
    have hU := (((ValuationDegreeRules G.K g (M.toFixedPairDecomposition.map ρ') h_loc_7959).2 (ρ' ∘ M.val i) h_loc_21698).2.2.2.2.2
      (D.toFixedPairDecomposition.map G.O.subtype) (G.s ^ e) Φ h_loc_7527 hiso.1).1
    refine hU.unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · have h := (((ValuationDegreeRules S g h_arg_13815 h_arg_11691).2 (complex_coordinate_components i) (h_loc_17970 i).1).2.2.2.2.1 G.K ιS).1
      rwa [h_arg_12450] at h
    · intro j
      have h1 := (h_loc_17970 i).2 j
      have h2 := (((ValuationDegreeRules S g h_arg_13815 h_arg_11691).2 (complex_coordinate_components i) (h_loc_17970 i).1).2.2.2.2.1 G.K ιS).2 (Φ₀ (C₀.f j))
      rw [← h_loc_1929, ← h_loc_131]
      show ρ' (M.val i j) = valuation_operator_compatibility.value_1 (ιS ∘ complex_coordinate_components i) (Φ' ((C₀.f j).map ιS))
      rw [h_arg_10459, h2, ← h1]
      rfl
    · exact (((ValuationDegreeRules G.O g D.toFixedPairDecomposition hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 G.K G.O.subtype).1
    · exact hiso.2 i
  have h_loc_576 : ∀ p, ((D₀.eval2_pderiv_sum_smul_map p : S) : G.K) = ((D.eval2_pderiv_sum_smul_map p : G.O) : G.K) := by
    intro p
    rcases p with ⟨j, w⟩ | ⟨i, j⟩
    · exact congrArg (fun K => Genus_1.FixedPairDecomposition.c K j w) h_arg_12450
    · exact congrFun (h_ne_126 i) j
  obtain ⟨r₀, hr₀, E, hE⟩ := algebraic_coordinates_of_basis.residue_data_1 G S h_loc_5273
  obtain ⟨r₁, hr₁, hr₁'⟩ := evaluation_eq_of_intertwining.complex_transform_of_embeddings G t h_loc_16305 ιS E ρ N (complex_transform : S)
    (fun a => (hE a).2.1) (fun a => h_loc_3500 a) G.coord
  set r := min r₀ r₁
  have h_loc_24420 : 0 < r := lt_min hr₀ hr₁
  have hball : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 r₀ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have h_le_3400 : ∀ u ∈ Metric.ball (0 : ℂ) r \ {0}, (E u).comp h_loc_16305 = ρ (u ^ N) := by
    intro u hu
    have hu' : u ∈ Metric.ball (0 : ℂ) r₁ \ {0} :=
      ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩
    exact evaluation_eq_of_intertwining.ring_hom_ext_of_adjoin_eq_top ht _ _ fun a ha => (hr₁' u hu').1 a ha
  have hlo_102 : ∀ u ∈ Metric.ball (0 : ℂ) r \ {0}, C₀.map (E u) = M.toFixedPairDecomposition.map (ρ (u ^ N)) := by
    intro u hu
    simp only [C₀, evaluation_eq_of_intertwining.ring_map_comp_compatible, h_le_3400 u hu]
  have finite_family_of_valuation_bound : ∀ u ∈ Metric.ball (0 : ℂ) r \ {0}, E u (complex_transform : S) = u := fun u hu =>
    (hr₁' u ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩).2
  let h_loc_902 := fun u : ℂ => ((intermediate_field_matrix_condition_8 S).2 μ₀).2 Φ₀ h_mem_2415.1 |>.2.2.1 ℂ (E u)
  let M' : ℂ → CyclicInvariantDivisor ℂ g n := fun u => if u = 0 then D.map G.ev else D₀.map (E u)
  let Ψ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩ := fun u => if u = 0 then AlgEquiv.refl else (h_loc_902 u).choose
  have h_loc_11985 : h_arg_13815.card_mul_error_le = D.card_mul_error_le := congrArg Genus_1.FixedPairDecomposition.card_mul_error_le h_arg_12450
  refine ⟨M', ⟨hN, r, h_loc_24420, ?_, ?_, Ψ, ?_, ?_⟩, by simp [M']⟩
  · intro p
    have hmem : (D₀.eval2_pderiv_sum_smul_map p : S).1 ∈ G.O := by rw [h_loc_576]; exact (D.eval2_pderiv_sum_smul_map p).2
    refine (((hE (D₀.eval2_pderiv_sum_smul_map p)).2.2 hmem).mono hball).congr fun u _ => ?_
    by_cases hu : u = 0
    · subst hu
      simp only [M', ↓reduceIte, evaluation_eq_of_intertwining.coordinate_factor_map, Function.update_self]
      exact congrArg G.ev (Subtype.ext (h_loc_576 p).symm)
    · simp only [M', hu, ↓reduceIte, evaluation_eq_of_intertwining.coordinate_factor_map, Function.update_of_ne hu]
  · intro u _
    by_cases hu : u = 0
    · subst hu
      simp only [M', ↓reduceIte]
      refine ⟨trivial, ((local_basis_condition G.O g D.toFixedPairDecomposition hD.1).2.2.2.2.2.1 ℂ G.ev).1, fun i => ?_⟩
      exact (((ValuationDegreeRules G.O g D.toFixedPairDecomposition hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 ℂ G.ev).1
    · simp only [M', hu, ↓reduceIte]
      refine ⟨h_loc_11985, ((local_basis_condition S g h_arg_13815 h_arg_11691).2.2.2.2.2.1 ℂ (E u)).1, fun i => ?_⟩
      exact (((ValuationDegreeRules S g h_arg_13815 h_arg_11691).2 (complex_coordinate_components i) (h_loc_17970 i).1).2.2.2.2.1 ℂ (E u)).1
  · intro j l
    refine ((hE ((Φ₀ (C₀.f j)).coeff l)).1.continuousOn.mono
      (Set.sdiff_subset_sdiff_left hball)).congr fun u hu => ?_
    have hu0 : u ≠ 0 := hu.2
    simp only [Ψ, hu0, ↓reduceIte]
    show ((h_loc_902 u).choose ((M.toFixedPairDecomposition.map (ρ (u ^ N))).f j)).coeff l = _
    rw [← hlo_102 u hu]
    show ((h_loc_902 u).choose ((C₀.f j).map (E u))).coeff l = _
    rw [(h_loc_902 u).choose_spec.2]
    rfl
  · intro u hu
    have hu' : (u : ℂ) ∈ Metric.ball (0 : ℂ) r \ {0} := ⟨mem_ball_zero_iff.2 hu, u.ne_zero⟩
    have hspec := (h_loc_902 u).choose_spec
    have H := ((local_basis_condition S g C₀ h_loc_21256).2.2.2.2.2.1 ℂ (E u)).2.2.2.2 h_arg_13815 μ₀ Φ₀ (h_loc_902 u).choose h_arg_11691 h_mem_2415
      hspec.1 hspec.2
    have com_102 : ∀ i j, ρ ((u : ℂ) ^ N) (M.val i j) =
        valuation_operator_compatibility.value_1 (E u ∘ complex_coordinate_components i) ((h_loc_902 u).choose ((C₀.f j).map (E u))) := by
      intro i j
      have h1 := (h_loc_17970 i).2 j
      have h2 := (((ValuationDegreeRules S g h_arg_13815 h_arg_11691).2 (complex_coordinate_components i) (h_loc_17970 i).1).2.2.2.2.1 ℂ (E u)).2 (Φ₀ (C₀.f j))
      rw [hspec.2, h2, ← h1, ← h_le_3400 u hu']
      rfl
    have h_loc_6669 : Units.map ((E u) : S →* ℂ) μ₀ = u ^ e := by
      have h1 : Units.map ((E u) : S →* ℂ) complex_transform = u := Units.ext (finite_family_of_valuation_bound u hu')
      simp only [μ₀, map_zpow, h1]
    simp only [Ψ, M', u.ne_zero, ↓reduceIte]
    generalize (h_loc_902 u).choose = h_arg_14328 at H com_102 ⊢
    rw [h_loc_6669, hlo_102 u hu'] at H
    refine ⟨H, fun i j => ?_⟩
    show ρ ((u : ℂ) ^ N) (M.val i j) =
      valuation_operator_compatibility.value_1 (E u ∘ complex_coordinate_components i) (h_arg_14328 ((M.toFixedPairDecomposition.map (ρ ((u : ℂ) ^ N))).f j))
    rw [← hlo_102 u hu']
    exact com_102 i j

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.germ_derivation_compatibility
