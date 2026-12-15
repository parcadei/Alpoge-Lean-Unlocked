module
public import P.DedekindIntegralityCondition_M09629
import P.ExistsExpandOfLinearCoeffZero_M69170
import P.MapAevalSimpleGenerator_M36901
import P.ValuationRootSpecialization_M11086
import P.ValuationMapEqOneOfEqOne_M93200

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1

private theorem valuation_sub_residue_lt_one {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : poi_100 F K) {f : K} (hf : f ∈ O.1) :
    O.1.valuation (f - algebraMap F K (value_1 O f)) < 1 := by
  have e : value_1 O f = (O.2.2 f hf).choose := by simp [value_1, hf]
  rw [e]
  exact (O.2.2 f hf).choose_spec

private theorem value_eq_of_valuation_sub_lt_one {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : poi_100 F K) {f : K} {c : F} (hf : f ∈ O.1) (h : O.1.valuation (f - algebraMap F K c) < 1) :
    value_1 O f = c := by
  by_contra eva_108
  have e : algebraMap F K (value_1 O f - c) =
      (f - algebraMap F K c) - (f - algebraMap F K (value_1 O f)) := by rw [map_sub]; ring
  have hlt : O.1.valuation (algebraMap F K (value_1 O f - c)) < 1 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h (valuation_sub_residue_lt_one O hf))
  rw [w_arith.tower_pairing_criterion.has_unique_valuation_extension.valuation_map_eq_one_of_eq_one O.2.1 (sub_ne_zero.2 eva_108)]
    at hlt
  exact lt_irrefl _ hlt

private theorem value_eq_zero_of_not_mem {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : poi_100 F K) {f : K} (hf : f ∉ O.1) : value_1 O f = 0 := by
  simp [value_1, hf]

private theorem spec_eq_map_of_value_eq {k F : Type} [Field k] [Field F] (z : FieldValuedPoint k F) (ι : k →+* F)
    (hz : ∀ c, z.val c = ι c) (G : k[X][X]) : spec z G = G.map (mapRingHom ι) := by
  have h1 : ∀ B : k[X], map_polynomial_at_point z B = B.map ι := fun B => by
    ext n
    rw [map_polynomial_at_point, finsetSum_coeff, coeff_map]
    simp only [coeff_monomial, hz]
    rw [Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · rw [notMem_support_iff.mp hn, map_zero]
  ext1 n
  rw [spec, finsetSum_coeff, coeff_map]
  simp only [coeff_monomial, h1]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [notMem_support_iff.mp hn, coe_mapRingHom, Polynomial.map_zero]

private theorem encard_preimage_finset_le {α β : Type} (f : α → β) (T : Finset β) {m : ℕ∞}
    (hm : ∀ b, (f ⁻¹' {b}).encard ≤ m) : (f ⁻¹' (T : Set β)).encard ≤ (T.card : ℕ∞) * m := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert b T hb ih =>
    rw [Finset.coe_insert, Set.insert_eq, Set.preimage_union, Finset.card_insert_of_notMem hb]
    calc (f ⁻¹' {b} ∪ f ⁻¹' (T : Set β)).encard ≤ (f ⁻¹' {b}).encard + (f ⁻¹' (T : Set β)).encard :=
          Set.encard_union_le _ _
      _ ≤ m + (T.card : ℕ∞) * m := add_le_add (hm b) ih
      _ = ((T.card + 1 : ℕ) : ℕ∞) * m := by push_cast; ring

private theorem le_iterate_of_growth {G : ℕ → ℕ} (hG : Num_100 G) (k x : ℕ) : x ≤ G^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hx : x ≤ G x :=
      le_trans (le_trans (by omega : x ≤ x + 2) (Nat.le_self_pow (by omega) _)) (hG.2 x)
    exact le_trans hx (ih _)

private theorem period_series_relation (g : ℕ) : 2 * g * (1 + g + g ^ 2 * (2 * g - 1)) ≤ (g + 2) ^ (g + 2) := by
  rcases lt_or_ge g 3 with h | h
  · interval_cases g <;> norm_num
  · calc 2 * g * (1 + g + g ^ 2 * (2 * g - 1)) ≤ 2 * g * (1 + g + g ^ 2 * (2 * g)) := by
          gcongr; omega
      _ ≤ (g + 2) ^ 5 := by ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 5)]
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem integral_projective_family_prim_part {k K : Type} [Field k] [DecidableEq k] [Field K] [Algebra k K]
    {P : k[X][X]} {t y : K}
    (hM : IntegralProjectiveFamily P t y) : IntegralProjectiveFamily P.primPart t y := by
  have hP0 : P ≠ 0 := fun h => by simpa [h] using hM.natDegree_pos
  have hc : P.content ≠ 0 := fun h => hP0 (content_eq_zero_iff.1 h)
  have exists_weighted_homogeneous_monic_relation : P.primPart.natDegree = P.natDegree := natDegree_primPart P
  refine ⟨hM.transcendental, hM.adjoin_eq, ?_, exists_weighted_homogeneous_monic_relation ▸ hM.natDegree_pos, exists_weighted_homogeneous_monic_relation ▸ hM.natDegree_eq⟩
  have scaled_root_bound := hM.root
  rw [eq_C_content_mul_primPart P, eval₂_mul, eval₂_C] at scaled_root_bound
  refine (mul_eq_zero.1 scaled_root_bound).resolve_left fun h => hM.transcendental ⟨P.content, hc, ?_⟩
  simpa using h

private theorem degree_le_prim_part {k : Type} [Field k] [DecidableEq k] {P : k[X][X]} {g : ℕ}
    (hP0 : P ≠ 0) (exists_weighted_homogeneous_monic_relation : DegreeLe_1 P g) : DegreeLe_1 P.primPart g := by
  have hc : P.content ≠ 0 := fun h => hP0 (content_eq_zero_iff.1 h)
  refine ⟨(natDegree_primPart P).symm ▸ exists_weighted_homogeneous_monic_relation.1, fun i => ?_⟩
  by_cases hq : P.primPart.coeff i = 0
  · rw [hq, natDegree_zero]; exact Nat.zero_le _
  · have e : P.coeff i = P.content * P.primPart.coeff i := by
      conv_lhs => rw [eq_C_content_mul_primPart P]
      rw [coeff_C_mul]
    refine le_trans (natDegree_le_of_dvd (dvd_mul_left _ _) ?_) (e ▸ exists_weighted_homogeneous_monic_relation.2 i)
    exact mul_ne_zero hc hq

theorem intermediate_field_valuation_bound_28 : relative_norm_condition := by
  classical
  intro com_102 mem_bot_of_is_algebraic hgen hlo_119 G G' hlift F₀ F K _ _ _ _ _ _ _ P t y g hC exists_weighted_homogeneous_monic_relation hM
  set ι := algebraMap F₀ F with hι
  let z : FieldValuedPoint F₀ F := ⟨⊤, ι.comp (⊤ : Subring F₀).subtype⟩
  have hz : ∀ c, z.val c = ι c := fun c => by
    simp only [FieldValuedPoint.val]
    split_ifs with h
    · rfl
    · exact absurd (Subring.mem_top c) h
  have h_loc_20176 : ∀ Γ, point_preserves_bounded_nonvanishing z Γ := fun Γ =>
    ⟨fun _ _ => Subring.mem_top _, fun _ => Subring.mem_top _⟩
  have hspec : spec z P = P.map (mapRingHom ι) := spec_eq_map_of_value_eq z ι hz P
  have h_loc_5860 : IntegralProjectiveFamily (spec z P) t y := hspec ▸ hM
  obtain ⟨K₀, _, _, t₀, y₀, hC₀, h_loc_3537⟩ :
      ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra F₀ K₀) (t₀ y₀ : K₀),
        IsCurveFunctionField F₀ K₀ ∧ IntegralProjectiveFamily P t₀ y₀ := by
    rcases mem_bot_of_is_algebraic F₀ P with h | ⟨Γ, hΓ⟩
    · exact h
    · exact absurd h_loc_5860 (hΓ F z (h_loc_20176 Γ) K t y hC)
  have h_loc_17065 : prime_matrix_condition_of_siegel_geometry F K = prime_matrix_condition_of_siegel_geometry F₀ K₀ := by
    obtain ⟨Γ, hΓ⟩ := hgen F₀ K₀ P t₀ y₀ hC₀ h_loc_3537
    exact hΓ F z (h_loc_20176 Γ) K t y h_loc_5860
  have hP0 : P ≠ 0 := fun h => by simpa [h] using h_loc_3537.natDegree_pos
  set Q := P.primPart with hQ
  have h_loc_2104 : IntegralProjectiveFamily Q t₀ y₀ := integral_projective_family_prim_part h_loc_3537
  have h_loc_1230 : DegreeLe_1 Q g := degree_le_prim_part hP0 exists_weighted_homogeneous_monic_relation
  set plane_polynomial_at_point := {p : F₀ × F₀ | Q.evalEval p.1 p.2 = 0 ∧ (derivative Q).evalEval p.1 p.2 = 0}
    with h_arg_10837
  have h_le_1968 : plane_polynomial_at_point.encard ≤ (g ^ 2 * (2 * g - 1) : ℕ) := by
    have := w_arith.tower_pairing_criterion.critical_point_bound_holds F₀ K₀ Q t₀ y₀ g h_loc_2104 h_loc_1230 (isPrimitive_primPart P)
    exact_mod_cast this
  have h_ne_zero_311 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  set S : Set F₀ := {0} ∪ {a | P.leadingCoeff.eval a = 0} ∪ Prod.fst '' plane_polynomial_at_point with hS
  have hroots : {a | P.leadingCoeff.eval a = 0}.encard ≤ g := by
    have e : {a | P.leadingCoeff.eval a = 0} = (P.leadingCoeff.roots.toFinset : Set F₀) := by
      ext a; simp [mem_roots h_ne_zero_311]
    rw [e, Set.encard_coe_eq_coe_finsetCard]
    have h1 := (Multiset.toFinset_card_le P.leadingCoeff.roots).trans (card_roots' _)
    have h2 : P.leadingCoeff.natDegree ≤ g := exists_weighted_homogeneous_monic_relation.2 _
    exact_mod_cast h1.trans h2
  have h_loc_24317 : S.encard ≤ (1 + g + g ^ 2 * (2 * g - 1) : ℕ) := by
    calc S.encard ≤ ({0} ∪ {a | P.leadingCoeff.eval a = 0} : Set F₀).encard +
          (Prod.fst '' plane_polynomial_at_point).encard :=
          Set.encard_union_le _ _
      _ ≤ (1 + g : ℕ∞) + (g ^ 2 * (2 * g - 1) : ℕ) := by
          gcongr
          · exact (Set.encard_union_le _ _).trans (by rw [Set.encard_singleton]; gcongr)
          · exact Set.encard_image_le _ _ |>.trans h_le_1968
      _ = (1 + g + g ^ 2 * (2 * g - 1) : ℕ) := by push_cast; ring
  have h_finite_95 : S.Finite := Set.finite_of_encard_le_coe h_loc_24317
  have log_height_nat_cast_le_finrank_mul : (P.map (mapRingHom ι)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (Polynomial.map_injective ι ι.injective) P
  have hfr : finrank F⟮t⟯ K = P.natDegree := by rw [← hM.natDegree_eq, log_height_nat_cast_le_finrank_mul]
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (by rw [hfr, ← log_height_nat_cast_le_finrank_mul]; exact hM.natDegree_pos)
  have h_loc_6858 : ∀ c : F,
      ((fun O : poi_100 F K => value_1 O t) ⁻¹' {c}).encard ≤ ((2 * g : ℕ) : ℕ∞) := by
    intro c
    refine ((com_102 F K).2 t hM.transcendental hfin c).trans ?_
    have : finrank F⟮t⟯ K ≤ g := hfr ▸ exists_weighted_homogeneous_monic_relation.1
    exact_mod_cast Nat.mul_le_mul_left 2 this
  set B : Set (poi_100 F K) := (fun O : poi_100 F K => value_1 O t) ⁻¹' (ι '' S) with hB
  have h_loc_22652 : B.encard ≤ G' g := by
    have h_loc_13710 : (ι '' S).Finite := h_finite_95.image ι
    have e : ι '' S = (h_loc_13710.toFinset : Set F) := (Set.Finite.coe_toFinset h_loc_13710).symm
    have h1 := encard_preimage_finset_le (fun O : poi_100 F K => value_1 O t) h_loc_13710.toFinset h_loc_6858
    rw [← e] at h1
    have h2 : (h_loc_13710.toFinset.card : ℕ∞) ≤ (1 + g + g ^ 2 * (2 * g - 1) : ℕ) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, ← e]
      exact (Set.encard_image_le _ _).trans h_loc_24317
    have h3 : 2 * g * (1 + g + g ^ 2 * (2 * g - 1)) ≤ G' g :=
      (period_series_relation g).trans ((hlift.1.2 g).trans ((le_iterate_of_growth hlift.1 98 (G g)).trans
        (by rw [← Function.iterate_succ_apply]; exact hlift.2 g)))
    calc B.encard ≤ (h_loc_13710.toFinset.card : ℕ∞) * ((2 * g : ℕ) : ℕ∞) := h1
      _ ≤ ((1 + g + g ^ 2 * (2 * g - 1) : ℕ) : ℕ∞) * ((2 * g : ℕ) : ℕ∞) := by gcongr
      _ = ((2 * g * (1 + g + g ^ 2 * (2 * g - 1)) : ℕ) : ℕ∞) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast h3
  refine ⟨K₀, inferInstance, inferInstance, t₀, y₀, B, hC₀, h_loc_3537, h_loc_17065.symm, h_loc_22652, ?_, ?_⟩
  · intro P' t' y' hM'
    obtain ⟨Γ, hΓ⟩ := hlo_119 F₀ P P' ⟨K₀, inferInstance, inferInstance, t₀, y₀, t', y', h_loc_3537, hM'⟩
    obtain ⟨t'', y'', h⟩ := hΓ F z (h_loc_20176 Γ) K t y h_loc_5860
    exact ⟨t'', y'', spec_eq_map_of_value_eq z ι hz P' ▸ h⟩
  · intro O hO a b ha hb
    have h_loc_15134 : ∀ c ∈ S, value_1 O t = ι c → False := fun c hc he => hO ⟨c, hc, he.symm⟩
    have ht : t ∈ O.1 := by
      by_contra h
      exact h_loc_15134 0 (by simp [hS]) (by rw [value_eq_zero_of_not_mem O h, map_zero])
    have hlc : P.leadingCoeff.eval a ≠ 0 := fun h => h_loc_15134 a (by simp [hS, h]) ha.symm
    have global_bound_of_local_estimates : O.1.valuation (t - algebraMap F K (ι a)) < 1 := by
      rw [ha]; exact valuation_sub_residue_lt_one O ht
    have h_loc_18829 : ∀ c : F₀,
        (P.map (mapRingHom ι)).leadingCoeff.eval (ι c) = ι (P.leadingCoeff.eval c) := by
      intro c
      rw [leadingCoeff_map_of_injective (Polynomial.map_injective ι ι.injective), coe_mapRingHom,
        eval_map, eval₂_at_apply]
    have hy : y ∈ O.1 := by
      by_contra h
      have := w_arith.tower_pairing_criterion.GeometricAuxiliaryHypotheses.uniform_plane_curve_bound.valuation_at_finite_point O.2 hM.root ht h global_bound_of_local_estimates
      rw [h_loc_18829, map_eq_zero] at this
      exact hlc this
    have hyb : O.1.valuation (y - algebraMap F K (ι b)) < 1 := by
      rw [hb]; exact valuation_sub_residue_lt_one O hy
    have h_loc_22438 : P.evalEval a b = 0 := by
      have := w_arith.tower_pairing_criterion.GeometricAuxiliaryHypotheses.uniform_plane_curve_bound.valuation_root_specialization O.2 hM.root ht hy global_bound_of_local_estimates hyb
      rwa [map_mapRingHom_evalEval, map_eq_zero] at this
    have hcont : P.content.eval a ≠ 0 := by
      intro h
      apply hlc
      rw [eq_C_content_mul_primPart P, leadingCoeff_mul, leadingCoeff_C, eval_mul, h, zero_mul]
    have h_loc_14095 : Q.evalEval a b = 0 := by
      rw [eq_C_content_mul_primPart P, evalEval_mul, evalEval_C] at h_loc_22438
      exact (mul_eq_zero.1 h_loc_22438).resolve_left hcont
    have h_ne_zero_4 : (derivative Q).evalEval a b ≠ 0 := fun h =>
      h_loc_15134 a (Or.inr ⟨(a, b), ⟨h_loc_14095, h⟩, rfl⟩) ha.symm
    obtain ⟨h_loc_21430, h_loc_11990, ht₀, hy₀, h_arg_1725, h_arg_7280⟩ := w_arith.tower_pairing_criterion.plane_curve_place_lifting_holds
      F₀ K₀ Q t₀ y₀ hC₀ h_loc_2104 (isPrimitive_primPart P) a b h_loc_14095 h_ne_zero_4
    exact ⟨⟨h_loc_21430, h_loc_11990⟩, value_eq_of_valuation_sub_lt_one _ ht₀ h_arg_1725,
      value_eq_of_valuation_sub_lt_one _ hy₀ h_arg_7280⟩

end Corollaries_1.Curves_1
