module

public import P.EvalSectionAtPoint_M88671

@[expose] public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

open NumberField Module Polynomial IntermediateField
open Corollaries_1.Curves_1 Corollaries_1.DedekindExtensions_1

variable {F : Type} [Field F]

private lemma valuation_map_eq_one_of_eq_one {E : Type} [Field E] [Algebra F E]
    {O : ValuationSubring E} (hO : ∀ c : F, algebraMap F E c ∈ O) {c : F} (hc : c ≠ 0) :
    O.valuation (algebraMap F E c) = 1 := by
  have h1 := (O.valuation_le_one_iff _).2 (hO c)
  have h2 := (O.valuation_le_one_iff _).2 (hO c⁻¹)
  have h3 : O.valuation (algebraMap F E c) * O.valuation (algebraMap F E c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc 1 = O.valuation (algebraMap F E c) * O.valuation (algebraMap F E c⁻¹) := h3.symm
    _ ≤ O.valuation (algebraMap F E c) * 1 := by gcongr
    _ = O.valuation (algebraMap F E c) := mul_one _

private lemma residue_constant_unique {E : Type} [Field E] [Algebra F E]
    {O : ValuationSubring E} (hO : ∀ c : F, algebraMap F E c ∈ O) {x : E} {a b : F}
    (ha : O.valuation (x - algebraMap F E a) < 1) (hb : O.valuation (x - algebraMap F E b) < 1) :
    a = b := by
  by_contra hab
  have h : O.valuation (algebraMap F E (a - b)) < 1 := by
    rw [map_sub, show algebraMap F E a - algebraMap F E b =
      (x - algebraMap F E b) - (x - algebraMap F E a) by ring]
    exact (O.valuation.map_sub _ _).trans_lt (max_lt hb ha)
  exact h.ne (valuation_map_eq_one_of_eq_one hO (sub_ne_zero.2 hab))

private lemma iterated_algebra_map_eq_single (c : F) :
    algebraMap F (LaurentSeries F) c = ((PowerSeries.C c : PowerSeries F) : LaurentSeries F) := by
  change HahnSeries.ofPowerSeries ℤ F (algebraMap F (PowerSeries F) c) = _
  rw [PowerSeries.algebraMap_eq]

private lemma integral_projective_family_estimate [CharZero F] {K E : Type} [Field K] [Algebra F K] [Field E]
    [Algebra F E] [Algebra K E] [IsScalarTower F K E] (hsmooth : laurent_series_embedding_at_point)
    (hlift : laurent_embedding_extension_to_square_root) (h_arg_13488 : valuation_lt_one_sub_constant_coeff) {G : F[X][X]} {t y : K}
    (hG : IntegralProjectiveFamily G t y) {b : ℕ} (p : Fin b → F × F) {r : E} (hr : K⟮r⟯ = ⊤)
    (rea_104 : r ^ 2 =
      algebraMap K E (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2)))
    {z : F × F} (hz : G.evalEval z.1 z.2 = 0) (hz' : G.derivative.evalEval z.1 z.2 ≠ 0) {q : F}
    (hq : q ≠ 0) (h_loc_22856 : ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2) :
    (∀ x : E, IsAlgebraic F x → ∃ c : F, algebraMap F E c = x) ∧
      ∃ O ∈ poi_100 F E, O.valuation (algebraMap K E t - algebraMap F E z.1) < 1 ∧
        O.valuation (algebraMap K E y - algebraMap F E z.2) < 1 := by
  obtain ⟨φ, s, hs, h_loc_4094, hφt⟩ := hsmooth F K G t y z.1 z.2 hG hz hz'
  let P : PowerSeries F := ∏ i, (PowerSeries.C z.1 + PowerSeries.X - PowerSeries.C (p i).1) *
    (s - PowerSeries.C (p i).2)
  have h_ne_zero_347 : φ (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2)) =
      (P : LaurentSeries F) := by
    simp only [P, map_prod, map_mul, map_sub, AlgHom.commutes, hφt, h_loc_4094,
      iterated_algebra_map_eq_single]
  have hP : PowerSeries.constantCoeff P = q ^ 2 := by
    simp [P, map_prod, hs, h_loc_22856]
  obtain ⟨ψ, hψ⟩ := hlift F K E φ _ r P q hr rea_104 h_ne_zero_347 hP hq
  obtain ⟨hconst, O, h_arg_10670, hO⟩ := h_arg_13488 F E ψ
  refine ⟨hconst, O, h_arg_10670, ?_, ?_⟩
  · have h := hO (algebraMap K E t) _ (by rw [hψ, hφt])
    rwa [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero] at h
  · simpa [hs] using hO (algebraMap K E y) s (by rw [hψ, h_loc_4094])

private lemma eval_product_linear_coordinates {K : Type} [Field K] [Algebra F K] {b : ℕ} (p : Fin b → F × F)
    (t y : K) :
    eval_section_at_point (C (∏ i, (X - C (p i).1)) * (∏ i, (X - C (p i).2)).map C) t y =
      ∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2) := by
  have hC : (aeval t : F[X] →ₐ[F] K).toRingHom.comp C = algebraMap F K := by
    ext; simp
  rw [eval_section_at_point, eval₂_mul, eval₂_C, eval₂_map, hC, Finset.prod_mul_distrib]
  simp [eval₂_finsetProd, map_prod]

private lemma degree_le_product_linear_coordinates {b : ℕ} (p : Fin b → F × F) :
    DegreeLe_1 (C (∏ i, (X - C (p i).1)) * (∏ i, (X - C (p i).2)).map C) b := by
  refine ⟨?_, fun i => ?_⟩
  · refine natDegree_C_mul_le _ _ |>.trans ?_
    rw [natDegree_map_eq_of_injective C_injective]
    refine natDegree_prod_le _ _ |>.trans ?_
    simp
  · rw [coeff_C_mul, coeff_map]
    refine natDegree_mul_C_le _ _ |>.trans ?_
    refine natDegree_prod_le _ _ |>.trans ?_
    simp

private lemma bounded_degree_extension_estimate {n d U : ℕ} (hsmooth : laurent_series_embedding_at_point) (hlift : laurent_embedding_extension_to_square_root)
    (h_arg_13488 : valuation_lt_one_sub_constant_coeff) (hlo_136 : valuation_bound_condition_6) (h_loc_17065 : bivariate_degree_of_expansion)
    (h_le_8751 : square_root_extension_cubic_bound) (h_loc_6125 : uniform_valuation_bound_1 (4 * (4 * n + 1) ^ 3) d U)
    [NumberField F] (hd : finrank ℚ F = d) {K E : Type} [Field K] [Algebra F K] [Field E]
    [Algebra F E] [Algebra K E] [IsScalarTower F K E] {G : F[X][X]} {t y : K} (hG : IntegralProjectiveFamily G t y)
    (hirr : Irreducible G) (h2 : 2 ≤ G.natDegree) (hn : DegreeLe_1 G n)
    {p : Fin (4 * n + 1) → F × F} (hp : point_configuration_condition G p) {r : E} (hr : K⟮r⟯ = ⊤)
    (rea_104 : r ^ 2 =
      algebraMap K E (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2))) :
    {z : F × F | G.evalEval z.1 z.2 = 0 ∧ G.derivative.evalEval z.1 z.2 ≠ 0 ∧
        ∃ q : F, q ≠ 0 ∧ ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2}.encard ≤ U := by
  set S := {z : F × F | G.evalEval z.1 z.2 = 0 ∧ G.derivative.evalEval z.1 z.2 ≠ 0 ∧
    ∃ q : F, q ≠ 0 ∧ ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2}
  rcases S.eq_empty_or_nonempty with hS | ⟨z₀, hz₀⟩
  · simp [hS]
  have key : ∀ z ∈ S, (∀ x : E, IsAlgebraic F x → ∃ c : F, algebraMap F E c = x) ∧
      ∃ O ∈ poi_100 F E, O.valuation (algebraMap K E t - algebraMap F E z.1) < 1 ∧
        O.valuation (algebraMap K E y - algebraMap F E z.2) < 1 := by
    rintro z ⟨hz, hz', q, hq, h_loc_22856⟩
    exact integral_projective_family_estimate hsmooth hlift h_arg_13488 hG p hr rea_104 hz hz' hq h_loc_22856
  obtain ⟨trace_bound_of_entry_bounds, commuting_matrix_polynomial_relation⟩ := hlo_136 F K E G t y _ r n hG hn.1 hr rea_104
  have h_loc_11649 : IsCurveFunctionField F E :=
    ⟨⟨_, trace_bound_of_entry_bounds, Module.finite_def.2 (commuting_matrix_polynomial_relation ▸ Submodule.fg_span (Set.finite_range _))⟩,
      (key z₀ hz₀).1⟩
  have has_independent_restrictions := h_loc_17065 n F K E G t y r p hG hirr h2 hn.1 hp h_loc_11649 hr rea_104
  have hle : prime_matrix_condition_of_siegel_geometry F E ≤ 4 * (4 * n + 1) ^ 3 :=
    h_le_8751 (4 * n + 1) F K E G _ t y r hG
      ⟨hn.1.trans (by omega), fun i => (hn.2 i).trans (by omega)⟩ (degree_le_product_linear_coordinates p) hr
      (by rw [eval_product_linear_coordinates]; exact rea_104)
  choose! O h_arg_10670 h_loc_20009 h_loc_22481 using fun z hz => (key z hz).2
  refine (Set.encard_le_encard_of_injOn (fun z hz => h_arg_10670 z hz) fun z hz w hw h => ?_).trans
    (h_loc_6125 F hd E h_loc_11649 has_independent_restrictions hle)
  have hw1 : (O z).valuation (algebraMap K E t - algebraMap F E w.1) < 1 := h ▸ h_loc_20009 w hw
  have exists_norm_reduction : (O z).valuation (algebraMap K E y - algebraMap F E w.2) < 1 := h ▸ h_loc_22481 w hw
  exact Prod.ext (residue_constant_unique (h_arg_10670 z hz).1 (h_loc_20009 z hz) hw1)
    (residue_constant_unique (h_arg_10670 z hz).1 (h_loc_22481 z hz) exists_norm_reduction)

theorem number_field_valuation_bound_17 : projective_valuation_condition_1 := by
  intro h_loc_3054 hsmooth hlift h_arg_13488 hlo_136 h_loc_17065 h_le_8751 n d U h_loc_6125 F _ _ G p hd hirr h2 hn hp
  obtain ⟨K, _, _, t, y, hG⟩ := h_loc_3054 F G hirr (by omega)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K)
    (∏ i, (t - algebraMap F K (p i).1) * (y - algebraMap F K (p i).2))) two_pos
  have : IsScalarTower F K K⟮r⟯ := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply F K (AlgebraicClosure K) x)
  have hgen : K⟮AdjoinSimple.gen K r⟯ = ⊤ :=
    lift_injective _ (by rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen])
  exact bounded_degree_extension_estimate hsmooth hlift h_arg_13488 hlo_136 h_loc_17065 h_le_8751 h_loc_6125 hd hG hirr h2 hn hp
    hgen (Subtype.ext (by simpa using hr))

end Corollaries_1.ArithmeticHeights_1
