import P.Bounded_M71206
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology SmoothHypersurfaces_1 MeasureTheory Matrix
open Filter hiding map
open scoped InnerProductSpace
namespace ProjectiveVarieties_1.ValuativeAnalysis
variable {k A J J' : Type} [Field k] [CommRing A] {σ : ValuativeRankOneBounds} {p q N : ℕ}

theorem affine_ratio_cover_compatibility (G : J → is_polynomial_map N A) (φ : A →+* ℂ) (x : Fin N → ℂ) : power_series_evaluation_condition (gen G) φ x ↔ x ∈ con_100 (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) :=
  and_congr_right fun _ => ⟨fun h j => (eval_map φ x (G j)).trans (h _ (Ideal.subset_span ⟨j, rfl⟩)), fun h _ m =>
    (Ideal.span_le (I := RingHom.ker (eval₂Hom φ x))).2 (by
      rintro _ ⟨j, rfl⟩
      exact (eval_map φ x (G j)).symm.trans (h j)) m⟩

theorem tangent_iff_bounded_degree_tests {G : J → is_polynomial_map N A} {φ : A →+* ℂ} {x : Fin N → ℂ} (h : power_series_evaluation_condition (gen G) φ x) (w : Fin N → ℂ) :
    w ∈ tangent_1 (gen G) φ x ↔ ∀ j, ∑ i, eval₂ φ x (pderiv i (G j)) * w i = 0 := by
  refine ⟨fun e j => e _ (Ideal.subset_span ⟨j, rfl⟩), fun e f m => ?_⟩
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨j, rfl⟩ := m
    exact e j
  | zero => simp
  | add f g _ _ a b => simp only [map_add, eval₂_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
  | smul c f m a =>
    simp only [smul_eq_mul, pderiv_mul, eval₂_add, eval₂_mul, h.2 f m, mul_zero, zero_add, mul_assoc, ← Finset.mul_sum, a]

theorem mem_tangent_base_change_iff {G : J → is_polynomial_map N A} {φ : A →+* ℂ} {x : Fin N → ℂ} (h : power_series_evaluation_condition (gen G) φ x) (w : Fin N → ℂ) :
    w ∈ tangent_1 (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)) (RingHom.id ℂ) x ↔ w ∈ tangent_1 (gen G) φ x := by
  have h1 := (affine_ratio_cover_compatibility G φ x).1 h
  rw [tangent_iff_bounded_degree_tests h, tangent_iff_bounded_degree_tests ((affine_ratio_cover_compatibility (eval_eq_zero_of_aeval_eq_zero_of_indep φ G) (RingHom.id ℂ) x).2 ⟨h1.1, fun j => by rw [eval_eq_zero_of_aeval_eq_zero_of_indep, MvPolynomial.map_id]; exact h1.2 j⟩)]
  simp only [eval_eq_zero_of_aeval_eq_zero_of_indep, pderiv_map, eval₂_map, RingHom.id_comp]

theorem base_change_eval (P : CompatibleCoordinateModel σ A) (φ : A →+* ℂ) (β : Fin σ.q) (x : Fin σ.N' → ℂ) (i : Fin σ.r) :
    (P.eval_eq_zero_of_aeval_eq_zero_of_indep φ).field_range_le_of_ratios_generate (RingHom.id ℂ) β x i = P.field_range_le_of_ratios_generate φ β x i := by
  ext j
  simp only [CompatibleCoordinateModel.field_range_le_of_ratios_generate, CompatibleCoordinateModel.eval_eq_zero_of_aeval_eq_zero_of_indep, eval₂_map, RingHom.id_comp]

theorem gram_form_pushout (P : CompatibleCoordinateModel σ A) (φ : A →+* ℂ) (β : Fin σ.q) (x : Fin σ.N' → ℂ) (w) :
    (P.eval_eq_zero_of_aeval_eq_zero_of_indep φ).gram_form_eq_quadratic_of_sum (RingHom.id ℂ) β x w = P.gram_form_eq_quadratic_of_sum φ β x w := by
  simp only [CompatibleCoordinateModel.gram_form_eq_quadratic_of_sum, CompatibleCoordinateModel.eval_eq_zero_of_aeval_eq_zero_of_indep, pderiv_map, eval₂_sub, eval₂_mul, eval₂_map, RingHom.id_comp]

variable [Algebra k ℂ] [Algebra k A] [Fintype J] [Fintype J'] {u u' : ℕ} {θ : reindexed_weighted_element σ.N' J'} {ϑ : indexed_valuation_space σ J'}
  {ν : (J' → GeneratedDegreeBound σ.N') → CompatibleCoordinateModel σ ℂ → ℝ} {G : J → is_polynomial_map σ.N A} {G' : J' → is_polynomial_map σ.N' A} {P : CompatibleCoordinateModel σ A}

def scaled_det_eq_of_mem_span (ϑ : indexed_valuation_space σ J') (δ : Fin p → Derivation k A A) (G' : J' → is_polynomial_map σ.N' A) (P : CompatibleCoordinateModel σ A) (φ : A →ₐ[k] ℂ) (j : ℕ) :
    MultilinearMap ℂ (fun _ : Fin j => Fin p → ℂ) analytic_parameter_space_3 := (ϑ (eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A →+* ℂ) G') (P.eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A →+* ℂ)) j).compLinearMap
  fun _ => Fintype.linearCombination ℂ fun a => eval_eq_zero_of_aeval_eq_zero_of_indep (φ : A →+* ℂ) fun j => derive_coefficients (δ a) (G' j)

omit [Fintype J'] in
theorem scaled_det_eq_coordinate_iterate (δ : Fin p → Derivation k A A) (φ : A →ₐ[k] ℂ) {j : ℕ} (v : Fin j → Fin p → ℂ) :
    scaled_det_eq_of_mem_span ϑ δ G' P φ j v = coordinate_condition_iterate ϑ δ G' P φ v := rfl

theorem analytic_family_specialization_1 (co : separated_basis_arithmetic_scheme_condition) (S : WeightedCoordinateComparison k u u' θ ϑ ν G G' P) {U : Set (Fin q → ℂ)} {Φ : (Fin q → ℂ) → A →ₐ[k] ℂ}
    (o : IsOpen U) (ana_103 : ∀ x, AnalyticOnNhd ℂ (fun w => Φ w x) U) :
    Isc_100 U (fun w => eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ) G) (fun w => eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ) G') (fun w => P.eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ)) ∧
      ∀ (δ : Fin p → Derivation k A A) w (j : ℕ) (v : Fin j → Fin q → ℂ) (c : Fin j → Fin p → ℂ),
        (∀ i x, fderiv ℂ (fun w' => Φ w' x) w (v i) = ∑ a, c i a * Φ w (δ a x)) →
        valuation_le_aeval_pow ϑ (fun w => eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ) G') (fun w => P.eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ)) w v = coordinate_condition_iterate ϑ δ G' P (Φ w) c :=
  ⟨(co q k A J J' U Φ o ana_103).2 σ G G' P S.base S.top S.patch, fun δ w j v c h => congrArg
    (fun t => ϑ (eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ) G') (P.eval_eq_zero_of_aeval_eq_zero_of_indep (Φ w : A →+* ℂ)) j t) (_root_.funext fun i =>
    ((co q k A J' J' U Φ o ana_103).1 _ _ _ 0 0 G' S.top).2.2 p δ (c i) w (v i) (h i))⟩

theorem eval_ne_zero_iff_eventually (co : separated_basis_arithmetic_scheme_condition) (S : WeightedCoordinateComparison k u u' θ ϑ ν G G' P) (δ : Fin p → Derivation k A A) (φ : A →ₐ[k] ℂ) :
    coordinate_condition_iterate ϑ δ G' P φ ![] ≠ 0 := fun z => by
  obtain ⟨c, e⟩ := analytic_family_specialization_1 (p := p) (q := 0) co S (Φ := fun _ => φ) isOpen_univ fun _ => analyticOnNhd_const
  obtain ⟨x, β, w, h1, h2, h3⟩ := S.ne φ
  exact h3 ((gram_form_pushout P _ β x w).symm.trans (S.iter.ne 0 _ _ _ _ c 0 trivial ((e δ 0 0 ![] ![] fun i => i.elim0).trans z) x
    ((affine_ratio_cover_compatibility G' _ x).1 h1) β w fun a => (mem_tangent_base_change_iff h1 _).2 (h2 a)))

end ProjectiveVarieties_1.ValuativeAnalysis
