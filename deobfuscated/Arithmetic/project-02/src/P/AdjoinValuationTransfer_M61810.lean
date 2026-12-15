import P.ExistsFiniteEvalExpansion_M19701
import P.CoordinatePowMemOfHomogeneousSystem_M56868
import P.ConstantMemAndEval_M50589
import P.UpZero_M75838

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

theorem linearized_chart_change {F W : Type} [Field F] [AddCommGroup W] [Module F W] {V : ValuationSubring F} {S S' : Set W} {a : F}
    (h : Submodule.span V S = map_aeval_eq_zero_of_ker_le V a S') (c : F) : map_aeval_eq_zero_of_ker_le V c S = map_aeval_eq_zero_of_ker_le V (c * a) S' :=
  le_antisymm (chart_bound_le_of_column_choice fun _ hs => smul_mem_of_generator_smul_mem c (fun _ h => exists_finite_eval_expansion _ h) (h ▸ Submodule.subset_span hs))
    (chart_bound_le_of_column_choice fun s hs => mul_smul c a s ▸ smul_mem_of_mem_span c (fun _ h => exists_finite_eval_expansion _ h) (h ▸ exists_finite_eval_expansion a hs))

theorem mem_of_prime_power_congruence {F : Type} [Field F] {V : ValuationSubring F} {a : F} {n : ℕ} (hn : 0 < n) (h : a ^ n ∈ V) :
    a ∈ V := by
  rwa [← V.valuation_le_one_iff, map_pow, pow_le_one_iff_of_nonneg zero_le hn.ne', V.valuation_le_one_iff] at h

section

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {ρ N : ℕ} {V : ValuationSubring K} {κ : Fin ρ → Ω}
  {E G G' : Set (GermExpressionBound K ρ)} {Λ : Set (K × K)} {p l : GermExpressionBound K ρ} {u x z m a θ : K}
  (h : Loc V N κ E G G' Λ p l u (x ^ N) z m) (hN : 0 < N) (hu : u ≠ 0) (hx : x ≠ 0) (ha : a ≠ 0)
include h hN hu hx ha

theorem Loc.low : map_aeval_eq_zero_of_ker_le V a E ⊔ map_aeval_eq_zero_of_ker_le V (a / (u * x)) G' = map_aeval_eq_zero_of_ker_le V a (insert (x⁻¹ • p) E) := by
  have e : ∀ y ∈ map_aeval_eq_zero_of_ker_le V (u * x ^ N) E, (a / (u * x)) • y ∈ map_aeval_eq_zero_of_ker_le V a E := fun y =>
    smul_mem_of_generator_smul_mem _ fun s => smul_mem_scaled_chart_1 ha <| by
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one.2 hN
      convert pow_mem (mem_of_prime_power_congruence hN h.hermitian_pairing_eq_twice_norm_sq) N using 1
      field_simp
      ring
  have e' : a • x⁻¹ • p = (a / (u * x) * u) • p := by
    rw [smul_smul]
    congr 1
    field_simp
  refine le_antisymm (sup_le (germ_bound_of_dvd (Set.subset_insert _ _)) (chart_bound_le_of_column_choice fun v wed_100 => ?_)) (chart_bound_le_of_column_choice ?_)
  · obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 (h.sub v wed_100)
    rw [smul_add]
    refine add_mem (smul_mem_of_generator_smul_mem _ ?_ hy) (germ_bound_of_dvd (Set.subset_insert _ _) (e _ hy'))
    rintro _ rfl
    exact e' ▸ exists_finite_eval_expansion a (Set.mem_insert _ _)
  · rintro _ (rfl | hs)
    · obtain ⟨y, hy, y', hy', e1⟩ := Submodule.mem_sup.1 h.gen
      rw [e', mul_smul, ← e1, smul_add, add_comm]
      exact Submodule.add_mem_sup (e _ hy') (smul_mem_of_mem_span _ (fun _ => exists_finite_eval_expansion _) hy)
    · exact Submodule.mem_sup_left (exists_finite_eval_expansion a hs)

theorem Loc.high (hθ : θ ≠ 0) (h1 : ∀ g ∈ G, g.2 / (u * θ * x ^ N) ∈ V)
    (h2 : ∃ g ∈ G, g.2 ≠ 0 ∧ u * θ * x ^ N / g.2 ∈ V) : map_aeval_eq_zero_of_ker_le V a (insert (x⁻¹ • p) E) ⊔ map_aeval_eq_zero_of_ker_le V (a / (u * x ^ N / x)) G =
      map_aeval_eq_zero_of_ker_le V a (insert ((θ * x) • l) (insert (x⁻¹ • p) E)) := by
  have key : ∀ g ∈ G, (a / (u * x ^ N / x)) • (g - g.2 • l) ∈ map_aeval_eq_zero_of_ker_le V a (insert (x⁻¹ • p) E) := fun g hg => by
    refine smul_mem_of_generator_smul_mem _ ?_ (h.sec g hg)
    rintro _ (rfl | hs)
    · have : z * x ^ 2 ∈ V := mem_of_prime_power_congruence hN (by convert h.adjoint_conjugate_bracket_coordinates using 1; ring)
      convert smul_mem_integral_differential_span this (exists_finite_eval_expansion a (Set.mem_insert (x⁻¹ • p) E)) using 1
      simp only [smul_smul]
      congr 1
      field_simp
    · exact smul_mem_scaled_chart_1 ha (by convert mem_of_prime_power_congruence hN h.hermitian_pairing_eq_twice_norm_sq using 1; field_simp) (Or.inr hs)
  refine le_antisymm (sup_le (germ_bound_of_dvd (Set.subset_insert _ _)) (chart_bound_le_of_column_choice fun g hg => ?_)) (chart_bound_le_of_column_choice ?_)
  · rw [← sub_add_cancel g (g.2 • l), smul_add]
    refine add_mem (germ_bound_of_dvd (Set.subset_insert _ _) (key g hg)) ?_
    convert smul_mem_integral_differential_span (h1 g hg) (exists_finite_eval_expansion a (Set.mem_insert ((θ * x) • l) _)) using 1
    simp only [smul_smul]
    congr 1
    field_simp
  · rintro _ (rfl | hs)
    · obtain ⟨g, hg, symmetric_shear_conjugation, g1⟩ := h2
      convert smul_mem_integral_differential_span g1 (Submodule.add_mem_sup (neg_mem (key g hg)) (exists_finite_eval_expansion (a / (u * x ^ N / x)) hg)) using 1
      rw [smul_sub, neg_sub, sub_add_cancel]
      simp only [smul_smul]
      congr 1
      field_simp
    · exact Submodule.mem_sup_left (exists_finite_eval_expansion a hs)

end

open ValuedSubspaces.weighted_integral_identity SaturatedSiegelFamilyData in
theorem adjoin_valuation_transfer : valued_extension_of_normal_level_subgroup := by
  intro o hR hS L Ω K _ _ _ _ _ t x₀ hb hK A A' hA r κ ν P G G' Ψ N D CompatibleTorsionAction DefinableFormula Q h bracket_quadratic_form_le definable_formula_exists_arrays
  have := hK.closed
  have ht : ∀ c : L, t - algebraMap L Ω c ≠ 0 := fun c e => by
    have := hA.map_of_equiv_add_smul
    rw [sub_eq_zero.1 e, show algebraMap Ω K (algebraMap L Ω c) = algebraic_relation_of_cofinite_specializations Ω c from rfl, hA.const] at this
    exact zero_ne_one this
  have t0 : t ≠ 0 := by simpa using ht 0
  obtain ⟨r1, r2, add_le_mul_add_div, mul_pow_add_sq_le⟩ := hR K
  obtain ⟨k, hk⟩ := o.transcendence_basis_specialization_step.submodule_bound L Ω t hb _ ν ⊤ h.valuation_group_data
  obtain ⟨Y, hY⟩ := hk k le_rfl
  obtain ⟨Z, int_109⟩ := h.valuation_matrix_eq
  set D₁ := D - DefinableFormula + Q + (k : ℚ) • exi_113 K t with h_le_6526
  obtain ⟨H', h_le_7456⟩ := hS K _ (Y.image (up K)) G' D₁ ((k : ℚ) • exi_113 K t) (D + -DefinableFormula) (by simpa [h_le_6526] using definable_formula_exists_arrays)
    (by convert r2 _ _ bracket_quadratic_form_le (add_le_mul_add_div k (exi_113 K t) (by positivity) (r1 _ _)) using 1; rw [h_le_6526]; abel)
  obtain ⟨R, s1, s2⟩ := mul_pow_add_sq_le (D + (N : ℚ) • -DefinableFormula - -DefinableFormula - D₁)
  obtain ⟨H, hH⟩ := hS K _ H' G (D₁ + R) D₁ (D + (N : ℚ) • -DefinableFormula - -DefinableFormula) (by simpa using s1)
    (by convert s2 using 1; abel)
  have key : ∀ b V, ValuedFieldExtensions_5.PolynomialTraceRealization b.1 V → ∃ θ x p, ∃ l : GermExpressionBound K r, GeneralPosition_1 CompatibleTorsionAction V θ ∧ GeneralPosition_1 (-DefinableFormula) V x ∧ x ∈ V ∧ ν b p ≤ 1 ∧
      (∃ c : Ω, ∃ p₀ ∈ P, p = c • p₀) ∧ l.2 = 1 ∧
      (∀ a, GeneralPosition_1 D₁ V a → exists_kernel_vector_or_bounded_multiplier H' V = map_aeval_eq_zero_of_ker_le V a (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1}))) ∧
      ∀ a, GeneralPosition_1 (D₁ + R) V a → exists_kernel_vector_or_bounded_multiplier H V = map_aeval_eq_zero_of_ker_le V a (insert ((θ * x) • l) (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1}))) ∧
        ∀ g ∈ H, lie_representation_of_adjoint_generation κ g ∈ map_aeval_eq_zero_of_ker_le V a (det_linear_evaluations_eq_det_mul_det A A' '' ↑(Ψ ∪ Z.image fun c => algebraMap Ω K (t - algebraMap L Ω c))) := by
    intro b V hV
    obtain ⟨u, θ, x, z, m, p, l, is_unit_det_of_mem_group, measure_threshold_1, exists_uniform_factorial_threshold, hp, hp', top, hl⟩ := h.loc b V hV
    obtain ⟨-, g1, g2, -⟩ := o.gen K V
    obtain ⟨h_loc_2971, -, -, h_lt_532⟩ := normalizing_coordinate_valuation o.gen t0 b V ((o.transcendence_basis_specialization_step.under L Ω t hb K V).2 b hV) k
    have u0 := general_position_ne_zero is_unit_det_of_mem_group
    have x0 := general_position_ne_zero exists_uniform_factorial_threshold
    have xV := mem_of_prime_power_congruence h.pos hl.hermitian_pairing_eq_twice_norm_sq
    have low : ∀ a, GeneralPosition_1 D₁ V a → exists_kernel_vector_or_bounded_multiplier H' V = map_aeval_eq_zero_of_ker_le V a (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1})) := fun a ga => by
      rw [h_le_7456 V a _ _ ga ((g2 _ _ k).1 h_loc_2971) (general_position_mul is_unit_det_of_mem_group exists_uniform_factorial_threshold), ← hl.low h.pos u0 x0 (general_position_ne_zero ga), Finset.coe_image]
      congr 1
      refine le_antisymm (chart_bound_le_of_column_choice ?_) (chart_bound_le_of_column_choice ?_)
      · rintro _ ⟨q, hq, rfl⟩
        rw [← smul_up_cancel_normalizer t0 b k, div_mul_cancel₀ _ (pow_ne_zero _ h_lt_532)]
        exact exists_finite_eval_expansion a ⟨_, normalized_smul_bound h.valuation_group_data b ((hY b).1 q hq).2, rfl⟩
      · rintro _ ⟨e, he, rfl⟩
        obtain ⟨c, hc, e1⟩ := (hY b).2 _ trivial (coordinate_power_action_bound h.valuation_group_data b k he)
        rw [show a • up K e = (a / algebraMap Ω K (weighted_integral_identity.coordinate_pow_mem_of_homogeneous_system b) ^ k) • up K (weighted_integral_identity.coordinate_pow_mem_of_homogeneous_system b ^ k • e) by
          rw [up_smul, smul_smul, map_pow, div_mul_cancel₀ _ (pow_ne_zero k h_lt_532)], e1, up_sum_smul, Finset.smul_sum]
        exact sum_mem fun q hq => by
          rw [smul_comm]
          exact smul_mem_integral_differential_span (hV _ (hc q)) (exists_finite_eval_expansion _ (Set.mem_image_of_mem _ hq))
    refine ⟨θ, x, p, l, measure_threshold_1, exists_uniform_factorial_threshold, xV, hp, hp', hl.one, low, fun a ga => ?_⟩
    obtain ⟨a', coordinate_mem_of_residue_derivation⟩ := exists_witt_coefficients_of_support_bound D₁ V
    have a0 := general_position_ne_zero ga
    have n0 : u * θ * x ^ N ≠ 0 := mul_ne_zero (mul_ne_zero u0 (general_position_ne_zero measure_threshold_1)) (pow_ne_zero _ x0)
    have e1 := hH V a a' _ ga coordinate_mem_of_residue_derivation ((g1 _ _ (general_position_mul is_unit_det_of_mem_group ((g2 _ _ N).1 exists_uniform_factorial_threshold))).2.2.2 _ _ exists_uniform_factorial_threshold).2
    rw [linearized_chart_change (low a' coordinate_mem_of_residue_derivation), div_mul_cancel₀ _ (general_position_ne_zero coordinate_mem_of_residue_derivation)] at e1
    refine ⟨e1.trans (hl.high h.pos u0 x0 a0 (general_position_ne_zero measure_threshold_1) (fun g hg => (valuation_aeval_le_pow V n0).1
      (top ▸ Finset.le_sup (f := fun g : GermExpressionBound K r => V.valuation g.2) hg)) ?_), fun g hg => ?_⟩
    · obtain ⟨g, hg, e⟩ := G.exists_mem_eq_sup (Finset.nonempty_iff_ne_empty.2 fun e => n0 <| by
        rw [e, Finset.sup_empty, bot_eq_zero] at top
        exact (map_eq_zero _).1 top.symm) fun g => V.valuation g.2
      have symmetric_shear_conjugation : g.2 ≠ 0 := fun e' => n0 ((map_eq_zero V.valuation).1 (by rw [← top, e, e', map_zero]))
      exact ⟨g, hg, symmetric_shear_conjugation, (valuation_aeval_le_pow V symmetric_shear_conjugation).1 (top.symm.trans e).le⟩
    have sub : det_linear_evaluations_eq_det_mul_det A A' '' Ψ ⊆ det_linear_evaluations_eq_det_mul_det A A' '' ↑(Ψ ∪ Z.image fun c => algebraMap Ω K (t - algebraMap L Ω c)) :=
      Set.image_mono (by simp)
    obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 (e1.le (Submodule.subset_span hg))
    rw [← adjoint_generation_eq, map_add]
    refine add_mem (map_mem_of_scaled_generators _ ?_ hy) (map_mem_of_scaled_generators _ (fun g hg => smul_mem_of_generator_smul_mem _ (fun s hs => smul_mem_scaled_chart_1 a0 ?_ (sub hs))
      (hl.log g hg)) hy')
    · rintro _ (rfl | ⟨e, he, rfl⟩)
      · rw [map_smul, smul_smul]
        refine smul_mem_of_generator_smul_mem _ (fun s hs => smul_mem_scaled_chart_1 a0 (mem_of_prime_power_congruence h.pos ?_) (sub hs)) hl.lie_representation_mem_chart
        convert hl.mm using 1
        rw [← div_pow]
        congr 1
        field_simp
      · obtain ⟨c, hc, e2⟩ := int_109 b
        have := lie_representation_smul_up_rescaled hA c (ht c) one_ne_zero 0 κ a0 a e
        rw [← map_smul, adjoint_generation_eq, this]
        refine smul_mem_integral_differential_span (by simpa [a0] using hV _ (e2 e he)) ?_
        rw [pow_zero, mul_one]
        exact exists_finite_eval_expansion a ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc), rfl⟩
    · convert xV using 1
      field_simp
  refine ⟨H, H', D₁ + R, k, ⟨h.valuation_group_data, fun b V hV => ?_, h.flat,
    Ψ ∪ Z.image fun c => algebraMap Ω K (t - algebraMap L Ω c), fun V hV a ga g hg => ?_⟩, fun V hV a a' ga coordinate_mem_of_residue_derivation w => ?_⟩
  · obtain ⟨θ, x, p, l, measure_threshold_1, exists_uniform_factorial_threshold, xV, hp, hp', l1, -, e⟩ := key b V hV
    obtain ⟨a, ga⟩ := exists_witt_coefficients_of_support_bound (D₁ + R) V
    refine ⟨a, θ, x, ga, measure_threshold_1, exists_uniform_factorial_threshold, xV, p, hp, hp', (a * θ * x) • l.1, (e a ga).1.trans ?_⟩
    rw [map_aeval_eq_zero_of_ker_le, Set.image_insert_eq, Set.image_insert_eq, Set.image_image, Set.union_insert, Set.union_singleton,
      Set.insert_comm, smul_smul, smul_smul, div_eq_mul_inv, ← mul_assoc]
    congr 3
    exact Prod.ext rfl (by simp [l1])
  · obtain ⟨b, hV⟩ := (o.transcendence_basis_specialization_step.under L Ω t hb K V).1.1 hV
    obtain ⟨θ, x, p, l, -, -, -, -, -, -, -, e⟩ := key b V hV
    have := (e a ga).2 g hg
    rwa [map_aeval_eq_zero_of_ker_le, Set.image_image] at this
  · obtain ⟨b, hV⟩ := (o.transcendence_basis_specialization_step.under L Ω t hb K V).1.1 hV
    obtain ⟨θ, x, p, l, measure_threshold_1, exists_uniform_factorial_threshold, -, -, -, l1, e', e⟩ := key b V hV
    have z : ∀ y ∈ Submodule.span V (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1})), y.2 = 0 := fun y hy =>
      linear_mem_lifts_of_bounded (LinearMap.snd K _ _) (U := ⊥) (by rintro _ (rfl | ⟨e, -, rfl⟩) <;> simp [up]) hy
    rw [e' a' coordinate_mem_of_residue_derivation, (e a ga).1, map_aeval_eq_zero_of_ker_le, map_aeval_eq_zero_of_ker_le, RationalUltrascale.mem_span_smul_image_iff (general_position_ne_zero coordinate_mem_of_residue_derivation), RationalUltrascale.mem_span_smul_image_iff (general_position_ne_zero ga),
      inv_smul_smul₀ (general_position_ne_zero coordinate_mem_of_residue_derivation), inv_smul_smul₀ (general_position_ne_zero ga)]
    refine ⟨fun hw => ⟨z w hw, Submodule.span_mono (Set.subset_insert _ _) hw⟩, fun ⟨h0, hw⟩ => ?_⟩
    obtain ⟨c, y, hy, rfl⟩ := Submodule.mem_span_insert.1 hw
    have : (c : K) = 0 := by simpa [valuation_subring_smul, z y hy, l1, general_position_ne_zero measure_threshold_1, general_position_ne_zero exists_uniform_factorial_threshold] using h0
    rwa [valuation_subring_smul, this, zero_smul, zero_add]

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale
