import P.ExistsUniformTraceBound_M38824
import P.SpanProductsEqProductSpans_M84341
import P.CoordinatePowMemOfHomogeneousSystem_M56868
import P.WeightedMomentMemMono_M24179
import P.UpZero_M75838
import P.ValuationBoundOfCanonicalData_M31002

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

open ValuedSubspaces.valuation_extension_condition exists_admissible_degree

theorem monodromy_scale_comparison {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {ρ : ℕ} {b : Valuation Ω ℝ≥0}
    {S : FiniteFieldFamily L} {M : AnalyticLocalSection Ω F S} {P : Finset S.monodromy_comparison_condition} {ω : Ω} {io : S.monodromy_comparison_condition → Fin ρ} {la : Fin ρ → Ω}
    (h : ScaleHierarchy b M P ω io la) {V : ValuationSubring F} (hV : PolynomialTraceRealization b V) (a : F) (j : Fin ρ) :
    a • up F (Pi.single j (1 : Ω)) ∈ map_aeval_eq_zero_of_ker_le V a (bounded_aeval_of_common_denominator F la) := by
  have h0 : la j ≠ 0 := fun e => by simpa [e] using h.size j
  have := smul_mem_integral_differential_span (hV (la j)⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (h.size j)))
    (exists_finite_eval_expansion (V := V) a (show _ ∈ bounded_aeval_of_common_denominator F la from ⟨j, rfl⟩))
  rwa [smul_comm, ← Int_103.up_smul, ← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ h0] at this

theorem valuation_field_bound : valuation_ramification_condition_3 := by
  intro o hS hL L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G k ω la τ hF hG hR hl
  obtain ⟨d₀, hd⟩ := o.valuation_extension_data_2 L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF n G hG τ
  obtain ⟨⟨J, blo_104⟩, hs⟩ := hS L Ω F t hB hg E.X b S M hP.model P hP G k hR
  choose s hs using hs
  obtain ⟨Γ, hΓ⟩ := hL L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G k hF hR
  set B : Finset (GermExpressionBound F ρ) := Finset.image₂ (· • ·) J (Finset.univ.image fun j => up F (Pi.single j (la j))) with h_le_2249
  have u0 := fun β => mul_ne_zero (hR.1.ne β) (pow_ne_zero (k β) (FilteredValuationUnit.indexed_polynomial_ne_zero (P := P) hP.model.pre β))
  have hB' : ∀ β V, EtaleSolution M P β V → exists_kernel_vector_or_bounded_multiplier B V = map_aeval_eq_zero_of_ker_le V (G β * indexed_univariate_polynomial M P β ^ k β) (bounded_aeval_of_common_denominator F la) := fun β V hV => by
    rw [exists_kernel_vector_or_bounded_multiplier, h_le_2249, Finset.coe_image₂, span_products_eq_product_spans (u0 β) (blo_104 β V hV), Finset.coe_image, Finset.coe_univ, Set.image_univ, bounded_aeval_of_common_denominator]
  have differential_field_condition_11 : ∀ g ∈ B, g.2 = 0 := fun g hg => by
    simp only [h_le_2249, Finset.mem_image₂, Finset.mem_image] at hg
    obtain ⟨_, -, _, ⟨j, -, rfl⟩, rfl⟩ := hg
    simp [up]
  have gi : ∀ T : Finset (GermExpressionBound F ρ), integral_and_residue_independent (T.image fun g => (eval_tagged_role g 0 0 0 : ValuedLinearData Ω F ρ)) = T := fun T => by
    rw [integral_and_residue_independent, Finset.image_image]
    exact Finset.image_id
  set d := (d₀.image fun i => eval_tagged_role 0 i.s (la * i.e) i.φ) ∪ (Γ ∪ B).image fun g => (eval_tagged_role g 0 0 0 : ValuedLinearData Ω F ρ) with h_diff_20
  have g1 : Γ ∪ B ⊆ integral_and_residue_independent d := (gi _).ge.trans (Finset.image_subset_image Finset.subset_union_right)
  have g2 : ∀ g ∈ integral_and_residue_independent d, g = 0 ∨ g ∈ Γ ∨ g ∈ B := fun g hg => by
    simp only [integral_and_residue_independent, h_diff_20, Finset.mem_image, Finset.mem_union] at hg
    obtain ⟨_, ⟨i, -, rfl⟩ | ⟨g, hg, rfl⟩, rfl⟩ := hg
    exacts [.inl rfl, .inr hg]
  have valuation_bound_polynomial_eval : ∀ β ∈ P, up F (exi_101 P io la β) ∈ bounded_aeval_of_common_denominator F la := fun β h => ⟨io β, by simp [exi_101, h]⟩
  have chart_linear_comp_eq_transition : ∀ β, exi_101 P io la (S.adj_100 β) = exi_101 P io la β := fun β => by simp only [exi_101, adjoint_mem_or_iff, hA.adj_100]
  refine ⟨d, ((P.image fun β => s β • up F (exi_101 P io la β)) ∪ B).image fun g => eval_tagged_role g 0 0 0, ⟨fun i hi => ?_, ?_⟩,
    ⟨d₀, hd, fun V => ?_, fun i hi => ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi), rfl⟩⟩,
    fun β V hV => ?_, fun β V hV g hg => ?_, fun β V hV => ?_, fun β V hV => ?_⟩
  · simp only [h_diff_20, Finset.mem_image, Finset.mem_union] at hi
    obtain ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ := hi <;> rfl
  · have e : (la * ·) '' (eval_sum_smul_basis d₀ : Set (Fin ρ → Ω)) = insert 0 (.range fun j => Pi.single j (la j)) := by
      rw [hd.exists_uniformization_lattice.2, Set.image_insert_eq, mul_zero, ← Set.range_comp]
      congr 2
      ext j i
      by_cases h : i = j <;> simp [h]
    rw [eval_sum_smul_basis, h_diff_20, Finset.image_union, Finset.coe_union, Set.union_eq_self_of_subset_right, ← e]
    · simp [eval_sum_smul_basis, Set.image_image, eval_tagged_role]
    · have h0 : (0 : Fin ρ → Ω) ∈ (la * ·) '' (eval_sum_smul_basis d₀ : Set (Fin ρ → Ω)) := e ▸ Set.mem_insert _ _
      simp only [Finset.coe_image, Set.image_image, eval_tagged_role, eval_sum_smul_basis] at h0 ⊢
      rintro _ ⟨_, -, rfl⟩
      exact h0
  · simp only [exists_injective_matrix_extension, h_diff_20, Finset.sup_union, Finset.sup_image]
    exact sup_eq_left.2 (by simp [eval_tagged_role])
  · rw [← (hΓ β V hV).1, show exists_combined_theta_data d V = (integral_and_residue_independent d).sup fun g => V.valuation g.2 by rw [integral_and_residue_independent, Finset.sup_image]; rfl]
    refine le_antisymm (Finset.sup_le fun g hg => ?_) (Finset.sup_mono (Finset.subset_union_left.trans g1))
    obtain rfl | h | h := g2 g hg
    · simp
    · exact Finset.le_sup (f := fun g : GermExpressionBound F ρ => V.valuation g.2) h
    · simp [differential_field_condition_11 g h]
  · obtain rfl | h | h := g2 g hg
    · simp
    · refine chart_bound_le_of_column_choice ?_ ((hΓ β V hV).2 g h)
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact exists_finite_eval_expansion _ (Set.mem_insert _ _)
      · exact germ_bound_of_dvd (Set.subset_insert _ _) (monodromy_scale_comparison hl
          (fun _ ha => hV.1 _ (M.algebra_map_mem_of_valuation_le_one o.k.has_100 hP.model.toCompatibleValuationReductions β ha)) _ j)
    · rw [differential_field_condition_11 g h, zero_smul, sub_zero]
      exact germ_bound_of_dvd (Set.subset_insert _ _) ((hB' β V hV).le (Submodule.subset_span h))
  · rw [← hB' β V hV, gi]
    exact le_inf (Submodule.span_mono (Finset.subset_union_right.trans g1))
      (Submodule.span_mono Finset.subset_union_right)
  · have e : ∀ β₀ ∈ P, s β₀ • up F (exi_101 P io la β₀) - (if β = β₀ ∨ S.adj_100 β = β₀ then G β₀ else 0) •
        up F (exi_101 P io la β₀) ∈ map_aeval_eq_zero_of_ker_le V (G β * indexed_univariate_polynomial M P β ^ k β) (bounded_aeval_of_common_denominator F la) := fun β₀ h =>
      sub_smul (s β₀) _ (up F (exi_101 P io la β₀)) ▸ smul_mem_scaled_chart_1 (u0 β) (hs β₀ β V hV) (valuation_bound_polynomial_eval β₀ h)
    rw [gi, exists_kernel_vector_or_bounded_multiplier, Finset.coe_union, Submodule.span_union, show Submodule.span V (B : Set (GermExpressionBound F ρ)) = _ from
      hB' β V hV]
    refine le_antisymm (sup_le (Submodule.span_le.2 fun g hg => ?_) le_sup_right) (sup_le (chart_bound_le_of_column_choice ?_) le_sup_right)
    · obtain ⟨β₀, h, rfl⟩ := Finset.mem_image.1 hg
      refine (Submodule.sub_mem_iff_left _ (Submodule.mem_sup_left ?_)).1 (Submodule.mem_sup_right (e β₀ h))
      split_ifs with h'
      · rcases h' with rfl | rfl
        · exact exists_finite_eval_expansion _ rfl
        · exact smul_mem_scaled_chart_1 (hR.1.ne β) (hV.1 _ (hR.1.adj_100 β)) (by rw [chart_linear_comp_eq_transition]; rfl)
      · simp
    · rintro _ rfl
      have m : ∀ β₀ ∈ P, β = β₀ ∨ S.adj_100 β = β₀ → G β₀ • up F (exi_101 P io la β₀) ∈ Submodule.span V
          ↑(P.image fun β => s β • up F (exi_101 P io la β)) ⊔ map_aeval_eq_zero_of_ker_le V (G β * indexed_univariate_polynomial M P β ^ k β) (bounded_aeval_of_common_denominator F la) := fun β₀ h h' => by
        have := e β₀ h
        rw [if_pos h'] at this
        exact (Submodule.sub_mem_iff_right _ (Submodule.mem_sup_left (Submodule.subset_span
          (Finset.mem_image_of_mem _ h)))).1 (Submodule.mem_sup_right this)
      by_cases h : β ∈ P
      · exact m β h (.inl rfl)
      by_cases h' : S.adj_100 β ∈ P
      · have := hR.1.adj_100 (S.adj_100 β)
        rw [S.pointwise_refl_eq_1, M.atlas_invariant_under_adjoint] at this
        exact smul_mem_of_div_mem (hR.1.ne _) (hV.1 _ this) (chart_linear_comp_eq_transition β ▸ m _ h' (.inr rfl))
      · simp [exi_101, h, h', Int_103.up_zero]

theorem valuation_basis_condition_holds : valuation_basis_condition_8 := by
  intro o hL L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hc hN hk hl hd
  obtain ⟨d₀, h₀, finite_family_of_valuation_bound, hφ⟩ := hd.padic_complex_valuation_partial_deriv
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := hL L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G c d₀ hF hc h₀
  have pre := hP.model.pre
  have x0 := FilteredValuationUnit.indexed_polynomial_ne_zero (P := P) pre
  have symmetric_shear_conjugation : ∀ β, M.gen E.X β ≠ 0 := fun β h => (o.transcendence_basis_specialization_step.discriminant_error_control L Ω F t hB E.X b S M pre).1.1.ne β (by simp [h])
  set τ := t - algebraMap L Ω c with hτ
  have h_lt_532 : τ ≠ 0 := fun e => by
    obtain ⟨δ, h1, h2, -⟩ := hE.lift
    rw [sub_eq_zero.1 e, h2] at h1
    exact zero_ne_one h1
  have nd : ∀ β ∈ P, w (io β) ≠ 0 ∧ la (io β) * w (io β) = ω ∧ b.1 ω ^ N = b.1 (w (io β)) ^ k β ∧
      b.1 (τ * E.κ (io β) / w (io β)) ≤ 1 ∧ b.1 ω ≤ 1 := fun β h => by
    have e : M.v (S.adj_100 β).1 (M.par β) = b.1 (w (io β)) := by
      rw [← pre.ext (S.adj_100 β).1, ← hA.width β h, map_mul, section_parameter_value_eq_one pre, mul_one]
    have wei_121 : b.1 (w (io β)) ≠ 0 := by
      rw [← e]
      simpa [indexed_univariate_polynomial, h] using x0 β
    have p := (hk.pow β h).2
    refine ⟨by simpa using wei_121, (algebraMap Ω F).injective ?_, e ▸ p, ?_, ?_⟩
    · rw [← hl.node β h, hA.width β h, map_mul, Algebra.smul_def]
    · rw [map_div₀, div_le_one₀ (zero_lt_iff.2 wei_121), ← e]
      exact l1 β h
    · rw [← pow_le_one_iff_of_nonneg zero_le hN.ne', p]
      exact pow_le_one₀ zero_le (pre.par β).1.2.2
  have weighted_unitary_estimate : ∀ j, b.1 (E.κ ⬝ᵥ Pi.single j (la j) * τ) ≤ 1 := fun j => by
    rw [dotProduct_single]
    by_cases h : ∃ β ∈ P, io β = j
    · obtain ⟨β, h, rfl⟩ := h
      obtain ⟨h1, h2, -, h4, h5⟩ := nd β h
      rw [show E.κ (io β) * la (io β) * τ = τ * E.κ (io β) / w (io β) * ω by rw [← h2]; field_simp, map_mul]
      exact mul_le_one' h4 h5
    · rw [hl.one j fun β h1 h2 => h ⟨β, h1, h2⟩, mul_one, mul_comm]
      exact hc.base j
  have antilinear_part_eq : ∀ e ∈ eval_sum_smul_basis d, e ∈ exists_ball_differentiable_scaled_chart b.1 d := fun e he i hi => by
    rw [hd.exists_uniformization_lattice.1 i hi, one_smul]
    exact Submodule.subset_span he
  have e1 : bounded_aeval_of_common_denominator F la ⊆ up F '' exists_ball_differentiable_scaled_chart b.1 d := by
    rintro _ ⟨j, rfl⟩
    exact ⟨_, antilinear_part_eq _ (hd.exists_uniformization_lattice.2.ge (.inr ⟨j, rfl⟩)), rfl⟩
  refine ⟨fun V hV => ?_, c, fun v wed_100 => ?_⟩
  swap
  · obtain ⟨i, hi, -⟩ := Finset.mem_image.1 (hd.exists_uniformization_lattice.2.ge (Set.mem_insert _ _))
    have := wed_100 i hi
    rw [hd.exists_uniformization_lattice.1 i hi, one_smul, hd.exists_uniformization_lattice.2] at this
    clear wed_100
    induction this using Submodule.span_induction with
    | mem e he =>
      obtain rfl | ⟨j, rfl⟩ := he
      exacts [by simp, weighted_unitary_estimate j]
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, add_mul]; exact b.1.map_add_le hx hy
    | smul a x _ hx => rw [Subring.smul_def, dotProduct_smul, smul_eq_mul, mul_assoc, map_mul]; exact mul_le_one' a.2 hx
  obtain ⟨β, hβ⟩ : ∃ β, EtaleSolution M P β V := by
    obtain ⟨β, h⟩ := o.transcendence_basis_specialization_step.centre L Ω F t hB E.X b S M pre V hV
    rcases V.mem_or_inv_mem (indexed_univariate_polynomial M P (S.adj_100 β) / indexed_univariate_polynomial M P β) with h' | h'
    · exact ⟨β, h, h'⟩
    · exact ⟨S.adj_100 β, by rwa [M.atlas_invariant_under_adjoint], by rwa [S.pointwise_refl_eq_1, ← inv_div]⟩
  have sl : padic_power_estimate E d₀ ⊆ padic_power_estimate E d := fun _ ⟨i, hi, e⟩ => (hφ i hi).elim fun j h => ⟨j, h.1, by rw [h.2, e]⟩
  have xV := small_range_analytic_section_condition.monodromy_comparison_of_atlas hP hβ.1 β (.inl rfl)
  have root_system_element : ∀ (a a' : F) e, a' ≠ 0 → a * algebraMap Ω F (E.κ ⬝ᵥ e * τ) / a' ∈ V →
      a • germ_pair_linear_map E.κ (up F e) ∈ map_aeval_eq_zero_of_ker_le V a' (padic_power_estimate E d) := fun a a' e h0 h => by
    convert smul_mem_scaled_chart_1 h0 h (sl (exists_square_decomposition_of_quartic β V hβ.1).1) using 1
    rw [← map_smul, adjoint_generation_eq, weighted_integral_identity.lie_representation_smul_up]
    simp [mul_assoc, h_lt_532]
  obtain ⟨z, m, map_zeta_ratio_inv_action, m1, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, dot_product_singleton_words⟩ : ∃ z m : F, z ^ N * (indexed_univariate_polynomial M P β ^ k β) ^ 2 ∈ V ∧ m ^ N / indexed_univariate_polynomial M P β ^ k β ∈ V ∧
      (indexed_univariate_polynomial M P β ^ 2)⁻¹ • up F (exi_101 P io (1 : Fin ρ → Ω) β) = z • up F (exi_101 P io la β) ∧
      z * algebraMap Ω F (E.κ ⬝ᵥ exi_101 P io la β * τ) ∈ V ∧ lie_representation_of_adjoint_generation E.κ (up F (exi_101 P io la β)) ∈ map_aeval_eq_zero_of_ker_le V m (padic_power_estimate E d) := by
    by_cases h : β ∈ P ∨ S.adj_100 β ∈ P
    swap
    · exact ⟨0, 0, by simp [hN.ne'], by simp [hN.ne'], by simp [exi_101, h, Int_103.up_zero], by simp,
        by simp [exi_101, h, Int_103.up_zero, ← adjoint_generation_eq]⟩
    obtain ⟨⟨h1, h2, h3, h4, -⟩, abv_100, h7⟩ : (w (io β) ≠ 0 ∧ la (io β) * w (io β) = ω ∧
        b.1 ω ^ N = b.1 (w (io β)) ^ k β ∧ b.1 (τ * E.κ (io β) / w (io β)) ≤ 1 ∧ b.1 ω ≤ 1) ∧ ω ≠ 0 ∧
        algebraMap Ω F (w (io β)) = indexed_univariate_polynomial M P β * indexed_univariate_polynomial M P (S.adj_100 β) := by
      simp only [indexed_univariate_polynomial, adjoint_mem_or_iff, h, if_true]
      rcases h with h | h
      · exact ⟨nd β h, (hk.pow β h).1, (hA.width β h).symm⟩
      · exact ⟨by simpa [hA.adj_100, hk.adj_100] using nd _ h, (hk.pow _ h).1,
          by simpa [hA.adj_100, S.pointwise_refl_eq_1, mul_comm] using (hA.width _ h).symm⟩
    have u1 := hV (ω ^ N / w (io β) ^ k β) (by simp [h3, h1])
    have mem_subfield_of_algebraic_sequence := hV (w (io β) ^ k β / ω ^ N) (by simp [h3, h1])
    have triple_sub_one_mul_eq_zero := hV _ h4
    have a0 : algebraMap Ω F (la (io β)) ≠ 0 := by simpa using left_ne_zero_of_mul (h2 ▸ abv_100)
    have := x0 β
    have := x0 (S.adj_100 β)
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (hk.one β).2
    simp only [← h2, map_div₀, map_pow, map_mul, h7] at u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero
    refine ⟨(indexed_univariate_polynomial M P β ^ 2 * algebraMap Ω F (la (io β)))⁻¹, algebraMap Ω F ω, ?_, ?_, ?_, ?_, ?_⟩
    · convert mul_mem mem_subfield_of_algebraic_sequence (pow_mem hβ.2 e) using 1
      simp only [inv_pow, mul_pow, div_pow]
      field_simp
      ring
    · convert mul_mem u1 (pow_mem (small_range_analytic_section_condition.monodromy_comparison_of_atlas hP hβ.1 _ (.inr rfl)) (k β)) using 1
      simp only [← h2, map_mul, h7, mul_pow]
      field_simp
    · ext j
      · by_cases h' : j = io β <;> simp [up, exi_101, h, h']
        field_simp
      · simp [up]
    · convert mul_mem triple_sub_one_mul_eq_zero hβ.2 using 1
      simp only [exi_101, h, if_true, dotProduct_single, map_mul]
      field_simp
    · rw [← one_smul F (lie_representation_of_adjoint_generation _ _)]
      refine root_system_element 1 _ _ (by simpa using abv_100) ?_
      convert triple_sub_one_mul_eq_zero using 1
      simp only [exi_101, h, if_true, dotProduct_single, map_mul, ← h2, h7]
      field_simp
  have u0 := mul_ne_zero (hG.exists_finite_bihomogeneous_relations.ne β) (pow_ne_zero (k β) (x0 β))
  have valuation_bound_polynomial_eval : exi_101 P io la β ∈ eval_sum_smul_basis d := hd.exists_uniformization_lattice.2.ge <| by
    unfold exi_101
    split_ifs
    exacts [.inr ⟨_, rfl⟩, .inl rfl]
  refine ⟨G β, indexed_univariate_polynomial M P β ^ k β, z, m, exi_101 P io la β, (lam β, 1), hG.exists_finite_bihomogeneous_relations.ne β, pow_ne_zero _ (x0 β),
    by rw [finite_family_of_valuation_bound, h₀.size β V hβ.1], ?_, antilinear_part_eq _ valuation_bound_polynomial_eval, ⟨1, _, valuation_bound_polynomial_eval, (one_smul _ _).symm⟩, pow_mem xV _, map_zeta_ratio_inv_action, m1, rfl,
    fun g hg => germ_bound_of_dvd (Set.insert_subset_insert e1) (determinant_product_equations_of_fintype ▸ hd.sec β V hβ g hg), fun g hg => ?_, dot_product_singleton_words,
    fun v wed_100 => ((hd.sub β V hβ).le.trans (sup_le le_sup_left ((germ_bound_of_dvd e1).trans le_sup_right)))
      (Submodule.subset_span wed_100),
    Submodule.mem_sup_left ((hd.sub β V hβ).ge (Submodule.mem_sup_left (exists_finite_eval_expansion _ rfl)))⟩
  · rw [hd.top β V hβ, exists_ring_maps_with_nilpotent_images, ← o.valued_subfield_data L Ω F t hB hg E.X E.l E.k hE.can b S M P hP β V hβ.1, mul_comm (G β), map_div₀]
    have : V.valuation (M.gen E.X β) ≠ 0 := by simpa using symmetric_shear_conjugation β
    field_simp
  · rw [← sub_add_cancel g (g.2 • (lam β, 1)), ← adjoint_generation_eq, map_add, map_smul]
    refine add_mem (map_mem_of_scaled_generators _ ?_ (determinant_product_equations_of_fintype ▸ hd.sec β V hβ g hg))
      (smul_mem_of_generator_smul_mem _ (fun s hs => smul_mem_scaled_chart_1 u0 ?_ (sl hs)) (exists_square_decomposition_of_quartic β V hβ.1).2)
    · rintro _ (rfl | ⟨j, rfl⟩)
      · rw [map_smul, smul_smul]
        exact root_system_element _ _ _ u0 (by rwa [mul_assoc, mul_div_cancel_left₀ _ u0])
      · exact root_system_element _ _ _ u0 (by rw [mul_div_cancel_left₀ _ u0]; exact hV _ (weighted_unitary_estimate j))
    · obtain ⟨i, hi, rfl⟩ := MonotoneSubadditiveFunctional.exists_representative_of_mem_germ_image hg
      rw [← div_div_eq_mul_div, ← valuation_aeval_le_pow V (div_ne_zero u0 (symmetric_shear_conjugation β)), ← hd.top β V hβ]
      exact Finset.le_sup (f := fun i : ValuedLinearData Ω F ρ => V.valuation i.g.2) hi

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale
