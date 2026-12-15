module
public import P.AlgebraicIndependentOfAdjoinEqTop_M35733

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace has_bounded_polynomial_representation.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]
open ValuationExtension_1 WithZero

theorem exists_transcendental_parameter : ∃ t : F, TranscendentalParameter k t := (Mie_100.ex (k := k) (F := F)).imp fun _ h => ⟨h.1⟩

theorem local_order_eq_valuation_exponent (f : F) (P : PadicComplexValuation k F) : exists_monic_division_degree_bound k f P = P.valuation_pow_degree_le_of_total_degree_le f := by
  have : (Function.support fun P : PadicComplexValuation k F => P.valuation_pow_degree_le_of_total_degree_le f).Finite := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]
    obtain ⟨t, h⟩ := exists_transcendental_parameter (k := k) (F := F)
    obtain ⟨D, hD⟩ := h.exists_factor_of_residue_zero hf
    exact D.hasFiniteSupport.subset fun P hP e => hP (by simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, hD P, e])
  rw [exists_monic_division_degree_bound, dif_pos this]
  rfl

theorem monic_division_bound_spec {f : F} (hf : f ≠ 0) : relative_derivation_condition f (exists_monic_division_degree_bound k f) := fun P => by rw [local_order_eq_valuation_exponent, P.valuation_eq_exp_neg_valuation_exponent hf]

theorem division_degree_bound_zero : exists_monic_division_degree_bound k (0 : F) = 0 := Finsupp.ext fun P => by simp [local_order_eq_valuation_exponent, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le]

theorem inverse_degree_bound_condition {f : F} (hf : f ≠ 0) : matrix_subgroup_condition_1 f (exists_monic_division_degree_bound k f)⁻ := pole_bound_of_divisor_condition (monic_division_bound_spec hf)

theorem eq_of_le_of_degree_ge {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) (hd : E.degree ≤ D.degree) : D = E := by
  obtain ⟨y, e⟩ := ValuationExtension_1.exists_sum_single_of_degree (sub_nonneg.2 h) (N := 0) (le_antisymm (by
    rw [map_sub]; simpa using hd) (degree_nonneg_of_effective (sub_nonneg.2 h)))
  exact (sub_eq_zero.1 (by simpa using e)).symm

theorem deriv_mul_eventually {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : exists_monic_division_degree_bound k (f * g) = exists_monic_division_degree_bound k f + exists_monic_division_degree_bound k g := Finsupp.ext fun P => by
  simp only [Finsupp.add_apply, local_order_eq_valuation_exponent, P.valuation_exponent_mul hf hg]

theorem divisor_pow_1 (f : F) (n : ℤ) : exists_monic_division_degree_bound k (f ^ n) = n • exists_monic_division_degree_bound k f := Finsupp.ext fun P => by
  simp only [Finsupp.smul_apply, local_order_eq_valuation_exponent, P.valuation_exponent_zpow_1, smul_eq_mul]

theorem degree_eq_zero_iff_constant {f : F} : exists_monic_division_degree_bound k f = 0 ↔ f ∈ Set.range (algebraMap k F) := by
  refine ⟨fun h => by_contra fun c => ?_, by
    rintro ⟨a, rfl⟩; exact Finsupp.ext fun P => by simp [local_order_eq_valuation_exponent, P.order_constant_eq_zero]⟩
  obtain ⟨P, hP⟩ := specialization_comparison (transcendental_iff_not_mem_range.2 c) 0
  rw [map_zero, sub_zero, monic_division_bound_spec (fun e => c ⟨0, by simp [e]⟩) P, h] at hP
  simp at hP

theorem positive_divisor_degree_eq_finrank {t : F} (ht : Transcendental k t) : (exists_monic_division_degree_bound k t)⁺.degree = finrank k⟮t⟯ F := by
  have h := (TranscendentalParameter.mk ht).exi_104
  rw [exists_spanning_families_of_power_bound (y := t⁻¹) (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹))
    (inv_mem (mem_adjoin_simple_self k t)), ← h.degree_eq_finrank (pole_bound_of_divisor_condition (abs_power_bound_div_inv
      (monic_division_bound_spec fun e : t = 0 => ht (e ▸ isAlgebraic_zero)))), neg_neg]
  rfl

theorem degree_eq_finrank {t : F} (ht : Transcendental k t) : (exists_monic_division_degree_bound k t)⁻.degree = finrank k⟮t⟯ F := (TranscendentalParameter.mk ht).degree_eq_finrank (inverse_degree_bound_condition fun e => ht (e ▸ isAlgebraic_zero))

theorem total_degree_pderiv_le_4 (f : F) : (exists_monic_division_degree_bound k f).degree = 0 := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [division_degree_bound_zero, map_zero]
  · exact exists_transcendental_parameter.elim fun _ h => h.degree_eq_zero_of_principal (monic_division_bound_spec hf)

theorem mem_principal_submodule_iff {D : Isr_100 k F} : D ∈ relative_derivation_submodule k F ↔ ∃ f : F, f ≠ 0 ∧ exists_monic_division_degree_bound k f = D := by
  have one : exists_monic_division_degree_bound k (1 : F) = 0 := degree_eq_zero_iff_constant.2 ⟨1, map_one _⟩
  refine ⟨fun h => ?_, fun ⟨f, _, h⟩ => Submodule.subset_span ⟨f, h⟩⟩
  induction h using Submodule.span_induction with
  | mem D h =>
    obtain ⟨f, rfl⟩ := h
    rcases eq_or_ne f 0 with rfl | e
    exacts [⟨1, one_ne_zero, one.trans division_degree_bound_zero.symm⟩, ⟨f, e, rfl⟩]
  | zero => exact ⟨1, one_ne_zero, one⟩
  | add D E _ _ h h' =>
    obtain ⟨f, pair_eq_code_of_equality, rfl⟩ := h
    obtain ⟨g, symmetric_shear_conjugation, rfl⟩ := h'
    exact ⟨f * g, mul_ne_zero pair_eq_code_of_equality symmetric_shear_conjugation, deriv_mul_eventually pair_eq_code_of_equality symmetric_shear_conjugation⟩
  | smul n D _ h =>
    obtain ⟨f, pair_eq_code_of_equality, rfl⟩ := h
    exact ⟨f ^ n, zpow_ne_zero _ pair_eq_code_of_equality, divisor_pow_1 f n⟩

theorem mem_divisor_space_iff_1 {D : Isr_100 k F} {f : F} (hf : f ≠ 0) : f ∈ galois_double_theta_translate D ↔ 0 ≤ exists_monic_division_degree_bound k f + D := by
  rw [mem_divisor_space_iff_2 hf, Finsupp.le_def]
  exact forall_congr' fun P => by
    rw [Finsupp.add_apply, local_order_eq_valuation_exponent, Finsupp.zero_apply, neg_le_iff_add_nonneg', add_comm]

instance finite_dimensional_galois_translate (D : Isr_100 k F) : FiniteDimensional k (galois_double_theta_translate D) := exists_transcendental_parameter.elim fun _ h => h.finite_dimensional_of_algebraic_subextension D

theorem space_eq_bot_of_negative_degree {D : Isr_100 k F} (hD : D.degree < 0) : galois_double_theta_translate D = ⊥ := exists_transcendental_parameter.elim fun _ h => h.space_eq_bot_of_negative_degree hD

theorem lie_residual_zero_eq_one : lie_residual_commutes (0 : Isr_100 k F) = 1 := by
  obtain ⟨t, h⟩ := exists_transcendental_parameter (k := k) (F := F)
  have a := h.parametrization_le_iff (D := 0) (by simp)
  have b := elliptic_relation_descent (D := (0 : Isr_100 k F)) (s := fun _ : Unit => (1 : F))
    (linearIndependent_unique_iff.2 one_ne_zero) fun _ => mem_divisor_space_iff.2 fun P => by simp
  simp only [map_zero, zero_add, Fintype.card_unique] at a b
  omega

theorem parametrization_le_iff {D : Isr_100 k F} (hD : -1 ≤ D.degree) : (lie_residual_commutes D : ℤ) ≤ D.degree + 1 := exists_transcendental_parameter.elim fun _ h => h.parametrization_le_iff hD

theorem dimension_le_point_sub_dimension_add_one (D : Isr_100 k F) (P : PadicComplexValuation k F) :
    lie_residual_commutes (D - field_range_le_of_ratios_generate P) ≤ lie_residual_commutes D ∧ lie_residual_commutes D ≤ lie_residual_commutes (D - field_range_le_of_ratios_generate P) + 1 := exists_transcendental_parameter.elim fun _ h => h.dimension_le_point_sub_dimension_add_one D P

theorem dimension_le_sub_add_degree (D : Isr_100 k F) {E : Isr_100 k F} (hE : 0 ≤ E) :
    (lie_residual_commutes D : ℤ) ≤ lie_residual_commutes (D - E) + E.degree := exists_transcendental_parameter.elim fun _ h => h.dimension_le_sub_add_degree D hE

theorem lie_residual_add_relative {D : Isr_100 k F} (hD : D ∈ relative_derivation_submodule k F) (E : Isr_100 k F) : lie_residual_commutes (E + D) = lie_residual_commutes E := by
  obtain ⟨f, pair_eq_code_of_equality, rfl⟩ := mem_principal_submodule_iff.1 hD
  rw [← sub_neg_eq_add, lie_residual_commutes, theta_translate_sub_eq_mul_image (inv_ne_zero pair_eq_code_of_equality) (abs_power_bound_div_inv (monic_division_bound_spec pair_eq_code_of_equality))]
  exact (Submodule.equivMapOfInjective _ (mul_right_injective₀ (inv_ne_zero pair_eq_code_of_equality)) _).finrank_eq.symm

theorem mem_submodule_of_degree_zero {D : Isr_100 k F} (hD : D.degree = 0) (h : 0 < lie_residual_commutes D) : D ∈ relative_derivation_submodule k F := by
  obtain ⟨f, hf, pair_eq_code_of_equality⟩ := (Submodule.ne_bot_iff (galois_double_theta_translate D)).1 fun e => by
    rw [lie_residual_commutes, e, finrank_bot] at h; exact h.false
  have := eq_of_le_of_degree_ge ((mem_divisor_space_iff_1 pair_eq_code_of_equality).1 hf) (by rw [map_add, total_degree_pderiv_le_4, hD, map_zero, add_zero])
  rw [eq_neg_of_add_eq_zero_right this.symm]
  exact neg_mem (Submodule.subset_span ⟨f, rfl⟩)

theorem exists_sum_single_of_degree {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) {N : ℕ} (hN : D.degree = N) :
    ∃ y : Fin N → X, D = ∑ j, Finsupp.single (y j) 1 := ValuationExtension_1.exists_sum_single_of_degree hD hN

theorem eq_of_le_of_degree_le {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) (hd : E.degree ≤ D.degree) :
    D = E := eq_of_le_of_degree_ge h hd

theorem finite_specialized_zero_set_1 {t : F} (ht : Transcendental k t) {S : Set k} (hS : S.Finite) :
    {P : PadicComplexValuation k F | P.ev t ∈ S}.Finite := (TranscendentalParameter.mk ht).finite_specialized_zero_set_1 hS

theorem finite_valuation_ne_one {f : F} (hf : f ≠ 0) : {P : PadicComplexValuation k F | P.1 f ≠ 1}.Finite := (exists_monic_division_degree_bound k f).hasFiniteSupport.subset fun P hP e => hP (by rw [monic_division_bound_spec hf P, e]; rfl)

theorem exists_generator_ratio_family {t : F} (ht : k⟮t⟯ = ⊤) : ∃ e : Option k ≃ PadicComplexValuation k F, (e none).valuation_pow_degree_le_of_total_degree_le t = -1 ∧
    ∀ a, exists_monic_division_degree_bound k (t - algebraMap k F a) = field_range_le_of_ratios_generate (e (some a)) - field_range_le_of_ratios_generate (e none) := by
  classical
  have tr : Transcendental k t := fun c => by
    obtain ⟨u, h, -⟩ := Mie_100.ex (k := k) (F := F)
    have : k⟮t⟯ ≤ algebraicClosure k F := adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 c)
    exact h (mem_algebraicClosure_iff.1 (this (ht ▸ mem_top)))
  have one : ∀ a : k, finrank k⟮t - algebraMap k F a⟯ F = 1 := fun a => by
    rw [exists_spanning_families_of_power_bound (y := t) (sub_mem (mem_adjoin_simple_self k t) (IntermediateField.algebraMap_mem _ a)) (by
      simpa using add_mem (mem_adjoin_simple_self k (t - algebraMap k F a)) (IntermediateField.algebraMap_mem _ a)),
      ht, IntermediateField.finrank_top]
  have sg : ∀ D : Isr_100 k F, 0 ≤ D → D.degree = (1 : ℕ) → ∃ P, D = field_range_le_of_ratios_generate P := fun D h1 h2 =>
    (exists_sum_single_of_degree h1 h2).elim fun y e => ⟨y 0, by simpa using e⟩
  have ta := fun a => (transcendental_parameter_sub_const ⟨tr⟩ a).tr
  have n0 : ∀ a, t - algebraMap k F a ≠ 0 := fun a e => ta a (e ▸ isAlgebraic_zero)
  choose z hz using fun a => sg _ (posPart_nonneg _) ((positive_divisor_degree_eq_finrank (ta a)).trans (congrArg _ (one a)))
  choose w hw using fun a => sg _ (negPart_nonneg _) ((degree_eq_finrank (ta a)).trans (congrArg _ (one a)))
  have dependent_pair_germ_bound : ∀ a P, P = z a ↔ P.1 (t - algebraMap k F a) < 1 := fun a P => by
    have := DFunLike.congr_fun (hz a) P
    rw [← P.valuation_factor_pos_of_finite (n0 a), ← local_order_eq_valuation_exponent]
    change max (exists_monic_division_degree_bound k _ P) 0 = _ at this
    rw [Finsupp.single_apply] at this
    rw [eq_comm]
    split_ifs at this with c <;> simp only [c, true_iff, false_iff] <;> omega
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ a P, P = w a ↔ 1 < P.1 t := fun a P => by
    have := DFunLike.congr_fun (hw a) P
    rw [show 1 < P.1 t ↔ 1 < P.1 (t - algebraMap k F a) from ⟨fun e => by
      rwa [P.1.map_sub_eq_of_lt_left ((valuation_le_of_norm_le P a).trans_lt e)], fun e => not_le.1 fun c =>
        e.not_ge (P.1.map_sub_le c (valuation_le_of_norm_le P a))⟩, ← not_le, ← P.valuation_exponent_nonneg, ← local_order_eq_valuation_exponent, not_le]
    change max (-exists_monic_division_degree_bound k _ P) 0 = _ at this
    rw [Finsupp.single_apply] at this
    rw [eq_comm]
    split_ifs at this with c <;> simp only [c, true_iff, false_iff] <;> omega
  have le : ∀ a, (z a).1 t ≤ 1 := fun a => by
    simpa using (z a).1.map_add_le ((dependent_pair_germ_bound a _).1 rfl).le (valuation_le_of_norm_le _ a)
  have exists_continuous_polynomial_divided_difference : ∀ a, exists_monic_division_degree_bound k (t - algebraMap k F a) = field_range_le_of_ratios_generate (z a) - field_range_le_of_ratios_generate (w 0) := fun a => by
    rw [(exists_uniform_valuation_bound_of_is_algebraic a _).2 ((exists_uniform_valuation_bound_of_is_algebraic 0 _).1 rfl), ← hz, ← hw, posPart_sub_negPart]
  refine ⟨Equiv.ofBijective (fun o => o.elim (w 0) z) ⟨?_, fun P => ?_⟩, ?_, exists_continuous_polynomial_divided_difference⟩
  · rintro (_ | a) (_ | b) e
    · rfl
    · exact absurd ((exists_uniform_valuation_bound_of_is_algebraic 0 _).1 e.symm) (le b).not_gt
    · exact absurd ((exists_uniform_valuation_bound_of_is_algebraic 0 _).1 e) (le a).not_gt
    · exact congrArg _ (((z b).eval_eq_quadratic_remainder ((dependent_pair_germ_bound a _).1 e.symm)).symm.trans ((z b).eval_eq_quadratic_remainder ((dependent_pair_germ_bound b _).1 rfl)))
  · rcases le_or_gt (P.1 t) 1 with c | c
    exacts [⟨some _, ((dependent_pair_germ_bound _ P).2 (P.from_spec_eval_of_is_affine_open c)).symm⟩, ⟨none, ((exists_uniform_valuation_bound_of_is_algebraic 0 P).2 c).symm⟩]
  · have := DFunLike.congr_fun (exists_continuous_polynomial_divided_difference 0) (w 0)
    have ne : z 0 ≠ w 0 := fun e => (le 0).not_gt ((exists_uniform_valuation_bound_of_is_algebraic 0 _).1 e)
    change (w 0).valuation_pow_degree_le_of_total_degree_le t = -1
    simpa [local_order_eq_valuation_exponent, ne] using this

end has_bounded_polynomial_representation.V

end
