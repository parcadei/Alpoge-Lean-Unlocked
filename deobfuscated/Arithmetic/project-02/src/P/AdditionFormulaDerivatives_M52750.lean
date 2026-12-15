import P.ExistsPolynomialLiftWithSupport_M06234

noncomputable section

namespace w_arith.EffectiveForm_1

open Module IntermediateFieldIndependence_2 DynamicalSetting_1 ValuedFieldExtensions_5 FieldArithmetic_2
open ValuedFieldExtensions_5.RingExpr (measure_estimate_of_continuous_graph)
open scoped Classical

namespace FiniteFieldSubsets

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {τ : Ω}

theorem eventually_trivial_on_finite_set (hM : ValuationActionHypotheses L τ) (S : Finset Ω) : uniform_extension_property fun b : AbsoluteValueExtensionPoint L τ => ∀ a ∈ S, a ≠ 0 → b.1 a = 1 := by
  refine Finset.induction_on S ⟨1, one_ne_zero, fun b _ a ha _ => by simp at ha⟩ fun c S _ ih => ?_
  have hc : uniform_extension_property fun b : AbsoluteValueExtensionPoint L τ => c ≠ 0 → b.1 c = 1 := by
    by_cases h : c = 0
    · exact ⟨1, one_ne_zero, fun _ _ h' => absurd h h'⟩
    · exact ⟨c, h, fun _ hb _ => hb⟩
  obtain ⟨w, hw, hw'⟩ := hM.both _ _ hc ih
  exact ⟨w, hw, fun b hb => (Finset.forall_mem_insert _ _ _).2 (hw' b hb)⟩

theorem valuation_action_estimate (hM : ValuationActionHypotheses L τ) {I : Type} [Finite I] (s : I → Ω) :
    Isn_100 fun b : AbsoluteValueExtensionPoint L τ => Real.log (⨆ i, (b.1 (s i) : ℝ)) := by
  have := Fintype.ofFinite I
  have mem : ∀ i, s i ∈ Finset.univ.image s := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨N, -, hN, -⟩ := hM.level ⟨⊥, inferInstance⟩ (Finset.univ.image s)
  refine ⟨⟨N, fun b b' h => congrArg Real.log (iSup_congr fun i => by rw [h _ (hN _ (mem i))])⟩, ?_⟩
  obtain ⟨w, hw, hw'⟩ := eventually_trivial_on_finite_set hM (Finset.univ.image s)
  refine ⟨w, hw, fun b hb => ?_⟩
  show Real.log _ = 0
  rcases isEmpty_or_nonempty I with h | h
  · simp
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => (b.1 (s i) : ℝ))
    rw [← hi]
    by_cases h0 : s i = 0
    · simp [h0]
    · simp [hw' b hb _ (mem i) h0]

theorem log_sup_difference_estimate (hM : ValuationActionHypotheses L τ) {I J : Type} [Finite I] [Finite J] (s : I → Ω) (t : J → Ω) {c : ℝ} (hc : 0 < c)
    (f : AbsoluteValueExtensionPoint L τ → ℝ) (e : ∀ b, c * f b = Real.log (⨆ i, (b.1 (s i) : ℝ)) - Real.log (⨆ i, (b.1 (t i) : ℝ)))
    (h : 0 ≤ mul_volume_ball_le_lintegral_of_circle_average f) : period_embedding_of_projective_criterion L τ t ≤ period_embedding_of_projective_criterion L τ s := by
  have sf : Isn_100 f := by
    have := hM.map₂ (fun x y => c⁻¹ * (x - y)) _ _ (by simp) (valuation_action_estimate hM s) (valuation_action_estimate hM t)
    simpa only [← e, inv_mul_cancel_left₀ hc.ne'] using this
  have sc : Isn_100 (c • f) := hM.map₂ (fun x _ => c * x) f f (by simp) sf sf
  have h1 := hM.valuation_extension_condition_77.add _ _ sc (valuation_action_estimate hM t)
  have e2 : (c • f + fun b : AbsoluteValueExtensionPoint L τ => Real.log (⨆ i, (b.1 (t i) : ℝ))) =
      fun b : AbsoluteValueExtensionPoint L τ => Real.log (⨆ i, (b.1 (s i) : ℝ)) := funext fun b => by simp [e]
  rw [e2, hM.valuation_extension_condition_77.smul _ _ sf] at h1
  unfold period_embedding_of_projective_criterion
  rw [h1]
  exact le_add_of_nonneg_left (mul_nonneg hc.le h)

theorem addition_formula_derivatives {c : ℕ} {ε h u : ℝ} (hε : 0 < ε) (hh : 0 ≤ h) (hu : u ≤ c * (h + 1)) :
    u / ((c * ⌈ε⁻¹⌉₊ : ℕ) + 1) ≤ ε * h + c := by
  have h1 : 1 ≤ ε * ⌈ε⁻¹⌉₊ := by
    simpa [hε.ne'] using mul_le_mul_of_nonneg_left (Nat.le_ceil ε⁻¹) hε.le
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ ⌈ε⁻¹⌉₊ := Nat.cast_nonneg _
  rw [div_le_iff₀ (by positivity)]
  push_cast
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc hh)
  have h3 := mul_nonneg hε.le hh
  have h4 := mul_nonneg hc (mul_nonneg hc hk)
  nlinarith

end FiniteFieldSubsets

open FiniteFieldSubsets in
theorem polynomial_core_property : index_block_hypothesis := by
  intro valuation_test_element hP h_loc_2605 D PeriodUniformization A h_loc_16413 hA P _ V κ _ a R h_arg_13017 hypersurface_presentation_inr thin f ε ⟨I, J, S, T, n, first_factor_relation_of_product, hS, hT, hf⟩ h_arg_5848
  have := hS.1.1
  have := hT.1.1
  have hQ : supported_family_condition V (fun π => I π ⊕ J π) fun π τ => Sum.elim (S π τ) (T π τ) := ⟨hS.1.pol_100 hT.1,
    A.elim (P := Σ π, I π ⊕ J π) (V := fun p => V p.1) (I := fun p => I p.1) (J := fun p => J p.1)
      (f := fun p τ => Sum.elim (S p.1 τ) (T p.1 τ)) (fun p => p.2)
      (fun _ _ ρ h_loc_4204 i => A.pull (ρ := fun p => ⟨(ρ p).1, i p⟩) hS.2 (h_loc_4204.finsum_sigma_of_finite_support.bounded_sum_sigma_lift _))
      (fun _ _ ρ h_loc_4204 i => A.pull (ρ := fun p => ⟨(ρ p).1, i p⟩) hT.2 (h_loc_4204.finsum_sigma_of_finite_support.bounded_sum_sigma_lift _))⟩
  obtain ⟨c, scaled_matrix_product_expansion, hc⟩ := hA P V κ a R h_arg_13017 hypersurface_presentation_inr thin _ _ hQ
  obtain ⟨C, residue_difference_mem, hC⟩ := h_loc_16413 P I J _ (fun π => c π * ⌈(ε π)⁻¹⌉₊) hS.1 hT.1 (polynomial_relation_image D PeriodUniformization hypersurface_presentation_inr hQ) (scaled_matrix_product_expansion.mul h_arg_5848.bounded_sum_nat_ceil)
  refine ⟨fun π => c π + |C π|, scaled_matrix_product_expansion.derivation_valuation_bound_mono.bounded_sum_absolute_value_add residue_difference_mem.valuation_lifting_of_independent_triple, fun π hε hm σ y hy E _ _ _ X hE => ?_⟩
  have hn : (0 : ℝ) < n π + 1 := by positivity
  have lie_generators_eq_smul : ∀ {k : Type} [Field k] (x : V π → k) (v v' : AbsoluteValue k ℝ), (n π + 1) * f π ⟨k, x, v⟩ =
      Real.log (⨆ i, v (S π ⟨k, x, v'⟩ i)) - Real.log (⨆ i, v (T π ⟨k, x, v'⟩ i)) := fun x v v' =>
    (hf π _).2.2.trans (congrArg₂ _ (congrArg _ (iSup_congr fun i => congrArg v (alg_100 hS π x _ _ i)))
      (congrArg _ (iSup_congr fun i => congrArg v (alg_100 hT π x _ _ i))))
  let s : I π → base_field := S π ⟨base_field, y, .trivial⟩
  let t : J π → base_field := T π ⟨base_field, y, .trivial⟩
  have s0 : s ≠ 0 := (hf π ⟨base_field, y, .trivial⟩).1
  have t0 : t ≠ 0 := (hf π ⟨base_field, y, .trivial⟩).2.1
  have h1 := hC π (by
    rintro L τ hτ s - t - ⟨x, hx, e⟩
    obtain rfl : s = S π ⟨ℂ, x, .trivial⟩ := funext fun i => e (.inl i)
    obtain rfl : t = T π ⟨ℂ, x, .trivial⟩ := funext fun i => e (.inr i)
    exact log_sup_difference_estimate (valuation_test_element.mean L ℂ τ hτ) _ _ hn _ (fun b => lie_generators_eq_smul x (measure_estimate_of_continuous_graph b.1) .trivial) (hm L τ hτ x hx))
    σ s s0 t t0 ⟨σ ∘ y, hy, fun i => (FieldArithmetic_2.map hQ π σ y .trivial _ i).symm⟩
  have h0 : 0 ≤ ht (y ∘ a π) := (hP.part.1 _ _ (y ∘ a π) _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have h2 := addition_formula_derivatives (u := ht (Sum.elim s t)) hε h0 (hc π σ y .trivial hy).1
  choose y₀ hy₀ using hE
  obtain rfl : y = algebraMap E base_field ∘ y₀ := funext fun v => (hy₀ v).symm
  obtain ⟨fs, eval_sum_smul_basis⟩ := (hP.sum E X _ s fun i => ⟨_, (FieldArithmetic_2.map hS π _ y₀ .trivial _ i).symm⟩).1 s0
  obtain ⟨exists_common_period_mod_ideal, exists_unique_adic_variable_lift⟩ := (hP.sum E X _ t fun i => ⟨_, (FieldArithmetic_2.map hT π _ y₀ .trivial _ i).symm⟩).1 t0
  obtain ⟨-, add, smul, -⟩ := h_loc_2605 E X
  obtain ⟨f1, e1⟩ := smul (fun v => Real.log (⨆ i, v (t i))) (-1) exists_common_period_mod_ideal
  obtain ⟨f2, e2, -⟩ := add (fun v => Real.log (⨆ i, v (s i))) _ fs f1
  obtain ⟨map_ring_bifiltration_exp_mul_exp, spe_100⟩ := smul _ (n π + 1 : ℝ)⁻¹ f2
  have e : (fun v => f π ⟨base_field, algebraMap E base_field ∘ y₀, v⟩) = fun v => (n π + 1 : ℝ)⁻¹ *
      (Real.log (⨆ i, v (s i)) + -1 * Real.log (⨆ i, v (t i))) := funext fun v => by
    rw [eq_inv_mul_iff_mul_eq₀ hn.ne', lie_generators_eq_smul _ v .trivial, neg_one_mul, ← sub_eq_add_neg]
  rw [e]
  refine ⟨map_ring_bifiltration_exp_mul_exp, ?_⟩
  rw [spe_100, e2, e1, eval_sum_smul_basis, exists_unique_adic_variable_lift, le_inv_mul_iff₀ hn]
  have hd : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  generalize ht ((algebraMap E base_field ∘ y₀) ∘ a π) = h at *
  have h3 : height_1 t - height_1 s ≤ ε π * h + (c π + |C π|) := by linarith [le_abs_self (C π)]
  have h4 := mul_le_mul_of_nonneg_left h3 hd
  have h5 : 0 ≤ n π * (finrank ℚ E * (ε π * h + (c π + |C π|))) := by positivity
  linarith

end w_arith.EffectiveForm_1
