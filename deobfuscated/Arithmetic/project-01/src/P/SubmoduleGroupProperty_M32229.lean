import P.ThetaValueTable_M75688
import P.TrdegOfIndependentCoordinatePolynomial_M72208

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : SeparatingFormFamily g k C Γ}

theorem SeparatingFormFamily.automorphic_valuation_bound {l : V (Fin g)} (hl : X.map l = 0) (t : V (Fin g)) :
    trdeg_of_independent_coordinate_polynomials 1 (16 • l) (trdeg_of_independent_coordinate_polynomials 1 t (EvenAutomorphicFunctionConditions X.Ω)) = ex (2 * sym ((16 : ℝ) • t) l) • trdeg_of_independent_coordinate_polynomials 1 t (EvenAutomorphicFunctionConditions X.Ω) := by
  conv_rhs => rw [← (SeparatingFormFamily.automorphic_norm_lattice_theta_function (X := X)).2 l hl]
  rw [period_uniformization_comp, period_uniformization_comp, add_comm, AdjointGeneratingTriple.sym_skew _ t, sym_nsmul_right, AdjointGeneratingTriple.sym_smul_left, smul_smul, ← AdjointGeneratingTriple.determinant_product_equations_add]
  congr 2
  push_cast
  ring

theorem submodule_group_property : lattice_theta_function_mem_span := by
  classical
  intro g k C _ Γ X F hF
  have key (s : Finset (FiniteRelationWitnesses (Fin g) (16 * k))) : ∀ c : _ → ℂ, F = ∑ b, c b • trdeg_of_independent_coordinate_polynomials 1 (field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions X.Ω) →
      (∀ b ∉ s, c b ≠ 0 → derivation_coordinate_condition X.map.ker ((16 : ℝ) • field_range_le_of_ratios_generate b)) → F ∈ Submodule.span ℂ (Set.range X.base_estimate_of_norm_transform) := by
    induction s using Finset.induction with
    | empty =>
      refine fun c e hc => e ▸ sum_mem fun b _ => ?_
      rcases eq_or_ne (c b) 0 with h | h
      · simp [h]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, ite_eq_left (hc b (by simp) h)⟩)
    | insert a s _ ih =>
      intro c e hc
      by_cases ha : derivation_coordinate_condition X.map.ker ((16 : ℝ) • field_range_le_of_ratios_generate a)
      · exact ih c e fun b hb h => (eq_or_ne b a).elim (· ▸ ha) fun n => hc b (by simp [n, hb]) h
      obtain ⟨l, hl, ne⟩ : ∃ l, X.map l = 0 ∧ 1 - ex (2 * sym ((16 : ℝ) • field_range_le_of_ratios_generate a) l) ≠ 0 := by
        by_contra! h
        refine ha fun l hl => (Complex.exp_eq_one_iff.1 (sub_eq_zero.1 (h l hl)).symm).imp fun n hn => ?_
        exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
          (show _ * (sym ((16 : ℝ) • field_range_le_of_ratios_generate a) l : ℂ) = _ * (n : ℂ) by linear_combination hn)
      refine ih (fun b => (1 - ex (2 * sym ((16 : ℝ) • field_range_le_of_ratios_generate a) l))⁻¹ * (c b *
        (ex (2 * sym ((16 : ℝ) • field_range_le_of_ratios_generate b) l) - ex (2 * sym ((16 : ℝ) • field_range_le_of_ratios_generate a) l)))) ?_ fun b hb h => hc b ?_ ?_
      · have e' := hF.2 l hl
        conv_lhs at e' => rw [e, AdjointGeneratingTriple.theta_series_translation]
        simp only [AdjointGeneratingTriple.valuation_polynomial_smul, SeparatingFormFamily.automorphic_valuation_bound hl] at e'
        simp only [mul_smul, ← Finset.smul_sum, sub_smul, smul_sub, Finset.sum_sub_distrib, e',
          smul_comm (c _) (ex (2 * sym ((16 : ℝ) • field_range_le_of_ratios_generate a) l)), ← e]
        rw [← smul_sub, eq_inv_smul_iff₀ ne, sub_smul, one_smul]
      · exact fun m => (Finset.mem_insert.1 m).elim (fun n => h (by simp [n])) hb
      · exact fun z => h (by simp [z])
  obtain ⟨c, e⟩ := X.exi_130.is_unit_of_specialized_block_matrix (m := 16 * k) ⟨8 * k, by ring⟩ (mul_ne_zero (by norm_num) X.ne_zero) hF.1
    (by simpa using hF.weighted_frame_of_homogeneous_eval.period)
  exact key Finset.univ c e fun b hb => absurd (Finset.mem_univ b) hb

end NumberFieldEmbeddings_1
