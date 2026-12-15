import P.NumberFieldCoordinateConditions_M09847

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 Polynomial Val
open scoped NNReal Classical

private theorem strict_bound_on_span {K : Type} [Field K] [Algebra base_field K] {β : Valuation base_field ℝ≥0} {μ : Valuation K ℝ≥0}
    (h : ∀ a, μ (algebraMap base_field K a) = β a) {A : Set K} {y : ℝ≥0} (hy : y ≠ 0) (z : K) (hA : ∀ a ∈ A, μ (z * a) < y)
    {φ : K} (hφ : φ ∈ exists_simultaneous_valuation_witness (hom_100 β) A) : μ (z * φ) < y := by
  obtain ⟨n, c, q, h1, rfl⟩ := hφ
  rw [Finset.mul_sum]
  refine μ.map_sum_lt hy fun i _ => ?_
  rw [mul_smul_comm, Algebra.smul_def, map_mul, h]
  exact (mul_le_of_le_one_left' (mod_cast (h1 i).2)).trans_lt (hA _ (h1 i).1)

theorem absolute_height_coefficient_bound_holds : absolute_height_coefficient_bound := by
  rintro T hF K _ _ _ X s b hb β g ν n₀ _ G q hn ⟨m, rfl⟩ hq hG η ⟨h1, h2⟩
  have cs : ∀ {c ρ μ}, 0 < ρ → PowerSeriesFrobeniusLift β X.x c ρ μ → ∀ a, μ (algebraMap base_field K a) = β a := fun {c ρ μ} hρ hμ a => by
    have := hμ (C a)
    rw [aeval_C, (T.poly base_field β c ρ hρ).const] at this
    exact_mod_cast this
  have tez_100 : 2 * n₀ + (2 * m + 1) - 1 = 2 * (n₀ + m) := by omega
  have twm_100 : 2 * n₀ + (2 * m + 1) - 1 ∈ homogeneous_elimination_estimate n₀ (2 * m + 1) := by
    simp only [homogeneous_elimination_estimate, Finset.mem_insert, true_or, or_true]
  have r2 : η ∈ X.R 2 0 := by
    obtain ⟨n, c, e, h, rfl⟩ := h1
    exact (hG.mab_100 2 (by simp [homogeneous_elimination_estimate])).1.le (sum_mem fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (h i).1))
  have lo : ∀ c, ∀ ρ > 0, ∀ μ, PowerSeriesFrobeniusLift β X.x c ρ μ → μ η * ρ ^ 2 ≤ 1 := fun c ρ hρ μ hμ => by
    lift ρ to ℝ≥0 using hρ.le
    have p : 0 < ρ ^ 2 := pow_pos hρ 2
    have : μ η ≤ 1 / ρ ^ 2 := le_of_forall_gt fun y hy => one_mul η ▸ strict_bound_on_span (cs hρ hμ) (zero_le.trans_lt hy).ne' 1 (by
      rintro _ ⟨j, rfl⟩
      rw [one_mul]
      exact lt_of_le_of_lt ((le_div_iff₀ p).mpr (mod_cast hG.low 2 (by simp [homogeneous_elimination_estimate]) j c ρ hρ μ hμ)) hy) h1
    exact_mod_cast (le_div_iff₀ p).mp this
  have add_le_mul_add_div : η ^ (n₀ + m) ∈ X.R (2 * n₀ + (2 * m + 1) - 1 : ℕ) 0 := tez_100 ▸ (hF K X).2.1 2 _ η r2
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := hG.mab_100 _ twm_100
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun base_field).mp (n1.ge add_le_mul_add_div)
  have t1 : first_factor_relation_of_product (hom_100 β) X b (2 * n₀ + (2 * m + 1) - 1) (η ^ (n₀ + m)) ≤ 1 := Real.iSup_le (fun π => by
    rcases (β (b π.1 - b π.2)).coe_nonneg.eq_or_lt with h | h
    · rw [integral_and_residue_independent, show hom_100 β (b π.1 - b π.2) = 0 from h.symm, zero_div, zero_pow (by omega), mul_zero]
      exact zero_le_one
    · obtain ⟨μ, m1, dot_product_singleton_words⟩ := T.valuation_condition_5 base_field K X s b hb β _ _ add_le_mul_add_div (b π.1) _ h
      refine dot_product_singleton_words.trans ?_
      rw [tez_100, map_pow, NNReal.coe_pow, pow_mul, ← mul_pow]
      exact pow_le_one₀ (by positivity) (lo _ _ h μ m1)) zero_le_one
  have c1 : η ^ (n₀ + m) ∈ exists_simultaneous_valuation_witness (hom_100 β) (.range (G (2 * n₀ + (2 * m + 1) - 1))) := ⟨_, a, _, fun i => ⟨⟨i, rfl⟩, by
    have := (le_ciSup (Finite.bddAbove_range fun i => hom_100 β (a i)) i).trans (power_growth_estimate_of_le_pow a).1
    rw [ha, Real.exp_zero, one_mul] at this
    exact this.trans t1⟩, ha.symm⟩
  refine ⟨r2, fun i => ?_⟩
  obtain ⟨Z, int_109⟩ := hG.thin i
  refine Z.finite_toSet.subset fun ρ ⟨hρ, h⟩ => by_contra fun hz => h.not_gt ?_
  obtain ⟨μ, m1, dot_product_singleton_words⟩ := T.valuation_condition_5 base_field K X s b hb β 2 η r2 (b i) ρ hρ
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := int_109 ρ hρ hz μ m1
  have l1 := fun w hw j => hG.low w hw j _ ρ hρ μ m1
  lift ρ to ℝ≥0 using hρ.le
  have p : 0 < ρ ^ (2 * (n₀ + m + 1)) := pow_pos hρ _
  have frame_residual := (one_div_pos.mpr p).ne'
  have k := strict_bound_on_span (cs hρ m1) frame_residual η (by
    rintro _ ⟨j, rfl⟩
    refine one_mul (η * _) ▸ strict_bound_on_span (cs hρ m1) frame_residual 1 ?_ (h2 j)
    rintro _ ((⟨i, i', l, rfl⟩ | ⟨i, l, hi, rfl⟩) | ⟨i, rfl⟩) <;>
      simp only [one_mul, lt_div_iff₀ p, Algebra.smul_def, map_mul, cs hρ m1, ← NNReal.coe_lt_coe] <;> push_cast
    · exact lt_of_eq_of_lt (by ring) (mul_lt_one_of_nonneg_of_lt_one_left (by positivity)
        (map_zeta_ratio_inv_action n₀ (by simp [homogeneous_elimination_estimate]) i i') (l1 (2 * m + 1) (by simp [homogeneous_elimination_estimate]) l))
    · refine lt_of_eq_of_lt ?_ (mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (determinant_product_equations_of_fintype i hi)
        (l1 _ twm_100 l))
      rw [show (ρ : ℝ) ^ (2 * n₀ + (2 * m + 1) - 1) = ρ ^ (2 * (n₀ + m)) by rw [tez_100]]
      ring
    · exact lt_of_eq_of_lt (by ring) (mul_lt_one_of_nonneg_of_lt_one_left (β q).coe_nonneg hq
        (l1 (2 * n₀ + (2 * m + 1) + 1) (by simp [homogeneous_elimination_estimate]) i))) c1
  rw [lt_div_iff₀ p, ← pow_succ', map_pow, pow_mul, ← mul_pow, pow_lt_one_iff (by omega)] at k
  exact dot_product_singleton_words.trans_lt (mod_cast k)

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
