module
public import P.WeightedFiniteFamilyBound_M18792
public import P.EvalWeightedHomogeneousScale_M46626
public import P.SumMeasureLeOfBoundedOverlap_M26279
public import P.CardExceptionalIntegralPointsLe_M09204

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.FiniteLogSum_2
open Finset Real LogarithmicSums
open scoped Classical

private lemma component_size_mono_1 {Ω : Type} (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.analytic_component_size E ≤ μ.analytic_component_size F := by
  unfold AdicLiftingConditions.analytic_component_size
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma component_size_nonneg {Ω : Type} (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (E : Ω → Prop) : 0 ≤ μ.analytic_component_size E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

theorem adic_lifting_log_estimate (exists_bihomogeneous_coordinates : number_field_arithmetic_condition_2) (ε : ℝ) (hε : 0 < ε) (congruent_one_pow : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∀ {Ω δ γ : Type} (μ : AdicLiftingConditions Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.adic_lifting_property →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.analytic_component_size (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.analytic_component_size (fun ω => A (c ω) (Z ω)) * μ.analytic_component_size (fun ω => B (V ω))) →
    μ.observable_dependence W (fun ω => (c ω, Z ω + V ω)) →
    ∀ r R : ℕ, 1 ≤ R → (r : ℝ) ≤ θ * R → μ.analytic_component_size (fun ω => V ω < -(r : ℤ)) ≤ θ → μ.analytic_component_size (fun ω => (r : ℤ) < V ω) ≤ θ →
    ∀ η : ℝ, 0 < η →
    ∑ j ∈ range R, μ.joint_information (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤
      R * (3 * ε / 256 * (∑ l ∈ μ.supp.image c, μ.analytic_component_size (fun ω => c ω = l) *
        log_weight (μ.analytic_component_size (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.analytic_component_size (fun ω => c ω = l)) +
        μ.analytic_component_size (fun ω => (R : ℤ) < V ω)) + η) := by
  obtain ⟨θ, hθ, h_le_327, hW⟩ := ExponentialEstimates.exists_small_log_parameters ε hε congruent_one_pow
  refine ⟨θ, hθ, h_le_327, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind dif_105 r R hR hrR hneg h_arg_12707 η hη
  have hw' := hμ.1
  have h_loc_15205 : r ≤ R := by
    have h1 : θ * (R : ℝ) ≤ R := by nlinarith [show (0 : ℝ) ≤ R from by positivity]
    exact_mod_cast hrR.trans h1
  have h_le_1258 : ∀ (n : ℕ) (z : ℤ), ((n : ℝ) + 1 / 2 < (z : ℝ)) ↔ (n : ℤ) < z := by
    intro n z
    have := FiniteLogSum.add_half_lt_int_iff (n : ℤ) z
    push_cast at this
    exact this
  set w := μ.analytic_component_size (fun ω => (R : ℤ) < V ω) with h_arg_482
  have hw0 : 0 ≤ w := component_size_nonneg μ hμ _
  have h_loc_4089 : w ≤ θ := (FiniteLogSum.component_size_mono_2 μ hw' fun ω _ h => by omega).trans h_arg_12707
  have hM : ∀ l, 0 ≤ μ.analytic_component_size (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.analytic_component_size (fun ω => c ω = l) ∧
      μ.analytic_component_size (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.analytic_component_size (fun ω => c ω = l) ≤ 1 := by
    intro l
    refine ⟨div_nonneg (component_size_nonneg μ hμ _) (component_size_nonneg μ hμ _), div_le_one_of_le₀ ?_ (component_size_nonneg μ hμ _)⟩
    exact component_size_mono_1 μ hμ fun ω h => h.1
  have hex : ∀ l, ∃ t q : ℝ, 0 < t ∧ t < 1 ∧ 0 < q ∧ q < 1 ∧
      2 * θ * (μ.analytic_component_size (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.analytic_component_size (fun ω => c ω = l)) * -Real.log t +
        -Real.log (1 - t) +
        (μ.analytic_component_size (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.analytic_component_size (fun ω => c ω = l)) * -Real.log q +
        (2 * θ * (μ.analytic_component_size (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.analytic_component_size (fun ω => c ω = l)) + w) *
          -Real.log (1 - q) ≤
      3 * ε / 256 * (log_weight (μ.analytic_component_size (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.analytic_component_size (fun ω => c ω = l)) + w)
        + η :=
    fun l => hW _ w η (hM l).1 (hM l).2 hw0 h_loc_4089 hη
  choose t q exc_101 mem_base_of_mem_dvr_localizations tan_101 tangent_size_one_of_height_axioms hbound using hex
  have step : ∀ j ∈ range R, μ.joint_information (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤ _ :=
    fun j _ => FiniteLiftingFamily.weighted_finite_family_bound exists_bihomogeneous_coordinates μ Z V c W hμ dif_105 _ t q exc_101 mem_base_of_mem_dvr_localizations tan_101 tangent_size_one_of_height_axioms
  refine (Finset.sum_le_sum step).trans ?_
  rw [Finset.sum_comm]
  have h_loc_12456 : ∑ l ∈ μ.supp.image c, μ.analytic_component_size (fun ω => c ω = l) = 1 := by
    have := FiniteEnumeration_11.sum_fiber_mass μ (fun _ => True) c
    simp only [true_and] at this
    rw [this]
    unfold AdicLiftingConditions.analytic_component_size
    simpa using hμ.2
  have eve_101 : ∀ l ∈ μ.supp.image c, ∑ j ∈ range R,
      ((μ.analytic_component_size fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (t l) +
        (μ.analytic_component_size fun ω => c ω = l) * -Real.log (1 - t l) +
        (μ.analytic_component_size fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) * -Real.log (q l) +
        (μ.analytic_component_size fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (1 - q l)) ≤
      (R : ℝ) * (μ.analytic_component_size (fun ω => c ω = l) * (3 * ε / 256 * (log_weight
        (μ.analytic_component_size (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.analytic_component_size (fun ω => c ω = l)) + w) + η)) := by
    intro l _
    set m := μ.analytic_component_size (fun ω => c ω = l) with hm
    set A := μ.analytic_component_size (fun ω => c ω = l ∧ (R : ℝ) < Z ω) with h_arg_13123
    set P := A / m with h_arg_7160
    have hm0 : 0 ≤ m := component_size_nonneg μ hμ _
    have h_ne_zero_861 : 0 ≤ A := component_size_nonneg μ hμ _
    have h_measurable_7 : A ≤ m := component_size_mono_1 μ hμ fun ω h => h.1
    have hA : A = m * P := by
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0]; simp only [zero_mul]; exact le_antisymm (h0 ▸ h_measurable_7) h_ne_zero_861
      · rw [h_arg_7160]; field_simp
    have shifted_commutator_sandwich_eq_zero : 0 ≤ -Real.log (t l) := by linarith [Real.log_nonpos (exc_101 l).le (mem_base_of_mem_dvr_localizations l).le]
    have mul_106 : 0 ≤ -Real.log (1 - t l) := by
      linarith [Real.log_nonpos (by linarith [mem_base_of_mem_dvr_localizations l] : 0 ≤ 1 - t l) (by linarith [exc_101 l])]
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 0 ≤ -Real.log (q l) := by linarith [Real.log_nonpos (tan_101 l).le (tangent_size_one_of_height_axioms l).le]
    have scaled_product_le_scaled_sq : 0 ≤ -Real.log (1 - q l) := by
      linarith [Real.log_nonpos (by linarith [tangent_size_one_of_height_axioms l] : 0 ≤ 1 - q l) (by linarith [tan_101 l])]
    have Sc : ∑ j ∈ range R, (μ.analytic_component_size fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) ≤ R * A := by
      have : ∀ j ∈ range R, (μ.analytic_component_size fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) ≤ A :=
        fun j _ => component_size_mono_1 μ hμ fun ω h => by
          refine ⟨h.1, ?_⟩
          have := (h_le_1258 _ _).mp h.2
          have h2 : (R : ℤ) < Z ω := by omega
          exact_mod_cast h2
      refine (Finset.sum_le_sum this).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have double_block_equiv_1 : (μ.analytic_component_size fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)) ≤ A * θ := by
      rw [hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => v < -(r : ℤ))]
      exact mul_le_mul_of_nonneg_left hneg h_ne_zero_861
    have submodule_criterion_eq : (μ.analytic_component_size fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω) ≤ A * θ := by
      rw [hind (fun l' z => l' = l ∧ (R : ℝ) < (z : ℝ)) (fun v => (r : ℤ) < v)]
      exact mul_le_mul_of_nonneg_left h_arg_12707 h_ne_zero_861
    have submodule_criterion : (μ.analytic_component_size fun ω => c ω = l ∧ (R : ℤ) < V ω) = m * w :=
      hind (fun l' _ => l' = l) (fun v => (R : ℤ) < v)
    have h_loc_24524 := FiniteAverages_1.sum_measure_le_of_bounded_overlap μ hμ R r
      (fun j ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω ∧ Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r))
      (fun ω => c ω = l ∧ (R : ℝ) < Z ω)
      (fun j ω h => ⟨h.1, by have := h.2.1; have h2 : (R : ℤ) < Z ω := by omega
                             exact_mod_cast h2⟩)
      (fun ω => (Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩).trans
          (sieve_count_bound.car_100 R r (2 * R) (Z ω)))
    have h_loc_6192 := FiniteAverages_1.sum_measure_le_of_bounded_overlap μ hμ R r
      (fun j ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω + r ∧ Z ω + r ≤ (2 * R : ℤ) + (j : ℤ) + r))
      (fun ω => c ω = l ∧ (R : ℝ) < Z ω)
      (fun j ω h => ⟨h.1, by have := h.2.1; have h2 : (R : ℤ) < Z ω := by omega
                             exact_mod_cast h2⟩)
      (fun ω => (Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩).trans
          (sieve_count_bound.car_100 R r (2 * R) (Z ω + r)))
    have valuative_approximation : ∑ j ∈ range R, (μ.analytic_component_size fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤ 2 * θ * R * A := by
      have : ∀ j ∈ range R, (μ.analytic_component_size fun ω => c ω = l ∧ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤
          (μ.analytic_component_size fun ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω ∧ Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r)) +
          μ.analytic_component_size (fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ V ω < -(r : ℤ)) :=
        fun j _ => FiniteLogSum.component_size_le_add μ hw' fun ω _ h => by
          have h1 := (h_le_1258 _ _).mp h.2.1
          have h2 : ¬ ((2 * R + j : ℕ) : ℤ) < Z ω + V ω := fun h' => h.2.2 ((h_le_1258 _ _).mpr h')
          by_cases h3 : Z ω ≤ (2 * R : ℤ) + (j : ℤ) + r
          · exact Or.inl ⟨h.1, by omega, h3⟩
          · refine Or.inr ⟨⟨h.1, ?_⟩, by omega⟩
            have h4 : (R : ℤ) < Z ω := by omega
            exact_mod_cast h4
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h5 : (r : ℝ) * A ≤ θ * R * A := mul_le_mul_of_nonneg_right hrR h_ne_zero_861
      have abv_100 := mul_le_mul_of_nonneg_left double_block_equiv_1 (show (0 : ℝ) ≤ R by positivity)
      nlinarith
    have RootCorootAxioms : ∑ j ∈ range R, (μ.analytic_component_size fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤ R * (2 * θ * A + m * w) := by
      have : ∀ j ∈ range R, (μ.analytic_component_size fun ω => c ω = l ∧ ¬ ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ) ∧
          ((2 * R + j : ℕ) : ℝ) + 1 / 2 < ((Z ω + V ω : ℤ) : ℝ)) ≤
          (μ.analytic_component_size fun ω => c ω = l ∧ ((2 * R : ℤ) + (j : ℤ) < Z ω + r ∧ Z ω + r ≤ (2 * R : ℤ) + (j : ℤ) + r)) +
          (μ.analytic_component_size (fun ω => (c ω = l ∧ (R : ℝ) < (Z ω : ℝ)) ∧ (r : ℤ) < V ω) +
            μ.analytic_component_size (fun ω => c ω = l ∧ (R : ℤ) < V ω)) := by
        intro j _
        refine (FiniteLogSum.component_size_le_add μ hw' fun ω _ h => ?_).trans
          (add_le_add le_rfl (FiniteLogSum.component_size_le_add μ hw' fun ω _ h => h))
        have h1 : ¬ ((2 * R + j : ℕ) : ℤ) < Z ω := fun h' => h.2.1 ((h_le_1258 _ _).mpr h')
        have h2 := (h_le_1258 _ _).mp h.2.2
        by_cases h3 : (2 * R : ℤ) + (j : ℤ) < Z ω + r
        · exact Or.inl ⟨h.1, h3, by omega⟩
        · by_cases h4 : (R : ℤ) < Z ω
          · exact Or.inr (Or.inl ⟨⟨h.1, by exact_mod_cast h4⟩, by omega⟩)
          · exact Or.inr (Or.inr ⟨h.1, by omega⟩)
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, submodule_criterion]
      have h5 : (r : ℝ) * A ≤ θ * R * A := mul_le_mul_of_nonneg_right hrR h_ne_zero_861
      have abv_100 := mul_le_mul_of_nonneg_left submodule_criterion_eq (show (0 : ℝ) ≤ R by positivity)
      have h7 : ∀ x y : ℝ, (R : ℝ) * (x + y) = R * x + R * y := fun x y => by ring
      nlinarith
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hb := mul_le_mul_of_nonneg_left (hbound l) (mul_nonneg (show (0 : ℝ) ≤ R by positivity) hm0)
    rw [← h_arg_13123, ← hm, ← h_arg_7160] at hb
    have f1 := mul_le_mul_of_nonneg_right valuative_approximation shifted_commutator_sandwich_eq_zero
    have map_ring_bifiltration_exp_mul_exp := mul_le_mul_of_nonneg_right Sc ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    have lie_bracket_matrix_intertwine := mul_le_mul_of_nonneg_right RootCorootAxioms scaled_product_le_scaled_sq
    rw [hA] at f1 map_ring_bifiltration_exp_mul_exp lie_bracket_matrix_intertwine
    have e : (R : ℝ) * m * (2 * θ * P * -Real.log (t l) + -Real.log (1 - t l) + P * -Real.log (q l) +
        (2 * θ * P + w) * -Real.log (1 - q l)) = 2 * θ * R * (m * P) * -Real.log (t l) + R * m * -Real.log (1 - t l) +
        R * (m * P) * -Real.log (q l) + R * (2 * θ * (m * P) + m * w) * -Real.log (1 - q l) := by ring
    have e2 : (R : ℝ) * (m * (3 * ε / 256 * (log_weight P + w) + η)) =
        R * m * (3 * ε / 256 * (log_weight P + w) + η) := by ring
    rw [e2]
    linarith
  calc _ ≤ ∑ l ∈ μ.supp.image c, (R : ℝ) * (μ.analytic_component_size (fun ω => c ω = l) * (3 * ε / 256 * (log_weight
        (μ.analytic_component_size (fun ω => c ω = l ∧ (R : ℝ) < Z ω) / μ.analytic_component_size (fun ω => c ω = l)) + w) + η)) := Finset.sum_le_sum eve_101
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h_loc_12456, one_mul, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun l _ => by ring

end Corollaries_1.SumProduct_1.FiniteLogSum_2
