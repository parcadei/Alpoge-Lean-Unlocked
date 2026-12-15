module
public import P.WittActionSumBound_M60616
public import P.CastBinaryMonomialRow_M25378
public import P.Place_M18843
public import P.ExistsFiniteFiberOffExceptionalSet_M96835
public import P.IntegrableStepSubIndicator_M81303
public import P.LintegralWeightedMeasureLe_M36691

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field.NumberFieldPrimeSets
open Ari_102 Ari_102.weighted_atlas_transform

variable {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽}

theorem chart_zero_integrable_bound (v : Place_1 (M.Sub Unit)) (ib : SubobjectRealization M v.T)
    (hib : ∀ S : M.Sub Unit, ib.disjoint_average_norm_dist_bounds S = v.disjoint_average_norm_dist_bounds S) {P : ℕ} (hP : P.Prime) (h_loc_14065 : v.T.matrix_measure_condition P) {K : ℕ}
    (hK : 1 ≤ K) (x : v.T.toCommensurableSublatticeFamily.X) (hx : v.compact_chart_density_gluing x = 0) {φ : ℝ} (hxb : v.T.Bounded_1 x.pt.1 φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (h : FixedPairDecomposition M) (v₀ v₁ : ℤ) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.exi_113 (((v₀ + P * j : ℤ) : 𝔽), 1)) x ≤
      ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.exi_113 (((v₁ + P * j : ℤ) : 𝔽), 1)) x +
        2 ^ (K - 1) * (4 * (K + 1) * h.coefficient_bound_of_algebraic_independence) := by
  classical
  have hxL : x.pt.1 ∈ v.T.L Unit := x.pt.2
  have height_cons_one_le_sum : v.T.toCommensurableSublatticeFamily.compact_chart_density_gluing x.pt.1 = 0 := hx
  have exists_square_parameter_configuration : ∀ (p : 𝔽 × 𝔽) (a : ℝ), (h.exi_113 p).step a = (h.step a).exi_113 p := fun p a =>
    IsCompleteFiltration.step_eq_1 _ a
  have hfin : ∀ p : 𝔽 × 𝔽, (Set.range (h.exi_113 p).step).Finite := fun p =>
    (h.fin.image fun B => B.exi_113 p).subset (by
      rintro _ ⟨a, rfl⟩
      exact ⟨h.step a, ⟨a, rfl⟩, (exists_square_parameter_configuration p a).symm⟩)
  have eq_zero_of_rat_mul_integral : v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds ⊥) x.pt.1 = 0 := by
    rw [Place_1.local_image_bot]
    exact Closed_1.measure_bot_eq_zero hxL
  have h_loc_21738 : v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds ⊤) x.pt.1 = 0 := by
    rw [Place_1.image_top_eq_power]
    have h4 := Closed_1.measure_pow_eq_card_mul (ι := Unit) hxL
    rw [Closed_1.pow_unit_1] at h4
    rw [h4, height_cons_one_le_sum]
    simp
  have hint : ∀ p : 𝔽 × 𝔽, MeasureTheory.Integrable fun a => v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds ((h.exi_113 p).step a)) x.pt.1 :=
    fun p => by
      have h5 := MeasureDifferentiation.integrable_step_sub_indicator_1 (f := fun S => v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds S) x.pt.1) eq_zero_of_rat_mul_integral (hfin p)
      simpa [h_loc_21738] using h5
  have h_loc_3933 : ∀ p : 𝔽 × 𝔽, v.b (h.exi_113 p) x = ∫ a, v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds ((h.exi_113 p).step a)) x.pt.1 := fun p =>
    v.coefficient_eq_step_integral _ (hfin p) x hx
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a : ℝ,
      ∑ j ∈ Finset.range (2 ^ (K - 1)), v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds ((h.exi_113 (((v₀ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 ≤
        ∑ j ∈ Finset.range (2 ^ (K - 1)), v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds ((h.exi_113 (((v₁ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 +
          2 ^ (K - 1) * (4 * (K + 1)) * (h.step a).coefficient_bound_of_algebraic_independence := by
    intro a
    obtain ⟨G, -, hGf, -, h_loc_19712⟩ := exists_matching_graded_model (h.step a) (h.deg a)
    have abv_100 := witt_action_sum_bound ib G hP h_loc_14065 hK hxL hxb hφ v₀ v₁
    simp only [hGf, hib, h_loc_19712] at abv_100
    simp only [exists_square_parameter_configuration]
    have e : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * (h.step a).coefficient_bound_of_algebraic_independence) =
        2 ^ (K - 1) * (4 * (K + 1)) * (h.step a).coefficient_bound_of_algebraic_independence := by ring
    linarith
  have hI0 := MeasureTheory.integrable_finset_sum (Finset.range (2 ^ (K - 1)))
    (fun (j : ℕ) (_ : j ∈ Finset.range (2 ^ (K - 1))) => hint (((v₀ + P * j : ℤ) : 𝔽), 1))
  have hI1 := MeasureTheory.integrable_finset_sum (Finset.range (2 ^ (K - 1)))
    (fun (j : ℕ) (_ : j ∈ Finset.range (2 ^ (K - 1))) => hint (((v₁ + P * j : ℤ) : 𝔽), 1))
  have hD := (weighted_atlas_transform.PolynomialIntegrals_3.integrable_step_coefficient h).const_mul ((2 : ℝ) ^ (K - 1) * (4 * (K + 1)))
  have I := MeasureTheory.integral_mono hI0 (hI1.add hD) (fun a => exists_ad_nilpotent_eigenvector_of_row_pairings a)
  simp only [Pi.add_apply] at I
  rw [MeasureTheory.integral_add hI1 hD, MeasureTheory.integral_finset_sum _ (fun j _ => hint _),
    MeasureTheory.integral_finset_sum _ (fun j _ => hint _), MeasureTheory.integral_const_mul] at I
  have e0 : ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.exi_113 (((v₀ + P * j : ℤ) : 𝔽), 1)) x =
      ∑ j ∈ Finset.range (2 ^ (K - 1)),
        ∫ a, v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds ((h.exi_113 (((v₀ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 :=
    Finset.sum_congr rfl fun j _ => h_loc_3933 _
  have e1 : ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.exi_113 (((v₁ + P * j : ℤ) : 𝔽), 1)) x =
      ∑ j ∈ Finset.range (2 ^ (K - 1)),
        ∫ a, v.T.relative_subobject_weight (v.disjoint_average_norm_dist_bounds ((h.exi_113 (((v₁ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 :=
    Finset.sum_congr rfl fun j _ => h_loc_3933 _
  have con_105 : h.coefficient_bound_of_algebraic_independence = ∫ a, (h.step a).coefficient_bound_of_algebraic_independence := rfl
  have e2 : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * h.coefficient_bound_of_algebraic_independence) =
      2 ^ (K - 1) * (4 * (K + 1)) * ∫ a, (h.step a).coefficient_bound_of_algebraic_independence := by rw [con_105]; ring
  rw [e0, e1]
  linarith

theorem compact_character_kernel_bound (v : Place_1 (M.Sub Unit)) (ib : SubobjectRealization M v.T)
    (hib : ∀ S : M.Sub Unit, ib.disjoint_average_norm_dist_bounds S = v.disjoint_average_norm_dist_bounds S) {P : ℕ} (hP : P.Prime) (h_loc_14065 : v.T.matrix_measure_condition P) {K : ℕ}
    (hK : 1 ≤ K) (x : v.T.toCommensurableSublatticeFamily.X) (hx : v.compact_chart_density_gluing x = 0) {φ : ℝ} (hxb : v.T.Bounded_1 x.pt.1 φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (h : FixedPairDecomposition M) (v₀ v₁ : ℤ) :
    ∃ j₀ : ℕ, j₀ < 2 ^ (K - 1) ∧ ∃ j₁ : ℕ, j₁ < 2 ^ (K - 1) ∧
      v.b (h.exi_113 (((v₀ + P * j₀ : ℤ) : 𝔽), 1)) x ≤
        v.b (h.exi_113 (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 4 * (K + 1) * h.coefficient_bound_of_algebraic_independence := by
  classical
  have hs := chart_zero_integrable_bound v ib hib hP h_loc_14065 hK x hx hxb hφ h v₀ v₁
  have eva_108 : (Finset.range (2 ^ (K - 1))).Nonempty := ⟨0, Finset.mem_range.2 (by positivity)⟩
  obtain ⟨j₀, degree_budget, h₀⟩ := Finset.exists_min_image _
    (fun j : ℕ => v.b (h.exi_113 (((v₀ + P * j : ℤ) : 𝔽), 1)) x) eva_108
  obtain ⟨j₁, hj₁, h₁⟩ := Finset.exists_max_image _
    (fun j : ℕ => v.b (h.exi_113 (((v₁ + P * j : ℤ) : 𝔽), 1)) x) eva_108
  refine ⟨j₀, Finset.mem_range.1 degree_budget, j₁, Finset.mem_range.1 hj₁, ?_⟩
  have analytic_at_of_local_condition := Finset.card_nsmul_le_sum _ _ _ h₀
  have l1 := Finset.sum_le_card_nsmul _ _ _ h₁
  simp only [Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at analytic_at_of_local_condition l1
  have blo_104 : (0 : ℝ) < 2 ^ (K - 1) := by positivity
  by_contra hc
  push_neg at hc
  have h7 := mul_lt_mul_of_pos_left hc blo_104
  have e : (2 : ℝ) ^ (K - 1) * (v.b (h.exi_113 (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 4 * (K + 1) * h.coefficient_bound_of_algebraic_independence) =
      2 ^ (K - 1) * v.b (h.exi_113 (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 2 ^ (K - 1) * (4 * (K + 1) * h.coefficient_bound_of_algebraic_independence) :=
    mul_add _ _ _
  linarith

end com_125.Field.NumberFieldPrimeSets
