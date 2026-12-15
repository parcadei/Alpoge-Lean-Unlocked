module
public import P.PrimeMatrixBoundNeTop_M97133
public import P.GeneratedSublatticeRestrictScalars_M38463
public import P.CardCarryPairsLe_M43925

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field
open Ari_102 NumberField

namespace NumberFieldScalarExtension
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : DenseRationalPlaceSystem} (chart_linear_comp_eq_transition : NumberFieldScalarExtension L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem chart_transition_complexity_bound (hb : ∀ j, b j = (ω j : L)) (deg : SubspaceDegree A) (S : chart_linear_comp_eq_transition.W.M.Sub κ) (hS : chart_linear_comp_eq_transition.W.GeneratedSublattice S) :
    ∃ C : ℝ, ∀ a : 𝓞 L, a ≠ 0 →
      A.local_component_lifting (derivation_frame_base_change ω (a • (1 : Matrix κ κ (𝓞 L)))) (chart_linear_comp_eq_transition.e κ S) ≤
        (Fintype.card D * Fin_101.eta_100 S) * Real.log (NumberField.house (a : L)) + C := by
  classical
  obtain ⟨c₀, hc₀, hrep⟩ := exists_repr_le_house ω
  set H : ℝ := ∑ j, house ((ω j : 𝓞 L) : L)
  have h_ne_zero_173 : 0 ≤ H := Finset.sum_nonneg fun j _ => house_nonneg _
  set M : ℝ := c₀ * (H + 1) with hM
  have hlg : 0 ≤ (Fintype.card D : ℝ) * Fin_101.eta_100 S := mul_nonneg (Nat.cast_nonneg _) (Fin_101.subspace_measure_nonneg_1 S)
  refine ⟨(Fintype.card D * Fin_101.eta_100 S) * Real.log M +
      Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)), fun a ha => ?_⟩
  set g := derivation_frame_base_change ω (a • (1 : Matrix κ κ (𝓞 L)))
  have hinj : Function.Injective g.mulVec := by
    refine base_change_mul_vec_injective ω ?_
    intro v w hvw
    have h1 : (a • (1 : Matrix κ κ (𝓞 L))).mulVec v = a • v := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 : (a • (1 : Matrix κ κ (𝓞 L))).mulVec w = a • w := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h1, h2] at hvw
    exact smul_right_injective _ ha hvw
  have h_loc_2541 := deg.prime_degree_bounds_map_cast_int_matrix g (chart_linear_comp_eq_transition.e κ S) (chart_linear_comp_eq_transition.generated_sublattice_restrict_scalars S hS) hinj
  rw [chart_linear_comp_eq_transition.transition_fixes_basis ω hb a ha S] at h_loc_2541
  have h_loc_6126 : A.local_component_lifting g (chart_linear_comp_eq_transition.e κ S) ≤ Fin_101.eta_100 (chart_linear_comp_eq_transition.e κ S) * Real.log (valued_linear_size g) + integer_matrix_height g := by
    linarith only [h_loc_2541]
  rw [chart_linear_comp_eq_transition.rank_map_eq_card_mul] at h_loc_6126
  have exists_homogeneous_specialization : integer_matrix_height g ≤ Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)) := by
    unfold integer_matrix_height
    calc _ ≤ ∑ _k : κ × D, Real.log (1 + Fintype.card (κ × D)) := by
          refine Finset.sum_le_sum fun k _ => Real.log_le_log (by positivity) ?_
          have : ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ) ≤ Fintype.card (κ × D) := by
            exact_mod_cast Finset.card_filter_le _ _
          linarith
      _ = _ := by simp
  have hei_109 : 1 ≤ c₀ * house (a : L) := by
    have hr : ω.repr a ≠ 0 := by simpa using ha
    obtain ⟨j, hj⟩ : ∃ j, ω.repr a j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hr (Finsupp.ext h)
    calc (1 : ℝ) ≤ |(ω.repr a j : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs hj
      _ ≤ c₀ * house (a : L) := hrep a j
  have ha0 : 0 ≤ house (a : L) := house_nonneg _
  have h_lt_686 : 1 ≤ M * house (a : L) := by
    have : c₀ * house (a : L) ≤ M * house (a : L) := by
      rw [hM]
      apply mul_le_mul_of_nonneg_right _ ha0
      nlinarith
    linarith
  have h_loc_576 : ∀ p q, |((g p q : ℤ) : ℝ)| ≤ M * house (a : L) := by
    intro p q
    have hx : house ((((a • (1 : Matrix κ κ (𝓞 L))) p.1 q.1 : 𝓞 L)) : L) ≤ house (a : L) := by
      by_cases h : p.1 = q.1
      · simp [h]
      · have h0 : house (0 : L) = 0 := by
          have := (house_intCast (0 : ℤ) : house ((0 : ℤ) : L) = _)
          simpa using this
        simpa [Matrix.one_apply_ne h, h0] using ha0
    have hlo_171 : house ((ω q.2 : 𝓞 L) : L) ≤ H :=
      Finset.single_le_sum (f := fun j => house ((ω j : 𝓞 L) : L)) (fun j _ => house_nonneg _)
        (Finset.mem_univ q.2)
    calc |((g p q : ℤ) : ℝ)|
        ≤ c₀ * house ((((a • (1 : Matrix κ κ (𝓞 L))) p.1 q.1 * ω q.2 : 𝓞 L)) : L) := hrep _ _
      _ ≤ c₀ * (house (a : L) * H) := by
          apply mul_le_mul_of_nonneg_left _ hc₀
          push_cast
          exact (house_mul_le _ _).trans (mul_le_mul hx hlo_171 (house_nonneg _) ha0)
      _ ≤ M * house (a : L) := by
          rw [hM]
          nlinarith [mul_nonneg hc₀ ha0]
  have hsup : (valued_linear_size g : ℝ) ≤ M * house (a : L) := by
    have : valued_linear_size g ≤ ⌊M * house (a : L)⌋₊ := by
      unfold valued_linear_size
      refine Finset.sup_le fun p _ => Nat.le_floor ?_
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact h_loc_576 p.1 p.2
    exact (Nat.cast_le.2 this).trans (Nat.floor_le (by linarith))
  have exh_100 : Real.log (valued_linear_size g) ≤ Real.log M + Real.log (house (a : L)) := by
    have first_period_eq : M ≠ 0 := by
      rintro h
      rw [h, zero_mul] at h_lt_686
      linarith
    have h_loc_12293 : house (a : L) ≠ 0 := by
      rintro h
      rw [h, mul_zero] at h_lt_686
      linarith
    rw [← Real.log_mul first_period_eq h_loc_12293]
    rcases (Nat.cast_nonneg (valued_linear_size g) : (0 : ℝ) ≤ _).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact Real.log_nonneg h_lt_686
    · exact Real.log_le_log hpos hsup
  calc A.local_component_lifting g (chart_linear_comp_eq_transition.e κ S)
      ≤ (Fintype.card D * Fin_101.eta_100 S) * Real.log (valued_linear_size g) + integer_matrix_height g := h_loc_6126
    _ ≤ (Fintype.card D * Fin_101.eta_100 S) * (Real.log M + Real.log (house (a : L))) +
          Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)) :=
        add_le_add (mul_le_mul_of_nonneg_left exh_100 hlg) exists_homogeneous_specialization
    _ = _ := by ring

end NumberFieldScalarExtension

end com_125.Field
