module
public import P.UltrafilterGaloisBounds_M67883

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.FiltrationBreakpoints
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem one_le_ultrascale_base (sc : RationalUltrascale) : 1 ≤ sc.Y := by
  obtain ⟨P, h_loc_14536⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.sum_fiber_eq_sum_sigma
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.seven_le_mem P h_loc_14536
  have hle := (sc.exists_computable_growth_exponent P h_loc_14536).2
  have : ((P : ℕ) : ℝ) ≤ sc.Y := hle
  linarith

open Classical in
theorem exists_rank_one_scale_bound : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
    ∀ γ : local_coordinate_family κ Ps sc.n, ball_index_weight (Ps := Ps) g sc.T sc.n q γ ≠ 0 := by
  refine ⟨16, ?_⟩
  intro c hc w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s hH γ
  rcases γ with α | ⟨⟨p, hp⟩, α, j⟩
  · exact NeZero.ne (q α)
  show scale_discretization_index (place_index p) (ball_scale_1 g sc.T) sc.n (q α) (j.1 + 1) ≠ 0
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_loc_22088 : sc.T ^ c ≤ g.β := hH.log_terms_le_fractional_powers.1.2.2.2.1
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith)).trans h_loc_22088
  have h_le_3913 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hβ
  have h_mem_2083 : 1 < g.β * sc.T := by linarith
  have hx : 1 < ball_scale_1 g sc.T := one_lt_pow₀ h_mem_2083 (by norm_num)
  have hP2 : 2 ≤ place_index p := p.1.P.2.two_le
  have hD : 1 ≤ Fintype.card w.D := by
    haveI : Nonempty w.D := w.ω.index_nonempty
    exact Fintype.card_pos
  have h_le_7061 : ((place_index p : ℕ) : ℝ) ≤ sc.T := by
    have h1 := (hH.finite_place_sum_bound p hp).2.2.1
    have hP1 : (1 : ℝ) ≤ ((place_index p : ℕ) : ℝ) := by
      have : (1 : ℕ) ≤ place_index p := by omega
      exact_mod_cast this
    exact (le_self_pow₀ hP1 (by omega)).trans h1
  obtain ⟨h_loc_6016, h_arg_7472, -⟩ := discretization_index_spec hP2 hx
  have h_le_296 : (1 : ℝ) ≤ (discretization_index (place_index p) (ball_scale_1 g sc.T) : ℝ) := by linarith
  have h_loc_23491 : (discretization_index (place_index p) (ball_scale_1 g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
    have h3 : (0 : ℝ) ≤ ball_scale_1 g sc.T := by linarith
    have h5 : ((place_index p : ℕ) : ℝ) * ball_scale_1 g sc.T ≤ (g.β * sc.T) * (g.β * sc.T) ^ 3 :=
      mul_le_mul (h_le_7061.trans h_le_3913) le_rfl h3 (by linarith)
    have h4 : (g.β * sc.T) * (g.β * sc.T) ^ 3 = (g.β * sc.T) ^ 4 := by ring
    linarith
  have hj : j.1 ≤ 2 * sc.n := Nat.lt_succ_iff.mp j.2
  have hle : scale_index (place_index p) (ball_scale_1 g sc.T) sc.n * discretization_index (place_index p) (ball_scale_1 g sc.T) ^ (j.1 + 1) ≤ q α := by
    have hR : ((scale_index (place_index p) (ball_scale_1 g sc.T) sc.n * discretization_index (place_index p) (ball_scale_1 g sc.T) ^ (j.1 + 1) : ℕ) : ℝ) ≤
        (q α : ℝ) := by
      have e1 : ((scale_index (place_index p) (ball_scale_1 g sc.T) sc.n * discretization_index (place_index p) (ball_scale_1 g sc.T) ^ (j.1 + 1) : ℕ) : ℝ) =
          (discretization_index (place_index p) (ball_scale_1 g sc.T) : ℝ) ^ (sc.n + 3 + (j.1 + 1)) := by
        unfold scale_index; push_cast; ring
      rw [e1]
      have s1 : (discretization_index (place_index p) (ball_scale_1 g sc.T) : ℝ) ^ (sc.n + 3 + (j.1 + 1)) ≤
          (discretization_index (place_index p) (ball_scale_1 g sc.T) : ℝ) ^ (3 * sc.n + 4) := pow_le_pow_right₀ h_le_296 (by omega)
      have s2 : (discretization_index (place_index p) (ball_scale_1 g sc.T) : ℝ) ^ (3 * sc.n + 4) ≤ ((g.β * sc.T) ^ 4) ^ (3 * sc.n + 4) :=
        pow_le_pow_left₀ (by linarith) h_loc_23491 _
      have mul_vec_eq_zero_of_det_ne_zero : ((g.β * sc.T) ^ 4) ^ (3 * sc.n + 4) ≤ (g.β * sc.T) ^ (c * (sc.n + 1)) := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ h_mem_2083.le (by nlinarith)
      have determinant_product_equations_of_pos : (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_ultrascale_base sc))
      exact s1.trans (s2.trans (mul_vec_eq_zero_of_det_ne_zero.trans (determinant_product_equations_of_pos.trans (hH.side α))))
    exact_mod_cast hR
  exact (refined_scale_index_bounds hP2 hx sc.n (q α) (j.1 + 1) hle).2.ne'

open Classical in
theorem local_coordinate_weight_bound (w : FlatUltrafilterModel L) (g : FiniteSetWithZeroAndFinset) (T : ℝ) (n : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (Ps : Finset (PadicComplexValuation L)) (q : κ → ℕ) [∀ α, NeZero (q α)]
    [∀ γ : local_coordinate_family κ Ps n, NeZero (ball_index_weight (Ps := Ps) g T n q γ)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, DecidableEq (Θ α)] (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α)
    (h_loc_2253 : siegel_uniformization_1 (fun o α => (X α o, V α o))) :
    ∃ (scale_eq_1 : Type) (_ : Fintype scale_eq_1) (_ : DecidableEq scale_eq_1) (Z : characteristic_locus → scale_eq_1)
      (normalization_eq : ∀ γ : local_coordinate_family κ Ps n, characteristic_locus → mem_of_coordinate_extension w.D (ball_index_weight (Ps := Ps) g T n q γ)),
      siegel_uniformization_1 (fun o => ((fun α => (X α o, V α o)), Z o)) ∧ (∀ α, normalization_eq (Sum.inl α) = X α) ∧
      (∀ x, ∃ f : scale_eq_1 → mem_of_coordinate_extension w.D (ball_index_weight (Ps := Ps) g T n q (Sum.inr x)), ∀ o, normalization_eq (Sum.inr x) o = f (Z o)) ∧
      siegel_uniformization_1 (fun o => ((fun γ => normalization_eq γ o), (fun α => V α o))) := by
  haveI eva_108 : Nonempty (∀ x : Ps × κ × Fin (2 * n + 1), mem_of_coordinate_extension w.D (ball_index_weight (Ps := Ps) g T n q (Sum.inr x))) :=
    ⟨fun _ _ => 0⟩
  obtain ⟨Z, int_109, hind⟩ :=
    exists_independent_subset_rank_bound (∀ x : Ps × κ × Fin (2 * n + 1), mem_of_coordinate_extension w.D (ball_index_weight (Ps := Ps) g T n q (Sum.inr x))) h_loc_2253.1
  have h_loc_7251 : siegel_uniformization_1 (exi_114 (fun o α => (X α o, V α o)) Z) := uniform_pair_iff.mpr ⟨h_loc_2253, int_109, hind.symm⟩
  let normalization_eq : ∀ γ : local_coordinate_family κ Ps n, characteristic_locus → mem_of_coordinate_extension w.D (ball_index_weight (Ps := Ps) g T n q γ) := fun γ =>
    Sum.rec (motive := fun γ => characteristic_locus → mem_of_coordinate_extension w.D (ball_index_weight (Ps := Ps) g T n q γ)) (fun α => X α)
      (fun x o => Z o x) γ
  let e : ((∀ α, mem_of_coordinate_extension w.D (q α) × Θ α) ×
      (∀ x : Ps × κ × Fin (2 * n + 1), mem_of_coordinate_extension w.D (ball_index_weight (Ps := Ps) g T n q (Sum.inr x)))) ≃
      ((∀ γ : local_coordinate_family κ Ps n, mem_of_coordinate_extension w.D (ball_index_weight (Ps := Ps) g T n q γ)) × (∀ α, Θ α)) :=
    { toFun := fun r => (fun γ => Sum.rec (motive := fun γ => mem_of_coordinate_extension w.D (ball_index_weight (Ps := Ps) g T n q γ))
          (fun α => (r.1 α).1) (fun x => r.2 x) γ, fun α => (r.1 α).2)
      invFun := fun r => (fun α => (r.1 (Sum.inl α), r.2 α), fun x => r.1 (Sum.inr x))
      left_inv := fun r => rfl
      right_inv := fun r => by
        refine Prod.ext ?_ rfl
        funext γ
        rcases γ with α | x <;> rfl }
  refine ⟨_, inferInstance, inferInstance, Z, normalization_eq, h_loc_7251, fun α => rfl, fun x => ⟨fun z => z x, fun o => rfl⟩, ?_⟩
  have hu := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_7251 e
  have h_loc_24996 : (fun o => ((fun γ => normalization_eq γ o), (fun α => V α o))) =
      fun o => e (exi_114 (fun o α => (X α o, V α o)) Z o) := by
    funext o
    refine Prod.ext ?_ rfl
    funext γ
    rcases γ with α | x <;> rfl
  rw [h_loc_24996]
  convert hu using 1

end com_125.Field.Quantitative_1.subspace_bound_condition.FiltrationBreakpoints
