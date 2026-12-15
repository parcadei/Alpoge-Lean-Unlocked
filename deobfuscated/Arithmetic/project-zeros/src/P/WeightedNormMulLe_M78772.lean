module

public import P.HomCongruenceOfTraceNondegenerate_M62702

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.IntegrableFunctions_3


def weighted_norm_mul_le (c b x : ℝ) : ℝ≥0∞ := if b ≤ x then ENNReal.ofReal (Real.exp c) else 0

def concatenate_intervals (φ : ℝ → ℝ) (B : Finset ℝ) (x : ℝ) : ℝ≥0∞ := B.sup fun b => weighted_norm_mul_le (φ b) b x

section concatenate_intervals
variable {φ : ℝ → ℝ}

private theorem weight_of_column_sums (c b : ℝ) :
    weighted_norm_mul_le c b = (Ici b).indicator fun _ => ENNReal.ofReal (Real.exp c) := by
  ext x; simp [weighted_norm_mul_le, indicator_apply]

theorem measurable_weighted_norm (c b : ℝ) : Measurable (weighted_norm_mul_le c b) := by
  rw [weight_of_column_sums]; exact measurable_const.indicator measurableSet_Ici

theorem lintegral_exp_ray_indicator (μ : Measure ℝ) (c b : ℝ) :
    ∫⁻ x, weighted_norm_mul_le c b x ∂μ = ENNReal.ofReal (Real.exp c) * μ (Ici b) := by
  rw [weight_of_column_sums, lintegral_indicator_const measurableSet_Ici]

theorem concatenate_insert_eq_sup (b : ℝ) (B : Finset ℝ) (x : ℝ) :
    concatenate_intervals φ (insert b B) x = weighted_norm_mul_le (φ b) b x ⊔ concatenate_intervals φ B x :=
  Finset.sup_insert

theorem measurable_interval_concatenation (B : Finset ℝ) : Measurable (concatenate_intervals φ B) :=
  Monotone.measurable fun _ _ h => Finset.sup_mono_fun fun b _ => by
    unfold weighted_norm_mul_le; split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; linarith)

theorem concatenated_point_upper_bound (hφ : Monotone φ) (B : Finset ℝ) (x : ℝ) :
    concatenate_intervals φ B x ≤ ENNReal.ofReal (Real.exp (φ x)) :=
  Finset.sup_le fun b _ => by
    unfold weighted_norm_mul_le; split_ifs with hb
    exacts [ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb)), zero_le]

theorem exp_ray_inf_interval_envelope (hφ : Monotone φ) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B)
    (last : ∀ c ∈ B, c ≤ b') (hb : b' ≤ b) (x : ℝ) :
    weighted_norm_mul_le (φ b) b x ⊓ concatenate_intervals φ B x = weighted_norm_mul_le (φ b') b x := by
  unfold weighted_norm_mul_le; split_ifs with hx
  · have hs : concatenate_intervals φ B x = ENNReal.ofReal (Real.exp (φ b')) := le_antisymm
      (Finset.sup_le fun c hc => by
        rw [weighted_norm_mul_le, if_pos ((last c hc).trans (hb.trans hx))]; gcongr; exact hφ (last c hc))
      ((if_pos (hb.trans hx)).symm.trans_le (Finset.le_sup (f := fun c => weighted_norm_mul_le (φ c) c x) hb'))
    rw [hs, inf_eq_right]; gcongr; exact hφ hb
  · exact inf_le_left.antisymm zero_le

theorem lintegral_exp_le_sup_rational_envelopes (hφ : Continuous φ) (μ : Measure ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ ≤
      ⨆ t : Finset ℚ, ∫⁻ x, concatenate_intervals φ (t.image (↑)) x ∂μ := by
  calc _ ≤ ∫⁻ x, ⨆ t : Finset ℚ, concatenate_intervals φ (t.image (↑)) x ∂μ := lintegral_mono fun x => by
        obtain ⟨u, -, hu, lim⟩ := Real.exists_seq_rat_strictMono_tendsto x
        exact le_of_tendsto'
          (((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hφ)).tendsto x).comp lim)
          fun n => le_iSup_of_le {u n} (by simp [concatenate_intervals, weighted_norm_mul_le, (hu n).le])
    _ = _ := lintegral_iSup_directed_of_measurable (fun _ => measurable_interval_concatenation _)
        (Monotone.directed_le fun _ _ h _ => Finset.sup_mono (Finset.image_subset_image h))

end concatenate_intervals

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : FinitelyGeneratedRelAlgClosedBase E E}

def ultrafilter_scale_embedding_bound (ρ : MonotoneSubspacePair r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.Sub Unit :=
  (B.sup fun b => ρ.weighted_sum_on_count_fibre e b ⟨0, φ b⟩) ⊔ ρ.K ⟨0, 0⟩

theorem scale_embedding_bound_insert (ρ : MonotoneSubspacePair r) (e : E) (φ : ℝ → ℝ) (b : ℝ) (B : Finset ℝ) :
    ultrafilter_scale_embedding_bound ρ e φ (insert b B) = ρ.weighted_sum_on_count_fibre e b ⟨0, φ b⟩ ⊔ ultrafilter_scale_embedding_bound ρ e φ B := by
  simp [ultrafilter_scale_embedding_bound, sup_assoc]

theorem kernel_zero_le_scale_bound (ρ : MonotoneSubspacePair r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) :
    ρ.K ⟨0, 0⟩ ≤ ultrafilter_scale_embedding_bound ρ e φ B :=
  le_sup_right

theorem weighted_fibre_sum_le_embedding_bound (ρ : MonotoneSubspacePair r) (e : E) (φ : ℝ → ℝ) {b : ℝ} {B : Finset ℝ} (hb : b ∈ B) :
    ρ.weighted_sum_on_count_fibre e b ⟨0, φ b⟩ ≤ ultrafilter_scale_embedding_bound ρ e φ B :=
  le_sup_of_le_left (Finset.le_sup (f := fun b => ρ.weighted_sum_on_count_fibre e b ⟨0, φ b⟩) hb)

variable (h : MatrixNormConvexity r) {ρ : MonotoneSubspacePair r} (W : NumberFieldApproximationData ρ) {φ : ℝ → ℝ}
include h

theorem integral_weighted_norm_bound (e : E) (b c : ℝ) :
    ρ.M.rel (ρ.weighted_sum_on_count_fibre e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) = ∫⁻ x, weighted_norm_mul_le c b x ∂(hom_congruence_of_trace_nondegenerate h W e).exists_computable_theta_level := by
  rw [lintegral_exp_ray_indicator, h.relation_shift_eq_exp_mul, ← chart_comparison_relation_eq_fibre_relation h ρ, ← tail_measure_eq_chart_comparison h W,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem weighted_fiber_inf_scale_bound (hφ : Monotone φ) (e : E) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B)
    (last : ∀ c ∈ B, c ≤ b') (hb : b' ≤ b) :
    ρ.weighted_sum_on_count_fibre e b ⟨0, φ b⟩ ⊓ ultrafilter_scale_embedding_bound ρ e φ B = ρ.weighted_sum_on_count_fibre e b ⟨0, φ b'⟩ :=
  le_antisymm ((h.weighted_fibre_inf_sup_le ρ e b _ _).trans' (inf_le_inf_left _ (sup_le (Finset.sup_le
    fun c hc => (weighted_fiber_sum_mono ρ e (hφ (last c hc)) le_rfl).trans (weighted_sum_zero_le_sup ρ e c _))
      le_sup_right)))
    (le_inf (weighted_fiber_sum_mono ρ e (hφ hb) le_rfl)
      ((weighted_fiber_sum_mono ρ e le_rfl hb).trans (weighted_fibre_sum_le_embedding_bound ρ e φ hb')))

theorem interval_concatenation_integral (hφ : Monotone φ) (e : E) (B : Finset ℝ) :
    ρ.M.rel (ultrafilter_scale_embedding_bound ρ e φ B) (ρ.K ⟨0, 0⟩) = ∫⁻ x, concatenate_intervals φ B x ∂(hom_congruence_of_trace_nondegenerate h W e).exists_computable_theta_level := by
  induction B using Finset.induction_on_max with
  | empty => simp [ultrafilter_scale_embedding_bound, concatenate_intervals, ρ.M.rel_self]
  | insert a s hlt ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa [ultrafilter_scale_embedding_bound, concatenate_intervals, ρ.M.rel_sup_right_1] using integral_weighted_norm_bound h W e a (φ a)
    have orbit_height := rel_sup_add_rel_inf (kernel_le_weighted_sum ρ e a ⟨0, φ a⟩) (kernel_zero_le_scale_bound ρ e φ s)
    have key := exp_ray_inf_interval_envelope hφ (s.max'_mem hs) (s.le_max' · ·) (hlt _ (s.max'_mem hs)).le
    rw [weighted_fiber_inf_scale_bound h hφ e (s.max'_mem hs) (s.le_max' · ·) (hlt _ (s.max'_mem hs)).le,
      ← scale_embedding_bound_insert, integral_weighted_norm_bound h W, integral_weighted_norm_bound h W, ih] at orbit_height
    refine (ENNReal.add_left_inj ?_).1 (orbit_height.trans ?_)
    · rw [← integral_weighted_norm_bound h W]; exact weighted_fibre_distance_ne_top h ρ e a _
    rw [← lintegral_add_left (measurable_weighted_norm _ _), ← lintegral_add_left (measurable_interval_concatenation _)]
    exact lintegral_congr fun x => by
      rw [concatenate_insert_eq_sup, ← key]; exact (min_add_max _ _).symm.trans (add_comm _ _)

theorem relative_rank_eq_integral (hφ : Monotone φ) (hφ' : Continuous φ) (e : E) {T : ρ.Sub Unit}
    (hK : ρ.K ⟨0, 0⟩ ≤ T) (below : ∀ b, ρ.weighted_sum_on_count_fibre e b ⟨0, φ b⟩ ≤ T)
    (span : ∀ ε > (0 : ℝ≥0∞), ∃ B, ρ.M.rel T (ultrafilter_scale_embedding_bound ρ e φ B) ≤ ε) :
    ρ.M.rel T (ρ.K ⟨0, 0⟩) = ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂(hom_congruence_of_trace_nondegenerate h W e).exists_computable_theta_level := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
    ((lintegral_exp_le_sup_rational_envelopes hφ' _).trans (iSup_le fun t => ?_))
  · obtain ⟨B, hB⟩ := span ε (ENNReal.coe_pos.2 hε)
    rw [add_comm]
    exact (ρ.M.rel_triangle_1 _ _ _).trans (add_le_add hB
      ((interval_concatenation_integral h W hφ e B).trans_le (lintegral_mono (concatenated_point_upper_bound hφ B))))
  · rw [← interval_concatenation_integral h W hφ]
    exact ρ.M.rel_monotone_left (sup_le (Finset.sup_le fun b _ => below b) hK) _

theorem lintegral_exp_eq (e : E) :
    ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂(hom_congruence_of_trace_nondegenerate h W e).exists_computable_theta_level =
      ENNReal.ofReal (Real.exp (‖e‖ ^ 2 / 2)) := by
  simpa [relative_measure_join_eq_exp h] using (relative_rank_eq_integral h W (φ := fun x => 0 + x) (monotone_id.const_add 0)
    (by fun_prop) e le_sup_right (fun b => weighted_fibre_sum_le_sup ρ e b 0) fun ε hε => by
      obtain ⟨B, hB⟩ := h.exists_finite_sup_approximation ρ e 0 hε
      exact ⟨B, (ρ.M.rel_monotone_left (sup_le_sup_left (kernel_zero_le_scale_bound ρ e _ B) _) _).trans
        ((ρ.M.rel_sup_right_1 _ _).trans_le hB)⟩).symm

theorem exists_weighted_fiber_approximation (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ b, ρ.M.rel (ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.weighted_sum_on_count_fibre e b ⟨0, c⟩) ≤ ε := by
  obtain ⟨δ, -, hδ, h_loc_11568⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  obtain ⟨b, hb⟩ : ∃ b, b = Real.log δ - c - ‖e‖ ^ 2 / 2 := ⟨_, rfl⟩
  refine ⟨b, ((ENNReal.le_sub_of_add_le_right (weighted_fibre_distance_ne_top h ρ e b c)
    (ρ.M.rel_add (kernel_le_weighted_sum ρ e b _) (weighted_sum_zero_le_sup ρ e b c)).ge).trans (le_trans ?_ h_loc_11568.le))⟩
  have key : Real.exp c * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp b) = δ := by
    rw [← Real.exp_add, ← Real.exp_add, hb]; ring_nf; exact Real.exp_log (ENNReal.ofReal_pos.1 hδ)
  rw [relative_measure_join_eq_exp h, h.relation_shift_eq_exp_mul, ← chart_comparison_relation_eq_fibre_relation h ρ, ← ENNReal.ofReal_mul (Real.exp_pos c).le,
    ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (chart_comparison_nonneg ρ e b))]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [one_sub_chart_comparison_le_exp h ρ e b, Real.exp_pos c])

theorem exponential_max_integral (ξ : E) (β β' : ℝ) : ρ.M.rel (ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩) (ρ.K ⟨0, 0⟩) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (max (x + β) β')) ∂(hom_congruence_of_trace_nondegenerate h W ξ).exists_computable_theta_level := by
  rw [← ρ.M.rel_sup_right_1]
  refine relative_rank_eq_integral h W (φ := fun x => max (x + β) β')
    (fun a b hab => max_le_max_right β' (add_le_add_left hab β)) (by fun_prop) ξ le_sup_right
    (fun b => ?_) fun ε hε => ?_
  · rcases le_total (b + β) β' with hb | hb
    · rw [max_eq_right hb]
      exact (weighted_sum_zero_le_sup ρ ξ b β').trans (sup_le_sup_right le_sup_right _)
    · rw [max_eq_left hb, add_comm]
      exact (weighted_fibre_sum_le_sup ρ ξ b β).trans (sup_le_sup_right le_sup_left _)
  obtain ⟨B, hB⟩ := h.exists_finite_sup_approximation ρ ξ β (ENNReal.half_pos hε.ne')
  obtain ⟨b₀, hb₀⟩ := exists_weighted_fiber_approximation h (ρ := ρ) ξ β' (ENNReal.half_pos hε.ne')
  refine ⟨insert b₀ B, ?_⟩
  rw [sup_assoc, ← ENNReal.add_halves ε]
  refine (relative_join_le_add _ _ _).trans (add_le_add ((ρ.M.rel_antitone_right_1 _ (sup_le
    (Finset.sup_le fun b hb => ?_) (kernel_zero_le_scale_bound ρ ξ _ _))).trans hB)
    ((ρ.M.rel_antitone_right_1 _ ?_).trans hb₀))
  · exact (weighted_fiber_sum_mono ρ ξ (le_max_of_le_left (add_comm β b).le) le_rfl).trans
      (weighted_fibre_sum_le_embedding_bound ρ ξ (fun x => max (x + β) β') (Finset.mem_insert_of_mem hb))
  · exact (weighted_fiber_sum_mono ρ ξ (le_max_right _ _) le_rfl).trans
      (weighted_fibre_sum_le_embedding_bound ρ ξ (fun x => max (x + β) β') (Finset.mem_insert_self _ _))

end Ari_102.FiniteConfigurations.IntegrableFunctions_3
