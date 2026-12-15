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

theorem measurable_weighted_norm (c b : ℝ) : Measurable (weighted_norm_mul_le c b) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem lintegral_exp_ray_indicator (μ : Measure ℝ) (c b : ℝ) :
    ∫⁻ x, weighted_norm_mul_le c b x ∂μ = ENNReal.ofReal (Real.exp c) * μ (Ici b) := by
  rw [← lintegral_indicator_const measurableSet_Ici]
  rfl

theorem concatenate_insert_eq_sup (b : ℝ) (B : Finset ℝ) (x : ℝ) : concatenate_intervals φ (insert b B) x = weighted_norm_mul_le (φ b) b x ⊔ concatenate_intervals φ B x :=
  Finset.sup_insert

theorem measurable_interval_concatenation (B : Finset ℝ) : Measurable (concatenate_intervals φ B) := by
  induction B using Finset.induction_on with
  | empty => exact measurable_const
  | insert b B _ ih => exact funext (concatenate_insert_eq_sup b B) ▸ (measurable_weighted_norm _ _).sup ih

theorem concatenated_point_upper_bound (hφ : Monotone φ) (B : Finset ℝ) (x : ℝ) : concatenate_intervals φ B x ≤ ENNReal.ofReal (Real.exp (φ x)) :=
  Finset.sup_le fun b _ => by
    unfold weighted_norm_mul_le
    split_ifs with hb
    · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb))
    · exact zero_le

theorem exp_ray_inf_interval_envelope (hφ : Monotone φ) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B) (last : ∀ c ∈ B, c ≤ b')
    (hb : b' ≤ b) (x : ℝ) : weighted_norm_mul_le (φ b) b x ⊓ concatenate_intervals φ B x = weighted_norm_mul_le (φ b') b x := by
  by_cases hx : b ≤ x
  · have top : concatenate_intervals φ B x = ENNReal.ofReal (Real.exp (φ b')) := by
      refine le_antisymm (Finset.sup_le fun c hc => ?_) (Finset.le_sup_of_le hb' (ite_eq_left (hb.trans hx)).ge)
      rw [weighted_norm_mul_le, ite_eq_left (((last c hc).trans hb).trans hx)]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ (last c hc)))
    rw [top, weighted_norm_mul_le, weighted_norm_mul_le, ite_eq_left hx, ite_eq_left hx,
      inf_eq_right.2 (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb)))]
  · simp [weighted_norm_mul_le, hx]

theorem lintegral_exp_le_sup_rational_envelopes (hφ : Continuous φ) (μ : Measure ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ ≤ ⨆ t : Finset ℚ, ∫⁻ x, concatenate_intervals φ (t.image (↑)) x ∂μ := by
  have mono : Monotone fun t : Finset ℚ => concatenate_intervals φ (t.image (↑)) :=
    fun _ _ hst _ => Finset.sup_mono (Finset.image_subset_image hst)
  rw [← lintegral_iSup_directed_of_measurable (fun _ => measurable_interval_concatenation _) mono.directed_le]
  refine lintegral_mono fun x => ?_
  obtain ⟨u, -, lt, lim⟩ := Real.exists_seq_rat_strictMono_tendsto x
  have cont : Continuous fun y => ENNReal.ofReal (Real.exp (φ y)) := ENNReal.continuous_ofReal.comp (by fun_prop)
  refine le_of_tendsto' ((cont.tendsto x).comp lim) fun n => le_iSup_of_le {u n} ?_
  simp [concatenate_intervals, weighted_norm_mul_le, (lt n).le]

end concatenate_intervals

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : FinitelyGeneratedRelAlgClosedBase E E}

def ultrafilter_scale_embedding_bound (ρ : MonotoneSubspacePair r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.Sub Unit :=
  (B.sup fun b => ρ.weighted_sum_on_count_fibre e b ⟨0, φ b⟩) ⊔ ρ.K ⟨0, 0⟩

theorem scale_embedding_bound_insert (ρ : MonotoneSubspacePair r) (e : E) (φ : ℝ → ℝ) (b : ℝ) (B : Finset ℝ) :
    ultrafilter_scale_embedding_bound ρ e φ (insert b B) = ρ.weighted_sum_on_count_fibre e b ⟨0, φ b⟩ ⊔ ultrafilter_scale_embedding_bound ρ e φ B := by
  rw [ultrafilter_scale_embedding_bound, Finset.sup_insert, sup_assoc, ultrafilter_scale_embedding_bound]

theorem kernel_zero_le_scale_bound (ρ : MonotoneSubspacePair r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.K ⟨0, 0⟩ ≤ ultrafilter_scale_embedding_bound ρ e φ B := le_sup_right

theorem weighted_fibre_sum_le_embedding_bound (ρ : MonotoneSubspacePair r) (e : E) (φ : ℝ → ℝ) {b : ℝ} {B : Finset ℝ} (hb : b ∈ B) :
    ρ.weighted_sum_on_count_fibre e b ⟨0, φ b⟩ ≤ ultrafilter_scale_embedding_bound ρ e φ B :=
  le_sup_of_le_left (Finset.le_sup (f := fun b => ρ.weighted_sum_on_count_fibre e b ⟨0, φ b⟩) hb)

variable (h : MatrixNormConvexity r) {ρ : MonotoneSubspacePair r} (W : NumberFieldApproximationData ρ) {φ : ℝ → ℝ}
include h

theorem integral_weighted_norm_bound (e : E) (b c : ℝ) :
    ρ.M.rel (ρ.weighted_sum_on_count_fibre e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) = ∫⁻ x, weighted_norm_mul_le c b x ∂(hom_congruence_of_trace_nondegenerate h W e).exists_computable_theta_level := by
  rw [lintegral_exp_ray_indicator, h.relation_shift_eq_exp_mul, ← chart_comparison_relation_eq_fibre_relation h, ← tail_measure_eq_chart_comparison h W, ofReal_measureReal]

theorem weighted_fiber_inf_scale_bound (hφ : Monotone φ) (e : E) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B) (last : ∀ c ∈ B, c ≤ b')
    (hb : b' ≤ b) : ρ.weighted_sum_on_count_fibre e b ⟨0, φ b⟩ ⊓ ultrafilter_scale_embedding_bound ρ e φ B = ρ.weighted_sum_on_count_fibre e b ⟨0, φ b'⟩ := by
  refine le_antisymm (le_trans (inf_le_inf_left _ ?_) (h.weighted_fibre_inf_sup_le ρ e b _ ⟨0, φ b'⟩))
    (le_inf (weighted_fiber_sum_mono ρ e (hφ hb) le_rfl) ((weighted_fiber_sum_mono ρ e le_rfl hb).trans (weighted_fibre_sum_le_embedding_bound ρ e φ hb')))
  refine sup_le (Finset.sup_le fun c hc => (weighted_fiber_sum_mono ρ e (hφ (last c hc)) le_rfl).trans ?_) le_sup_right
  exact weighted_sum_zero_le_sup ρ e c _

theorem interval_concatenation_integral (hφ : Monotone φ) (e : E) (B : Finset ℝ) :
    ρ.M.rel (ultrafilter_scale_embedding_bound ρ e φ B) (ρ.K ⟨0, 0⟩) = ∫⁻ x, concatenate_intervals φ B x ∂(hom_congruence_of_trace_nondegenerate h W e).exists_computable_theta_level := by
  induction B using Finset.induction_on_max with
  | empty => simp [ultrafilter_scale_embedding_bound, concatenate_intervals, ρ.M.rel_self]
  | insert b B hB ih =>
    rcases B.eq_empty_or_nonempty with rfl | ne
    · simp [ultrafilter_scale_embedding_bound, concatenate_intervals, ρ.M.rel_sup_right_1, integral_weighted_norm_bound h W]
    have hb' := B.max'_mem ne
    have auxiliary_scale_bounds_1 := rel_sup_add_rel_inf (kernel_le_weighted_sum ρ e b ⟨0, φ b⟩) (kernel_zero_le_scale_bound ρ e φ B)
    rw [← scale_embedding_bound_insert, weighted_fiber_inf_scale_bound h hφ e hb' B.le_max' (hB _ hb').le, ih, integral_weighted_norm_bound h W e b (φ b),
      ← lintegral_add_left (measurable_weighted_norm _ _)] at auxiliary_scale_bounds_1
    refine (ENNReal.add_left_inj (weighted_fibre_distance_ne_top h ρ e b (φ (B.max' ne)))).1 (auxiliary_scale_bounds_1.trans ?_)
    rw [integral_weighted_norm_bound h W, ← lintegral_add_left (measurable_interval_concatenation _)]
    refine lintegral_congr fun x => ?_
    rw [concatenate_insert_eq_sup, ← exp_ray_inf_interval_envelope hφ hb' B.le_max' (hB _ hb').le, max_add_min]

theorem relative_rank_eq_integral (hφ : Monotone φ) (hφ' : Continuous φ) (e : E) {T : ρ.Sub Unit} (hK : ρ.K ⟨0, 0⟩ ≤ T)
    (below : ∀ b, ρ.weighted_sum_on_count_fibre e b ⟨0, φ b⟩ ≤ T) (span : ∀ ε > (0 : ℝ≥0∞), ∃ B, ρ.M.rel T (ultrafilter_scale_embedding_bound ρ e φ B) ≤ ε) :
    ρ.M.rel T (ρ.K ⟨0, 0⟩) = ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂(hom_congruence_of_trace_nondegenerate h W e).exists_computable_theta_level := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) ?_
  · obtain ⟨B, hB⟩ := span ε (by exact_mod_cast hε)
    refine (ρ.M.rel_triangle_1 T (ultrafilter_scale_embedding_bound ρ e φ B) _).trans ?_
    rw [add_comm, interval_concatenation_integral h W hφ]
    exact add_le_add (lintegral_mono (concatenated_point_upper_bound hφ B)) hB
  · refine (lintegral_exp_le_sup_rational_envelopes hφ' _).trans (iSup_le fun t => ?_)
    rw [← interval_concatenation_integral h W hφ]
    exact ρ.M.rel_monotone_left (sup_le (Finset.sup_le fun b _ => below b) hK) _

theorem lintegral_exp_eq (e : E) :
    ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂(hom_congruence_of_trace_nondegenerate h W e).exists_computable_theta_level = ENNReal.ofReal (Real.exp (‖e‖ ^ 2 / 2)) := by
  have := relative_rank_eq_integral h W (φ := fun b => 0 + b) (fun _ _ hb => by simpa using hb) (by fun_prop) e
    le_sup_right (fun b => weighted_fibre_sum_le_sup ρ e b 0) fun ε hε => by
      obtain ⟨B, hB⟩ := h.exists_finite_sup_approximation ρ e 0 hε
      refine ⟨B, le_trans ?_ hB⟩
      simpa only [ultrafilter_scale_embedding_bound, sup_assoc, sup_idem] using
        ρ.M.rel_finset_sup_le_integral (ρ.U ⟨e, 0⟩) (ultrafilter_scale_embedding_bound ρ e (fun b => 0 + b) B) (ρ.K ⟨0, 0⟩)
  simpa only [relative_measure_join_eq_exp h, zero_add] using this.symm

theorem exists_weighted_fiber_approximation (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ b, ρ.M.rel (ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.weighted_sum_on_count_fibre e b ⟨0, c⟩) ≤ ε := by
  have lim : Tendsto (fun b => ENNReal.ofReal (Real.exp c * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp b))) atBot (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      ((Real.tendsto_exp_atBot.const_mul (Real.exp (‖e‖ ^ 2 / 2))).const_mul (Real.exp c))
  obtain ⟨b, hb⟩ := (lim.eventually (ge_mem_nhds hε)).exists
  refine ⟨b, le_trans ?_ hb⟩
  have add := ρ.M.rel_add (kernel_le_weighted_sum ρ e b ⟨0, c⟩) (weighted_sum_zero_le_sup ρ e b c)
  rw [relative_measure_join_eq_exp h, h.relation_shift_eq_exp_mul, ← chart_comparison_relation_eq_fibre_relation h, ← ENNReal.ofReal_mul (Real.exp_pos c).le] at add
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top add.symm,
    ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (chart_comparison_nonneg ρ e b))]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left (one_sub_chart_comparison_le_exp h ρ e b) (Real.exp_pos c).le
  simpa [mul_sub] using this

theorem exponential_max_integral (ξ : E) (β β' : ℝ) : ρ.M.rel (ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩) (ρ.K ⟨0, 0⟩) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (max (x + β) β')) ∂(hom_congruence_of_trace_nondegenerate h W ξ).exists_computable_theta_level := by
  rw [← ρ.M.rel_sup_right_1]
  refine relative_rank_eq_integral h W (φ := fun x => max (x + β) β')
    (fun _ _ hb => max_le_max_right _ (by simpa using hb)) (by fun_prop) ξ le_sup_right (fun b => ?_) fun ε hε => ?_
  · rcases le_total (b + β) β' with hb | hb
    · rw [max_eq_right hb]
      exact (weighted_sum_zero_le_sup ρ ξ b β').trans (sup_le_sup_right le_sup_right _)
    · rw [max_eq_left hb, add_comm]
      exact (weighted_fibre_sum_le_sup ρ ξ b β).trans (sup_le_sup_right le_sup_left _)
  obtain ⟨B, hB⟩ := h.exists_finite_sup_approximation ρ ξ β (ENNReal.half_pos hε.ne')
  obtain ⟨b, hb⟩ := exists_weighted_fiber_approximation h (ρ := ρ) ξ β' (ENNReal.half_pos hε.ne')
  refine ⟨insert b B, ?_⟩
  set φ : ℝ → ℝ := fun x => max (x + β) β'
  have h₁ : ρ.M.rel (ρ.U ⟨ξ, β⟩) (ultrafilter_scale_embedding_bound ρ ξ φ (insert b B)) ≤ ε / 2 := by
    refine (ρ.M.rel_antitone_right_1 _ (sup_le (Finset.sup_le fun c hc => ?_) (kernel_zero_le_scale_bound ρ ξ φ _))).trans hB
    exact (weighted_fiber_sum_mono ρ ξ ((add_comm β c).trans_le (le_max_left _ _)) le_rfl).trans
      (weighted_fibre_sum_le_embedding_bound ρ ξ φ (Finset.mem_insert_of_mem hc))
  have h₂ : ρ.M.rel (ρ.U ⟨0, β'⟩ ⊔ ρ.K ⟨0, 0⟩) (ultrafilter_scale_embedding_bound ρ ξ φ (insert b B)) ≤ ε / 2 :=
    (ρ.M.rel_antitone_right_1 _ ((weighted_fiber_sum_mono ρ ξ (le_max_right _ _) le_rfl).trans
      (weighted_fibre_sum_le_embedding_bound ρ ξ φ (Finset.mem_insert_self b B)))).trans hb
  rw [sup_assoc, ← ENNReal.add_halves ε]
  exact (relative_join_le_add _ _ _).trans (add_le_add h₁ h₂)

end Ari_102.FiniteConfigurations.IntegrableFunctions_3
