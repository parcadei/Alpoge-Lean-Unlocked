module

public import P.IntegrableStepSubIndicator_M80717

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace Ari_102
namespace Mri_100
open Con_101

private theorem val_le_add_rel {L : Type*} [CompleteValuedLattice L] (p q : L) : val p ≤ val q + rel p q := by
  have := val_mono (inf_le_right : p ⊓ q ≤ q); unfold rel; linarith

variable {L : Type*} [CompleteValuedLattice L] (hm : paired_integrals_eq_diagonal L = 1)
include hm

theorem sub_mul_rel_le_dist (x y : Mri_100 L) {a b : ℝ} (h : b ≤ a) :
    (a - b) * rel (x.step a) (y.step b) ≤ dist x y := by
  have hi := integrable_rel_step x y
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ c ∈ Icc b a, rel (x.step a) (y.step b) ≤ rel (x.step c) (y.step c) :=
    fun c hc => (rel_monotone_left (x.anti hc.2) _).trans (rel_antitone_right_1 _ (y.anti hc.1))
  calc (a - b) * rel (x.step a) (y.step b) = ∫ _ in Icc b a, rel (x.step a) (y.step b) := by
        simp [Real.volume_real_Icc_of_le h]
    _ ≤ ∫ c in Icc b a, rel (x.step c) (y.step c) :=
        setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn measurableSet_Icc exists_ad_nilpotent_eigenvector_of_row_pairings
    _ ≤ ∫ c, rel (x.step c) (y.step c) :=
        setIntegral_le_integral hi (Eventually.of_forall fun c => rel_nonneg _ _)
    _ ≤ dist x y := integral_rel_steps_le_dist hm x y

variable {I : Type*} {l : Filter I} {x : I → Mri_100 L} {y : Mri_100 L} (h : Tendsto x l (𝓝 y))
include h

theorem tendsto_scaled_combination {a b : ℝ} (lt : b < a) :
    Tendsto (fun i => rel ((x i).step a) (y.step b)) l (𝓝 0) ∧
      Tendsto (fun i => rel (y.step a) ((x i).step b)) l (𝓝 0) := by
  have hd : Tendsto (fun i => dist (x i) y / (a - b)) l (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.1 h).div_const (a - b)
  have hab : 0 < a - b := sub_pos.2 lt
  refine ⟨squeeze_zero (fun _ => rel_nonneg _ _) (fun i => ?_) hd,
    squeeze_zero (fun _ => rel_nonneg _ _) (fun i => ?_) hd⟩
  · rw [le_div_iff₀ hab, mul_comm]; exact sub_mul_rel_le_dist hm _ _ lt.le
  · rw [le_div_iff₀ hab, mul_comm, dist_comm]; exact sub_mul_rel_le_dist hm _ _ lt.le

theorem step_val_of_tendsto [l.NeBot] {G : ℝ → ℝ} (cont : Continuous G)
    (lim : ∀ b, Tendsto (fun i => val ((x i).step b)) l (𝓝 (G b))) (b : ℝ) :
    val (y.step b) = G b := by
  have up : ∀ c d, c < d → val (y.step d) ≤ G c := fun c d hcd =>
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using (lim c).add (tendsto_scaled_combination hm h hcd).2)
      fun i => val_le_add_rel _ _
  have exi_145 : ∀ c d, c < d → G d ≤ val (y.step c) := fun c d hcd =>
    le_of_tendsto_of_tendsto' (lim d)
      (by simpa using tendsto_const_nhds.add (tendsto_scaled_combination hm h hcd).1)
      fun i => val_le_add_rel _ _
  apply le_antisymm
  · exact ge_of_tendsto (cont.tendsto b |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Iio b) fun c hc => up c b hc)
  · exact le_of_tendsto (cont.tendsto b |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Ioi b) fun d hd => exi_145 b d hd)

theorem step_distance_tendsto_zero {b : ℝ} (cont : ContinuousAt (fun c => val (y.step c)) b) :
    Tendsto (fun i => is_term_conditional_prod ((x i).step b) (y.step b)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h_loc_23814⟩ := Metric.continuousAt_iff.1 cont (ε / 4) (by positivity)
  have mab_100 : ∀ c, |c - b| < δ → |val (y.step c) - val (y.step b)| < ε / 4 := fun c hc => by
    simpa [Real.dist_eq] using h_loc_23814 (by simpa [Real.dist_eq] using hc)
  have h1 := mab_100 (b - δ / 2) (by rw [abs_lt]; constructor <;> linarith)
  have h2 := mab_100 (b + δ / 2) (by rw [abs_lt]; constructor <;> linarith)
  have e1 := (tendsto_scaled_combination hm h (a := b) (b := b - δ / 2) (by linarith)).1
  have e2 := (tendsto_scaled_combination hm h (a := b + δ / 2) (b := b) (by linarith)).2
  filter_upwards [(tendsto_order.1 e1).2 (ε / 4) (by positivity),
    (tendsto_order.1 e2).2 (ε / 4) (by positivity)] with i r1 r2
  have t1 := rel_triangle_1 ((x i).step b) (y.step (b - δ / 2)) (y.step b)
  have t2 := rel_triangle_1 (y.step b) (y.step (b + δ / 2)) ((x i).step b)
  have s1 : rel (y.step (b - δ / 2)) (y.step b) = val (y.step (b - δ / 2)) - val (y.step b) := by
    rw [rel_eq_val_sup_sub, sup_eq_left.2 (y.anti (by linarith))]
  have s2 : rel (y.step b) (y.step (b + δ / 2)) = val (y.step b) - val (y.step (b + δ / 2)) := by
    rw [rel_eq_val_sup_sub, sup_eq_left.2 (y.anti (by linarith))]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (controlled_product_nonneg_1 _ _), derivation_correction_formula]
  rw [abs_lt] at h1 h2
  linarith

end Mri_100
end Ari_102
