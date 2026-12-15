module

public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
import P.TendstoBilinearForm_M31527
import P.NormSumLeHomogeneousCard_M64749
import P.ProjMem_M64211
import P.PiLpDistSqEqSum_M44549

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Mri_100
variable {L : Type*} [CompleteValuedLattice L]
open MetricCone
def ExtremalGrowthParameter (deg : L → EReal) (h : Mri_100 L) : Prop :=
  (∀ S, deg S ≤ (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) h : ℝ)) ∧ ∀ a, deg (h.step a) = (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (h.step a)) h : ℝ)
structure SupermodularDegree (deg : L → EReal) : Prop where
  bot : deg ⊥ = 0
  top : deg ⊤ ≠ ⊥
  ne_top : ∀ a, deg a ≠ ⊤
  sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)
  eventually_cone_projection_mem : @UpperSemicontinuous L _ (Con_101.measure_metric (L := L)).toUniformSpace.toTopologicalSpace _ deg
private theorem SupermodularDegree.degree_supermodular_on_lattice {deg : L → EReal} (hd : SupermodularDegree deg) : ∃ P : Sublattice L, (∀ S, S ∈ P ↔ deg S ≠ ⊥) ∧
    ∀ a ∈ P, ∀ b ∈ P, (deg a).toReal + (deg b).toReal ≤ (deg (a ⊔ b)).toReal + (deg (a ⊓ b)).toReal := by
  have fin : ∀ a b, deg a ≠ ⊥ → deg b ≠ ⊥ → deg (a ⊔ b) ≠ ⊥ ∧ deg (a ⊓ b) ≠ ⊥ := fun a b ha hb =>
    EReal.add_ne_bot_iff.1 (ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) (hd.sup a b))
  refine ⟨⟨{S | deg S ≠ ⊥}, fun a ha b hb => (fin a b ha hb).1, fun a ha b hb => (fin a b ha hb).2⟩,
    fun _ => .rfl, fun a ha b hb => ?_⟩
  have := hd.sup a b
  rw [← EReal.coe_toReal (hd.ne_top a) ha, ← EReal.coe_toReal (hd.ne_top b) hb,
    ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).1, ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).2] at this
  exact_mod_cast this
private theorem SupermodularDegree.dir_103 {deg : L → EReal} (hd : SupermodularDegree deg) {T : L} {c : ℝ}
    (h : ∀ ε > 0, ∃ S, Con_101.is_term_conditional_prod S T < ε ∧ ((c - ε : ℝ) : EReal) < deg S) : (c : EReal) ≤ deg T := by
  let _ := Con_101.measure_metric (L := L)
  by_contra! lt
  obtain ⟨c', h₁, h₂⟩ := EReal.lt_iff_exists_real_btwn.1 lt
  obtain ⟨δ, hδ, mab_100⟩ := Metric.eventually_nhds_iff.1 (hd.eventually_cone_projection_mem T c' h₁)
  obtain ⟨S, h₃, h₄⟩ := h (min δ (c - c')) (lt_min hδ (sub_pos.2 (EReal.coe_lt_coe_iff.1 h₂)))
  have := EReal.coe_lt_coe_iff.1 (h₄.trans (mab_100 (h₃.trans_le (min_le_left _ _))))
  linarith [min_le_right δ (c - c')]
theorem SupermodularDegree.exists_extremal_filtration {deg : L → EReal} (hd : SupermodularDegree deg) (B : ℝ) (hB : ∀ x : Mri_100 L, (Set.range x.step).Finite →
    (∀ a, deg (x.step a) ≠ ⊥) → filtration_degree (fun S => (deg S).toReal) x ≤ B * isi_100 x) :
    ∃ h : Mri_100 L, ExtremalGrowthParameter deg h ∧ isi_100 h ≤ |B| := by
  obtain ⟨P, mem, sup⟩ := hd.degree_supermodular_on_lattice
  have coe : ∀ S ∈ P, ((deg S).toReal : EReal) = deg S := fun S hS => EReal.coe_toReal (hd.ne_top S) ((mem S).1 hS)
  have hB' : ∀ x : Mri_100 L, (Set.range x.step).Finite → (∀ a, x.step a ∈ P) →
      filtration_degree (fun S => (deg S).toReal) x ≤ B * isi_100 x := fun x hx hx' => hB x hx fun a => (mem _).1 (hx' a)
  have bot : ⊥ ∈ P := (mem _).2 (by simp [hd.bot])
  have top : ⊤ ∈ P := (mem _).2 hd.top
  have h0 : (deg ⊥).toReal = 0 := by simp [hd.bot]
  have real : MeasureDifferentiation.IsNormalizedSupermodularOn P fun S => (deg S).toReal := by
    refine ⟨bot, top, h0, sup, fun T c mab_100 => ?_, |B| * √(paired_integrals_eq_diagonal L), fun S hS => ?_⟩
    · have le : (c : EReal) ≤ deg T := hd.dir_103 fun ε hε =>
        let ⟨S, hS, h₁, h₂⟩ := mab_100 ε hε
        ⟨S, h₁, (EReal.coe_lt_coe_iff.2 h₂).trans_eq (coe S hS)⟩
      have hT : T ∈ P := (mem T).2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) le)
      exact ⟨hT, EReal.coe_le_coe_iff.1 (le.trans_eq (coe T hT).symm)⟩
    · exact (MeasureDifferentiation.dimension_le_mul_sqrt_val h0 bot top hB' hS).trans (mul_le_mul (le_abs_self B)
        (Real.sqrt_le_sqrt (val_le_total S)) (Real.sqrt_nonneg _) (abs_nonneg B))
  obtain ⟨h, le, eq, norm⟩ := real.exists_computable_monotone_filtration_bound hB'
  refine ⟨h, ⟨fun S => ?_, fun a => by rw [← (eq a).2, coe _ (eq a).1]⟩, norm⟩
  rcases eq_or_ne (deg S) ⊥ with e | e
  · rw [e]; exact bot_le
  · exact (coe S ((mem S).2 e)).ge.trans (EReal.coe_le_coe_iff.2 (le S ((mem S).2 e)))
private theorem ereal_sum_coe {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = (∑ i ∈ s, f i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, EReal.coe_add]
theorem exists_extremal_filtration (deg : L → EReal) (h0 : deg ⊥ = 0) (h1 : deg ⊤ ≠ ⊥) (hT : ∀ a, deg a ≠ ⊤)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    (eventually_cone_projection_mem : @UpperSemicontinuous L _ (Con_101.measure_metric (L := L)).toUniformSpace.toTopologicalSpace _ deg)
    (B : ℝ) (hB : ∀ (n : ℕ) (S : Fin n → L) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : Mri_100 L), Antitone S →
      (∀ z, matrix_family_bilinear_form z x = ∑ i, w i * matrix_family_bilinear_form z (algebraic_independent_of_adjoin_eq_top (S i)) - c * z.mul_volume_ball_le_lintegral_of_circle_average) →
      ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ ≤ (B * isi_100 x : ℝ)) :
    ∃ h : Mri_100 L, ExtremalGrowthParameter deg h := by
  refine (SupermodularDegree.exists_extremal_filtration ⟨h0, h1, hT, sup, eventually_cone_projection_mem⟩ B fun x fin hx => ?_).imp fun _ => And.left
  obtain ⟨n, β, hβ, top, chain⟩ := exists_strict_mono_step_representation fin
  let w : Fin (n + 1) → ℝ≥0 := Fin.cons (β 0).toNNReal fun i => (β i.succ - β i.castSucc).toNNReal
  have sum : ∀ f : L → ℝ, f ⊥ = 0 →
      filtration_degree f x = ∑ i, w i * f (x.step (β i)) - (-β 0).toNNReal * f ⊤ := fun f hf => by
    rw [MeasureDifferentiation.filtration_degree_finite_range hβ top chain fin hf, Fin.sum_univ_succ, top]
    simp only [w, Fin.cons_zero, Fin.cons_succ, Real.coe_toNNReal',
      fun i : Fin n => max_eq_left (sub_nonneg.2 (hβ i.castSucc_lt_succ).le)]
    linear_combination -f ⊤ * max_zero_sub_max_neg_zero_eq_self (β 0)
  have key := hB (n + 1) (fun i => x.step (β i)) w (-β 0).toNNReal x (x.anti.comp_monotone hβ.monotone) fun z => by
    rw [matrix_family_pairing_comm, bilinear_filtration_degree, sum _ (MeasureDifferentiation.bilinear_bot_left z), pairing_top_eq]
    simp only [matrix_family_pairing_comm z]
  rw [sum _ (by simp [h0]), ← EReal.coe_le_coe_iff]
  refine le_of_eq_of_le ?_ key
  rw [EReal.coe_sub, ← ereal_sum_coe, EReal.coe_mul, EReal.coe_toReal (hT _) h1]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => by rw [EReal.coe_mul, EReal.coe_toReal (hT _) (hx _)])
def local_derivation_defect (deg : L → EReal) (h x : Mri_100 L) : ℝ≥0∞ :=
  ∫⁻ a, (((matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) h : ℝ) : EReal) - deg (x.step a)).toENNReal
variable {deg total_degree_le_twice : L → EReal} {h h' : Mri_100 L}
theorem ExtremalGrowthParameter.projection_coloring_eq (H : ExtremalGrowthParameter deg h)
    (eventually_cone_projection_mem : @UpperSemicontinuous L _ (Con_101.measure_metric (L := L)).toUniformSpace.toTopologicalSpace _ deg) :
    deg ⊤ = (h.mul_volume_ball_le_lintegral_of_circle_average : ℝ) := by
  let _ := Con_101.measure_metric (L := L)
  refine le_antisymm (pairing_top_eq h ▸ H.1 ⊤) (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
  have d1 : Tendsto (fun n : ℕ => Con_101.is_term_conditional_prod (h.step (-n)) ⊤) atTop (𝓝 0) := by
    simpa only [Con_101.relative_value_eq_sub_of_le le_top, paired_integrals_eq_diagonal, sub_self] using (tendsto_step_neg_nat h).const_sub (paired_integrals_eq_diagonal L)
  have lim : Tendsto (fun n : ℕ => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (h.step (-n))) h) atTop (𝓝 h.mul_volume_ball_le_lintegral_of_circle_average) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => pairing_top_eq h ▸ pairing_le_norm_mul_sqrt (h.step (-n)) ⊤ h) ?_)
    simpa using d1.sqrt.const_mul (isi_100 h)
  refine le_of_tendsto ((continuous_coe_real_ereal.tendsto _).comp lim) ?_
  filter_upwards [(tendsto_iff_dist_tendsto_zero.2 d1).eventually (eventually_cone_projection_mem ⊤ c hc)] with n hn
  exact (H.2 _).ge.trans hn.le
private theorem to_ennreal_sub_le_iff {e : ℝ} {g : EReal} {r : ℝ} (hr : 0 ≤ r) :
    ((e : EReal) - g).toENNReal ≤ ENNReal.ofReal r ↔ ((e - r : ℝ) : EReal) ≤ g := by
  induction g with
  | bot => simp [-EReal.coe_sub]
  | top => simp
  | coe g => rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ENNReal.ofReal_le_ofReal_iff hr, EReal.coe_le_coe_iff,
      sub_le_comm]
private theorem ExtremalGrowthParameter.residual_degree_gap_bound (hd : SupermodularDegree deg) (H : ExtremalGrowthParameter deg h) :
    MeasureDifferentiation.LowerSemicontinuousError fun S => (((matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) h : ℝ) : EReal) - deg S).toENNReal := by
  refine ⟨by simp [MeasureDifferentiation.bilinear_bot_left, hd.bot], by simp [H.projection_coloring_eq hd.eventually_cone_projection_mem, pairing_top_eq], ?_⟩
  let _ := Con_101.measure_metric (L := L)
  have cont : Continuous fun S : L => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) h := continuous_iff_continuousAt.2 fun T => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun S => pairing_le_norm_mul_sqrt S T h) ?_)
    have lim : Tendsto (fun S => Con_101.is_term_conditional_prod S T) (𝓝 T) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
    simpa using lim.sqrt.const_mul (isi_100 h)
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => ?_
  induction c with
  | top => simp
  | coe r =>
    convert (upperSemicontinuous_iff_IsClosed_hypograph.1 hd.eventually_cone_projection_mem).preimage
      (continuous_id.prodMk (continuous_coe_real_ereal.comp (cont.sub (continuous_const (y := (r : ℝ)))))) using 1
    ext S
    simpa using to_ennreal_sub_le_iff r.coe_nonneg
theorem ExtremalGrowthParameter.lower_semicontinuous_derivation_defect (hd : SupermodularDegree deg) (H : ExtremalGrowthParameter deg h) : LowerSemicontinuous (local_derivation_defect deg h) :=
  (H.residual_degree_gap_bound hd).lower_semicontinuous_filtration_bound
theorem ExtremalGrowthParameter.exists_step_filtration_approximation (hd : SupermodularDegree deg) (H : ExtremalGrowthParameter deg h) (x : Mri_100 L) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Mri_100 L, (Set.range y.step).Finite ∧ (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < ε ∧ local_derivation_defect deg h y ≤ local_derivation_defect deg h x := (H.residual_degree_gap_bound hd).exists_finite_exceptional_specializations x hε
end Mri_100

end Ari_102
