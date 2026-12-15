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
  eventually_cone_projection_mem : @UpperSemicontinuous L _ (Con_101.measure_metric (L := L)).toUniformSpace.toTopologicalSpace _
    deg

private theorem dir_103 {deg : L → EReal}
    (eventually_cone_projection_mem : @UpperSemicontinuous L _ (Con_101.measure_metric (L := L)).toUniformSpace.toTopologicalSpace _
      deg) {T : L} {c : ℝ}
    (h : ∀ ε > 0, ∃ S, Con_101.is_term_conditional_prod S T < ε ∧ ((c - ε : ℝ) : EReal) < deg S) :
    (c : EReal) ≤ deg T := by
  let _ := Con_101.measure_metric (L := L)
  by_contra! hlt
  obtain ⟨r, hr1, rea_104⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_cone_projection_mem T r hr1)
  obtain ⟨S, hS, exists_weighted_homogeneous_monic_relation⟩ := h (min δ (c - r)) (lt_min hδ (sub_pos.2 (mod_cast rea_104)))
  have : c - min δ (c - r) < r := mod_cast exists_weighted_homogeneous_monic_relation.trans (hball (hS.trans_le (min_le_left _ _)))
  linarith [min_le_right δ (c - r)]

private theorem SupermodularDegree.degree_supermodular_on_lattice {deg : L → EReal} (hd : SupermodularDegree deg) : ∃ P : Sublattice L,
    (∀ S, S ∈ P ↔ deg S ≠ ⊥) ∧ ∀ a ∈ P, ∀ b ∈ P,
      (deg a).toReal + (deg b).toReal ≤ (deg (a ⊔ b)).toReal + (deg (a ⊓ b)).toReal := by
  have key : ∀ a b, deg a ≠ ⊥ → deg b ≠ ⊥ → deg (a ⊔ b) ≠ ⊥ ∧ deg (a ⊓ b) ≠ ⊥ := by
    intro a b ha hb
    constructor <;> intro h0 <;> simpa [h0, ha, hb] using hd.sup a b
  refine ⟨{ carrier := {S | deg S ≠ ⊥}
            supClosed' := fun a ha b hb => (key a b ha hb).1
            infClosed' := fun a ha b hb => (key a b ha hb).2 }, fun S => Iff.rfl,
    fun a ha b hb => ?_⟩
  obtain ⟨hs, hi⟩ := key a b ha hb
  have h' := hd.sup a b
  rw [← EReal.coe_toReal (hd.ne_top a) ha, ← EReal.coe_toReal (hd.ne_top b) hb,
    ← EReal.coe_toReal (hd.ne_top _) hs, ← EReal.coe_toReal (hd.ne_top _) hi] at h'
  exact_mod_cast h'

theorem SupermodularDegree.exists_extremal_filtration {deg : L → EReal} (hd : SupermodularDegree deg) (B : ℝ)
    (hB : ∀ x : Mri_100 L, (Set.range x.step).Finite →
    (∀ a, deg (x.step a) ≠ ⊥) → filtration_degree (fun S => (deg S).toReal) x ≤ B * isi_100 x) :
    ∃ h : Mri_100 L, ExtremalGrowthParameter deg h ∧ isi_100 h ≤ |B| := by
  obtain ⟨P, hP, hsup⟩ := hd.degree_supermodular_on_lattice
  set d : L → ℝ := fun S => (deg S).toReal
  have hcoe : ∀ S ∈ P, deg S = (d S : EReal) :=
    fun S hS => (EReal.coe_toReal (hd.ne_top S) ((hP S).1 hS)).symm
  have h0 : d ⊥ = 0 := by simp [d, hd.bot]
  have bot : ⊥ ∈ P := (hP ⊥).2 (by simp [hd.bot])
  have top : ⊤ ∈ P := (hP ⊤).2 hd.top
  have hB' : ∀ y : Mri_100 L, (Set.range y.step).Finite → (∀ a, y.step a ∈ P) →
      filtration_degree d y ≤ B * isi_100 y := fun y hy h_loc_22316 => hB y hy fun a => (hP _).1 (h_loc_22316 a)
  have hR : MeasureDifferentiation.IsNormalizedSupermodularOn P d :=
    { bot_mem := bot
      top_mem := top
      bot := h0
      sup := hsup
      eventually_cone_projection_mem := fun T c hc => by
        have hle : (c : EReal) ≤ deg T := dir_103 hd.eventually_cone_projection_mem fun ε hε => by
          obtain ⟨S, hS, h1, h2⟩ := hc ε hε
          exact ⟨S, h1, by rw [hcoe S hS]; exact_mod_cast h2⟩
        have hT : T ∈ P := (hP T).2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) hle)
        exact ⟨hT, by rw [hcoe T hT] at hle; exact_mod_cast hle⟩
      bdd := ⟨|B| * √(paired_integrals_eq_diagonal L), fun S hS =>
        (MeasureDifferentiation.dimension_le_mul_sqrt_val h0 bot top hB' hS).trans <| by
          gcongr; exacts [le_abs_self B, CompleteValuedLattice.val_le_total S]⟩ }
  obtain ⟨h, hle, exists_square_parameter_configuration, hn⟩ := hR.exists_computable_monotone_filtration_bound hB'
  refine ⟨h, ⟨fun S => ?_, fun a => ?_⟩, hn⟩
  · by_cases hS : S ∈ P
    · rw [hcoe S hS]; exact_mod_cast hle S hS
    · simp [not_not.1 (mt (hP S).2 hS)]
  · rw [hcoe _ (exists_square_parameter_configuration a).1, (exists_square_parameter_configuration a).2]

private theorem ereal_sum_coe {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = (∑ i ∈ s, f i : ℝ) :=
  (map_sum (⟨⟨Real.toEReal, EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) f s).symm

theorem exists_extremal_filtration (deg : L → EReal) (h0 : deg ⊥ = 0) (h1 : deg ⊤ ≠ ⊥) (hT : ∀ a, deg a ≠ ⊤)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    (eventually_cone_projection_mem : @UpperSemicontinuous L _ (Con_101.measure_metric (L := L)).toUniformSpace.toTopologicalSpace _
      deg)
    (B : ℝ) (hB : ∀ (n : ℕ) (S : Fin n → L) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : Mri_100 L), Antitone S →
      (∀ z, matrix_family_bilinear_form z x = ∑ i, w i * matrix_family_bilinear_form z (algebraic_independent_of_adjoin_eq_top (S i)) - c * z.mul_volume_ball_le_lintegral_of_circle_average) →
      ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ ≤ (B * isi_100 x : ℝ)) :
    ∃ h : Mri_100 L, ExtremalGrowthParameter deg h := by
  set d : L → ℝ := fun S => (deg S).toReal
  have h_loc_23187 : d ⊥ = 0 := by simp [d, h0]
  refine (SupermodularDegree.exists_extremal_filtration ⟨h0, h1, hT, sup, eventually_cone_projection_mem⟩ B fun x hx eva_108 => ?_).imp fun h hh => hh.1
  obtain ⟨n, β, hβ, htop, hxs⟩ := exists_strict_mono_step_representation hx
  let S : Fin (n + 1) → L := fun i => x.step (β i)
  let w : Fin (n + 1) → ℝ≥0 :=
    Fin.cons (β 0).toNNReal fun i : Fin n => (β i.succ - β i.castSucc).toNNReal
  let c : ℝ≥0 := (-β 0).toNNReal
  have hw : ∀ i : Fin n, ((β i.succ - β i.castSucc).toNNReal : ℝ) = β i.succ - β i.castSucc :=
    fun i => Real.coe_toNNReal _ (sub_nonneg.2 (hβ.monotone (Fin.castSucc_le_succ i)))
  have key : ∀ f : L → ℝ, f ⊥ = 0 → filtration_degree f x = ∑ i, (w i : ℝ) * f (S i) - (c : ℝ) * f ⊤ := by
    intro f hf
    rw [MeasureDifferentiation.filtration_degree_finite_range hβ htop hxs hx hf, Fin.sum_univ_succ]
    simp only [w, S, c, Fin.cons_zero, Fin.cons_succ, hw, htop]
    rw [Real.coe_toNNReal', Real.coe_toNNReal']
    linear_combination (-f ⊤) * max_zero_sub_max_neg_zero_eq_self (β 0)
  have exists_weighted_homogeneous_monic_relation : ∀ T, deg T ≠ ⊥ → deg T = (d T : EReal) :=
    fun T hT' => (EReal.coe_toReal (hT T) hT').symm
  have hchain := hB (n + 1) S w c x (fun i j hij => x.anti (hβ.monotone hij)) fun z => by
    rw [matrix_family_pairing_comm z x, bilinear_filtration_degree x z, key (fun T => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top T) z) (MeasureDifferentiation.bilinear_bot_left z)]
    rw [pairing_top_eq]
    simp only [matrix_family_pairing_comm (algebraic_independent_of_adjoin_eq_top _) z]
  have e : ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ =
      ((∑ i, (w i : ℝ) * d (S i) - c * d ⊤ : ℝ) : EReal) := by
    rw [EReal.coe_sub, ← ereal_sum_coe, EReal.coe_mul, ← exists_weighted_homogeneous_monic_relation ⊤ h1]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [EReal.coe_mul, ← exists_weighted_homogeneous_monic_relation _ (eva_108 _)]
  rw [key d h_loc_23187]
  exact_mod_cast e ▸ hchain

def local_derivation_defect (deg : L → EReal) (h x : Mri_100 L) : ℝ≥0∞ :=
  ∫⁻ a, (((matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) h : ℝ) : EReal) - deg (x.step a)).toENNReal
variable {deg total_degree_le_twice : L → EReal} {h h' : Mri_100 L}

private theorem exists_step_close_top (x : Mri_100 L) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, Con_101.is_term_conditional_prod (x.step a) ⊤ < ε := by
  have hm : Monotone fun n : ℕ => x.step (-(n : ℝ)) :=
    fun m n hmn => x.anti (neg_le_neg (Nat.cast_le.2 hmn))
  have hsup : ⨆ n : ℕ, x.step (-(n : ℝ)) = ⊤ := by
    rw [eq_top_iff, ← x.top]
    exact iSup_le fun a => (exists_nat_ge (-a)).elim fun n hn =>
      le_iSup_of_le n (x.anti (by linarith))
  have hlim := hsup ▸ CompleteValuedLattice.tendsto_val_isup_of_monotone hm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
  refine ⟨-(N : ℝ), ?_⟩
  rw [Con_101.relative_value_eq_sub_of_le le_top]
  linarith [(abs_lt.1 (hN N le_rfl)).1]

private theorem exists_pairing_approximation (x : Mri_100 L) (T : L) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ S, Con_101.is_term_conditional_prod S T < δ → |matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x - matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top T) x| < ε := by
  have hn : 0 ≤ isi_100 x := dist_nonneg
  refine ⟨(ε / (isi_100 x + 1)) ^ 2, by positivity, fun S hS => (pairing_le_norm_mul_sqrt S T x).trans_lt ?_⟩
  have := (lt_div_iff₀ (by positivity)).1 ((Real.sqrt_lt' (by positivity)).2 hS)
  nlinarith [Real.sqrt_nonneg (Con_101.is_term_conditional_prod S T)]

theorem ExtremalGrowthParameter.projection_coloring_eq (H : ExtremalGrowthParameter deg h)
    (eventually_cone_projection_mem : @UpperSemicontinuous L _ (Con_101.measure_metric (L := L)).toUniformSpace.toTopologicalSpace _
      deg) :
    deg ⊤ = (h.mul_volume_ball_le_lintegral_of_circle_average : ℝ) := by
  rw [← pairing_top_eq h]
  refine le_antisymm (H.1 ⊤) (dir_103 eventually_cone_projection_mem fun ε hε => ?_)
  obtain ⟨δ, hδ, h_loc_19040⟩ := exists_pairing_approximation h ⊤ hε
  obtain ⟨a, ha⟩ := exists_step_close_top h (lt_min hε hδ)
  refine ⟨h.step a, ha.trans_le (min_le_left _ _), ?_⟩
  rw [H.2 a]
  have := abs_lt.1 (h_loc_19040 _ (ha.trans_le (min_le_right _ _)))
  exact_mod_cast (show matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top ⊤) h - ε < matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (h.step a)) h by linarith)

private theorem to_ennreal_sub_le_iff {e : ℝ} {g : EReal} {r : ℝ} (hr : 0 ≤ r) :
    ((e : EReal) - g).toENNReal ≤ ENNReal.ofReal r ↔ ((e - r : ℝ) : EReal) ≤ g := by
  induction g with
  | bot => simpa using EReal.coe_ne_bot (e - r)
  | top => simp
  | coe g =>
    rw [← EReal.coe_sub, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
      ENNReal.ofReal_le_ofReal_iff hr, EReal.coe_le_coe_iff]
    constructor <;> intro <;> linarith

private theorem ExtremalGrowthParameter.residual_degree_gap_bound (hd : SupermodularDegree deg) (H : ExtremalGrowthParameter deg h) :
    MeasureDifferentiation.LowerSemicontinuousError fun S => (((matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) h : ℝ) : EReal) - deg S).toENNReal where
  bot := by rw [MeasureDifferentiation.bilinear_bot_left, hd.bot]; simp
  top := by rw [pairing_top_eq, H.projection_coloring_eq hd.eventually_cone_projection_mem, ← EReal.coe_sub, sub_self]; simp
  eventually_rank_ge := by
    let _ := Con_101.measure_metric (L := L)
    refine lowerSemicontinuous_iff_isClosed_preimage.2 fun y => ?_
    rcases eq_or_ne y ⊤ with rfl | hy
    · simp
    have hpre : (fun S => (((matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) h : ℝ) : EReal) - deg S).toENNReal) ⁻¹' Set.Iic y =
        {S | ((matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) h - y.toReal : ℝ) : EReal) ≤ deg S} := by
      ext S
      simpa [ENNReal.ofReal_toReal hy] using to_ennreal_sub_le_iff (ENNReal.toReal_nonneg (a := y))
    rw [hpre]
    refine isClosed_of_closure_subset fun T hT => ?_
    rw [Metric.mem_closure_iff] at hT
    refine dir_103 hd.eventually_cone_projection_mem fun ε hε => ?_
    obtain ⟨δ, hδ, h_loc_19040⟩ := exists_pairing_approximation h T (half_pos hε)
    obtain ⟨S, hS, hTS⟩ := hT (min ε δ) (lt_min hε hδ)
    have hST : Con_101.is_term_conditional_prod S T < min ε δ := by rwa [Con_101.controlled_product_with_indicator_comm]
    refine ⟨S, hST.trans_le (min_le_left _ _), lt_of_lt_of_le ?_ hS⟩
    have := abs_lt.1 (h_loc_19040 S (hST.trans_le (min_le_right _ _)))
    exact_mod_cast (show matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top T) h - y.toReal - ε < matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) h - y.toReal by linarith)

theorem ExtremalGrowthParameter.lower_semicontinuous_derivation_defect (hd : SupermodularDegree deg) (H : ExtremalGrowthParameter deg h) : LowerSemicontinuous (local_derivation_defect deg h) :=
  (H.residual_degree_gap_bound hd).lower_semicontinuous_filtration_bound
theorem ExtremalGrowthParameter.exists_step_filtration_approximation (hd : SupermodularDegree deg) (H : ExtremalGrowthParameter deg h) (x : Mri_100 L) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ y : Mri_100 L, (Set.range y.step).Finite ∧
      (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < ε ∧ local_derivation_defect deg h y ≤ local_derivation_defect deg h x :=
  (H.residual_degree_gap_bound hd).exists_finite_exceptional_specializations x hε
end Mri_100

end Ari_102
