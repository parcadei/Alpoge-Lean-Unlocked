module

public import P.StepPairingEqIntegral_M95519

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102

section Chain
variable {α : Type*} [PartialOrder α] {s : ℝ → α} (anti : Antitone s) (fin : (range s).Finite)
include anti fin

theorem measurable_comp_selector {β : Type*} [MeasurableSpace β] (χ : α → β) :
    Measurable fun a => χ (s a) := by
  intro t _
  have e : (fun a => χ (s a)) ⁻¹' t = ⋃ v ∈ range s ∩ χ ⁻¹' t, s ⁻¹' {v} := by ext a; simp
  rw [e]
  exact (fin.subset inter_subset_left).measurableSet_biUnion fun v _ =>
    (ordConnected_preimage (⟨OrderDual.toDual ∘ s, anti⟩ : ℝ →o αᵒᵈ)
      (s := {OrderDual.toDual v})).measurableSet

theorem integrable_sub_step {T B : α} {lo hi : ℝ} (low : ∀ a ≤ lo, s a = T)
    (high : ∀ a ≥ hi, s a = B)
    (χ : α → ℝ) (h₀ : χ B = 0) : Integrable fun a => χ (s a) - if a ≤ 0 then χ T else 0 := by
  obtain ⟨C, hC⟩ := (fin.image fun v => ‖χ v‖).bddAbove
  refine (Measure.integrableOn_of_bounded (M := C + ‖χ T‖) measure_Icc_lt_top.ne
    ((measurable_comp_selector anti fin χ).sub (Measurable.ite measurableSet_Iic measurable_const
      measurable_const)).aestronglyMeasurable (ae_of_all _ fun a => (norm_sub_le _ _).trans
      (add_le_add (hC (mem_image_of_mem _ (mem_range_self a)))
        (by dsimp only; split_ifs <;> simp))))
    |>.integrable_of_forall_notMem_eq_zero (s := Icc (min lo 0) (max hi 0)) fun a ha => ?_
  have := low a
  have := high a
  grind [Pi.sub_apply]
end Chain

namespace Mri_100
open MetricCone Con_101
variable {L : Type*} [CompleteValuedLattice L]

theorem filtration_degree_eq_integral_2 {deg : L → ℝ} {x : Mri_100 L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    filtration_degree deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [filtration_degree, ← integral_add_compl measurableSet_Iic int, compl_Iic, add_comm]
  congr 1 <;> exact setIntegral_congr_fun (by simp) fun a ha => by grind

theorem BoundedFiltration.integral_step_le {x : Mri_100 L} {R : ℝ} (hR : BoundedFiltration x R) (h_arg_12204 : 0 ≤ R)
    (hx : (range x.step).Finite)
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {c : ℝ} (h : ∀ a, χ (x.step a) ≤ c) :
    ∫ a, χ (x.step a) ≤ 2 * R * c := by
  have hb a : χ (x.step a) ≤ (Ioc (-R) R).indicator (fun _ => c) a := by
    have := hR.low a
    have := hR.high a
    grind [indicator_apply]
  refine (integral_mono (integrable_comp_step_1 hx χ h₀ h₁)
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc)
    hb).trans_eq ?_
  simp [integral_indicator_const _ measurableSet_Ioc, h_arg_12204, two_mul, add_mul]

private theorem tendsto_step_integral_zero {ι : Type*} {l : Filter ι} {x : Mri_100 L}
    (hx : (range x.step).Finite) (χ : ι → L → ℝ) (h₀ : ∀ i, χ i ⊥ = 0)
    (lim : ∀ S, Tendsto (χ · S) l (𝓝 0)) :
    Tendsto (fun i => ∫ a, (χ i (x.step a) - if a ≤ 0 then χ i ⊤ else 0)) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := exists_bound_of_finite_step_range hx
  refine squeeze_zero_norm
    (a := fun i => volume.real (Icc (-R : ℝ) R) • (2 * ∑ S ∈ hx.toFinset, ‖χ i S‖))
    (fun i => (norm_integral_le_of_norm_le ((integrableOn_const measure_Icc_lt_top.ne)
      |>.integrable_indicator measurableSet_Icc) (ae_of_all _ fun a => ?_)).trans_eq
      (integral_indicator_const _ measurableSet_Icc))
    (by simpa using ((tendsto_finsetSum hx.toFinset fun S _ => (lim S).norm).const_mul 2)
          |>.const_smul (volume.real (Icc (-R : ℝ) R)))
  have hS {S} (h : S ∈ range x.step) : ‖χ i S‖ ≤ ∑ S ∈ hx.toFinset, ‖χ i S‖ :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (hx.mem_toFinset.2 h)
  have := hS (mem_range_self a)
  have := hS ⟨-R - 1, hR.low _ (by linarith [R.coe_nonneg])⟩
  have := hR.low a
  have := hR.high a
  have := norm_sub_le (χ i (x.step a)) (χ i ⊤)
  grind [indicator_apply, R.coe_nonneg, norm_nonneg, sub_zero, sub_self, norm_zero]

theorem tendsto_integral_rescaled_step {ι : Type*} {l : Filter ι} {x : Mri_100 L} (hx : (range x.step).Finite)
    (χ : ι → L → ℝ)
    (h₀ : ∀ i, χ i ⊥ = 0) (h₁ : ∀ i, χ i ⊤ = 0) (lim : ∀ S, Tendsto (χ · S) l (𝓝 0)) :
    Tendsto (fun i => ∫ a, χ i (x.step a)) l (𝓝 0) := by
  simpa [h₁] using tendsto_step_integral_zero hx χ h₀ lim

private theorem tendsto_finite_step_filtration {L' : Type*} [CompleteValuedLattice L'] {ι : Type*} {l : Filter ι}
    {F : ι → Mri_100 L → Mri_100 L'} (hF : ∀ i z w, dist (F i z) (F i w) ≤ dist z w)
    (fin : ∀ z w : Mri_100 L, (range z.step).Finite → (range w.step).Finite →
      Tendsto (fun i => dist (F i z) (F i w)) l (𝓝 (dist z w))) (x y : Mri_100 L) :
    Tendsto (fun i => dist (F i x) (F i y)) l (𝓝 (dist x y)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have e : 0 < ε / 5 := by positivity
  obtain ⟨x', -, hx', -, hxx⟩ := exists_finite_step_approximation x e
  obtain ⟨y', -, hy', -, h_loc_7969⟩ := exists_finite_step_approximation y e
  filter_upwards [Metric.tendsto_nhds.1 (fin x' y' hx' hy') _ e] with i hi
  linarith [(dist_dist_dist_le (F i x) (F i y) (F i x') (F i y')).trans
    (add_le_add (hF i x x') (hF i y y')), dist_dist_dist_le x y x' y',
    dist_comm (dist x y) (dist x' y'),
    dist_triangle4 (dist (F i x) (F i y)) (dist (F i x') (F i y')) (dist x' y') (dist x y)]

section h_arg_8252
variable {L' : Type*} [CompleteValuedLattice L'] {ι : Type*} {l : Filter ι} (f : ι → L →o L')
  (wed_100 : ∀ i a, val (f i a) = val a)
  (ht : ∀ i, f i ⊤ = ⊤) (lim : ∀ S T, Tendsto (fun i => val (f i S ⊓ f i T)) l (𝓝 (val (S ⊓ T))))
include lim

private theorem tendsto_pairing_sub_indicator (S : L) {y : Mri_100 L} (hy : (range y.step).Finite) :
    Tendsto (fun i => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (f i S)) (ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) y) - matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) y) l (𝓝 0) := by
  refine (tendsto_integral_rescaled_step hy (fun i T => val (f i S ⊓ f i T) - val (S ⊓ T))
    (fun i => by simp [map_bot_eq_bot (f i) (wed_100 i), CompleteValuedLattice.val_bot]) (fun i => by simp [ht i, wed_100 i])
    (fun T => by simpa using (lim S T).sub_const (val (S ⊓ T)))).congr fun i => ?_
  rw [step_pairing_eq_integral, step_pairing_eq_integral,
    ← integral_sub (integrable_meet_step_sub _ _) (integrable_meet_step_sub _ _)]
  congr 1; ext a; simp only [map_filtration_step, wed_100 i S]; ring

private theorem tendsto_pairing_sub {x y : Mri_100 L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) :
    Tendsto (fun i => matrix_family_bilinear_form (ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) x) (ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) y) - matrix_family_bilinear_form x y) l
      (𝓝 0) := by
  refine (tendsto_step_integral_zero hx
    (fun i S => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (f i S)) (ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) y) - matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) y)
    (fun i => by simp [map_bot_eq_bot (f i) (wed_100 i), step_pairing_eq_integral, CompleteValuedLattice.val_bot])
    (fun S => tendsto_pairing_sub_indicator f wed_100 ht lim S hy)).congr fun i => ?_
  rw [integrable_and_pairing_eq_integral (ultraproduct_order_hom_transfer _ _ _ x), integrable_and_pairing_eq_integral x y,
    ← integral_sub (integrable_centered_weighted_tail _ _) (integrable_centered_weighted_tail _ _)]
  congr 1; ext a; simp only [map_filtration_step, ht i, pairing_top_eq]; split_ifs <;> ring

theorem bilinear_form_tendsto (x y : Mri_100 L) :
    Tendsto (fun i => matrix_family_bilinear_form (ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) x) (ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) y)) l
      (𝓝 (matrix_family_bilinear_form x y)) := by
  have hn i z : isi_100 (ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) z) = isi_100 z :=
    (pairing_le_and_norm_eq (f i) (wed_100 i) (ht i) z z).2
  have hd := tendsto_finite_step_filtration (F := fun i => ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i))
    (fun i z w => by simpa using (lipschitz_with_one_pullback (f i) (wed_100 i) (ht i)).dist_le_mul z w)
    (fun z w hz hw => by
      have h := (((tendsto_pairing_sub f wed_100 ht lim hz hw).const_mul 2).const_sub
        (dist z w ^ 2)).congr fun i => show _ = dist (ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) z)
          (ultraproduct_order_hom_transfer (f i) (wed_100 i) (ht i) w) ^ 2 by simp only [MetricCone.matrix_family_bilinear_form, hn]; ring
      simpa [Real.sqrt_sq dist_nonneg] using h.sqrt) x y
  exact (((hd.pow 2).const_sub (isi_100 x ^ 2 + isi_100 y ^ 2)).div_const 2).congr fun i => by
    simp only [MetricCone.matrix_family_bilinear_form, hn]
end h_arg_8252

end Mri_100
end Ari_102
