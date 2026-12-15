import P.NormalLevelSubgroup_M10377

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis

open Hyperbolic_1 (matrix_analyticity_hypothesis analytic_map_measure_condition analytic_map_differential_condition differential_data_analytic_condition)

namespace measure_integral_condition_2

open MeasureTheory Set Filter Topology Hyperbolic_1
open scoped ENNReal

variable {n : ℕ} {X : Type} [TopologicalSpace X] (U : BoundaryClosedFlags X n)

open Classical in
def shift_sample (z : U.Ω) (σ : Space_1 n → X) (ξ : Space_1 n) : U.Ω :=
  if h : σ ξ ∈ U.Ω then ⟨σ ξ, h⟩ else z

omit [TopologicalSpace X] in
theorem shift_sample_of_mem {z : U.Ω} {σ : Space_1 n → X} {ξ : Space_1 n} (h : σ ξ ∈ U.Ω) :
    (shift_sample U z σ ξ : X) = σ ξ := by
  simp [shift_sample, h]

theorem evaluation_chart_transfer [MeasurableSpace U.Ω] (hU : U.radial_contraction_condition) (C : AuxiliaryPolynomialBounds U.Ω n)
    (hp : ∀ x, C.p x = U.p x) (hb : C.base = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0}) (z : U.Ω)
    {O : Set (Space_1 n)} {σ : Space_1 n → X} (h : U.evaluation_chart_condition O σ) : C.evaluation_chart_condition O (shift_sample U z σ) := by
  obtain ⟨hO, hc, hσ⟩ := h
  refine ⟨hO, fun ξ hξ => ?_, ?_, fun ξ hξ => ?_⟩
  · rw [hb]
    have := hU.2.1 _ (hσ ξ hξ).1
    rwa [(hσ ξ hξ).2] at this
  · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact hc.congr fun ξ hξ => shift_sample_of_mem U (hσ ξ hξ).1
  · rw [hp, shift_sample_of_mem U (hσ ξ hξ).1, (hσ ξ hξ).2]

theorem local_sections_eq_near_of_eq (h_loc_19040 : ∀ O σ, U.evaluation_chart_condition O σ → ∀ ξ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x)
    {O O' : Set (Space_1 n)} {σ τ : Space_1 n → X} (hσ : U.evaluation_chart_condition O σ) (hτ : U.evaluation_chart_condition O' τ)
    {ξ : Space_1 n} (hξ : ξ ∈ O) (h_loc_11991 : ξ ∈ O') (he : σ ξ = τ ξ) : σ =ᶠ[𝓝 ξ] τ := by
  have hO : O ∈ 𝓝 ξ := hσ.1.mem_nhds hξ
  have ht : Tendsto σ (𝓝 ξ) (𝓝[U.Ω] (τ ξ)) := by
    rw [← he, tendsto_nhdsWithin_iff]
    exact ⟨(hσ.2.1.continuousAt hO).tendsto,
      Filter.mem_of_superset hO fun η h => (hσ.2.2 η h).1⟩
  filter_upwards [ht.eventually (h_loc_19040 O' τ hτ ξ h_loc_11991), hO] with η h1 h2
  rw [(hσ.2.2 η h2).2] at h1
  exact h1.symm

end measure_integral_condition_2

open measure_integral_condition_2 MeasureTheory Set Filter Topology Hyperbolic_1 in
open scoped ENNReal in
open Classical in
theorem measure_integral_condition_2 : scheme_setting_of_growth_and_differentials := by
  intro h_arg_5654 polynomial_property_of_reduction intermediate_field_condition_86 n X _ U _ _ hU
  obtain ⟨hpc, -, hsplit, h_loc_19040, h_loc_23680, -, -, -⟩ := polynomial_property_of_reduction n X U hU
  obtain ⟨⟨height_pair_one, aev_102, -, hμ⟩, -⟩ := intermediate_field_condition_86 n X U hU
  obtain ⟨μ, -, -, h_loc_18941⟩ := hμ
  have hbase : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0 := hU.2.1
  have hex : ∀ x : U.Ω, ∃ (O : Set (Space_1 n)) (σ : Space_1 n → X),
      U.evaluation_chart_condition O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x := by
    intro x
    have h0 : U.DifferentiablePointGerm 0 := fun O σ _ => (differentiableOn_const (0 : ℂ)).congr fun _ _ => rfl
    obtain ⟨O, σ, hs, hO, hx, -⟩ := (h_loc_23680 0).1 h0 x x.2
    exact ⟨O, σ, hs, hO, hx⟩
  choose O σ hs hO hx using hex
  let C : AuxiliaryPolynomialBounds U.Ω n :=
    ⟨fun x => U.p x, fun x => shift_sample U x (σ x), {ξ | MvPolynomial.eval ξ U.Δ ≠ 0}, μ⟩
  have h_loc_20222 : ∀ (z : U.Ω) {O' : Set (Space_1 n)} {τ : Space_1 n → X}, U.evaluation_chart_condition O' τ →
      C.evaluation_chart_condition O' (shift_sample U z τ) := fun z _ _ h => evaluation_chart_transfer U hU C (fun _ => rfl) rfl z h
  refine ⟨C, ⟨height_pair_one, aev_102, inferInstance, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl, rfl, ?_, ?_⟩
  · exact isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
  · exact continuousOn_iff_continuous_domRestrict.mp hpc
  · intro x _
    refine ⟨⟨O x, h_loc_20222 x (hs x), hO x⟩, ?_⟩
    have hT : Tendsto (fun y : U.Ω => (y : X)) (𝓝 x) (𝓝[U.Ω] (x : X)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
        Filter.Eventually.of_forall fun y => y.2⟩
    have h1 := h_loc_19040 _ _ (hs x) _ (hO x)
    rw [hx x] at h1
    filter_upwards [hT.eventually h1] with y hy
    apply Subtype.ext
    change ((shift_sample U x (σ x) (U.p y) : U.Ω) : X) = y
    rw [shift_sample_of_mem U (by rw [hy]; exact y.2), hy]
  · intro O' h_loc_12522 hc hsub
    rcases isEmpty_or_nonempty U.Ω with hE | hN
    · exact ⟨0, Fin.elim0, fun i => i.elim0, fun ξ _ =>
        ⟨fun i _ => i.elim0, fun i _ => i.elim0, fun y _ => isEmptyElim y⟩⟩
    obtain ⟨z⟩ := hN
    obtain ⟨τ, hτ, hbij⟩ := hsplit O' h_loc_12522 hc fun ξ h => hsub h
    refine ⟨U.finrank_adjoin_le_card_of_galois_labels, fun i => shift_sample U z (τ i), ⟨fun i => h_loc_20222 z (hτ i), fun ξ hξ => ?_⟩⟩
    have hb := hbij ξ hξ
    have hm : ∀ i, τ i ξ ∈ U.exists_nearby_value_with_bounded_finset ξ := fun i => hb.mapsTo (mem_univ i)
    refine ⟨fun i _ => ?_, fun i _ j _ hij => ?_, fun y hy => ?_⟩
    · change U.p (shift_sample U z (τ i) ξ : X) = ξ
      rw [shift_sample_of_mem U (hm i).1]
      exact (hm i).2
    · apply hb.injOn (mem_univ i) (mem_univ j)
      have := congrArg Subtype.val hij
      simp only at this
      rwa [shift_sample_of_mem U (hm i).1, shift_sample_of_mem U (hm j).1] at this
    · obtain ⟨i, -, hi⟩ := hb.surjOn (show (y : X) ∈ U.exists_nearby_value_with_bounded_finset ξ from ⟨y.2, hy⟩)
      refine ⟨i, mem_univ i, Subtype.ext ?_⟩
      simp only at hi ⊢
      rw [shift_sample_of_mem U (hm i).1, hi]
  · intro g hg
    let g' : X → ℝ≥0∞ := fun y => if h : y ∈ U.Ω then g ⟨y, h⟩ else 0
    have hr : U.Ω.domRestrict g' = g := funext fun x => by simp [Set.domRestrict, g', x.2]
    obtain ⟨-, hm⟩ := h_loc_18941 g' (by rw [hr]; exact hg)
    have hg' : ∀ x : U.Ω, g' x = g x := fun x => by simp [g', x.2]
    calc ∫⁻ x, g x ∂C.μ = ∫⁻ x, g' x ∂μ := lintegral_congr fun x => (hg' x).symm
      _ = ∫⁻ ξ, ∑' x : U.exists_nearby_value_with_bounded_finset ξ, g' x := hm.symm
      _ = ∫⁻ ξ in C.base, ∑' x : U.exists_nearby_value_with_bounded_finset ξ, g' x := by
        refine (setLIntegral_eq_of_support_subset fun ξ hξ => ?_).symm
        by_contra hn
        apply hξ
        have : IsEmpty (U.exists_nearby_value_with_bounded_finset ξ) :=
          ⟨fun y => hn ((show U.p y = ξ from y.2.2) ▸ hbase y y.2.1)⟩
        exact tsum_empty
      _ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x := by
        refine lintegral_congr fun ξ => ?_
        let e : (C.p ⁻¹' {ξ}) ≃ U.exists_nearby_value_with_bounded_finset ξ :=
          { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩, invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        exact (e.tsum_eq fun y => g' y).symm.trans (tsum_congr fun x => hg' x.1)
  · intro f
    constructor
    · intro hf x _
      have hN : O x ∈ 𝓝 (U.p x) := (hs x).1.mem_nhds (hO x)
      refine ((hf _ _ (hs x)).differentiableAt hN).congr_of_eventuallyEq ?_
      filter_upwards [hN] with η hη
      change f (shift_sample U x (σ x) η : X) = f (σ x η)
      rw [shift_sample_of_mem U ((hs x).2.2 η hη).1]
    · intro hf O' τ hτ ξ hξ
      let x : U.Ω := ⟨τ ξ, (hτ.2.2 ξ hξ).1⟩
      have hpx : U.p x = ξ := (hτ.2.2 ξ hξ).2
      have hd := hf x (hbase x x.2)
      have h_loc_6777 : ξ ∈ O x := hpx ▸ hO x
      have he : τ ξ = σ x ξ := by
        have := hx x
        rw [hpx] at this
        exact this.symm
      have hg := local_sections_eq_near_of_eq U h_loc_19040 hτ (hs x) hξ h_loc_6777 he
      have hN : O x ∈ 𝓝 ξ := (hs x).1.mem_nhds h_loc_6777
      rw [show C.p x = ξ from hpx] at hd
      refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hg, hN] with η h1 h2
      change f (τ η) = f (shift_sample U x (σ x) η : X)
      rw [shift_sample_of_mem U ((hs x).2.2 η h2).1, h1]
  · exact fun g hg => (h_loc_18941 g hg).2

end w_arith.PolynomialLinearAlgebra_1.bombieri_lang_height_hypothesis
