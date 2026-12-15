import P.LaurentSeriesSmulEqMul_M45309
import P.AevalPderivPolynomialAeval_M24923

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace differentiable_extension_condition_holds

theorem paired_integrals_congr {X : Type} {n : ℕ} (U : BoundaryClosedFlags X n) {g g' : X → ℝ≥0∞}
    (hg : ∀ x ∈ U.Ω, g x = g' x) : U.paired_integrals_eq_diagonal g = U.paired_integrals_eq_diagonal g' := by
  unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
  congr 1
  funext ξ
  exact tsum_congr fun x => hg x.1 x.2.1

theorem weighted_integral_mono {X : Type} {n : ℕ} (U : BoundaryClosedFlags X n) {g g' : X → ℝ≥0∞}
    (hg : ∀ x ∈ U.Ω, g x ≤ g' x) : U.paired_integrals_eq_diagonal g ≤ U.paired_integrals_eq_diagonal g' := by
  unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => hg x.1 x.2.1

theorem integral_const_mul_1 {X : Type} {n : ℕ} (U : BoundaryClosedFlags X n) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (g : X → ℝ≥0∞) : U.paired_integrals_eq_diagonal (fun x => c * g x) = c * U.paired_integrals_eq_diagonal g := by
  unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' c _ hc

theorem integral_mul_const_1 {X : Type} {n : ℕ} (U : BoundaryClosedFlags X n) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (g : X → ℝ≥0∞) : U.paired_integrals_eq_diagonal (fun x => g x * c) = U.paired_integrals_eq_diagonal g * c := by
  rw [mul_comm, ← integral_const_mul_1 U c hc]
  congr 1
  funext x
  exact mul_comm _ _

theorem differentiable_at_finset_prod {m : ℕ} {ι : Type} (s : Finset ι) {f : ι → Space_1 m → ℂ} {w₀ : Space_1 m}
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) w₀) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ s, f i w) w₀ := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a s ha ih hf
    simp only [Finset.prod_insert ha]
    exact (hf a (by simp)).mul (ih fun i hi => hf i (by simp [hi]))

theorem differentiable_at_finset_sum {m : ℕ} {ι : Type} (s : Finset ι) {f : ι → Space_1 m → ℂ} {w₀ : Space_1 m}
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) w₀) :
    DifferentiableAt ℂ (fun w => ∑ i ∈ s, f i w) w₀ :=
  DifferentiableAt.fun_sum hf

theorem differentiable_at_pair_coordinates {m : ℕ} (a b : Fin m) (w₀ : Space_1 m) :
    DifferentiableAt ℂ (fun w : Space_1 m => (![w a, w b] : Space_1 2)) w₀ := by
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i
  · exact differentiableAt_apply (𝕜 := ℂ) a w₀
  · exact differentiableAt_apply (𝕜 := ℂ) b w₀

theorem differentiable_at_coordinate_const (c : ℂ) (w₀ : Space_1 1) :
    DifferentiableAt ℂ (fun w : Space_1 1 => (![w 0, c] : Space_1 2)) w₀ := by
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i
  · exact differentiableAt_apply (𝕜 := ℂ) (0 : Fin 1) w₀
  · exact differentiableAt_const c

theorem differentiable_at_det {g : ℕ} {M : Space_1 1 → Matrix (Fin g) (Fin g) ℂ} {w₀ : Space_1 1}
    (hM : ∀ i j, DifferentiableAt ℂ (fun w => M w i j) w₀) :
    DifferentiableAt ℂ (fun w => (M w).det) w₀ := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact differentiable_at_finset_sum _ fun s _ =>
    (differentiableAt_const _).mul (differentiable_at_finset_prod _ fun i _ => hM _ _)

def complex_evaluation_product {Y : Type} {g : ℕ} (h : Fin g → Y → ℂ) (y : Fin g → Y) : ℂ :=
  (Matrix.of fun i j => h i (y j)).det

theorem continuous_on_enorm_sq_mul_of_real {X : Type} [TopologicalSpace X] {s : Set X} {F : X → ℂ} {r : X → ℝ}
    (hF : ContinuousOn F s) (hr : ContinuousOn r s) :
    ContinuousOn (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (r z)) s := by
  have he : (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (r z)) =
      fun z => ((‖F z‖₊ ^ 2 * (r z).toNNReal : NNReal) : ℝ≥0∞) := by
    funext z
    simp [ENNReal.ofReal, enorm_eq_nnnorm]
  rw [he]
  exact ENNReal.continuous_coe.comp_continuousOn
    (((continuous_nnnorm.comp_continuousOn hF).pow 2).mul
      (continuous_real_toNNReal.comp_continuousOn hr))

theorem exists_evaluation_chart_through (h_loc_20222 : extend_family_off_zero_locus) {X : Type} [TopologicalSpace X] {n : ℕ}
    {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {x : X} (hx : x ∈ U.Ω) :
    ∃ O σ, U.evaluation_chart_condition O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x := by
  obtain ⟨-, -, -, -, h5, -, -, -⟩ := h_loc_20222 n X U hU
  have h0 : U.DifferentiablePointGerm fun _ => 0 := fun O σ _ => differentiableOn_const (0 : ℂ)
  obtain ⟨O, σ, h1, h2, h3, -⟩ := (h5 _).1 h0 x hx
  exact ⟨O, σ, h1, h2, h3⟩

theorem differentiable_germ_comp (h_loc_20222 : extend_family_off_zero_locus) {X : Type} [TopologicalSpace X] {n m : ℕ} {U : BoundaryClosedFlags X n}
    (hU : U.radial_contraction_condition) {f : X → ℂ} (hf : U.DifferentiablePointGerm f) {ρ : Space_1 m → X} {A : Space_1 m → Space_1 n}
    {w₀ : Space_1 m} (hρ : ContinuousAt ρ w₀) (hA : DifferentiableAt ℂ A w₀)
    (exi_115 : ∀ᶠ w in 𝓝 w₀, ρ w ∈ U.Ω ∧ U.p (ρ w) = A w) :
    DifferentiableAt ℂ (fun w => f (ρ w)) w₀ := by
  obtain ⟨-, -, -, h4, h5, -, -, -⟩ := h_loc_20222 n X U hU
  have hx : ρ w₀ ∈ U.Ω := exi_115.self_of_nhds.1
  obtain ⟨O, σ, hσ, h_loc_4461, h_loc_12867, hd⟩ := (h5 f).1 hf (ρ w₀) hx
  have h_ne_zero_861 : A w₀ = U.p (ρ w₀) := exi_115.self_of_nhds.2.symm
  have ht : Tendsto ρ (𝓝 w₀) (𝓝[U.Ω] (ρ w₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨hρ, exi_115.mono fun w hw => hw.1⟩
  have h_loc_2751 : ∀ᶠ x in 𝓝[U.Ω] (ρ w₀), σ (U.p x) = x := by
    have := h4 O σ hσ _ h_loc_4461
    rwa [h_loc_12867] at this
  have h_diff_76 : DifferentiableAt ℂ (f ∘ σ) (A w₀) := by
    rw [h_ne_zero_861]
    exact hd.differentiableAt (hσ.1.mem_nhds h_loc_4461)
  refine (h_diff_76.comp w₀ hA).congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually h_loc_2751, exi_115] with w h1 h2
  simp only [Function.comp_apply]
  rw [← h2.2, h1]

theorem evaluation_chart_local_estimate (h_loc_20222 : extend_family_off_zero_locus) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : BoundaryClosedFlags B 1} {T : BoundaryClosedFlags Y 2} {q : Y → B} (hS : boundary_flags_compatible C T q)
    {O : Set (Space_1 1)} {σ : Space_1 1 → B} (hσ : C.evaluation_chart_condition O σ) {w₀ : Space_1 1} (hw₀ : w₀ ∈ O)
    {y₁ : Y} (hy₁ : y₁ ∈ T.Ω) (hq : q y₁ = σ w₀) :
    ∃ τ : Space_1 1 → Y, τ w₀ = y₁ ∧ ContinuousAt τ w₀ ∧
      ∀ᶠ w in 𝓝 w₀, τ w ∈ T.Ω ∧ q (τ w) = σ w ∧ T.p (τ w) = ![w 0, T.p y₁ 1] := by
  obtain ⟨hC, hT, hqc, h_lt_1099, -⟩ := hS
  obtain ⟨O', τ', hτ', h_arg_14521, h_loc_18371⟩ := exists_evaluation_chart_through h_loc_20222 hT hy₁
  obtain ⟨-, -, -, h4, -, -, -, -⟩ := h_loc_20222 1 B C hC
  have h_loc_12278 : C.p (σ w₀) = w₀ := (hσ.2.2 w₀ hw₀).2
  let L : Space_1 1 → Space_1 2 := fun w => ![w 0, T.p y₁ 1]
  have hLc : Continuous L := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_const
  have h_lt_325 : L w₀ = T.p y₁ := by
    funext i
    fin_cases i
    · show w₀ 0 = T.p y₁ 0
      rw [(h_lt_1099 y₁ hy₁).2, hq, h_loc_12278]
    · rfl
  have h_loc_12522 : O' ∈ 𝓝 (L w₀) := hτ'.1.mem_nhds (h_lt_325 ▸ h_arg_14521)
  have exi_115 : ∀ᶠ w in 𝓝 w₀, L w ∈ O' := hLc.continuousAt.preimage_mem_nhds h_loc_12522
  have h_loc_6168 : ContinuousAt (fun w => τ' (L w)) w₀ :=
    (hτ'.2.1.continuousAt h_loc_12522).comp hLc.continuousAt
  have h_le_4907 : τ' (L w₀) = y₁ := by rw [h_lt_325, h_loc_18371]
  have h_mem_2553 : ∀ᶠ w in 𝓝 w₀, τ' (L w) ∈ T.Ω ∧ T.p (τ' (L w)) = L w :=
    exi_115.mono fun w hw => hτ'.2.2 _ hw
  have h_loc_21736 : Tendsto (fun w => τ' (L w)) (𝓝 w₀) (𝓝 y₁) := by
    rw [← h_le_4907]
    exact h_loc_6168
  have h1 : Tendsto (fun w => τ' (L w)) (𝓝 w₀) (𝓝[T.Ω] y₁) :=
    tendsto_nhdsWithin_iff.2 ⟨h_loc_21736, h_mem_2553.mono fun w hw => hw.1⟩
  have ht : Tendsto (fun w => q (τ' (L w))) (𝓝 w₀) (𝓝[C.Ω] (σ w₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, h_mem_2553.mono fun w hw => (h_lt_1099 _ hw.1).1⟩
    rw [← hq]
    exact (hqc y₁ hy₁).tendsto.comp h1
  refine ⟨fun w => τ' (L w), h_le_4907, h_loc_6168, ?_⟩
  filter_upwards [h_mem_2553, ht.eventually (h4 O σ hσ w₀ hw₀)] with w hw hw'
  refine ⟨hw.1, ?_, hw.2⟩
  have hp : C.p (q (τ' (L w))) = w := by
    funext i
    rw [Fin.fin_one_eq_zero i, ← (h_lt_1099 _ hw.1).2, hw.2]
    rfl
  rw [← hw', hp]

theorem evaluation_chart_local_property (h_loc_20222 : extend_family_off_zero_locus) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : BoundaryClosedFlags B 1} {T : BoundaryClosedFlags Y 2} {q : Y → B} (hS : boundary_flags_compatible C T q)
    {O : Set (Space_1 1)} {σ : Space_1 1 → B} (hσ : C.evaluation_chart_condition O σ) {w₀ : Space_1 1} (hw₀ : w₀ ∈ O)
    {ι : Type} [Finite ι] {y : ι → Y} (hy : ∀ j, y j ∈ T.Ω ∧ q (y j) = σ w₀) :
    ∃ analytic_jet_coordinates : Space_1 1 → ι → Y, analytic_jet_coordinates w₀ = y ∧ ContinuousAt analytic_jet_coordinates w₀ ∧ ∀ᶠ w in 𝓝 w₀, ∀ j,
      analytic_jet_coordinates w j ∈ T.Ω ∧ q (analytic_jet_coordinates w j) = σ w ∧ T.p (analytic_jet_coordinates w j) = ![w 0, T.p (y j) 1] := by
  choose τ h1 h2 h3 using fun j => evaluation_chart_local_estimate h_loc_20222 hS hσ hw₀ (hy j).1 (hy j).2
  exact ⟨fun w j => τ j w, funext h1, continuousAt_pi.2 h2, eventually_all.2 h3⟩

theorem fiber_power_radial_contraction_1 (h_loc_20222 : extend_family_off_zero_locus) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : BoundaryClosedFlags B 1} {T : BoundaryClosedFlags Y 2} {q : Y → B} {N : ℕ}
    (hP : (fiber_power_flags C T q N).radial_contraction_condition) {F : B × (Fin N → Y) → ℂ}
    (hF : (fiber_power_flags C T q N).DifferentiablePointGerm F) {O : Set (Space_1 1)} {σ : Space_1 1 → B}
    (hσ : C.evaluation_chart_condition O σ) {w₀ : Space_1 1} (hw₀ : w₀ ∈ O) {analytic_jet_coordinates : Space_1 1 → Fin N → Y}
    {c : Fin N → ℂ} (hc : ContinuousAt analytic_jet_coordinates w₀)
    (exi_115 : ∀ᶠ w in 𝓝 w₀, ∀ j, analytic_jet_coordinates w j ∈ T.Ω ∧ q (analytic_jet_coordinates w j) = σ w ∧ T.p (analytic_jet_coordinates w j) 1 = c j) :
    DifferentiableAt ℂ (fun w => F (σ w, analytic_jet_coordinates w)) w₀ := by
  have hO : O ∈ 𝓝 w₀ := hσ.1.mem_nhds hw₀
  refine differentiable_germ_comp h_loc_20222 hP hF (ρ := fun w => (σ w, analytic_jet_coordinates w))
    (A := fun w => (Fin.cons (w 0) c : Space_1 (N + 1)))
    ((hσ.2.1.continuousAt hO).prodMk hc) ?_ ?_
  · refine differentiableAt_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using differentiableAt_apply (𝕜 := ℂ) (0 : Fin 1) w₀
    · simpa using differentiableAt_const (c j)
  · filter_upwards [exi_115, hO] with w h1 h2
    obtain ⟨h3, h4⟩ := hσ.2.2 w h2
    refine ⟨⟨h3, fun j => ⟨(h1 j).1, (h1 j).2.1⟩⟩, ?_⟩
    show (Fin.cons (C.p (σ w) 0) fun j => T.p (analytic_jet_coordinates w j) 1 : Space_1 (N + 1)) = Fin.cons (w 0) c
    rw [h4]
    congr 1
    funext j
    exact (h1 j).2.2

theorem fiber_power_differentiability (h_loc_20222 : extend_family_off_zero_locus) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : BoundaryClosedFlags B 1} {T : BoundaryClosedFlags Y 2} {q : Y → B} {g l : ℕ}
    (hP : (fiber_power_flags C T q (l * g)).radial_contraction_condition) {F : B × (Fin (l * g) → Y) → ℂ}
    (hF : (fiber_power_flags C T q (l * g)).DifferentiablePointGerm F) {O : Set (Space_1 1)} {σ : Space_1 1 → B}
    (hσ : C.evaluation_chart_condition O σ) {w₀ : Space_1 1} (hw₀ : w₀ ∈ O) {analytic_jet_coordinates : Space_1 1 → Fin g → Y}
    {c : Fin g → ℂ} (hc : ContinuousAt analytic_jet_coordinates w₀)
    (exi_115 : ∀ᶠ w in 𝓝 w₀, ∀ j, analytic_jet_coordinates w j ∈ T.Ω ∧ q (analytic_jet_coordinates w j) = σ w ∧ T.p (analytic_jet_coordinates w j) 1 = c j) :
    DifferentiableAt ℂ (fun w => prod_linear_combinations_eq_det_smul (l := l) (fun z => F (σ w, z)) (analytic_jet_coordinates w)) w₀ := by
  unfold prod_linear_combinations_eq_det_smul
  refine differentiable_at_finset_sum _ fun s _ => DifferentiableAt.const_mul ?_ _
  exact fiber_power_radial_contraction_1 h_loc_20222 hP hF hσ hw₀
    (analytic_jet_coordinates := fun w j => analytic_jet_coordinates w (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
    (c := fun j => c (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
    (continuousAt_pi.2 fun j => continuousAt_pi.1 hc _) (exi_115.mono fun w hw j => hw _)

theorem continuous_jet_coordinates (h_loc_20222 : extend_family_off_zero_locus) {Y : Type} [TopologicalSpace Y] {T : BoundaryClosedFlags Y 2}
    (hT : T.radial_contraction_condition) {g : ℕ} {h : Fin g → Y → ℂ} (hh : ∀ i, T.DifferentiablePointGerm (h i))
    {analytic_jet_coordinates : Space_1 1 → Fin g → Y} {c : Fin g → ℂ} {w₀ : Space_1 1} (hc : ContinuousAt analytic_jet_coordinates w₀)
    (exi_115 : ∀ᶠ w in 𝓝 w₀, ∀ j, analytic_jet_coordinates w j ∈ T.Ω ∧ T.p (analytic_jet_coordinates w j) = ![w 0, c j]) :
    DifferentiableAt ℂ (fun w => complex_evaluation_product h (analytic_jet_coordinates w)) w₀ :=
  differentiable_at_det (M := fun w => Matrix.of fun i j => h i (analytic_jet_coordinates w j)) fun i j =>
    differentiable_germ_comp h_loc_20222 hT (hh i) (continuousAt_pi.1 hc j) (differentiable_at_coordinate_const (c j) w₀)
      (exi_115.mono fun w hw => hw j)

theorem determinant_linear_combination_identity {Y : Type} {g l : ℕ} (h : Fin g → Y → ℂ) (y : Fin g → Y) :
    prod_linear_combinations_eq_det_smul (l := l) (fun z : Fin (l * g) → Y => ∏ j, h (finProdFinEquiv.symm j).2 (z j)) y =
      complex_evaluation_product h y ^ l := by
  unfold prod_linear_combinations_eq_det_smul complex_evaluation_product
  have key : ∀ s : Fin l → Equiv.Perm (Fin g),
      (∏ j : Fin (l * g), h (finProdFinEquiv.symm j).2
        (y (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))) =
        ∏ m, ∏ i, h i (y (s m i)) := by
    intro s
    rw [Equiv.prod_comp finProdFinEquiv.symm (fun p => h p.2 (y (s p.1 p.2))),
      Fintype.prod_prod_type]
  simp_rw [key, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (m : Fin l) (τ : Equiv.Perm (Fin g)) =>
    (Equiv.Perm.sign τ : ℂ) * ∏ i, h i (y (τ i)))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Matrix.det_transpose,
    Matrix.det_apply]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

end differentiable_extension_condition_holds

theorem differentiable_extension_condition_holds : differentiable_extension_condition_2 := by
  intro hL h_loc_14001 hPL hAB g l B Y _ _ C T q h H hS hh hbasis t
  classical
  have h_loc_20222 := hL.analytic_family_specialization_1
  have exists_bounded_automorphy_factor_1 := hL.slice
  have hC := hS.1
  have hT := hS.2.1
  have h_lt_1099 := hS.2.2.2.1
  obtain ⟨hP, h_arg_4759, hPx⟩ := hPL (l * g) B Y C T q hS
  by_cases eva_108 : (C.exists_nearby_value_with_bounded_finset t).Nonempty
  swap
  · refine ⟨fun _ => 0, fun O σ _ => differentiableOn_const (0 : ℂ),
      fun x hx => absurd ⟨x, hx⟩ eva_108, ?_⟩
    simp [BoundaryClosedFlags.paired_integrals_eq_diagonal]
  obtain ⟨x₀, h_mem_323, h_mem_1535⟩ := eva_108
  obtain ⟨-, -, h_arg_12701, -, h_le_5098⟩ := hPx x₀ h_mem_323
  set P := fiber_power_flags C T q (l * g) with h_loc_20177
  set S := P.slice (Pi.single 0 (C.p x₀ 0)) with h_loc_17124
  let pair_eq_code_of_equality : B × (Fin (l * g) → Y) → ℂ := fun z => ∏ j, h (finProdFinEquiv.symm j).2 (z.2 j)
  let f : B × (Fin (l * g) → Y) → ℂ := fun z => if z ∈ S.Ω then pair_eq_code_of_equality z else 0
  have eq_zero_of_rat_mul_integral : P.DifferentiablePointGerm pair_eq_code_of_equality := by
    intro O σ hσ w hw
    have hO : O ∈ 𝓝 w := hσ.1.mem_nhds hw
    refine DifferentiableAt.differentiableWithinAt ?_
    show DifferentiableAt ℂ (fun w => ∏ j, h (finProdFinEquiv.symm j).2 ((σ w).2 j)) w
    refine differentiable_extension_condition_holds.differentiable_at_finset_prod _ fun j _ => ?_
    refine differentiable_extension_condition_holds.differentiable_germ_comp h_loc_20222 hT (hh _) (ρ := fun w => (σ w).2 j)
      (A := fun w => ![w 0, w j.succ])
      ((continuous_apply j).continuousAt.comp
        (continuous_snd.continuousAt.comp (hσ.2.1.continuousAt hO)))
      (differentiable_extension_condition_holds.differentiable_at_pair_coordinates 0 j.succ w) ?_
    filter_upwards [hO] with v wed_100
    obtain ⟨⟨-, h2⟩, h3⟩ := hσ.2.2 v wed_100
    have h_le_6153 : C.p (σ v).1 0 = v 0 := by simpa [h_loc_20177, fiber_power_flags] using congrFun h3 0
    have h3s : T.p ((σ v).2 j) 1 = v j.succ := by
      simpa [h_loc_20177, fiber_power_flags] using congrFun h3 j.succ
    refine ⟨(h2 j).1, ?_⟩
    funext i
    fin_cases i
    · show T.p ((σ v).2 j) 0 = v 0
      rw [(h_lt_1099 _ (h2 j).1).2, (h2 j).2, h_le_6153]
    · exact h3s
  have h_cont_72 : ContinuousOn pair_eq_code_of_equality P.Ω := (h_loc_20222 _ _ P hP).2.2.2.2.2.1 pair_eq_code_of_equality eq_zero_of_rat_mul_integral
  have bracket_cartan_lowering : S.DifferentiablePointGerm f := by
    intro O σ hσ
    refine (((exists_bounded_automorphy_factor_1 _ _ P hP).2 _ h_arg_12701).2.2.1 pair_eq_code_of_equality eq_zero_of_rat_mul_integral O σ hσ).congr fun w hw => ?_
    have hm : σ w ∈ S.Ω := (hσ.2.2 w hw).1
    simp only [Function.comp_apply, f, if_pos hm]
  have hfm : S.paired_integrals_eq_diagonal (fun z => ‖f z‖ₑ ^ 2) < ⊤ := by
    rw [differentiable_extension_condition_holds.paired_integrals_congr S (g' := fun z => ‖pair_eq_code_of_equality z‖ₑ ^ 2)
      fun z hz => by simp only [f, if_pos hz]]
    rw [h_le_5098 (fun z => ‖pair_eq_code_of_equality z‖ₑ ^ 2) ((ENNReal.continuous_pow 2).comp_continuousOn
      (continuous_enorm.comp_continuousOn h_cont_72))]
    have hfin : (C.exists_nearby_value_with_bounded_finset (C.p x₀)).Finite := hC.2.2.2 _
    have := hfin.to_subtype
    have := Fintype.ofFinite (C.exists_nearby_value_with_bounded_finset (C.p x₀))
    rw [tsum_fintype]
    refine ENNReal.sum_lt_top.2 fun x' _ => ?_
    exact (hAB g l Y (fiber_flags C T q x'.1) h (H x'.1) (hPx x'.1 x'.2.1).1
      (hbasis x'.1 x'.2.1)).2.1
  have h_mem_1993 : f ∈ S.exists_spanning_families_of_power_bound 0 := by
    refine ⟨bracket_cartan_lowering, fun z hz => by simp only [f, if_neg hz], ?_⟩
    simpa using hfm
  obtain ⟨F, h_mem_664, hFf⟩ := h_loc_14001 (l * g) _ P (C.p x₀ 0) hP h_arg_12701 f h_mem_1993
  obtain ⟨h_arg_1971, -, h_le_7651⟩ := h_mem_664
  have hFc : ContinuousOn F P.Ω := (h_loc_20222 _ _ P hP).2.2.2.2.2.1 F h_arg_1971
  let wt : B → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖C.p x 0‖ ^ 2))))
  let m : B → ℝ≥0∞ := fun x =>
    (exists_joint_modular_model (fiber_flags C T q x) (l * g)).paired_integrals_eq_diagonal fun y => ‖F (x, y)‖ₑ ^ 2
  have h_le_1465 : ∀ x, wt x ≠ 0 := fun x => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have h_ne_202 : ∀ x, wt x ≠ ⊤ := fun x => ENNReal.ofReal_ne_top
  have hk : C.paired_integrals_eq_diagonal (fun x => m x * wt x) < ⊤ := by
    have hG : ContinuousOn (fun z => ‖F z‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖P.p z 0‖ ^ 2))))) P.Ω := by
      refine differentiable_extension_condition_holds.continuous_on_enorm_sq_mul_of_real hFc ?_
      have hp : ContinuousOn (fun z => P.p z 0) P.Ω :=
        (continuous_apply 0).comp_continuousOn (h_loc_20222 _ _ P hP).1
      refine Real.continuous_exp.comp_continuousOn (ContinuousOn.neg (continuousOn_const.mul ?_))
      refine ContinuousOn.log
        (continuousOn_const.add ((continuous_norm.comp_continuousOn hp).pow 2)) ?_
      intro z _
      positivity
    have h1 := h_arg_4759 _ hG
    calc C.paired_integrals_eq_diagonal (fun x => m x * wt x) = P.paired_integrals_eq_diagonal (fun z => ‖F z‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖P.p z 0‖ ^ 2))))) := by
          rw [h1]
          congr 1
          funext x
          rw [← differentiable_extension_condition_holds.integral_mul_const_1 _ _ (h_ne_202 x)]
          congr 1
      _ < ⊤ := h_le_7651
  have K1 : ∀ x ∈ C.Ω, m x < ⊤ → ∃ coordinate_values : ℂ, (∀ y : Fin g → Y,
      (∀ j, y j ∈ (fiber_flags C T q x).Ω) →
        prod_linear_combinations_eq_det_smul (l := l) (fun z => F (x, z)) y = coordinate_values * differentiable_extension_condition_holds.complex_evaluation_product h y ^ l) ∧
      ENNReal.ofReal (‖coordinate_values‖ ^ 2 * (H x).det.re ^ l) ≤ g.factorial ^ l * m x := by
    intro x hx hm
    obtain ⟨hFs, -, -, h_loc_22819, -⟩ := hPx x hx
    obtain ⟨-, -, h3⟩ := hAB g l Y (fiber_flags C T q x) h (H x) hFs (hbasis x hx)
    obtain ⟨coordinate_values, h4, h5⟩ := h3 (fun z => F (x, z)) (h_loc_22819 F h_arg_1971) hm
    exact ⟨coordinate_values, h4, h5⟩
  have lie_word_bound_condition : ∀ x ∈ C.Ω, ∀ y y' : Fin g → Y, (∀ j, y j ∈ (fiber_flags C T q x).Ω) →
      (∀ j, y' j ∈ (fiber_flags C T q x).Ω) →
      prod_linear_combinations_eq_det_smul (l := l) (fun z => F (x, z)) y * differentiable_extension_condition_holds.complex_evaluation_product h y' ^ l =
        prod_linear_combinations_eq_det_smul (l := l) (fun z => F (x, z)) y' * differentiable_extension_condition_holds.complex_evaluation_product h y ^ l := by
    intro x hx y y' hy hy'
    obtain ⟨O, σ, hσ, h_loc_13692, h_loc_12867⟩ := differentiable_extension_condition_holds.exists_evaluation_chart_through h_loc_20222 hC hx
    obtain ⟨analytic_jet_coordinates, h_arg_9194, h_arg_8817, h_arg_6666⟩ := differentiable_extension_condition_holds.evaluation_chart_local_property h_loc_20222 hS hσ h_loc_13692 (y := y)
      fun j => ⟨(hy j).1, (hy j).2.trans h_loc_12867.symm⟩
    obtain ⟨h_arg_3867, h_arg_13187, h_arg_6393, h_arg_5425⟩ := differentiable_extension_condition_holds.evaluation_chart_local_property h_loc_20222 hS hσ h_loc_13692 (y := y')
      fun j => ⟨(hy' j).1, (hy' j).2.trans h_loc_12867.symm⟩
    have e1 : ∀ᶠ w in 𝓝 (C.p x), ∀ j, analytic_jet_coordinates w j ∈ T.Ω ∧ q (analytic_jet_coordinates w j) = σ w ∧
        T.p (analytic_jet_coordinates w j) 1 = T.p (y j) 1 :=
      h_arg_6666.mono fun w hw j => ⟨(hw j).1, (hw j).2.1, by simp [(hw j).2.2]⟩
    have h_loc_19995 : ∀ᶠ w in 𝓝 (C.p x), ∀ j, h_arg_3867 w j ∈ T.Ω ∧ q (h_arg_3867 w j) = σ w ∧
        T.p (h_arg_3867 w j) 1 = T.p (y' j) 1 :=
      h_arg_5425.mono fun w hw j => ⟨(hw j).1, (hw j).2.1, by simp [(hw j).2.2]⟩
    have d1 := differentiable_extension_condition_holds.fiber_power_differentiability h_loc_20222 hP h_arg_1971 hσ h_loc_13692 h_arg_8817 e1
    have h_loc_7169 := differentiable_extension_condition_holds.fiber_power_differentiability h_loc_20222 hP h_arg_1971 hσ h_loc_13692 h_arg_6393 h_loc_19995
    have d2 := differentiable_extension_condition_holds.continuous_jet_coordinates h_loc_20222 hT hh h_arg_8817
      (h_arg_6666.mono fun w hw j => ⟨(hw j).1, (hw j).2.2⟩)
    have h_loc_9581 := differentiable_extension_condition_holds.continuous_jet_coordinates h_loc_20222 hT hh h_arg_6393
      (h_arg_5425.mono fun w hw j => ⟨(hw j).1, (hw j).2.2⟩)
    have hΦ := (d1.mul (h_loc_9581.pow l)).sub (h_loc_7169.mul (d2.pow l))
    by_contra eva_108
    have h0 : prod_linear_combinations_eq_det_smul (l := l) (fun z => F (σ (C.p x), z)) (analytic_jet_coordinates (C.p x)) *
        differentiable_extension_condition_holds.complex_evaluation_product h (h_arg_3867 (C.p x)) ^ l -
        prod_linear_combinations_eq_det_smul (l := l) (fun z => F (σ (C.p x), z)) (h_arg_3867 (C.p x)) *
        differentiable_extension_condition_holds.complex_evaluation_product h (analytic_jet_coordinates (C.p x)) ^ l ≠ 0 := by
      rw [h_loc_12867, h_arg_9194, h_arg_13187]
      exact sub_ne_zero.2 eva_108
    have exi_115 := hΦ.continuousAt.eventually_ne h0
    have h_loc_15676 : ∀ᶠ w in 𝓝 (C.p x), ∑' x' : C.exists_nearby_value_with_bounded_finset w, m x' * wt x' = ⊤ := by
      filter_upwards [exi_115, h_arg_6666, h_arg_5425, hσ.1.mem_nhds h_loc_13692] with w hw h1 h2 h3
      obtain ⟨h4, h5⟩ := hσ.2.2 w h3
      have hmem : σ w ∈ C.exists_nearby_value_with_bounded_finset w := ⟨h4, h5⟩
      refine eq_top_iff.2 (le_trans ?_ (ENNReal.le_tsum (⟨σ w, hmem⟩ : C.exists_nearby_value_with_bounded_finset w)))
      show ⊤ ≤ m (σ w) * wt (σ w)
      by_cases hm : m (σ w) = ⊤
      · rw [hm, ENNReal.top_mul (h_le_1465 _)]
      · exfalso
        obtain ⟨coordinate_values, h_loc_11991, -⟩ := K1 (σ w) h4 (lt_top_iff_ne_top.2 hm)
        apply hw
        simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
        rw [h_loc_11991 _ fun j => ⟨(h1 j).1, (h1 j).2.1⟩, h_loc_11991 _ fun j => ⟨(h2 j).1, (h2 j).2.1⟩]
        ring
    obtain ⟨V, h_loc_1727, hVo, hxV⟩ := _root_.mem_nhds_iff.1 h_loc_15676
    have hpos : 0 < volume V := hVo.measure_pos volume ⟨_, hxV⟩
    have htop : C.paired_integrals_eq_diagonal (fun x => m x * wt x) = ⊤ := by
      refine eq_top_iff.2 ?_
      calc (⊤ : ℝ≥0∞) = ∫⁻ w, V.indicator (fun _ => ⊤) w := by
            rw [lintegral_indicator_const hVo.measurableSet, ENNReal.top_mul hpos.ne']
        _ ≤ C.paired_integrals_eq_diagonal (fun x => m x * wt x) := by
            unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
            refine lintegral_mono fun w => ?_
            by_cases hw : w ∈ V
            · rw [Set.indicator_of_mem hw]
              exact (h_loc_1727 hw).ge
            · rw [Set.indicator_of_notMem hw]
              exact bot_le
    exact hk.ne htop
  have hlo_168 : ∀ x ∈ C.Ω, ∃ y : Fin g → Y, (∀ j, y j ∈ (fiber_flags C T q x).Ω) ∧
      differentiable_extension_condition_holds.complex_evaluation_product h y ≠ 0 := fun x hx =>
    (hAB g l Y (fiber_flags C T q x) h (H x) (hPx x hx).1 (hbasis x hx)).1
  have h_exists_15 : ∃ ξ : B → ℂ, ∀ x ∈ C.Ω, ∀ y : Fin g → Y, (∀ j, y j ∈ (fiber_flags C T q x).Ω) →
      differentiable_extension_condition_holds.complex_evaluation_product h y ≠ 0 →
        ξ x = prod_linear_combinations_eq_det_smul (l := l) (fun z => F (x, z)) y / differentiable_extension_condition_holds.complex_evaluation_product h y ^ l := by
    refine ⟨fun x => if hx : ∃ y : Fin g → Y, (∀ j, y j ∈ (fiber_flags C T q x).Ω) ∧
      differentiable_extension_condition_holds.complex_evaluation_product h y ≠ 0 then prod_linear_combinations_eq_det_smul (l := l) (fun z => F (x, z)) hx.choose /
        differentiable_extension_condition_holds.complex_evaluation_product h hx.choose ^ l else 0, fun x hx y hy hd => ?_⟩
    have he : ∃ y : Fin g → Y, (∀ j, y j ∈ (fiber_flags C T q x).Ω) ∧
        differentiable_extension_condition_holds.complex_evaluation_product h y ≠ 0 := ⟨y, hy, hd⟩
    simp only [dif_pos he]
    obtain ⟨h1, h2⟩ := he.choose_spec
    rw [div_eq_div_iff (pow_ne_zero _ h2) (pow_ne_zero _ hd)]
    exact lie_word_bound_condition x hx _ _ h1 hy
  obtain ⟨ξ, hξ⟩ := h_exists_15
  refine ⟨ξ, ?_, ?_, ?_⟩
  ·
    intro O σ hσ w₀ hw₀
    have hO : O ∈ 𝓝 w₀ := hσ.1.mem_nhds hw₀
    obtain ⟨hx, -⟩ := hσ.2.2 w₀ hw₀
    obtain ⟨y, hy, hd⟩ := hlo_168 _ hx
    obtain ⟨analytic_jet_coordinates, h_arg_9194, h_arg_8817, h_arg_6666⟩ := differentiable_extension_condition_holds.evaluation_chart_local_property h_loc_20222 hS hσ hw₀ (y := y)
      fun j => ⟨(hy j).1, (hy j).2⟩
    have e1 : ∀ᶠ w in 𝓝 w₀, ∀ j, analytic_jet_coordinates w j ∈ T.Ω ∧ q (analytic_jet_coordinates w j) = σ w ∧
        T.p (analytic_jet_coordinates w j) 1 = T.p (y j) 1 :=
      h_arg_6666.mono fun w hw j => ⟨(hw j).1, (hw j).2.1, by simp [(hw j).2.2]⟩
    have hA := differentiable_extension_condition_holds.fiber_power_differentiability h_loc_20222 hP h_arg_1971 hσ hw₀ h_arg_8817 e1
    have hD := differentiable_extension_condition_holds.continuous_jet_coordinates h_loc_20222 hT hh h_arg_8817
      (h_arg_6666.mono fun w hw j => ⟨(hw j).1, (hw j).2.2⟩)
    have has_matrix_derivative_at_ratio : differentiable_extension_condition_holds.complex_evaluation_product h (analytic_jet_coordinates w₀) ≠ 0 := by rw [h_arg_9194]; exact hd
    have h_loc_19869 : DifferentiableAt ℂ (fun w => differentiable_extension_condition_holds.complex_evaluation_product h (analytic_jet_coordinates w) ^ l) w₀ :=
      hD.pow l
    have hx0 : differentiable_extension_condition_holds.complex_evaluation_product h (analytic_jet_coordinates w₀) ^ l ≠ 0 := pow_ne_zero _ has_matrix_derivative_at_ratio
    have hR : DifferentiableAt ℂ (fun w => prod_linear_combinations_eq_det_smul (l := l) (fun z => F (σ w, z)) (analytic_jet_coordinates w) /
        differentiable_extension_condition_holds.complex_evaluation_product h (analytic_jet_coordinates w) ^ l) w₀ := by
      simp only [div_eq_mul_inv]
      exact hA.mul (h_loc_19869.fun_inv hx0)
    refine (hR.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hO, h_arg_6666, hD.continuousAt.eventually_ne has_matrix_derivative_at_ratio] with w hw h1 h2
    exact hξ _ (hσ.2.2 w hw).1 _ (fun j => ⟨(h1 j).1, (h1 j).2.1⟩) h2
  ·
    intro x hxt
    obtain ⟨hx, hxp⟩ := hxt
    obtain ⟨y, hy, hd⟩ := hlo_168 x hx
    rw [hξ x hx y hy hd]
    have hpx : C.p x = C.p x₀ := hxp.trans h_mem_1535.symm
    have halt : prod_linear_combinations_eq_det_smul (l := l) (fun z => F (x, z)) y = differentiable_extension_condition_holds.complex_evaluation_product h y ^ l := by
      rw [← differentiable_extension_condition_holds.determinant_linear_combination_identity h y]
      unfold prod_linear_combinations_eq_det_smul
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      have hmem : (x, fun j => y (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
          ∈ S.Ω := by
        refine ⟨⟨hx, fun j => ⟨(hy _).1, (hy _).2⟩⟩, ?_⟩
        simp [h_loc_20177, fiber_power_flags, hpx]
      beta_reduce
      rw [hFf hmem]
      simp only [f, pair_eq_code_of_equality, if_pos hmem]
    rw [halt, div_self (pow_ne_zero _ hd)]
  ·
    refine lt_of_le_of_lt (differentiable_extension_condition_holds.weighted_integral_mono C
      (g' := fun x => (g.factorial ^ l : ℝ≥0∞) * (m x * wt x)) ?_) ?_
    · intro x hx
      by_cases hm : m x = ⊤
      · rw [hm, ENNReal.top_mul (h_le_1465 x), ENNReal.mul_top (pow_ne_zero _ (by
          exact_mod_cast (Nat.factorial_pos g).ne'))]
        exact le_top
      · obtain ⟨coordinate_values, h_loc_11991, hb⟩ := K1 x hx (lt_top_iff_ne_top.2 hm)
        obtain ⟨y, hy, hd⟩ := hlo_168 x hx
        have he : ξ x = coordinate_values := by
          rw [hξ x hx y hy hd, h_loc_11991 y hy, mul_div_assoc, div_self (pow_ne_zero _ hd), mul_one]
        rw [he, div_eq_mul_inv, ENNReal.ofReal_mul' (by positivity), ← mul_assoc]
        refine mul_le_mul' hb (le_of_eq ?_)
        have hb1 : 0 < 1 + ‖C.p x 0‖ ^ 2 := by positivity
        show ENNReal.ofReal ((1 + exists_bounded_radical_certificate (C.p x)) ^ 2)⁻¹ =
          ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖C.p x 0‖ ^ 2))))
        congr 1
        have hn : exists_bounded_radical_certificate (C.p x) = ‖C.p x 0‖ ^ 2 := by simp [exists_bounded_radical_certificate]
        rw [hn, Real.exp_neg, show 2 * Real.log (1 + ‖C.p x 0‖ ^ 2) =
          Real.log ((1 + ‖C.p x 0‖ ^ 2) ^ 2) by rw [Real.log_pow]; norm_num,
          Real.exp_log (by positivity)]
    · rw [differentiable_extension_condition_holds.integral_const_mul_1 C _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))]
      exact ENNReal.mul_lt_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)).lt_top hk

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
