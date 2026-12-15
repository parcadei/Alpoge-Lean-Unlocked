import Mathlib

set_option autoImplicit false
noncomputable section
open Filter Topology Metric Set

namespace is_admissible_matrix.CountableFibers

theorem countable_cover_local_image {κ Y : Type} [Fintype κ] [TopologicalSpace Y] {D : Set (κ → ℂ)} (hD : IsOpen D)
    {β : (κ → ℂ) → Y} (hβ : ContinuousOn β D) {M : Set Y} (hM : ∀ w ∈ D, β w ∈ M) {𝒳 : Set (Set Y)}
    (hc : 𝒳.Countable) (nonvanishing_on_closed_ball_of_frequently : ∀ X ∈ 𝒳, ∀ y ∈ M, y ∈ closure X → y ∈ X) {w : κ → ℂ} (hw : w ∈ D)
    (hg : ∀ᶠ w' in 𝓝 w, β w' ∈ ⋃₀ 𝒳) :
    ∃ X ∈ 𝒳, ∃ V : Set (κ → ℂ), IsOpen V ∧ V.Nonempty ∧ V ⊆ D ∧ ∀ v ∈ V, β v ∈ X := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hg.and (hD.mem_nhds hw))
  set B := closedBall w (ε / 2) with hB
  have hBD : B ⊆ D := fun x hx => (hb x (lt_of_le_of_lt (mem_closedBall.1 hx) (by linarith))).2
  have h_subset_127 : ∀ x ∈ B, β x ∈ ⋃₀ 𝒳 := fun x hx => (hb x (lt_of_le_of_lt (mem_closedBall.1 hx) (by linarith))).1
  haveI : Countable 𝒳 := hc.to_subtype
  let f : Option 𝒳 → Set (κ → ℂ) := fun o => o.elim (ball w (ε / 2))ᶜ fun X => B ∩ β ⁻¹' closure (X : Set Y)
  have hfc : ∀ o, IsClosed (f o) := by
    rintro (_ | X)
    · exact isOpen_ball.isClosed_compl
    · exact (hβ.mono hBD).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_closure
  have hfu : ⋃ o, f o = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ ball w (ε / 2)
    · have hxB : x ∈ B := ball_subset_closedBall hx
      obtain ⟨X, hX, h_loc_23044⟩ := h_subset_127 x hxB
      exact mem_iUnion.2 ⟨some ⟨X, hX⟩, hxB, subset_closure h_loc_23044⟩
    · exact mem_iUnion.2 ⟨none, hx⟩
  have h_loc_17519 := dense_iUnion_interior_of_closed hfc hfu
  obtain ⟨p, hp1, hp2⟩ := h_loc_17519.inter_open_nonempty (ball w (ε / 2)) isOpen_ball
    ⟨w, mem_ball_self (by linarith)⟩
  obtain ⟨o, hpo⟩ := mem_iUnion.1 hp2
  cases o with
  | none =>
    exfalso
    have := interior_subset hpo
    exact this hp1
  | some X =>
    refine ⟨X, X.2, interior (f (some X)) ∩ ball w (ε / 2), isOpen_interior.inter isOpen_ball, ⟨p, hpo, hp1⟩,
      fun v wed_100 => hBD (ball_subset_closedBall wed_100.2), fun v wed_100 => ?_⟩
    have k := interior_subset wed_100.1
    exact nonvanishing_on_closed_ball_of_frequently X X.2 (β v) (hM v (hBD k.1)) k.2

theorem open_subset_image_criterion {κ Y : Type} [Fintype κ] [TopologicalSpace Y] {D : Set (κ → ℂ)} (hD : IsOpen D)
    (h_loc_1476 : IsPreconnected D) {β : (κ → ℂ) → Y} {X : Set Y} {V : Set (κ → ℂ)} (hV : IsOpen V) (hVn : V.Nonempty)
    (h_loc_10553 : V ⊆ D) (h_le_6203 : ∀ v ∈ V, β v ∈ X)
    (hloc : ∀ w ∈ D, w ∈ closure {u | ∀ᶠ u' in 𝓝 u, β u' ∈ X} → ∀ᶠ u' in 𝓝 w, β u' ∈ X) :
    ∀ w ∈ D, β w ∈ X := by
  set E := {u | ∀ᶠ u' in 𝓝 u, β u' ∈ X} with hE
  have h_loc_22671 : IsOpen E := isOpen_setOf_eventually_nhds
  have h_loc_15241 : V ⊆ E := fun v wed_100 => Filter.mem_of_superset (hV.mem_nhds wed_100) fun u hu => h_le_6203 u hu
  obtain ⟨v, wed_100⟩ := hVn
  have hsub : D ⊆ E := h_loc_1476.subset_of_closure_inter_subset h_loc_22671 ⟨v, h_loc_10553 wed_100, h_loc_15241 wed_100⟩
    (fun w ⟨hw1, exists_norm_reduction⟩ => hloc w exists_norm_reduction hw1)
  intro w hw
  exact (hsub hw).self_of_nhds

theorem analytic_at_tsum_of_summable_bound {κ ι : Type} [Fintype κ] {s : Set (κ → ℂ)} (u : Finset ι) (f : ι → (κ → ℂ) → ℂ)
    (h : ∀ i ∈ u, AnalyticOnNhd ℂ (f i) s) : AnalyticOnNhd ℂ (fun t => ∑ i ∈ u, f i t) s := by
  have e : (fun t => ∑ i ∈ u, f i t) = ∑ i ∈ u, f i := by
    funext t
    simp [Finset.sum_apply]
  rw [e]
  exact Finset.analyticOnNhd_sum u h

theorem analytic_on_nhd_finset_prod {κ ι : Type} [Fintype κ] {s : Set (κ → ℂ)} (u : Finset ι) (f : ι → (κ → ℂ) → ℂ)
    (h : ∀ i ∈ u, AnalyticOnNhd ℂ (f i) s) : AnalyticOnNhd ℂ (fun t => ∏ i ∈ u, f i t) s := by
  have e : (fun t => ∏ i ∈ u, f i t) = ∏ i ∈ u, f i := by
    funext t
    simp [Finset.prod_apply]
  rw [e]
  exact Finset.analyticOnNhd_prod u h

theorem analytic_on_nhd_det {κ : Type} [Fintype κ] {n : ℕ} {s : Set (κ → ℂ)} (M : (κ → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, AnalyticOnNhd ℂ (fun t => M t i j) s) : AnalyticOnNhd ℂ (fun t => (M t).det) s := by
  simp only [Matrix.det_apply]
  have : ∀ σ : Equiv.Perm (Fin n), AnalyticOnNhd ℂ (fun t => Equiv.Perm.sign σ • ∏ i, M t (σ i) i) s := by
    intro σ
    simp only [Units.smul_def, zsmul_eq_mul]
    exact analyticOnNhd_const.mul (analytic_on_nhd_finset_prod _ (fun i t => M t (σ i) i) fun i _ => h (σ i) i)
  exact analytic_at_tsum_of_summable_bound _ (fun σ t => Equiv.Perm.sign σ • ∏ i, M t (σ i) i) fun σ _ => this σ

theorem analytic_on_nhd_matrix_inv_entry {κ : Type} [Fintype κ] {n : ℕ} {s : Set (κ → ℂ)} (M : (κ → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, AnalyticOnNhd ℂ (fun t => M t i j) s) (hd : ∀ t ∈ s, (M t).det ≠ 0) :
    ∀ i j, AnalyticOnNhd ℂ (fun t => (M t)⁻¹ i j) s := by
  intro i j
  have e : ∀ t, (M t)⁻¹ i j = ((M t).det)⁻¹ * (M t).adjugate i j := fun t => by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  simp only [e]
  refine ((analytic_on_nhd_det M h).inv hd).mul ?_
  simp only [Matrix.adjugate_apply]
  apply analytic_on_nhd_det
  intro a b
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact analyticOnNhd_const
  · exact h a b

theorem analytic_on_nhd_matrix_mul_entry {κ : Type} [Fintype κ] {n : ℕ} {s : Set (κ → ℂ)} {l m : Type} [Fintype m]
    (A : (κ → ℂ) → Matrix l m ℂ) (B : (κ → ℂ) → Matrix m (Fin n) ℂ)
    (hA : ∀ i j, AnalyticOnNhd ℂ (fun t => A t i j) s) (hB : ∀ i j, AnalyticOnNhd ℂ (fun t => B t i j) s) :
    ∀ i j, AnalyticOnNhd ℂ (fun t => (A t * B t) i j) s := by
  intro i j
  simp only [Matrix.mul_apply]
  exact analytic_at_tsum_of_summable_bound _ (fun k t => A t i k * B t k j) fun k _ => (hA i k).mul (hB k j)

theorem analytic_linear_map_matrix {κ : Type} [Fintype κ] {n : ℕ} {s : Set (κ → ℂ)} (M : (κ → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, AnalyticOnNhd ℂ (fun t => M t i j) s) (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) :
    AnalyticOnNhd ℂ (fun t => φ (M t)) s := by
  have e : ∀ t, φ (M t) = ∑ i, ∑ j, M t i j * φ (Matrix.single i j 1) := by
    intro t
    conv_lhs => rw [Matrix.matrix_eq_sum_single (M t)]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  simp only [e]
  exact analytic_at_tsum_of_summable_bound _ (fun i t => ∑ j, M t i j * φ (Matrix.single i j 1)) fun i _ =>
    analytic_at_tsum_of_summable_bound _ (fun j t => M t i j * φ (Matrix.single i j 1)) fun j _ => (h i j).mul analyticOnNhd_const

local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B

theorem analytic_matrix_transform {κ : Type} [Fintype κ] {G m : ℕ} {D : Set (κ → ℂ)} (hD : IsOpen D)
    {β : (κ → ℂ) → Matrix (Fin G) (Fin G) ℂ} (hβ : ∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) D)
    (DifferentialGeneratingSystem : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (h_le_5518 : DifferentialGeneratingSystem.det ≠ 0)
    {D' : Set (Fin m → ℂ)} (hD' : IsOpen D') (h0 : (0 : Fin m → ℂ) ∈ D')
    (Φ : (Fin m → ℂ) → Matrix (Fin G) (Fin G) ℂ) (Ξ : Fin m → Matrix (Fin G) (Fin G) ℂ)
    (h_loc_23822 : LinearIndependent ℂ Ξ)
    (log_height_rat_cast_le_1 : ∀ c ∈ D', ∃ k : Matrix (Fin G) (Fin G) ℂ, k.det ≠ 0 ∧
      Matrix.fromRows (Φ c) 1 ⬝ₘ k = DifferentialGeneratingSystem ⬝ₘ Matrix.fromRows 1 (∑ i, c i • Ξ i))
    {w : κ → ℂ} (hw : w ∈ D) (h_loc_3015 : Φ 0 = β w)
    (hacc : w ∈ closure {u | ∀ᶠ u' in 𝓝 u, β u' ∈ Φ '' D'}) :
    ∀ᶠ u in 𝓝 w, β u ∈ Φ '' D' := by
  classical
  set F : (κ → ℂ) → Matrix (Fin G ⊕ Fin G) (Fin G) ℂ := fun u => DifferentialGeneratingSystem⁻¹ ⬝ₘ Matrix.fromRows (β u) 1 with hF
  set P : (κ → ℂ) → Matrix (Fin G) (Fin G) ℂ := fun u => (F u).toRows₁ with hP
  set Q : (κ → ℂ) → Matrix (Fin G) (Fin G) ℂ := fun u => (F u).toRows₂ with hQ
  have h_loc_6463 : IsUnit DifferentialGeneratingSystem.det := isUnit_iff_ne_zero.2 h_le_5518
  have h_loc_6722 : ∀ u, F u = Matrix.fromRows (P u) (Q u) := fun u => (Matrix.fromRows_toRows (F u)).symm
  have key : ∀ u (A k M : Matrix (Fin G) (Fin G) ℂ), β u = A →
      Matrix.fromRows A 1 ⬝ₘ k = DifferentialGeneratingSystem ⬝ₘ Matrix.fromRows 1 M → P u * k = 1 ∧ Q u * k = M := by
    intro u A k M hA e
    have e2 : F u ⬝ₘ k = Matrix.fromRows 1 M := by
      have finite_prime_condition_of_max_valuation_diff : F u ⬝ₘ k = DifferentialGeneratingSystem⁻¹ ⬝ₘ (Matrix.fromRows A 1 ⬝ₘ k) := by
        simp only [hF]
        rw [hA]
        exact Matrix.mul_assoc _ _ _
      rw [finite_prime_condition_of_max_valuation_diff, e, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h_loc_6463, Matrix.one_mul]
    rw [h_loc_6722, Matrix.fromRows_mul] at e2
    exact ⟨by simpa using congrArg Matrix.toRows₁ e2, by simpa using congrArg Matrix.toRows₂ e2⟩
  obtain ⟨com_109, -, matrix_comparison_of_local_data⟩ := log_height_rat_cast_le_1 0 h0
  have h_le_331 : Matrix.fromRows (Φ 0) 1 ⬝ₘ com_109 = DifferentialGeneratingSystem ⬝ₘ Matrix.fromRows 1 0 := by simpa using matrix_comparison_of_local_data
  obtain ⟨h_loc_2631, h_mem_1677⟩ := key w (Φ 0) com_109 0 h_loc_3015.symm h_le_331
  have h_ne_zero_1169 : (P w).det ≠ 0 := by
    have := congrArg Matrix.det h_loc_2631
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  have hFa : ∀ i j, AnalyticOnNhd ℂ (fun u => F u i j) D := by
    intro i j
    simp only [hF, Matrix.mul_apply]
    refine analytic_at_tsum_of_summable_bound _ (fun k u => DifferentialGeneratingSystem⁻¹ i k * Matrix.fromRows (β u) 1 k j) fun k _ => analyticOnNhd_const.mul ?_
    cases k with
    | inl k => simpa using hβ k j
    | inr k => simp only [Matrix.fromRows_apply_inr]; exact analyticOnNhd_const
  have hPa : ∀ i j, AnalyticOnNhd ℂ (fun u => P u i j) D := fun i j => hFa (Sum.inl i) j
  have hQa : ∀ i j, AnalyticOnNhd ℂ (fun u => Q u i j) D := fun i j => hFa (Sum.inr i) j
  have h_cont_137 : ContinuousAt (fun u => (P u).det) w := (analytic_on_nhd_det P hPa w hw).continuousAt
  obtain ⟨δ, hδ, hBD, h_le_8079⟩ : ∃ δ > 0, Metric.ball w δ ⊆ D ∧ ∀ u ∈ Metric.ball w δ, (P u).det ≠ 0 := by
    have h1 : ∀ᶠ u in 𝓝 w, (P u).det ≠ 0 := h_cont_137.eventually_ne h_ne_zero_1169
    have h2 : ∀ᶠ u in 𝓝 w, u ∈ D := hD.mem_nhds hw
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
    exact ⟨δ, hδ, fun u hu => (hb u hu).2, fun u hu => (hb u hu).1⟩
  set B := Metric.ball w δ with hB
  have h_loc_11160 : ∀ i j, AnalyticOnNhd ℂ (fun u => (P u)⁻¹ i j) B :=
    analytic_on_nhd_matrix_inv_entry P (fun i j => (hPa i j).mono hBD) h_le_8079
  set ConvexEquivariantParametrization : (κ → ℂ) → Matrix (Fin G) (Fin G) ℂ := fun u => Q u * (P u)⁻¹ with h_measurable_43
  have h_le_2568 : ∀ i j, AnalyticOnNhd ℂ (fun u => ConvexEquivariantParametrization u i j) B :=
    analytic_on_nhd_matrix_mul_entry Q (fun u => (P u)⁻¹) (fun i j => (hQa i j).mono hBD) h_loc_11160
  set L : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin G) (Fin G) ℂ := Fintype.linearCombination ℂ Ξ with h_loc_13903
  have hL : ∀ c, L c = ∑ i, c i • Ξ i := fun c => Fintype.linearCombination_apply ℂ Ξ c
  have h_inj_4 : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    rw [hL] at hc
    funext i
    exact Fintype.linearIndependent_iff.1 h_loc_23822 c hc i
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective L h_inj_4
  have h_mem_518 : ∀ c, π (L c) = c := fun c => by simpa using LinearMap.congr_fun hπ c
  have mem : ∀ u ∈ B, β u ∈ Φ '' D' → L (π (ConvexEquivariantParametrization u)) = ConvexEquivariantParametrization u := by
    rintro u - ⟨c, hc, h_cont_19⟩
    obtain ⟨k, -, hk⟩ := log_height_rat_cast_le_1 c hc
    obtain ⟨h1, h2⟩ := key u (Φ c) k (∑ i, c i • Ξ i) h_cont_19.symm hk
    have hk' : (P u)⁻¹ = k := Matrix.inv_eq_right_inv h1
    have e : ConvexEquivariantParametrization u = L c := by
      simp only [h_measurable_43]
      rw [hk', h2, hL]
    rw [e, h_mem_518]
  obtain ⟨z0, h_arg_7961, h_arg_1010⟩ : (B ∩ {u | ∀ᶠ u' in 𝓝 u, β u' ∈ Φ '' D'}).Nonempty :=
    mem_closure_iff.1 hacc B Metric.isOpen_ball (Metric.mem_ball_self hδ)
  have hH : ∀ u ∈ B, L (π (ConvexEquivariantParametrization u)) = ConvexEquivariantParametrization u := by
    intro u hu
    ext i j
    let φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M => (M - L (π M)) i j
        map_add' := by intro x y; simp only [map_add, Matrix.sub_apply, Matrix.add_apply]; ring
        map_smul' := by intro c x; simp only [map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
    have han : AnalyticOnNhd ℂ (fun u => φ (ConvexEquivariantParametrization u)) B := analytic_linear_map_matrix ConvexEquivariantParametrization h_le_2568 φ
    have house_zero_2 : (fun u => φ (ConvexEquivariantParametrization u)) =ᶠ[𝓝 z0] 0 := by
      have h2 : ∀ᶠ u in 𝓝 z0, u ∈ B := Metric.isOpen_ball.mem_nhds h_arg_7961
      filter_upwards [h_arg_1010, h2] with u hu1 hu2
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, mem u hu2 hu1, sub_self, Matrix.zero_apply]
    have k := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball w δ).isPreconnected h_arg_7961 house_zero_2 hu
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Matrix.sub_apply] at k
    exact (sub_eq_zero.1 k).symm
  set cf : (κ → ℂ) → (Fin m → ℂ) := fun u => π (ConvexEquivariantParametrization u) with hcf
  have h_loc_2234 : ConvexEquivariantParametrization w = 0 := by
    simp only [h_measurable_43]
    rw [Matrix.inv_eq_right_inv h_loc_2631, h_mem_1677]
  have h_loc_8932 : cf w = 0 := by simp only [hcf, h_loc_2234, map_zero]
  have hco_100 : ContinuousAt ConvexEquivariantParametrization w :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (h_le_2568 i j w (Metric.mem_ball_self hδ)).continuousAt
  have hcc : ContinuousAt cf w := (LinearMap.continuous_of_finiteDimensional π).continuousAt.comp hco_100
  have exi_115 : ∀ᶠ u in 𝓝 w, cf u ∈ D' := hcc.preimage_mem_nhds (by rw [h_loc_8932]; exact hD'.mem_nhds h0)
  filter_upwards [exi_115, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with u hu1 hu2
  refine ⟨cf u, hu1, ?_⟩
  obtain ⟨k', -, hk'⟩ := log_height_rat_cast_le_1 (cf u) hu1
  have e1 : ∑ i, cf u i • Ξ i = ConvexEquivariantParametrization u := by rw [← hL]; exact hH u hu2
  rw [e1] at hk'
  have h_loc_14659 : IsUnit (P u).det := isUnit_iff_ne_zero.2 (h_le_8079 u hu2)
  have spe_100 : Matrix.fromRows 1 (ConvexEquivariantParametrization u) = F u ⬝ₘ (P u)⁻¹ := by
    rw [h_loc_6722, Matrix.fromRows_mul, Matrix.mul_nonsing_inv _ h_loc_14659]
  have e2 : DifferentialGeneratingSystem ⬝ₘ Matrix.fromRows 1 (ConvexEquivariantParametrization u) = Matrix.fromRows (β u) 1 ⬝ₘ (P u)⁻¹ := by
    rw [spe_100]
    have integral_polynomial_hypothesis_of_aux_conditions : F u ⬝ₘ (P u)⁻¹ = DifferentialGeneratingSystem⁻¹ ⬝ₘ (Matrix.fromRows (β u) 1 ⬝ₘ (P u)⁻¹) := by
      simp only [hF]
      exact Matrix.mul_assoc _ _ _
    rw [integral_polynomial_hypothesis_of_aux_conditions, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h_loc_6463, Matrix.one_mul]
  rw [e2] at hk'
  have blm_100 : k' = (P u)⁻¹ := by simpa using congrArg Matrix.toRows₂ hk'
  have evr_100 : Φ (cf u) * k' = β u * (P u)⁻¹ := by simpa using congrArg Matrix.toRows₁ hk'
  rw [blm_100] at evr_100
  have := congrArg (· * P u) evr_100
  simpa [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h_loc_14659] using this

end is_admissible_matrix.CountableFibers
