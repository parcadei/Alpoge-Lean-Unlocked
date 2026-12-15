import Mathlib
import P.ExistsSectionDerivativeMatrix_M13195

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.B.AnalyticDifferentiability_1

open scoped Topology
open Filter Module

noncomputable section

theorem exists_independent_subfamily_3 {ι V : Type} [Finite ι] [AddCommGroup V] [Module ℂ V]
    (v : ι → V) (n : ℕ) (hn : n ≤ finrank ℂ (Submodule.span ℂ (Set.range v))) :
    ∃ e : Fin n → ι, LinearIndependent ℂ (v ∘ e) := by
  obtain ⟨κ, a, ha, commuting_matrix_polynomial_relation, hli⟩ := exists_linearIndependent' ℂ v
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : finrank ℂ (Submodule.span ℂ (Set.range (v ∘ a))) = Fintype.card κ :=
    finrank_span_eq_card hli
  rw [commuting_matrix_polynomial_relation] at hcard
  have hle : n ≤ Fintype.card κ := hcard ▸ hn
  let emb : Fin n ↪ κ := (Fin.castLEEmb hle).trans (Fintype.equivFin κ).symm.toEmbedding
  exact ⟨a ∘ emb, hli.comp emb emb.injective⟩

theorem independent_evaluation_criterion {R D : Type} [Fintype R] [Fintype D] (A : Matrix R D ℂ) (n : ℕ)
    (hn : n ≤ A.rank) : ∃ (e₁ : Fin n → R) (e₂ : Fin n → D), (A.submatrix e₁ e₂).det ≠ 0 := by
  rw [Matrix.rank_eq_finrank_span_cols] at hn
  obtain ⟨e₂, he₂⟩ := exists_independent_subfamily_3 A.col n hn
  let B : Matrix R (Fin n) ℂ := A.submatrix id e₂
  have hBc : LinearIndependent ℂ B.transpose.row := he₂
  have hBt : B.transpose.rank = n := by rw [hBc.rank_matrix, Fintype.card_fin]
  have h_subset_119 : n ≤ finrank ℂ (Submodule.span ℂ (Set.range B.row)) := by
    rw [← Matrix.rank_eq_finrank_span_row, ← Matrix.rank_transpose, hBt]
  obtain ⟨e₁, he₁⟩ := exists_independent_subfamily_3 B.row n h_subset_119
  have hC : LinearIndependent ℂ (A.submatrix e₁ e₂).row := he₁
  have hu : IsUnit (A.submatrix e₁ e₂) := Matrix.linearIndependent_rows_iff_isUnit.mp hC
  exact ⟨e₁, e₂, ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero⟩

theorem le_rank_of_minor_det_ne_zero {R D : Type} [Fintype R] [Fintype D] (A : Matrix R D ℂ) (n : ℕ)
    (e₁ : Fin n → R) (e₂ : Fin n → D) (h : (A.submatrix e₁ e₂).det ≠ 0) : n ≤ A.rank := by
  have hu : IsUnit (A.submatrix e₁ e₂) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  have h1 := Matrix.rank_of_isUnit _ hu
  rw [Fintype.card_fin] at h1
  exact h1 ▸ Matrix.rank_submatrix_le A e₁ e₂

theorem derivative_range_rank {D R : Type} [Fintype D] [Fintype R] [DecidableEq D]
    (h : (D → ℂ) → (R → ℂ)) (x : D → ℂ) :
    (AnalyticFieldExtensions_1.B.exists_section_derivative_matrix h x).rank = finrank ℂ (LinearMap.range
      ((fderiv ℂ h x : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))) := by
  have e : (AnalyticFieldExtensions_1.B.exists_section_derivative_matrix h x).mulVecLin =
      ((fderiv ℂ h x : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ)) := by
    apply LinearMap.ext; intro v
    simp only [AnalyticFieldExtensions_1.B.exists_section_derivative_matrix, Matrix.mulVecLin_apply, LinearMap.toMatrix'_mulVec]
  rw [Matrix.rank, e]

theorem linear_map_product_range_bound {V K F X : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup K] [Module ℂ K] [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup X] [Module ℂ X]
    (G : V × K →ₗ[ℂ] F) (A : X →ₗ[ℂ] F) (B : V × K →ₗ[ℂ] X) (hG : G = A.comp B)
    (p : F →ₗ[ℂ] V) (hp : p.comp G = LinearMap.fst ℂ V K)
    (hA : finrank ℂ (LinearMap.range A) ≤ finrank ℂ V) (e : K) : G (0, e) = 0 := by
  by_contra hz
  let S : V × ℂ →ₗ[ℂ] F :=
    G.comp (LinearMap.prodMap LinearMap.id (LinearMap.toSpanSingleton ℂ K e))
  have hS : ∀ u c, S (u, c) = G (u, c • e) := fun u c => rfl
  have h_loc_3522 : ∀ x, p (G x) = x.1 := fun x => LinearMap.congr_fun hp x
  have hinj : Function.Injective S := by
    refine (injective_iff_map_eq_zero S).mpr ?_
    rintro ⟨u, c⟩ huc
    have hu0 : p (S (u, c)) = u := h_loc_3522 (u, c • e)
    rw [huc, map_zero] at hu0
    subst hu0
    have hc : c • G (0, e) = 0 := by
      rw [← map_smul, Prod.smul_mk, smul_zero]; exact huc
    rcases smul_eq_zero.mp hc with hc | hc
    · simp [hc]
    · exact absurd hc hz
  have h1 : finrank ℂ (LinearMap.range S) = finrank ℂ V + 1 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_self]
  have h2 : LinearMap.range S ≤ LinearMap.range A := by
    refine (LinearMap.range_comp_le_range _ _).trans ?_
    rw [hG]; exact LinearMap.range_comp_le_range B A
  have h3 := Submodule.finrank_mono h2
  omega

theorem finrank_derivative_range_le {D R : Type} [Fintype D] [Fintype R] (h : (D → ℂ) → (R → ℂ))
    (hcd : ContDiffAt ℂ 1 h 0)
    (hrank : ∀ᶠ x in 𝓝 (0 : D → ℂ),
      finrank ℂ (LinearMap.range ((fderiv ℂ h x : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ)))
        ≤ finrank ℂ (LinearMap.range
          ((fderiv ℂ h 0 : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))))
    (hlt : finrank ℂ (LinearMap.range
      ((fderiv ℂ h 0 : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))) < Fintype.card D) :
    ∃ γ : ℂ → (D → ℂ), γ 0 = 0 ∧ AnalyticAt ℂ γ 0 ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), h (γ w) = h 0 := by
  classical
  set L : (D → ℂ) →L[ℂ] (R → ℂ) := fderiv ℂ h 0 with hL
  set V : Submodule ℂ (R → ℂ) := LinearMap.range (L : (D → ℂ) →ₗ[ℂ] (R → ℂ)) with hV
  set K : Submodule ℂ (D → ℂ) := LinearMap.ker (L : (D → ℂ) →ₗ[ℂ] (R → ℂ)) with hK
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  obtain ⟨W', hKW⟩ := Submodule.exists_isCompl K
  let p : (R → ℂ) →L[ℂ] V :=
    LinearMap.toContinuousLinearMap (Submodule.projectionOnto V W hVW)
  let q : (D → ℂ) →L[ℂ] K :=
    LinearMap.toContinuousLinearMap (Submodule.projectionOnto K W' hKW)
  have hpV : ∀ v : V, p v = v := fun v => Submodule.projectionOnto_apply_left hVW v
  have h_loc_11889 : ∀ v : K, q v = v := fun v => Submodule.projectionOnto_apply_left hKW v
  have hdiff : HasFDerivAt h L 0 := (hcd.differentiableAt one_ne_zero).hasFDerivAt
  let φ : (D → ℂ) → V × K := fun x => (p (h x), q x)
  let T : (D → ℂ) →L[ℂ] V × K := (p.comp L).prod q
  have h_inj_39 : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun x hx => ?_
    have h1 : p (L x) = 0 := congrArg Prod.fst hx
    have h2 : q x = 0 := congrArg Prod.snd hx
    have h_le_2899 : L x = 0 := by
      have e1 := hpV ⟨L x, LinearMap.mem_range_self _ x⟩
      rw [show ((⟨L x, LinearMap.mem_range_self _ x⟩ : V) : R → ℂ) = L x from rfl, h1] at e1
      have e2 := congrArg Subtype.val e1
      simpa using e2.symm
    have hxK : x ∈ K := LinearMap.mem_ker.mpr h_le_2899
    have spe_100 := h_loc_11889 ⟨x, hxK⟩
    rw [show ((⟨x, hxK⟩ : K) : D → ℂ) = x from rfl, h2] at spe_100
    have finite_prime_condition_of_max_valuation_diff := congrArg Subtype.val spe_100
    simpa using finite_prime_condition_of_max_valuation_diff.symm
  have hdim : finrank ℂ (D → ℂ) = finrank ℂ (V × K) := by
    rw [Module.finrank_prod]
    exact (LinearMap.finrank_range_add_finrank_ker (L : (D → ℂ) →ₗ[ℂ] (R → ℂ))).symm
  have h_surj_10 : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (T : (D → ℂ) →ₗ[ℂ] V × K))).mp h_inj_39
  let ZeroSeparation : (D → ℂ) ≃L[ℂ] V × K :=
    (LinearEquiv.ofBijective (T : (D → ℂ) →ₗ[ℂ] V × K) ⟨h_inj_39, h_surj_10⟩).toContinuousLinearEquiv
  have h_loc_17865 : (ZeroSeparation : (D → ℂ) →L[ℂ] V × K) = T := ContinuousLinearMap.ext fun x => rfl
  have h_diff_31 : HasFDerivAt φ (ZeroSeparation : (D → ℂ) →L[ℂ] V × K) 0 := by
    rw [h_loc_17865]; exact (p.hasFDerivAt.comp 0 hdiff).prodMk q.hasFDerivAt
  have hφc : ContDiffAt ℂ 1 φ 0 :=
    (p.contDiff.contDiffAt.comp 0 hcd).prodMk q.contDiff.contDiffAt
  have hn : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  set ψ := hφc.localInverse h_diff_31 hn with h_loc_18013
  have h_loc_9247 : ContDiffAt ℂ 1 ψ (φ 0) := hφc.to_localInverse h_diff_31 hn
  have h_ne_zero_999 : ψ (φ 0) = 0 := hφc.localInverse_apply_image h_diff_31 hn
  have hri : ∀ᶠ y in 𝓝 (φ 0), φ (ψ y) = y :=
    (hφc.hasStrictFDerivAt' h_diff_31 hn).eventually_right_inverse
  have h_loc_2904 : HasFDerivAt ψ (ZeroSeparation.symm : V × K →L[ℂ] (D → ℂ)) (φ 0) :=
    (hφc.hasStrictFDerivAt' h_diff_31 hn).to_localInverse.hasFDerivAt
  have h_loc_792 : Tendsto ψ (𝓝 (φ 0)) (𝓝 0) := by
    have := h_loc_9247.continuousAt.tendsto
    rwa [h_ne_zero_999] at this
  have h_le_545 : ∀ᶠ x in 𝓝 (0 : D → ℂ), DifferentiableAt ℂ h x :=
    (hcd.eventually (by simp)).mono fun x hx => hx.differentiableAt one_ne_zero
  have h_diff_69 : ∀ᶠ y in 𝓝 (φ 0), DifferentiableAt ℂ ψ y :=
    (h_loc_9247.eventually (by simp)).mono fun y hy => hy.differentiableAt one_ne_zero
  have hlo_168 : ∀ᶠ y in 𝓝 (φ 0), DifferentiableAt ℂ ψ y ∧ DifferentiableAt ℂ h (ψ y) ∧
      finrank ℂ (LinearMap.range
        ((fderiv ℂ h (ψ y) : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))) ≤ finrank ℂ V ∧
      ∀ᶠ y' in 𝓝 y, φ (ψ y') = y' :=
    h_diff_69.and ((h_loc_792.eventually h_le_545).and ((h_loc_792.eventually hrank).and hri.eventually_nhds))
  have house_zero_2 : ∀ᶠ y in 𝓝 (φ 0), ∀ e : K,
      fderiv ℂ (fun y' => h (ψ y')) y ((0 : V), e) = 0 := by
    filter_upwards [hlo_168] with y hy e
    obtain ⟨h_loc_18787, hhy, h_loc_23522, h_arg_5489⟩ := hy
    have hg : HasFDerivAt (fun y' => h (ψ y')) ((fderiv ℂ h (ψ y)).comp (fderiv ℂ ψ y)) y :=
      hhy.hasFDerivAt.comp y h_loc_18787.hasFDerivAt
    have h1 : HasFDerivAt (fun y' => p (h (ψ y')))
        (p.comp ((fderiv ℂ h (ψ y)).comp (fderiv ℂ ψ y))) y :=
      p.hasFDerivAt.comp y hg
    have h2 : HasFDerivAt (fun y' => p (h (ψ y'))) (ContinuousLinearMap.fst ℂ V K) y :=
      hasFDerivAt_fst.congr_of_eventuallyEq (h_arg_5489.mono fun y' hy' => congrArg Prod.fst hy')
    have h12 := h1.unique h2
    rw [hg.fderiv]
    exact linear_map_product_range_bound
      (((fderiv ℂ h (ψ y)).comp (fderiv ℂ ψ y) : V × K →L[ℂ] (R → ℂ)) : V × K →ₗ[ℂ] (R → ℂ))
      ((fderiv ℂ h (ψ y) : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))
      ((fderiv ℂ ψ y : V × K →L[ℂ] (D → ℂ)) : V × K →ₗ[ℂ] (D → ℂ)) rfl
      (p : (R → ℂ) →ₗ[ℂ] V) (LinearMap.ext fun x => DFunLike.congr_fun h12 x) h_loc_23522 e
  obtain ⟨e, he⟩ : ∃ e : K, e ≠ 0 := by
    have h_loc_13761 : 0 < finrank ℂ K := by
      have h7 : finrank ℂ V + finrank ℂ K = finrank ℂ (D → ℂ) :=
        LinearMap.finrank_range_add_finrank_ker (L : (D → ℂ) →ₗ[ℂ] (R → ℂ))
      rw [Module.finrank_fintype_fun_eq_card] at h7
      omega
    exact Module.finrank_pos_iff_exists_ne_zero.mp h_loc_13761
  let ℓ : ℂ → V × K := fun w => φ 0 + w • ((0 : V), e)
  have h_loc_20164 : ∀ w, HasDerivAt ℓ ((0 : V), e) w := fun w => by
    have h_loc_9582 := ((hasDerivAt_id w).smul_const ((0 : V), e)).const_add (φ 0)
    simp only [one_smul] at h_loc_9582
    exact h_loc_9582
  have h_ne_zero_134 : ℓ 0 = φ 0 := by simp [ℓ]
  have h_loc_22497 : Tendsto ℓ (𝓝 0) (𝓝 (φ 0)) := by
    have hc : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
    have h_loc_102 := hc.tendsto 0
    rw [h_ne_zero_134] at h_loc_102
    exact h_loc_102
  refine ⟨fun w => ψ (ℓ w), ?_, ?_, ?_, ?_⟩
  · show ψ (ℓ 0) = 0
    rw [h_ne_zero_134, h_ne_zero_999]
  · apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [h_loc_22497.eventually h_diff_69] with w hw
    exact hw.comp w (h_loc_20164 w).differentiableAt
  · have h_loc_11601 : HasFDerivAt ψ (ZeroSeparation.symm : V × K →L[ℂ] (D → ℂ)) (ℓ 0) := by
      rw [h_ne_zero_134]; exact h_loc_2904
    have hd : HasDerivAt (fun w => ψ (ℓ w)) (ZeroSeparation.symm ((0 : V), e)) 0 :=
      h_loc_11601.comp_hasDerivAt (0 : ℂ) (h_loc_20164 0)
    rw [hd.deriv]
    intro h0
    apply he
    have h5 := congrArg ZeroSeparation h0
    simp at h5
    exact h5
  · have hG : ∀ᶠ w in 𝓝 (0 : ℂ), HasDerivAt (fun w => h (ψ (ℓ w))) 0 w := by
      filter_upwards [h_loc_22497.eventually (hlo_168.and house_zero_2)] with w hw
      obtain ⟨⟨h_loc_18787, hhy, -, -⟩, hz⟩ := hw
      have hg : HasFDerivAt (fun y' => h (ψ y')) (fderiv ℂ (fun y' => h (ψ y')) (ℓ w)) (ℓ w) :=
        (hhy.comp (ℓ w) h_loc_18787).hasFDerivAt
      have abv_100 := hg.comp_hasDerivAt w (h_loc_20164 w)
      rw [hz e] at abv_100
      exact abv_100
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hG
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with w hw
    have hconst : h (ψ (ℓ w)) = h (ψ (ℓ 0)) :=
      (convex_ball (0 : ℂ) ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
        (f := fun w => h (ψ (ℓ w)))
        (fun z hz => (hball z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hz, (hball z hz).hasFDerivAt.fderiv]
          simp)
        hw (Metric.mem_ball_self hε)
    rw [hconst, h_ne_zero_134, h_ne_zero_999]

theorem analytic_finite_family_extension : AnalyticFieldExtensions_1.B.analytic_evaluation_condition := by
  intro D R _ _ _ h hcd stable_subspace_of_commuting_span hrk
  classical
  have house_zero_2 : ∀ (e₁ : Fin ((AnalyticFieldExtensions_1.B.exists_section_derivative_matrix h 0).rank + 1) → R)
      (e₂ : Fin ((AnalyticFieldExtensions_1.B.exists_section_derivative_matrix h 0).rank + 1) → D),
      ((AnalyticFieldExtensions_1.B.exists_section_derivative_matrix h 0).submatrix e₁ e₂).det = 0 := by
    intro e₁ e₂
    by_contra eva_108
    have := le_rank_of_minor_det_ne_zero _ _ e₁ e₂ eva_108
    omega
  have exi_115 : ∀ᶠ x in 𝓝 (0 : D → ℂ), ∀ (e₁ : Fin ((AnalyticFieldExtensions_1.B.exists_section_derivative_matrix h 0).rank + 1) → R)
      (e₂ : Fin ((AnalyticFieldExtensions_1.B.exists_section_derivative_matrix h 0).rank + 1) → D),
      ((AnalyticFieldExtensions_1.B.exists_section_derivative_matrix h x).submatrix e₁ e₂).det = 0 := by
    rw [eventually_all]; intro e₁
    rw [eventually_all]; intro e₂
    exact stable_subspace_of_commuting_span _ e₁ e₂ (house_zero_2 e₁ e₂)
  have hrank : ∀ᶠ x in 𝓝 (0 : D → ℂ), (AnalyticFieldExtensions_1.B.exists_section_derivative_matrix h x).rank ≤ (AnalyticFieldExtensions_1.B.exists_section_derivative_matrix h 0).rank := by
    filter_upwards [exi_115] with x hx
    by_contra hlt
    push Not at hlt
    obtain ⟨e₁, e₂, eva_108⟩ := independent_evaluation_criterion (AnalyticFieldExtensions_1.B.exists_section_derivative_matrix h x) _ (Nat.succ_le_of_lt hlt)
    exact eva_108 (hx e₁ e₂)
  simp only [derivative_range_rank] at hrank hrk
  exact finrank_derivative_range_le h hcd hrank hrk

end

end AnalyticFieldExtensions_1.B.AnalyticDifferentiability_1
