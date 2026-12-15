import Mathlib
import P.PeriodUniformization_M39459
import P.TraceQuadraticNonnegAndEqZero_M19825
import P.TrdegOfIndependentCoordinatePolynomial_M92900
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms

theorem analytic_continuation_condition_holds_2 : analytic_continuity_of_differential_subfield := by
  intro analytic_continuity_13 G d e _ _ h S Γ hc hconn φ han hz p hp
  obtain ⟨r, hr, 𝓑, -, hB, hs⟩ := hc.loc p.1 (hc.mem p hp).1
  obtain ⟨-, -, σ, hσ, -⟩ := hs p hp (mem_ball_self hr)
  obtain ⟨h1, h2⟩ := hB σ hσ
  have hd : ∀ w ∈ ball p.1 r, DifferentiableAt ℝ (fun y => φ (y, σ y)) w := fun w hw =>
    (AnalyticAt.comp (f := fun y => (y, σ y)) (han _ (h2 w hw))
      (analyticAt_id.prod (h1 w hw).restrictScalars)).differentiableAt
  have h0 : Set.EqOn (fderiv ℝ fun y => φ (y, σ y)) 0 (ball p.1 r) := fun w hw => ContinuousLinearMap.ext fun z => by
    have hl : AnalyticAt ℂ (fun t : ℂ => w + t • z) 0 := by fun_prop
    have e0 : w + (0 : ℂ) • z = w := by simp
    have hw' : w + (0 : ℂ) • z ∈ ball p.1 r := by rwa [e0]
    have h3 := hz (fun t => (w + t • z, σ (w + t • z))) (hl.prod (AnalyticAt.comp_of_eq (h1 w hw) hl e0))
      ((hl.continuousAt.eventually (isOpen_ball.mem_nhds hw')).mono fun t ht => h2 _ ht)
    have h4 : HasFDerivAt (fun t : ℂ => w + t • z) (((ContinuousLinearMap.id ℂ ℂ).smulRight z).restrictScalars ℝ) 0 :=
      (((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).smul_const z).const_add w).restrictScalars ℝ
    have h5 := (HasFDerivAt.comp (f := fun t : ℂ => w + t • z) 0 (hd _ hw').hasFDerivAt h4).fderiv
    rw [show (fun t : ℂ => φ (w + t • z, σ (w + t • z))) = (fun y => φ (y, σ y)) ∘ fun t : ℂ => w + t • z from rfl,
      h5] at h3
    simpa using h3
  have key := analytic_continuity_13 G d e h S Γ hc hconn (fun q => ((φ q - φ (p.1, σ p.1) : ℝ) : ℂ))
    (fun q hq => (ofRealCLM.analyticAt _).comp ((han q hq).sub analyticAt_const))
    ⟨p.1, σ, (h1 _ (mem_ball_self hr)).continuousAt, Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw =>
      ⟨h2 w hw, by
        rw [isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
          (fun w hw => (hd w hw).differentiableWithinAt) h0 hw (mem_ball_self hr), sub_self, ofReal_zero]⟩⟩
  intro q hq
  rw [sub_eq_zero.1 (ofReal_eq_zero.1 (key p hp)), sub_eq_zero.1 (ofReal_eq_zero.1 (key q hq))]

section
variable {E E' m n m' n' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']

theorem matrix_analytic_comp_singleton {f : E → Matrix m n ℝ} {s : Set E} (hf : matrix_analytic_on ℝ f s) {β : E' → E} {u : E'} (hβ : AnalyticAt ℂ β u)
    (hu : β u ∈ s) : matrix_analytic_on ℝ (fun t => f (β t)) {u} := fun i j _ hx =>
  hx ▸ AnalyticAt.comp (f := β) (hf i j _ hu) hβ.restrictScalars

theorem matrix_derivative_comp {f : E → Matrix m n ℝ} {s : Set E} (hf : matrix_analytic_on ℝ f s) {β : ℂ → E} {u : ℂ} (hβ : AnalyticAt ℂ β u)
    (hu : β u ∈ s) (w : ℂ) : matrix_directional_derivative ℝ (fun t => f (β t)) u w = matrix_directional_derivative ℝ f (β u) (fderiv ℂ β u w) ∧
      matrix_directional_derivative ℝ (fun t => f (β t)) u (I * w) = matrix_directional_derivative ℝ f (β u) (I • fderiv ℂ β u w) := by
  have h := fun w => directional_derivative_comp_1 (fun i j => (hf i j _ hu).differentiableAt) (hβ.differentiableAt.restrictScalars ℝ) w
  rw [hβ.differentiableAt.fderiv_restrictScalars ℝ] at h
  exact ⟨h w, by rw [← map_smul]; exact h _⟩

theorem directional_deriv_linear_comp [Fintype m] [Fintype n] (T : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) {f : E → Matrix m n ℝ} {s : Set E}
    (hf : matrix_analytic_on ℝ f s) : matrix_analytic_on ℝ (fun x => T (f x)) s ∧ ∀ x ∈ s, ∀ w, matrix_directional_derivative ℝ (fun x => T (f x)) x w = T (matrix_directional_derivative ℝ f x w) :=
  ⟨fun i j x hx => analytic_linear_map_matrix ((entryLinearMap ℝ ℝ i j).comp T) fun a b => hf a b x hx, fun x hx w => by
    ext i j
    exact fderiv_matrix_linear_form ((entryLinearMap ℝ ℝ i j).comp T) (fun a b => (hf a b x hx).differentiableAt) w⟩
end

theorem analytic_at_projection {G g : ℕ} {d e : Type} [Fintype d] [Fintype e] {S : Set (conjugate_point_condition G d e)} {Γ : Subgroup (GermExpressionBound G)}
    (X : EquivariantAnalyticProjection S Γ g) {q : conjugate_point_condition G d e} (hq : q ∈ S) : AnalyticAt ℂ (fun q : conjugate_point_condition G d e => X.pr q.2.1) q :=
  AnalyticAt.comp (f := fun q : conjugate_point_condition G d e => q.2.1) (X.ana_103 q hq).1 (analyticAt_fst.comp analyticAt_snd)

theorem analytic_continuity_22 : relation_witness_locus_of_continuation := by
  intro u1 _ tensor_valuation_bound norm_continuity_condition scaled_product_le_scaled_sq derivation_eq_on_transcendence_basis G d e _ _ h S Γ hc hconn g X p _ _ R K hK
  let Λ : Submodule ℤ (p → ℤ) := (K.restrictScalars ℤ).comap ((Int.castAddHom ℚ).toIntLinearMap.compLeft p)
  have hΛ : ∀ b, b ∈ Λ ↔ (fun i => (b i : ℚ)) ∈ K := fun _ => Iff.rfl
  have hst : ∀ γ : Γ, ∀ b ∈ Λ, R.ρ (X.π γ) *ᵥ b ∈ Λ := fun γ b hb => by
    rw [hΛ]
    convert hK γ _ ((hΛ b).1 hb) using 1
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨r, B, hB, hinj, hC⟩ := norm_continuity_condition p Λ
  set B' := B.map (Int.cast : ℤ → ℝ) with hB'
  have hcol : ∀ j, (fun i => B i j) ∈ Λ := fun j => (hB _).2 ⟨Pi.single j 1, by rw [mulVec_single_one]; rfl⟩
  have h_mem_236 : ∀ b ∈ Λ, (fun i => (b i : ℝ)) ∈ LinearMap.range B'.mulVecLin := fun b hb => by
    obtain ⟨k, rfl⟩ := (hB b).1 hb
    refine ⟨fun j => (k j : ℝ), funext fun i => ?_⟩
    simp [hB', mulVec, dotProduct]
  have commuting_matrix_polynomial_relation : Submodule.span ℝ ((fun (x : p → ℚ) i => (x i : ℝ)) '' (K : Set (p → ℚ))) =
      LinearMap.range B'.mulVecLin := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨⟨n, hn⟩, h1⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
      choose b hb using h1
      have hb' : ∀ i, (b i : ℚ) = n * x i := fun i => by simpa using hb i
      have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hn)
      have := (LinearMap.range B'.mulVecLin).smul_mem (n : ℝ)⁻¹
        (h_mem_236 b ((hΛ b).2 (by rw [funext hb']; exact K.smul_mem (n : ℚ) hx)))
      refine Set.mem_of_eq_of_mem (funext fun i => ?_) this
      have h2 : (b i : ℝ) = n * x i := by exact_mod_cast hb' i
      simp [h2, hn']
    · rw [range_mulVecLin]
      refine Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨_, (hΛ _).1 (hcol j), funext fun i => by simp [hB']⟩
  let L : Submodule ℝ (upper_half_plane_relation g ℝ) := (LinearMap.range (mulLeftLinearMap (Fin r) ℝ B')).comap
    ((mulRightLinearMap p ℝ B').comp R.mal_100)
  have hL : ∀ q ∈ S, ∀ q' ∈ S, lift_paired_indices (X.pr q.2.1) - lift_paired_indices (X.pr q'.2.1) ∈ L := fun q hq q' hq' => by
    choose c hc' using fun j => Submodule.span_le.2 (Set.image_subset_iff.2 h_mem_236)
      (scaled_product_le_scaled_sq G d e h S Γ hc hconn g X p R Λ hst q hq q' hq' _ (hcol j))
    exact ⟨of fun k j => c j k, by ext i j; exact congrFun (hc' j) i⟩
  have aH : matrix_analytic_on ℝ (fun v => blo_100 R.Hp (lift_paired_indices v)) (weight_submonoid g) := fun i j v wed_100 =>
    AnalyticAt.aeval_mvPolynomial (f := fun v (x : coordinate_linear_map_2 g × coordinate_linear_map_2 g) => lift_paired_indices v x.1 x.2)
      (fun x => (tensor_valuation_bound g).2.1 x.1 x.2 v wed_100) (R.Hp i j)
  let M : invariant_forms_submodule g → Matrix (Fin r) p ℝ := fun v => B'ᵀ * blo_100 R.Hp (lift_paired_indices v)
  let Ψ : invariant_forms_submodule g → Matrix (Fin r) p ℝ := fun v => (M v * B')⁻¹ * M v
  obtain ⟨scaled_different_family, h_arg_12528⟩ := directional_deriv_linear_comp (mulLeftLinearMap p ℝ B'ᵀ) aH
  obtain ⟨aG, bounded_relation_complexity_comp⟩ := directional_deriv_linear_comp (mulRightLinearMap (Fin r) ℝ B') (f := M) scaled_different_family
  have hG : ∀ v ∈ weight_submonoid g, (M v * B').PosDef := fun v wed_100 => (R.pos v wed_100).conjTranspose_mul_mul_same hinj
  have hu : ∀ v ∈ weight_submonoid g, IsUnit (M v * B').det := fun v wed_100 => (hG v wed_100).det_pos.ne'.isUnit
  have h_analytic_45 : matrix_analytic_on ℝ Ψ (weight_submonoid g) := ((u1 ℝ _ _).1 _ _ _ _ M
    (((u1 ℝ _ _).2.2 _ (fun v => M v * B') aG).2.2 fun v wed_100 => (hu v wed_100).ne_zero) scaled_different_family).1
  have h_diff_39 : ∀ v ∈ weight_submonoid g, ∀ w, matrix_directional_derivative ℝ lift_paired_indices v (I • w) ∈ L → matrix_directional_derivative ℝ Ψ v w = 0 := by
    rintro v wed_100 w ⟨C, hC'⟩
    have ev := (tensor_valuation_bound g).1.mem_nhds wed_100
    have h1 : matrix_directional_derivative ℝ M v w = Cᵀ * M v := by
      have h2 : (matrix_directional_derivative ℝ (fun v => blo_100 R.Hp (lift_paired_indices v)) v w)ᵀ = matrix_directional_derivative ℝ (fun v => blo_100 R.Hp (lift_paired_indices v)) v w :=
        directional_derivative_congr_2 (f := fun v => (blo_100 R.Hp (lift_paired_indices v))ᵀ) (Filter.mem_of_superset ev fun y hy => (R.pos y hy).1.eq) w
      have h3 : B' * C = R.mal_100 (matrix_directional_derivative ℝ lift_paired_indices v (I • w)) * B' := hC'
      refine (h_arg_12528 v wed_100 w).trans ?_
      rw [mulLeftLinearMap_apply, ← h2, R.aev_100 v wed_100, transpose_mul, ← Matrix.mul_assoc, ← transpose_mul, ← h3,
        transpose_mul, show (blo_100 R.Hp (lift_paired_indices v))ᵀ = _ from (R.pos v wed_100).1.eq, Matrix.mul_assoc]
    have h4 : ∀ y ∈ weight_submonoid g, M y * B' * Ψ y = M y := fun y hy => mul_nonsing_inv_cancel_left _ _ (hu y hy)
    have h5 := ((u1 ℝ _ _).1 _ _ _ (fun v => M v * B') Ψ aG h_analytic_45).2 v wed_100 w
    rw [directional_derivative_congr_2 (f' := M) (Filter.mem_of_superset ev h4), show matrix_directional_derivative ℝ (fun v => M v * B') v w = _ from bounded_relation_complexity_comp v wed_100 w, h1,
      mulRightLinearMap_apply, Matrix.mul_assoc Cᵀ, Matrix.mul_assoc Cᵀ, h4 v wed_100, left_eq_add] at h5
    rw [← nonsing_inv_mul_cancel_left _ (matrix_directional_derivative ℝ Ψ v w) (hu v wed_100), h5, Matrix.mul_zero]
  obtain ⟨q0, tan_101⟩ := hconn.nonempty
  have hΨ : ∀ q ∈ S, Ψ (X.pr q0.2.1) = Ψ (X.pr q.2.1) := fun q hq => by
    ext i j
    refine derivation_eq_on_transcendence_basis G d e h S Γ hc hconn.isPreconnected (fun q => Ψ (X.pr q.2.1) i j)
      (fun q hq => matrix_analytic_comp_singleton h_analytic_45 (analytic_at_projection X hq) (X.ana_103 q hq).2 i j q rfl) (fun β hβ hS => ?_) q0 tan_101 q hq
    have h0 := hS.self_of_nhds
    have hτ : AnalyticAt ℂ (fun t => X.pr (β t).2.1) 0 := AnalyticAt.comp (f := β) (analytic_at_projection X h0) hβ
    have h1 := directional_derivative_mem_subspace L (fun i j => (matrix_analytic_comp_singleton (tensor_valuation_bound g).2.1 hτ (X.ana_103 _ h0).2 i j 0 rfl).differentiableAt) _
      (hS.mono fun t ht => hL _ ht _ h0) (I * 1)
    rw [(matrix_derivative_comp (tensor_valuation_bound g).2.1 hτ (X.ana_103 _ h0).2 1).2] at h1
    exact congrFun (congrFun ((matrix_derivative_comp h_analytic_45 hτ (X.ana_103 _ h0).2 1).1.trans (h_diff_39 _ (X.ana_103 _ h0).2 _ h1)) i) j
  have h_loc_24806 : Ψ (X.pr q0.2.1) * B' = 1 := by
    rw [Matrix.mul_assoc]
    exact nonsing_inv_mul _ (hu _ (X.ana_103 _ tan_101).2)
  have hsy : ∀ q ∈ S, (blo_100 R.Hp (lift_paired_indices (X.pr q.2.1)) * (B' * Ψ (X.pr q0.2.1))).IsSymm := fun q hq => by
    have h1 : (blo_100 R.Hp (lift_paired_indices (X.pr q.2.1)))ᵀ = _ := (R.pos _ (X.ana_103 q hq).2).1.eq
    have h2 : ((M (X.pr q.2.1) * B')⁻¹)ᵀ = _ := (hG _ (X.ana_103 q hq).2).inv.1.eq
    rw [hΨ q hq, IsSymm]
    simp only [Ψ, transpose_mul, h2]
    simp only [M, transpose_mul, transpose_transpose, h1, Matrix.mul_assoc]
  generalize Ψ (X.pr q0.2.1) = ψ at h_loc_24806 hsy
  have hfix : ∀ (k : Type) (C : Matrix (Fin r) k ℝ), B' * ψ * (B' * C) = B' * C := fun k C => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ψ, h_loc_24806, Matrix.one_mul]
  have hz : ∀ γ δ : Γ, γ * δ = 1 → R.ρ (X.π γ) * R.ρ (X.π δ) = 1 := fun γ δ e => by
    rw [← map_mul, ← map_mul, e, map_one, map_one]
  have hρ : ∀ γ : Γ, B' * ψ * (projective_line_zero_count (R.ρ (X.π γ)) * (B' * ψ)) = projective_line_zero_count (R.ρ (X.π γ)) * (B' * ψ) := fun γ => by
    obtain ⟨C, h1, -⟩ := hC _ _ (hz γ γ⁻¹ (mul_inv_cancel γ)) fun b hb => ⟨hst γ b hb, hst γ⁻¹ b hb⟩
    have h2 := congrArg (fun A => A.map (Int.castRingHom ℝ)) h1
    simp only [Matrix.map_mul] at h2
    rw [← Matrix.mul_assoc (projective_line_zero_count _), show projective_line_zero_count (R.ρ (X.π γ)) * B' = B' * projective_line_zero_count C from h2, Matrix.mul_assoc B' (projective_line_zero_count C) ψ, hfix]
  refine ⟨B' * ψ, hfix _ ψ, fun y => ?_, hsy, fun γ => ?_⟩
  · rw [commuting_matrix_polynomial_relation]
    refine ⟨fun hy => ⟨ψ *ᵥ y, (mulVec_mulVec _ _ _).trans hy⟩, ?_⟩
    rintro ⟨c, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc, h_loc_24806, Matrix.mul_one]
  · have h1 := (hsy q0 tan_101).eq
    have h2 := (hsy _ (hc.der_100 γ.1 γ.2 q0 tan_101)).eq
    have h3 := R.pos _ (X.ana_103 _ (hc.der_100 γ.1 γ.2 q0 tan_101)).2
    have h4 : (projective_line_zero_count _)ᵀ * _ * projective_line_zero_count _ = _ := R.inv (X.π γ) _ (X.ana_103 _ tan_101).2
    have h5 : projective_line_zero_count (R.ρ (X.π γ)) * projective_line_zero_count (R.ρ (X.π γ⁻¹)) = 1 := by
      have := congrArg (fun A => A.map (Int.castRingHom ℝ)) (hz γ γ⁻¹ (mul_inv_cancel γ))
      simp only [Matrix.map_mul] at this
      exact this.trans (Matrix.map_one _ (map_zero _) (map_one _))
    have abv_100 := congrArg transpose (hρ γ⁻¹)
    have h7 := congrArg transpose h5
    have h_loc_9582 := hfix _ ψ
    rw [← X.modular_action_equivariance γ q0 tan_101] at h4
    rw [transpose_mul, show (blo_100 R.Hp _)ᵀ = _ from (R.pos _ (X.ana_103 _ tan_101).2).1.eq] at h1
    rw [transpose_mul, show (blo_100 R.Hp _)ᵀ = _ from h3.1.eq] at h2
    rw [← hρ γ]
    refine (((isUnit_iff_isUnit_det _).2 h3.det_pos.ne'.isUnit).mul_right_inj).1 ?_
    simp only [exists_rational_matrix_polynomials] at h2 ⊢
    generalize B' * ψ = P, projective_line_zero_count (R.ρ (X.π γ)) = ρ, projective_line_zero_count (R.ρ (X.π γ⁻¹)) = σ, blo_100 R.Hp (lift_paired_indices (X.pr q0.2.1)) = H,
      blo_100 R.Hp (lift_paired_indices (X.pr (act_on_analytic_coordinates γ.1 q0.2.1))) = H' at *
    simp only [transpose_mul, transpose_one] at abv_100 h7
    have h_loc_102 : H' * (P * ρ) = Pᵀ * σᵀ * (H * P) := by
      rw [← h1, ← Matrix.mul_assoc _ Pᵀ, abv_100, ← h4, ← Matrix.mul_assoc, ← h2]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc σᵀ, h7, Matrix.one_mul]
    rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc H' _ P, h_loc_102]
    simp only [Matrix.mul_assoc, h_loc_9582]

def matrix_uncurry_linear_equiv (R m n : Type) [CommRing R] : Matrix m n R ≃ₗ[R] (m × n → R) where
  toFun x i := x i.1 i.2
  invFun y := of fun i j => y (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem block_diagonal_mul_vec {R m n : Type} [CommRing R] [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m m R)
    (x : Matrix m n R) : (blockDiagonal fun _ : n => A) *ᵥ matrix_uncurry_linear_equiv R m n x = matrix_uncurry_linear_equiv R m n (A * x) := by
  funext y
  show ∑ z, _ = ∑ j, _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

theorem differential_polynomial_criterion_3 : tensor_subspace_condition_1 := by
  intro wed_100 ht is_semisimple_ad_of_commuting G g r d e _ _ h S Γ hc hconn X K hK
  obtain ⟨⟨R, r1, -, add_le_mul_add_div⟩, -⟩ := wed_100 g
  obtain ⟨Z, map_zeta_ratio_inv_action, -, unit_equation_ratio_height_le⟩ := (ht g _ (Fin r) R).2
  have int_109 : ∀ (k : Type) [CommRing k] γ, (Z.ρ γ).map (Int.cast : ℤ → k) = blockDiagonal fun _ => integral_matrix_over_ring k γ :=
    fun k _ γ => by rw [map_zeta_ratio_inv_action, r1, blockDiagonal_map _ _ Int.cast_zero]; rfl
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := is_semisimple_ad_of_commuting G d e h S Γ hc hconn g X.toEquivariantAnalyticProjection _ Z (K.map (matrix_uncurry_linear_equiv ℚ _ _).toLinearMap) (by
    rintro γ _ ⟨x, hx, rfl⟩
    exact ⟨_, hK γ x hx, by rw [int_109]; exact (block_diagonal_mul_vec _ _).symm⟩)
  have hm : ∀ x, P *ᵥ matrix_uncurry_linear_equiv ℝ _ _ x = matrix_uncurry_linear_equiv ℝ _ _ x ↔ x ∈ extend_matrix_subspace ℝ K := fun x => by
    rw [p2, Submodule.map_coe, Set.image_image, extend_matrix_subspace, ← Submodule.apply_mem_span_image_iff_mem_span
      (f := (matrix_uncurry_linear_equiv ℝ _ _).toLinearMap) (matrix_uncurry_linear_equiv ℝ _ _).injective, Set.image_image]
    rfl
  have hn : ∀ (H : upper_half_plane_relation g ℝ) (x y : is_projective_tensor_power g r ℝ),
      tensor_pairing H x y = matrix_uncurry_linear_equiv ℝ _ _ x ⬝ᵥ (blockDiagonal fun _ => H) *ᵥ matrix_uncurry_linear_equiv ℝ _ _ y := fun H x y => by
    rw [block_diagonal_mul_vec, tensor_pairing, Matrix.mul_assoc, dotProduct, Fintype.sum_prod_type_right]
    rfl
  let T := (matrix_uncurry_linear_equiv ℝ (coordinate_linear_map_2 g) (Fin r)).symm.toLinearMap ∘ₗ P.mulVecLin ∘ₗ (matrix_uncurry_linear_equiv ℝ (coordinate_linear_map_2 g) (Fin r)).toLinearMap
  have hT : ∀ x, matrix_uncurry_linear_equiv ℝ _ _ (T x) = P *ᵥ matrix_uncurry_linear_equiv ℝ _ _ x := fun _ => rfl
  refine ⟨T, fun x => (hm _).1 (by rw [hT, mulVec_mulVec, p1]),
    fun x hx => (matrix_uncurry_linear_equiv ℝ _ _).injective ((hT x).trans ((hm x).2 hx)), fun γ x => (matrix_uncurry_linear_equiv ℝ _ _).injective ?_,
    fun p hp x y => ?_⟩
  · rw [hT, ← block_diagonal_mul_vec, ← block_diagonal_mul_vec, hT, mulVec_mulVec, mulVec_mulVec, ← int_109]
    exact congrArg (· *ᵥ _) (transpose_mul_form_eq_form_mul γ)
  · have h1 := (projection_eq_of_bracket_eq_zero p hp).eq
    rw [transpose_mul, show (blo_100 Z.Hp _)ᵀ = _ from (Z.pos _ (X.ana_103 p hp).2).1.eq, unit_equation_ratio_height_le, add_le_mul_add_div] at h1
    rw [hn, hn, hT, hT, mulVec_mulVec, ← h1, ← mulVec_mulVec, dotProduct_mulVec _ Pᵀ, vecMul_transpose]

end is_admissible_matrix.holds_for_admissible_forms
