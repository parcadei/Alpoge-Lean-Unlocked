import P.PadicComplexValuation_M26974

set_option autoImplicit false
noncomputable section
namespace Sym_100.AnalyticCoordinates_1
open Matrix Complex differential_continuity_condition Finset Sym_100.B Sym_100.MatrixDifferential
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation GermExpressionBound Lie power_series_order_ideal arithmeticAction_1 den is_compatible_complex_structure_1 exists_uniform_specialization_bounds exi_130 complex_of_rooted_direction_system toR exists_derivation_over_algebraic_extension SmallRangeSequence dyadic_quadratic_valuation_bound derivation_residue_set dist_le_of_approximates_linear PlaceSpecialization coefficientNorm_1 nondegenerate_matrix_conditions period_coordinate_list exponential_coordinate_list finite_type_of_open_fiber_point lie_subspace_compatible analytic_sequence_of_auxiliary_hypotheses)
open finite_scale_index (IntegralLieBracket ad scaled_mul_mem_filtration homogeneous_system_of_integral_extension prime_quotient_substitution_relations mollify_support_and_fderiv DifferentialGeneratingSystem IntegralDifferentialBasis real_matrix_condition is_arithmetic_subgroup)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : IntegralLieBracket n} {J₀ : Fin n → ℝ}

open SiegelGeometry (toC hermitian_pairing_eq_twice_norm_sq siegel_transition_matrix co translate_witt_lift disjoint_average_norm_dist_bounds slice stacked_period_matrix derivation_to_triples)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {κ μ ν ι : Type}
def analytic_on_complex_ball (f : E → Matrix κ μ ℂ) (x : E) : Prop := ∀ i j, AnalyticAt ℂ (fun y => f y i j) x
theorem analytic_on_complex_ball.const (A : Matrix κ μ ℂ) : analytic_on_complex_ball (fun _ => A) x := fun _ _ => analyticAt_const
theorem analytic_on_complex_ball.add {f f' : E → Matrix κ μ ℂ} (h : analytic_on_complex_ball f x) (h' : analytic_on_complex_ball f' x) : analytic_on_complex_ball (fun y => f y + f' y) x :=
  fun i j => (h i j).add (h' i j)
theorem analytic_on_complex_ball.fg_adjoin_and_is_transcendence_basis {f f' : E → Matrix κ μ ℂ} (h : analytic_on_complex_ball f x) (h' : analytic_on_complex_ball f' x) : analytic_on_complex_ball (fun y => f y - f' y) x :=
  fun i j => (h i j).sub (h' i j)
theorem analytic_on_complex_ball.smul {f : E → Matrix κ μ ℂ} (z : ℂ) (h : analytic_on_complex_ball f x) : analytic_on_complex_ball (fun y => z • f y) x :=
  fun i j => (analyticAt_const (v := z)).mul (h i j)
theorem analytic_on_complex_ball.mul [Fintype μ] {f : E → Matrix κ μ ℂ} {f' : E → Matrix μ ν ℂ} (h : analytic_on_complex_ball f x) (h' : analytic_on_complex_ball f' x) :
    analytic_on_complex_ball (fun y => f y * f' y) x := fun i j => Finset.analyticAt_fun_sum _ fun k _ => (h i k).mul (h' k j)
theorem analytic_on_complex_ball.analytic_at_matrix_of [Fintype κ] [Fintype μ] (x : κ → μ → ℂ) : analytic_on_complex_ball (fun y : κ → μ → ℂ => of y) x := fun i j =>
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => μ → ℂ) i)).analyticAt x
theorem analytic_on_complex_ball.wei_100 [Fintype κ] [Fintype μ] {f : E → Matrix κ μ ℂ} (h : analytic_on_complex_ball f x) : AnalyticAt ℂ (fun y i j => f y i j) x :=
  AnalyticAt.pi fun i => AnalyticAt.pi fun j => h i j
theorem analytic_on_complex_ball.polynomial_expression_bound_map_of_monomials [Fintype κ] [Fintype μ] (l : Matrix κ μ ℂ →ₗ[ℂ] Matrix ν ι ℂ) {f : E → Matrix κ μ ℂ} (h : analytic_on_complex_ball f x) :
    analytic_on_complex_ball (fun y => l (f y)) x := fun i j => ((LinearMap.toContinuousLinearMap ((entryLinearMap ℂ ℂ i j ∘ₗ l) ∘ₗ
      (Matrix.ofLinearEquiv ℂ).toLinearMap)).analyticAt _).comp h.wei_100
variable [Fintype κ] [DecidableEq κ] {f : E → Matrix κ κ ℂ}
theorem analytic_on_complex_ball.det (h : analytic_on_complex_ball f x) : AnalyticAt ℂ (fun y => (f y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem analytic_on_complex_ball.exi_104 (h : analytic_on_complex_ball f x) (d : (f x).det ≠ 0) : analytic_on_complex_ball (fun y => (f y)⁻¹) x := fun i j => by
  have e : ∀ A : Matrix κ κ ℂ, A.det⁻¹ * (A.updateRow j (Pi.single i 1)).det = A⁻¹ i j := fun A => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]; rfl
  refine ((h.det.inv d).mul (analytic_on_complex_ball.det (f := fun u => (f u).updateRow j (Pi.single i 1)) fun a b => ?_)).congr
    (Filter.Eventually.of_forall fun u => e _)
  by_cases u : a = j
  · exact (analyticAt_const (v := (Pi.single i 1 : κ → ℂ) b)).congr
      (Filter.Eventually.of_forall fun _ => (updateRow_apply.trans (if_pos u)).symm)
  · exact (h a b).congr (Filter.Eventually.of_forall fun _ => (updateRow_apply.trans (if_neg u)).symm)
end

theorem indexed_polynomial_row (h : J₀ ∈ homogeneous_system_of_integral_extension L) : block_sum_equiv L J₀ * (block_sum_equiv L J₀ * block_sum_equiv L J₀) = -block_sum_equiv L J₀ := by
  have := congrArg ofRealHom.mapMatrix h.1
  rw [pow_three, map_mul, map_mul, map_neg] at this
  rw [block_sum_equiv, ← intertwine_transformed_weight]
  exact this

theorem exists_integer_basis_of_coeff_bound (h : J₀ ∈ homogeneous_system_of_integral_extension L) : ∃ (B : Matrix (Fin n) (Fin (mollify_support_and_fderiv L J₀)) ℂ) (C : Matrix (Fin (mollify_support_and_fderiv L J₀)) (Fin n) ℂ),
    C * B = 1 ∧ ∀ v, block_sum_equiv L J₀ *ᵥ v = I • v ↔ ∃ w, B *ᵥ w = v := by
  let F := LinearMap.ker ((block_sum_equiv L J₀).mulVecLin - I • LinearMap.id)
  have hF : ∀ v, v ∈ F ↔ block_sum_equiv L J₀ *ᵥ v = I • v := fun v => sub_eq_zero
  have re : ∀ (l : ℂ →ₗ[ℝ] ℝ) (v : Fin n → ℂ), (ad L ℝ J₀ *ᵥ fun i => l (v i)) = fun i => l ((block_sum_equiv L J₀ *ᵥ v) i) :=
    fun l v => funext fun i => by
      rw [block_sum_equiv, ← intertwine_transformed_weight]
      simp only [mulVec, dotProduct, map_sum, map_apply]
      exact sum_congr rfl fun k _ => (l.map_smul _ _).symm.trans (congrArg l real_smul)
  let ψ : F →ₗ[ℝ] (Fin n → ℝ) := (imLm.compLeft (Fin n)).comp (F.subtype.restrictScalars ℝ)
  have ist_101 : Function.Injective ψ := (injective_iff_map_eq_zero _).2 fun v e => Subtype.ext (funext fun i => by
    have a := congrFun (re imLm v.1) i
    rw [show (fun i => imLm (v.1 i)) = 0 from e, mulVec_zero, (hF _).1 v.2] at a
    exact Complex.ext (by simpa using a.symm) (congrFun e i))
  have ite_101 : ψ.range = (ad L ℝ J₀).mulVecLin.range := le_antisymm (by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun i => (-reLm) (v.1 i), (re _ _).trans (funext fun i => ?_)⟩
    rw [(hF _).1 v.2]
    show _ = (v.1 i).im
    simp) (by
    rintro _ ⟨y, rfl⟩
    have exists_residue_unit_generator : ∀ y : Fin n → ℝ, (block_sum_equiv L J₀ *ᵥ fun i => (y i : ℂ)) = fun i => ((ad L ℝ J₀ *ᵥ y) i : ℂ) := fun y =>
      funext fun i => by rw [block_sum_equiv, ← intertwine_transformed_weight]; simp [mulVec, dotProduct]
    refine ⟨⟨block_sum_equiv L J₀ *ᵥ block_sum_equiv L J₀ *ᵥ (fun i => (y i : ℂ)) + I • block_sum_equiv L J₀ *ᵥ fun i => (y i : ℂ), (hF _).2 ?_⟩, funext fun i => ?_⟩
    · rw [mulVec_add, mulVec_smul, smul_add, smul_smul, I_mul_I, neg_one_smul, add_comm, mulVec_mulVec, mulVec_mulVec,
        indexed_polynomial_row h, neg_mulVec]
    · show ((block_sum_equiv L J₀ *ᵥ block_sum_equiv L J₀ *ᵥ (fun i => (y i : ℂ)) + I • block_sum_equiv L J₀ *ᵥ fun i => (y i : ℂ)) i).im = _
      rw [exists_residue_unit_generator, exists_residue_unit_generator]
      simp)
  have d : Module.finrank ℂ F = mollify_support_and_fderiv L J₀ := by
    rw [mollify_support_and_fderiv, Matrix.rank, ← ite_101, LinearMap.finrank_range_of_inj ist_101, finrank_real_of_complex]
    omega
  let b := (Module.finBasisOfFinrankEq ℂ F d).equivFun.symm
  obtain ⟨l, hl⟩ := (F.subtype ∘ₗ b.toLinearMap).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp b.injective))
  refine ⟨LinearMap.toMatrix' (F.subtype ∘ₗ b.toLinearMap), LinearMap.toMatrix' l, by
    rw [← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id], fun v => ?_⟩
  simp only [LinearMap.toMatrix'_mulVec, ← hF]
  exact ⟨fun u => ⟨b.symm ⟨v, u⟩, congrArg Subtype.val (b.apply_symm_apply _)⟩, fun ⟨w, e⟩ => e ▸ (b w).2⟩

theorem matrix_ext_of_eval_eq {k l : Type} [Fintype l] [DecidableEq l] {A B : Matrix k l ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i

theorem exists_homogeneous_of_bounded_polynomial (pt : etale_solution_specialization_lift) (exists_theta_mem_mul_with_smul_identity : local_automorphism_compatibility_criterion) : dehomogenization_coeff_spec_1 := by
  intro g n m L J₀ c h
  obtain ⟨B, C, valuation_det_le_of_span, hB⟩ := exists_integer_basis_of_coeff_bound h
  have e0 : block_sum_equiv L J₀ * B = I • B := matrix_ext_of_eval_eq fun v => by rw [← mulVec_mulVec, smul_mulVec]; exact (hB _).2 ⟨v, rfl⟩
  obtain ⟨l, hl⟩ := (real_linear_combination ℂ c).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (real_linear_combination_injective c))
  obtain ⟨ζ, hζ⟩ : ∃ ζ : WittCoordinateLift g →ₗ[ℂ] (Fin n → ℂ), ∀ s ∈ slice c.transfer_derivation_bounds c.τ₀, real_linear_combination ℂ c (ζ s) = hermitian_pairing_eq_twice_norm_sq c.τ₀ s ∧
      block_sum_equiv L J₀ *ᵥ ζ s = -(I • ζ s) :=
    ⟨l ∘ₗ mulRightLinearMap _ ℂ (derivation_to_triples (disjoint_average_norm_dist_bounds c.τ₀)) ∘ₗ mulLeftLinearMap _ ℂ (stacked_period_matrix (disjoint_average_norm_dist_bounds c.τ₀)), fun s hs => by
      obtain ⟨-, z, _, r, -, -, -, e⟩ := split c hs
      obtain rfl : l (hermitian_pairing_eq_twice_norm_sq c.τ₀ s) = z := (congrArg l r.symm).trans (LinearMap.congr_fun hl z)
      exact ⟨r, e⟩⟩
  have exists_kernel_vector_detecting_rows : scaled_mul_mem_filtration L ℂ * block_sum_equiv L J₀ = -((block_sum_equiv L J₀)ᵀ * scaled_mul_mem_filtration L ℂ) := eq_neg_of_add_eq_zero_right (ad_skew_adjoint_1 _)
  obtain ⟨μ, hμ⟩ := ((mulRightLinearMap _ ℂ B ∘ₗ matrix_to_derivation_polynomial L ℂ ∘ₗ ζ).domRestrict (slice c.transfer_derivation_bounds c.τ₀)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun s e => by
      obtain ⟨r, z⟩ := hζ s.1 s.2
      have a : ∀ v, ζ s.1 ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ block_sum_equiv L J₀ *ᵥ v = I * ζ s.1 ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ v := fun v => by
        rw [mulVec_mulVec, exists_kernel_vector_detecting_rows, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, dotProduct_mulVec, vecMul_transpose, z,
          neg_dotProduct, neg_neg, smul_dotProduct, smul_eq_mul]
      have b : ∀ v, ζ s.1 ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ v = 0 := fun v => by
        obtain ⟨w, u⟩ := (hB (block_sum_equiv L J₀ *ᵥ block_sum_equiv L J₀ *ᵥ v + I • block_sum_equiv L J₀ *ᵥ v)).1 (by
          rw [mulVec_add, mulVec_smul, smul_add, smul_smul, I_mul_I, neg_one_smul, add_comm, mulVec_mulVec, mulVec_mulVec,
            indexed_polynomial_row h, neg_mulVec])
        have z0 : ad L ℂ (ζ s.1) *ᵥ B *ᵥ w = 0 := by rw [mulVec_mulVec, show ad L ℂ (ζ s.1) * B = 0 from e, zero_mulVec]
        have map_zeta_ratio_inv_action := a (B *ᵥ w)
        rw [ad_mul_vec_eq_neg_swap, mulVec_neg, mulVec_mulVec, eq_neg_of_add_eq_zero_right (ad_skew_adjoint_1 (B *ᵥ w)), neg_mulVec, neg_neg,
          ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ad_mul_vec_eq_neg_swap, z0, neg_zero, zero_dotProduct, u, mulVec_add,
          mulVec_smul, dotProduct_add, dotProduct_smul, a, a, smul_eq_mul] at map_zeta_ratio_inv_action
        linear_combination (-I / 2) * map_zeta_ratio_inv_action - (I ^ 2 - 1) * (ζ s.1 ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ v) * I_sq
      have determinant_product_equations_of_fintype : ζ s.1 = 0 := eq_zero_of_vecMul_eq_zero (killing_det_ne_zero h) (funext fun i => by
        have := b (Pi.single i 1)
        rwa [dotProduct_mulVec, dotProduct_single_one] at this)
      rw [determinant_product_equations_of_fintype, map_zero] at r
      exact Subtype.ext (((SiegelGeometry.padic_lie_comparison g _ c.mem).2.1 0 (zero_mem _) (by simp [PlaceSpecialization])).unique
        ⟨(split c s.2).1, by rw [siegel_transition_matrix, ← r]; exact Matrix.ext fun _ _ => by simp⟩
        ⟨isSymm_zero, Matrix.ext fun _ _ => by simp [siegel_transition_matrix, hermitian_pairing_eq_twice_norm_sq]⟩))
  obtain ⟨l1, exists_square_decomposition_of_quartic, exi_119, -⟩ := SiegelGeometry.polynomial_continuity g _ c.mem
  let U : DifferentialGeneratingSystem L J₀ → Matrix (Fin (mollify_support_and_fderiv L J₀)) (Fin (mollify_support_and_fderiv L J₀)) ℂ := fun F =>
    C * (-(2 : ℂ)⁻¹ • (block_sum_equiv L J₀ * block_sum_equiv L J₀ + I • block_sum_equiv L J₀)) * of F
  let S : DifferentialGeneratingSystem L J₀ → WittCoordinateLift g := fun F => ((slice c.transfer_derivation_bounds c.τ₀).subtype ∘ₗ μ) ((1 + block_sum_equiv L J₀ * block_sum_equiv L J₀) * of F * (U F)⁻¹)
  have exi_122 : lie_adjoint_matrix L (ζ (co c.τ₀ c.τ₀)) * B = B := by
    rw [exi_119, map_zero, lie_adjoint_matrix, ad_eq_structure_matrix, map_zero, mul_zero, smul_zero, add_zero, add_zero, Matrix.one_mul]
  have key : ∀ τ x, c.LocalAutomorphismCompatibility τ x → IntegralDifferentialBasis L J₀ x (lie_adjoint_matrix L (ζ (co c.τ₀ τ)) * B :) ∧
      Bᴴ * scaled_mul_mem_filtration L ℂ * (lie_adjoint_matrix L (ζ (co c.τ₀ τ)) * B) = Bᴴ * scaled_mul_mem_filtration L ℂ * B ∧ ∀ F, IntegralDifferentialBasis L J₀ x F → S F = co c.τ₀ τ ∧
        (U F).det ≠ 0 ∧ of F = lie_adjoint_matrix L (ζ (co c.τ₀ τ)) * B * U F := fun τ x o => by
    obtain ⟨hs, hc⟩ := exists_chart_for_parameter_fiber o
    obtain ⟨r, z⟩ := hζ _ hs
    obtain ⟨ist_101, hc⟩ := hc _ r
    have mu : ((slice c.transfer_derivation_bounds c.τ₀).subtype ∘ₗ μ) (ad L ℂ (ζ (co c.τ₀ τ)) * B) = co c.τ₀ τ :=
      congrArg Subtype.val (LinearMap.congr_fun hμ ⟨_, hs⟩)
    have cm : block_sum_equiv L J₀ * ad L ℂ (ζ (co c.τ₀ τ)) = ad L ℂ (ζ (co c.τ₀ τ)) * block_sum_equiv L J₀ - I • ad L ℂ (ζ (co c.τ₀ τ)) := by
      rw [sub_eq_add_neg, ← sub_eq_iff_eq_add', ← ad_mul_vec_eq_commutator, z, ad_eq_structure_matrix, ad_eq_structure_matrix, map_neg, map_smul]
    have ex : lie_adjoint_matrix L (ζ (co c.τ₀ τ)) * B = B + ad L ℂ (ζ (co c.τ₀ τ)) * B +
        (2 : ℂ)⁻¹ • (ad L ℂ (ζ (co c.τ₀ τ)) * (ad L ℂ (ζ (co c.τ₀ τ)) * B)) := by
      rw [lie_adjoint_matrix, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
    have e1 : block_sum_equiv L J₀ * (ad L ℂ (ζ (co c.τ₀ τ)) * B) = 0 := by
      rw [← Matrix.mul_assoc, cm, Matrix.sub_mul, Matrix.mul_assoc, e0, Matrix.mul_smul, Matrix.smul_mul, sub_self]
    generalize ad L ℂ (ζ (co c.τ₀ τ)) * B = B₁ at mu ex e1
    have e2 : block_sum_equiv L J₀ * (ad L ℂ (ζ (co c.τ₀ τ)) * B₁) = -I • (ad L ℂ (ζ (co c.τ₀ τ)) * B₁) := by
      rw [← Matrix.mul_assoc, cm, Matrix.sub_mul, Matrix.mul_assoc, e1, Matrix.mul_zero, Matrix.smul_mul, zero_sub, neg_smul]
    generalize ad L ℂ (ζ (co c.τ₀ τ)) * B₁ = B₂ at ex e2
    generalize lie_adjoint_matrix L (-ζ (co c.τ₀ τ)) = X' at ist_101
    generalize lie_adjoint_matrix L (ζ (co c.τ₀ τ)) = X at ist_101 hc ex
    have p1 : (-(2 : ℂ)⁻¹ • (block_sum_equiv L J₀ * block_sum_equiv L J₀ + I • block_sum_equiv L J₀)) * (X * B) = B := by
      simp only [ex, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_smul, e0, e1, e2,
        Matrix.mul_zero]
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      linear_combination (-B p q) * I_mul_I
    have p0 : (1 + block_sum_equiv L J₀ * block_sum_equiv L J₀) * (X * B) = B₁ := by
      simp only [ex, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_smul, e0, e1, e2, Matrix.mul_zero,
        Matrix.one_mul]
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      linear_combination (B p q + 2⁻¹ * B₂ p q) * I_mul_I
    have bilinear_operation_bound : Bᴴ * scaled_mul_mem_filtration L ℂ * block_sum_equiv L J₀ = I • (Bᴴ * scaled_mul_mem_filtration L ℂ) := by
      rw [Matrix.mul_assoc, exists_kernel_vector_detecting_rows, Matrix.mul_neg, ← Matrix.mul_assoc, show (block_sum_equiv L J₀)ᵀ = (block_sum_equiv L J₀)ᴴ by
        rw [block_sum_equiv, ← intertwine_transformed_weight]; exact Matrix.ext fun _ _ => (conj_ofReal _).symm, ← conjTranspose_mul, e0, conjTranspose_smul,
        Matrix.smul_mul, ← neg_smul, star_def, conj_I, neg_neg]
    refine ⟨⟨(pt g n m L J₀ c h τ o.1).elim fun y u => mul_vec_injective c (u.2.2.symm.trans o.2) ▸ u.1, ?_, ?_⟩, ?_, fun F f => ?_⟩
    · show (ad L ℝ x).map ofReal * (X * B) = I • (X * B)
      exact matrix_ext_of_eval_eq fun v => by
        rw [intertwine_transformed_weight, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact (hc _).1 ((hB _).2 ⟨v, rfl⟩)
    · refine le_antisymm (rank_le_width (X * B)) (le_trans ?_ (rank_mul_le_right (C * X') (X * B)))
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc X', mul_eq_one_comm.1 ist_101, Matrix.one_mul, valuation_det_le_of_span, rank_one, Fintype.card_fin]
    · refine Eq.trans (Eq.symm ?_) (congrArg (fun M => Bᴴ * scaled_mul_mem_filtration L ℂ * M) p1)
      beta_reduce
      generalize X * B = Z
      generalize Bᴴ * scaled_mul_mem_filtration L ℂ = K at bilinear_operation_bound
      rw [← Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc K, bilinear_operation_bound,
        Matrix.smul_mul I K, bilinear_operation_bound, ← two_smul ℂ, smul_smul, smul_smul, smul_smul,
        show -(2 : ℂ)⁻¹ * 2 * I * I = 1 by linear_combination -I_mul_I, one_smul]
    have indexed_univariate_polynomial : ∀ v, X *ᵥ X' *ᵥ v = v := fun v => by rw [mulVec_mulVec, ist_101, one_mulVec]
    have f1 : of F = X * B * (C * X' * of F) := matrix_ext_of_eval_eq fun v => by
      obtain ⟨w, u⟩ := (hB _).1 ((hc (X' *ᵥ of F *ᵥ v)).2 (by
        rw [indexed_univariate_polynomial, mulVec_mulVec, block_sum_equiv, ← intertwine_transformed_weight, f.2.1, smul_mulVec]))
      simp only [← mulVec_mulVec]
      rw [← u, mulVec_mulVec w C, valuation_det_le_of_span, one_mulVec, u, indexed_univariate_polynomial]
    generalize C * X' * of F = u at f1
    have f2 : U F = u := by
      show C * _ * of F = u
      rw [f1, Matrix.mul_assoc, ← Matrix.mul_assoc _ (X * B), p1, ← Matrix.mul_assoc, valuation_det_le_of_span, Matrix.one_mul]
    have map_ring_bifiltration_exp_mul_exp : u.det ≠ 0 := fun e => by
      obtain ⟨v, v1, v2⟩ := exists_mulVec_eq_zero_iff.2 e
      have := presentation_support_restriction f.2.2 (u := vecMulVec v v) (v := 0) (by
        rw [f1, Matrix.mul_assoc, mul_vecMulVec, v2, zero_vecMulVec, Matrix.mul_zero, Matrix.mul_zero])
      exact v1 (funext fun i => mul_self_eq_zero.1 (congrFun (congrFun this i) i))
    refine ⟨Eq.trans ?_ mu, f2.symm ▸ map_ring_bifiltration_exp_mul_exp, f2.symm ▸ f1⟩
    show ((slice c.transfer_derivation_bounds c.τ₀).subtype ∘ₗ μ) (_ * of F * (U F)⁻¹) = _
    rw [f2, f1, ← Matrix.mul_assoc, p0, mul_nonsing_inv_cancel_right _ _ map_ring_bifiltration_exp_mul_exp.isUnit]
  have generator_u_ne_zero : ∀ F, analytic_on_complex_ball U F := fun F => (analytic_on_complex_ball.const _).mul (analytic_on_complex_ball.analytic_at_matrix_of F)
  refine ⟨fun τ => (lie_adjoint_matrix L (ζ (co c.τ₀ τ)) * B :), fun F => translate_witt_lift c.τ₀ (S F), fun F => (U F).det, fun p q τ u => ?_,
    fun F ⟨x, f⟩ => ?_, fun F _ => (generator_u_ne_zero F).det.analyticWithinAt, fun τ x o => ⟨(key τ x o).1, ?_, fun F f => ?_⟩⟩
  · have d : (of τ - disjoint_average_norm_dist_bounds c.τ₀).det ≠ 0 := fun e => (exists_square_decomposition_of_quartic _ (l1 _ u.1).1).2.2 (by
      rw [co, add_sub_cancel, det_nonsing_inv, e, Ring.inverse_zero])
    have a := analytic_on_complex_ball.polynomial_expression_bound_map_of_monomials (matrix_to_derivation_polynomial L ℂ ∘ₗ ζ) (((((analytic_on_complex_ball.analytic_at_matrix_of τ).fg_adjoin_and_is_transcendence_basis (analytic_on_complex_ball.const _)).exi_104 d)).fg_adjoin_and_is_transcendence_basis (analytic_on_complex_ball.const (c.τ₀ - disjoint_average_norm_dist_bounds c.τ₀)⁻¹))
    exact (((((analytic_on_complex_ball.const 1).add a).add ((a.mul a).smul (2 : ℂ)⁻¹)).mul (analytic_on_complex_ball.const B)) p q).differentiableAt.differentiableWithinAt
  · obtain ⟨τ, o⟩ := exists_theta_mem_mul_with_smul_identity g n m L J₀ c h x f.1
    obtain ⟨e1, e2, -⟩ := (key τ x o).2.2 F f
    have a : analytic_on_complex_ball S F := analytic_on_complex_ball.polynomial_expression_bound_map_of_monomials _ (((analytic_on_complex_ball.const _).mul (analytic_on_complex_ball.analytic_at_matrix_of F)).mul ((generator_u_ne_zero F).exi_104 e2))
    exact ((analytic_on_complex_ball.const (disjoint_average_norm_dist_bounds c.τ₀)).add (((analytic_on_complex_ball.const _).add a).exi_104
      (by rw [e1]; exact (exists_square_decomposition_of_quartic _ (l1 _ o.1.1).1).2.2))).wei_100.analyticWithinAt
  · show (lie_adjoint_matrix L _ * B)ᴴ * _ * (lie_adjoint_matrix L _ * B) = (lie_adjoint_matrix L _ * B)ᴴ * _ * (lie_adjoint_matrix L _ * B)
    rw [exi_122]
    exact (key τ x o).2.1
  · obtain ⟨e1, e2, spe_100⟩ := (key τ x o).2.2 F f
    exact ⟨(congrArg (translate_witt_lift c.τ₀) e1).trans (l1 _ o.1.1).2, _, e2, spe_100, rfl⟩

end Sym_100.AnalyticCoordinates_1
