import P.SubstitutionOfIntegralPolynomialTests_M98322
import P.ExistsEmbeddingTensorRetraction_M73876
import P.ExistsEmbeddingTensorRetraction_M89577
import P.WeightedNormMulLe_M65134
import P.RadicalBoundPosOfUnit_M47531
import P.IntegrableOnUnitBall_M43547

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w_arith.Hyperbolic_1.Log_1.AnalyticDifferentiation_4

open w_arith.Hyperbolic_1.MultivariatePolynomialMeasure w_arith.Hyperbolic_1.PolynomialSpaceCoordinates w_arith.Hyperbolic_1.PolynomialMeasure_6 HyperbolicPolynomials

variable {N n R : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem cont_diff_radical_certificate {k : ℕ} : ContDiff ℝ 2 (exists_bounded_radical_certificate : Space_1 k → ℝ) := by
  unfold exists_bounded_radical_certificate
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem radical_bound_pos_of_unit {y : Space_1 N} (hy : y ≠ 0) : 0 < exists_bounded_radical_certificate y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

private theorem cont_diff_at_star {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 2 (fun y => star (f y)) x :=
  conjCLE.contDiff.contDiffAt.comp x hf

private theorem cont_diff_at_polynomial_eval {m : ℕ} (p : MvPolynomial (Fin m) ℂ) {f : E → Fin m → ℂ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 2 (fun y => MvPolynomial.eval (f y) p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiffAt_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiffAt_pi.1 hf i)

private theorem cont_diff_at_dot_product {k : ℕ} {f g : E → Space_1 k} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) : ContDiffAt ℝ 2 (fun y => f y ⬝ᵥ g y) x := by
  unfold dotProduct
  exact ContDiffAt.sum fun i _ => (contDiffAt_pi.1 hf i).mul (contDiffAt_pi.1 hg i)

private theorem cont_diff_at_of_coordinates {k : ℕ} {M : E → Matrix (Fin k) (Fin k) ℂ} {v : E → Space_1 k} {x : E}
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun y => M y i j) x) (wed_100 : ContDiffAt ℝ 2 v x) :
    ContDiffAt ℝ 2 (fun y => exists_hermitian_quadratic_potential (M y) (v y)) x := by
  unfold exists_hermitian_quadratic_potential
  have hs : ContDiffAt ℝ 2 (fun y => star (v y)) x := contDiffAt_pi.2 fun i => cont_diff_at_star (contDiffAt_pi.1 wed_100 i)
  have hm : ContDiffAt ℝ 2 (fun y => (M y).mulVec (v y)) x := by
    refine contDiffAt_pi.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffAt.sum fun j _ => (hM i j).mul (contDiffAt_pi.1 wed_100 j)
  exact reCLM.contDiff.contDiffAt.comp x (cont_diff_at_dot_product hs hm)

private theorem weighted_norm_twice_differentiable_at (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : Space_1 N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (weighted_norm_mul_le σ c) y := by
  have hc : ContDiffAt ℝ 2 (fun y : Space_1 N => fun i j => eval_polynomial_matrix c y i j) y :=
    ((cont_diff_on_eval_polynomial_matrix c).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
  have h_ne_zero_624 : ∀ i j, ContDiffAt ℝ 2 (fun y => eval_polynomial_matrix c y i j) y := fun i j =>
    contDiffAt_pi.1 (contDiffAt_pi.1 hc i) j
  have hn : ContDiffAt ℝ 2 (fun y : Space_1 N => (exists_bounded_radical_certificate y : ℂ)) y := ofRealCLM.contDiff.contDiffAt.comp y cont_diff_radical_certificate.contDiffAt
  have h_loc_10773 : ∀ l, ContDiffAt ℝ 2 (fun y : Space_1 N => coordinate_transform_2 y l) y := by
    intro l
    unfold coordinate_transform_2
    refine contDiffAt_pi.2 fun k => contDiffAt_const.sub ?_
    simp only [div_eq_mul_inv]
    refine (((contDiff_apply ℝ ℂ l).contDiffAt).mul (cont_diff_at_star (contDiff_apply ℝ ℂ k).contDiffAt)).mul (hn.inv ?_)
    exact_mod_cast (radical_bound_pos_of_unit hy).ne'
  unfold weighted_norm_mul_le
  refine ContDiffAt.div (ContDiffAt.sum fun l _ => cont_diff_at_of_coordinates h_ne_zero_624 ?_) cont_diff_radical_certificate.contDiffAt (radical_bound_pos_of_unit hy).ne'
  exact contDiffAt_pi.2 fun i => cont_diff_at_dot_product (h_loc_10773 l)
    (contDiffAt_pi.2 fun k => cont_diff_at_polynomial_eval _ contDiffAt_id)

private theorem cont_diff_at_pairing_of_ne_zero {f g : E → Space_1 N} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (eva_108 : f x ≠ 0) : ContDiffAt ℝ 2 (fun y => measurable_fiber_integral_sum (f y) (g y)) x := by
  unfold measurable_fiber_integral_sum
  have hs : ContDiffAt ℝ 2 (fun y => star (f y)) x := contDiffAt_pi.2 fun i => cont_diff_at_star (contDiffAt_pi.1 hf i)
  exact ContDiffAt.div (((cont_diff_radical_certificate.contDiffAt.comp x hf).mul (cont_diff_radical_certificate.contDiffAt.comp x hg)).sub
      ((contDiff_norm_sq ℝ).contDiffAt.comp x (cont_diff_at_dot_product hs hg)))
    ((cont_diff_radical_certificate.contDiffAt.comp x hf).pow 2) (pow_ne_zero 2 (radical_bound_pos_of_unit eva_108).ne')

private theorem fiber_integral_smul (y V : Space_1 N) (a : ℂ) : measurable_fiber_integral_sum y (a • V) = ‖a‖ ^ 2 * measurable_fiber_integral_sum y V := by
  unfold measurable_fiber_integral_sum exists_bounded_radical_certificate
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, dotProduct_smul, ← Finset.mul_sum]
  ring

private theorem block_weight_sum {ι : Type} (s : Finset ι) {f : ι → ℂ → ℝ} {z : ℂ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) z) : mem_weight_subgroup_of_block_diagonal (fun t => ∑ i ∈ s, f i t) z 1 = ∑ i ∈ s, mem_weight_subgroup_of_block_diagonal (f i) z 1 := by
  have exi_115 : fderiv ℝ (fun t => ∑ i ∈ s, f i t) =ᶠ[𝓝 z] fun t => ∑ i ∈ s, fderiv ℝ (f i) t := by
    have h : ∀ᶠ t in 𝓝 z, ∀ i ∈ s, ContDiffAt ℝ 2 (f i) t :=
      (eventually_all_finset s).2 fun i hi => (hf i hi).eventually (by simp)
    filter_upwards [h] with t ht
    exact fderiv_fun_sum fun i hi => (ht i hi).differentiableAt (by norm_num)
  have hd : ∀ i ∈ s, DifferentiableAt ℝ (fderiv ℝ (f i)) z := fun i hi =>
    ((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold mem_weight_subgroup_of_block_diagonal
  rw [exi_115.fderiv_eq, fderiv_fun_sum hd]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [← Finset.sum_add_distrib, Finset.sum_div]

private theorem integrable_on_unit_ball {u : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
    IntegrableOn (fun z => mem_weight_subgroup_of_block_diagonal u z 1) (ball (0 : ℂ) 1) := by
  refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_).mono_set ball_subset_closedBall
  intro z hz
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) z :=
    (((hu z hz).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have : ContinuousAt (fun x => mem_weight_subgroup_of_block_diagonal u x 1) z := by
    unfold mem_weight_subgroup_of_block_diagonal
    exact (((h2.clm_apply continuousAt_const).clm_apply continuousAt_const).add
      ((h2.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const 4
  exact this.continuousWithinAt

theorem analytic_family_transformation (hG : analytic_differential_hypothesis_1) {C : Pair N n} {T : ℝ}
    (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ)
    {X : ℂ → Space_1 N} {c : ℂ → Fin n → Space_1 C.R} {L : ℂ → Fin (n + 1) → Space_1 C.P} (hX : C.complex_coordinate_family_condition_1 T X c L)
    {U : ℂ → Fin n → Fin n → ℂ} (hU : AnalyticOnNhd ℂ U (closedBall 0 1)) {β : ℕ}
    (combine_arithmetic_bounds : ∀ z ∈ ball (0 : ℂ) 1,
      exists_bounded_radical_certificate (X z) ^ β * weighted_norm_mul_le C.field h (X z) ≤ ∑ j, measurable_fiber_integral_sum (X z) (coordinate_representation_binop C.field (X z) (transform_section_component U c z j)))
    (hon : ∀ z ∈ sphere (0 : ℂ) 1,
      exists_bounded_radical_certificate (X z) ^ β * weighted_norm_mul_le C.field h (X z) = ∑ j, measurable_fiber_integral_sum (X z) (coordinate_representation_binop C.field (X z) (transform_section_component U c z j))) :
    ∑ j, ∫ z in ball (0 : ℂ) 1, mem_weight_subgroup_of_block_diagonal (fun t => measurable_fiber_integral_sum (X t) (t • coordinate_representation_binop C.field (X t) (transform_section_component U c t j))) z 1 ≤
      ∫ z in ball (0 : ℂ) 1, mem_weight_subgroup_of_block_diagonal (fun t => ‖t‖ ^ 2 * (exists_bounded_radical_certificate (X t) ^ β * weighted_norm_mul_le C.field h (X t))) z 1 := by
  have h_mem_2113 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := fun z hz => (hX.1 z hz).1.1
  have h_mem_1673 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 X z := fun z hz =>
    ((hX.2.1.1 z hz).contDiffAt).restrict_scalars ℝ
  have hcd : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 c z := fun z hz =>
    ((hX.2.2.1.1 z hz).contDiffAt).restrict_scalars ℝ
  have pairwise_disjoint_1 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 U z := fun z hz => ((hU z hz).contDiffAt).restrict_scalars ℝ
  have noe_100 : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
      ContDiffAt ℝ 2 (fun t => t • coordinate_representation_binop C.field (X t) (transform_section_component U c t j)) z := by
    intro j z hz
    refine contDiffAt_id.smul ?_
    unfold coordinate_representation_binop transform_section_component
    refine contDiffAt_pi.2 fun l => ContDiffAt.sum fun i _ => ?_
    refine ContDiffAt.mul ?_ (cont_diff_at_polynomial_eval _ (h_mem_1673 z hz))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact ContDiffAt.sum fun a _ =>
      (contDiffAt_pi.1 (contDiffAt_pi.1 (pairwise_disjoint_1 z hz) j) a).mul (contDiffAt_pi.1 (contDiffAt_pi.1 (hcd z hz) a) i)
  have hF : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
      ContDiffAt ℝ 2 (fun t => measurable_fiber_integral_sum (X t) (t • coordinate_representation_binop C.field (X t) (transform_section_component U c t j))) z :=
    fun j z hz => cont_diff_at_pairing_of_ne_zero (h_mem_1673 z hz) (noe_100 j z hz) (h_mem_2113 z hz)
  have hsum : ∀ z ∈ ball (0 : ℂ) 1,
      mem_weight_subgroup_of_block_diagonal (fun t => ∑ j, measurable_fiber_integral_sum (X t) (t • coordinate_representation_binop C.field (X t) (transform_section_component U c t j))) z 1 =
        ∑ j, mem_weight_subgroup_of_block_diagonal (fun t => measurable_fiber_integral_sum (X t) (t • coordinate_representation_binop C.field (X t) (transform_section_component U c t j))) z 1 := fun z hz =>
    block_weight_sum Finset.univ fun j _ => hF j z (ball_subset_closedBall hz)
  rw [← integral_finsetSum _ fun j _ => integrable_on_unit_ball (hF j),
    ← setIntegral_congr_fun measurableSet_ball hsum]
  refine ContinuousDerivative_6.ball_boundary_comparison hG (fun z hz => ContDiffAt.sum fun j _ => hF j z hz) (fun z hz => ?_)
    (fun z hz => ?_) (fun z hz => ?_)
  · exact (contDiff_norm_sq ℝ).contDiffAt.mul (((cont_diff_radical_certificate.contDiffAt.comp z (h_mem_1673 z hz)).pow β).mul
      ((weighted_norm_twice_differentiable_at C.field h (h_mem_2113 z hz)).comp z (h_mem_1673 z hz)))
  · simp only [fiber_integral_smul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (combine_arithmetic_bounds z hz) (sq_nonneg _)
  · simp only [fiber_integral_smul, ← hon z hz, mem_sphere_zero_iff_norm.1 hz, one_pow, one_mul]

end w_arith.Hyperbolic_1.Log_1.AnalyticDifferentiation_4
