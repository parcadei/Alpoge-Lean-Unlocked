import P.CoordinatePairWeight_M72494

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace modular_matrix_witness

variable {p : ℕ} [Fact p.Prime]

theorem countable_padic_transform : Countable (PrimeLocalAnalysis.padic_matrix_set_transform p) := by
  have h := Algebra.IsAlgebraic.cardinalMk_le_max (ZMod p) (PrimeLocalAnalysis.padic_matrix_set_transform p)
  rw [max_eq_right Cardinal.mk_le_aleph0] at h
  exact Cardinal.mk_le_aleph0_iff.1 h

theorem lifted_field_basis_one {σ : Type} [Fintype σ] [DecidableEq σ] : IntegralDifferentialBasis (1 : Matrix σ σ (witt_vector_ring p)) := by
  rw [IntegralDifferentialBasis, Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrFun hg i
  simpa [Matrix.one_apply, apply_ite (fun x : witt_vector_ring p => x.coeff 0), Finset.sum_apply] using h

theorem lifted_basis_row_operation {A σ : Type} [Fintype σ] [DecidableEq σ] {w : Matrix σ A (witt_vector_ring p)} {α γ : σ} (hαγ : α ≠ γ)
    (t : witt_vector_ring p) (hw : IntegralDifferentialBasis w) : IntegralDifferentialBasis (witt_row_operation α γ t w) := by
  rw [IntegralDifferentialBasis, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ x l, (witt_row_operation α γ t w x l).coeff 0 =
      (w x l).coeff 0 + if x = α then t.coeff 0 * (w γ l).coeff 0 else 0 := fun x l => by
    simp [witt_row_operation, paired_row_transform, WittVector.add_coeff_zero, apply_ite (fun x : witt_vector_ring p => x.coeff 0),
      WittVector.mul_coeff_zero, eq_comm]
  have key := hw (g + Pi.single γ (g α * t.coeff 0)) (by
    rw [← hg]
    funext l
    simp only [row, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.single_apply,
      ite_mul, zero_mul]
    ring)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using key α
  intro x
  by_cases hx : x = γ
  · subst hx; simpa [hα] using key x
  · simpa [Pi.single_apply, hx] using key x

theorem row_operation_one_mul {A σ : Type} [Fintype σ] [DecidableEq σ] (w : Matrix σ A (witt_vector_ring p)) (α γ : σ) (t : witt_vector_ring p) :
    witt_row_operation α γ t (1 : Matrix σ σ (witt_vector_ring p)) * w = witt_row_operation α γ t w := by
  ext x l
  simp [witt_row_operation, paired_row_transform, Matrix.mul_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply, ite_mul]

theorem ideal_tuple_condition_hom_le {K : Type} [Field K] [Infinite K] {Λ : weighted_atlas_transform.ThresholdIndexedPath K} {M N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) (c : weighted_atlas_transform.TranscendentalParameter Λ M) :
    (c.hom φ hφ).ideal_tuple_condition ≤ c.ideal_tuple_condition :=
  MeasureTheory.lintegral_mono fun a => weighted_atlas_transform.IterateGrowthBounds.coefficient_bound_hom_le φ hφ (c.step a)

def projective_extension {X : Type} [Zero X] (y : PrimeLocalAnalysis.padic_matrix_set_transform p → X) (v : OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)) : X := v.elim 0 y

theorem constant_radius_family_estimate {M : Fin_101.{0} (PrimeLocalAnalysis.padic_matrix_set_transform p)} (T : Finset (PrimeLocalAnalysis.padic_matrix_set_transform p)) (hT : T.Nonempty)
    (y : PrimeLocalAnalysis.padic_matrix_set_transform p → M.F) {r δ D : ℝ} (hr : 0 ≤ r) (hy : ∀ t ∈ T, isi_100 (y t) = r)
    {c : weighted_atlas_transform.TranscendentalParameter (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (PrimeLocalAnalysis.padic_matrix_set_transform p) p) M} (hc : c.transcendental_parameter_condition) (con_105 : c.coefficient_bound_of_algebraic_independence ≤ D) (hn : isi_100 c = r)
    (hcon : ∀ t ∈ T, r ^ 2 - δ ≤ weighted_atlas_transform.TranscendentalParameter.estimate_of_single_depth_weight (t : OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)) (y t) c) :
    dist c (((T.card : ℝ≥0)⁻¹) • PrimeLocalAnalysis.linear_relation_space p (T.map ⟨((↑) : PrimeLocalAnalysis.padic_matrix_set_transform p → OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)),
      OnePoint.coe_injective⟩) (projective_extension y)) ^ 2 ≤ 2 * δ + 2 * D / T.card := by
  set N := T.map ⟨((↑) : PrimeLocalAnalysis.padic_matrix_set_transform p → OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)), OnePoint.coe_injective⟩
  set h := PrimeLocalAnalysis.linear_relation_space p N (projective_extension y)
  have H := PrimeLocalAnalysis.transcendental_submodule_condition p N (projective_extension y)
  have hm : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hsum : ∀ ξ : weighted_atlas_transform.TranscendentalParameter (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (PrimeLocalAnalysis.padic_matrix_set_transform p) p) M,
      weighted_atlas_transform.TranscendentalParameter.PolynomialGrowthFiltration N (projective_extension y) ξ = ∑ t ∈ T, weighted_atlas_transform.TranscendentalParameter.estimate_of_single_depth_weight (t : OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)) (y t) ξ - ξ.coefficient_bound_of_algebraic_independence := fun ξ => by
    simp only [weighted_atlas_transform.TranscendentalParameter.PolynomialGrowthFiltration, N, Finset.sum_map]
    rfl
  have low : T.card * (r ^ 2 - δ) - D ≤ matrix_family_bilinear_form c h := by
    have le := H.le c hc
    rw [hsum] at le
    have s := Finset.sum_le_sum hcon
    rw [Finset.sum_const, nsmul_eq_mul] at s
    linarith
  have up : isi_100 h ≤ T.card * r := by
    have e := H.eq
    rw [hsum] at e
    have theta_addition_condition_of_plane_curve : ∀ t ∈ T, weighted_atlas_transform.TranscendentalParameter.estimate_of_single_depth_weight (t : OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)) (y t) h ≤ r * isi_100 h := fun t ht => by
      have l := weighted_atlas_transform.TranscendentalParameter.weight_sub_le_dist_mul_sqrt h (t : OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)) (y t) 0
      rw [weighted_atlas_transform.TranscendentalParameter.estimate_zero, show dist (y t) 0 = isi_100 (y t) from rfl, hy t ht] at l
      linarith
    have s := Finset.sum_le_sum theta_addition_condition_of_plane_curve
    rw [Finset.sum_const, nsmul_eq_mul] at s
    have ideal_tuple_iff : 0 ≤ h.coefficient_bound_of_algebraic_independence := ENNReal.toReal_nonneg
    have n0 := matrix_norm_nonneg h
    nlinarith [mul_nonneg hm.le hr]
  set u := ((T.card : ℝ≥0)⁻¹) • h
  have nu : isi_100 u ≤ r := by
    rw [gauss_valuation_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hm]
    exact up
  have valuation_int_eq_one_of_not_dvd_1 : matrix_family_bilinear_form c u = (T.card : ℝ)⁻¹ * matrix_family_bilinear_form c h := by
    rw [matrix_family_pairing_comm, bilinear_form_smul_left, NNReal.coe_inv, NNReal.coe_natCast, matrix_family_pairing_comm]
  have h_le_6876 : r ^ 2 - δ - D / T.card ≤ matrix_family_bilinear_form c u := by
    rw [valuation_int_eq_one_of_not_dvd_1, le_inv_mul_iff₀ hm]
    have : (T.card : ℝ) * (r ^ 2 - δ - D / T.card) = T.card * (r ^ 2 - δ) - D := by field_simp
    linarith
  rw [dist_sq_eq_symm_integral, hn]
  have := pow_le_pow_left₀ (matrix_norm_nonneg u) nu 2
  have two : 2 * D / T.card = 2 * (D / T.card) := by ring
  linarith

section Rule
variable [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n} {ξ : local_measure_index W n} {κ : ℝ}

def local_measure_bound_1 (ξ : local_measure_index W n) (κ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n)) (α γ : A) (j : Fin n)
    (F : Finset (PrimeLocalAnalysis.padic_matrix_set_transform p)), α ≠ γ → siegel_uniformization_1 (fun ω α => Z α ω) →
    ∃ c, PadicRowComparison ξ κ Z (1 : Matrix A A (witt_vector_ring p)) α γ (coordinate_pair_weight α γ j) F c

theorem witt_matrix_residue_comparison (hR : SumPullbackCompatibility ζ ξ κ) {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype σ] [DecidableEq σ] (Z : A → characteristic_locus → ZMod (p ^ n)) (Z' : A' → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p))
    (w' : Matrix σ A' (witt_vector_ring p)) (a : σ × Fin n → ℝ≥0) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (hZ' : siegel_uniformization_1 (fun ω α => Z' α ω))
    (hw : IntegralDifferentialBasis w) (hw' : IntegralDifferentialBasis w') : isi_100 (ξ Z w a) = isi_100 (ξ Z' w' a) := by
  have e := (hR.gram Z w a a int_109 hw).trans (hR.gram Z' w' a a hZ' hw').symm
  rw [pairing_self_eq_norm_sq, pairing_self_eq_norm_sq] at e
  exact (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 e

omit [NeZero p] in
theorem dist_le_of_near_nonneg_pairing (lim : prime_measure_square_corner_bounds) {x y : W.M.F} {ε : ℝ} (hε : 0 ≤ ε) (h : Pri_101.SquareCornerBounds x y ε) :
    dist x y ≤ ε :=
  (lim p W.M fun _ => x).2.2 x y ε W.mass hε h

theorem residue_matrix_entry_comparison (lim : prime_measure_square_corner_bounds) (trace_bound_of_entry_bounds : residue_independence_condition ξ) (exists_uniformization_lattice : local_measure_bound_1 ξ κ) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) {α γ : σ}
    (j : Fin n) (hαγ : α ≠ γ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (hw : IntegralDifferentialBasis w) (t : PrimeLocalAnalysis.padic_matrix_set_transform p) (t' : witt_vector_ring p)
    (ht : t'.coeff 0 = t) :
    ξ Z (witt_row_operation α γ t' w) (coordinate_pair_weight α γ j) =
      ξ Z (witt_row_operation α γ (WittVector.teichmuller p t) w) (coordinate_pair_weight α γ j) := by
  obtain ⟨E, hE, mab_100⟩ := trace_bound_of_entry_bounds (I := Bool) (τ := fun _ => σ) Z w
    (fun b => witt_row_operation α γ (if b then t' else WittVector.teichmuller p t) 1) (fun _ => coordinate_pair_weight α γ j) int_109 hw
    (fun _ => lifted_basis_row_operation hαγ _ lifted_field_basis_one)
  obtain ⟨c, -, -, B, hB, fib⟩ := exists_uniformization_lattice E α γ j {t} hαγ hE
  have h_loc_9423 : t ∉ B := Finset.disjoint_singleton_right.1 hB
  have sta_101 : ξ E (witt_row_operation α γ t' 1) (coordinate_pair_weight α γ j) =
      ξ E (witt_row_operation α γ (WittVector.teichmuller p t) 1) (coordinate_pair_weight α γ j) :=
    (fib t h_loc_9423 t' ht).1.symm.trans (fib t h_loc_9423 _ (WittVector.teichmuller_coeff_zero p t)).1
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨Φ, -, hΦ, -, -, h⟩ := mab_100 (ε / 2) (half_pos hε)
  have h₁ := dist_le_of_near_nonneg_pairing lim (half_pos hε).le (h true)
  have h₂ := dist_le_of_near_nonneg_pairing lim (half_pos hε).le (h false)
  simp only [ite_true, ite_false, Bool.false_eq_true, row_operation_one_mul, sta_101] at h₁ h₂
  linarith [dist_triangle_left (ξ Z (witt_row_operation α γ t' w) (coordinate_pair_weight α γ j))
    (ξ Z (witt_row_operation α γ (WittVector.teichmuller p t) w) (coordinate_pair_weight α γ j))
    (Pri_101.induced_element_map hΦ (ξ E (witt_row_operation α γ (WittVector.teichmuller p t) 1) (coordinate_pair_weight α γ j)))]

theorem witt_matrix_estimate (lim : prime_measure_square_corner_bounds) (trace_bound_of_entry_bounds : residue_independence_condition ξ) (hR : SumPullbackCompatibility ζ ξ κ) (exists_uniformization_lattice : local_measure_bound_1 ξ κ)
    {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → characteristic_locus → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_ring p)) {α γ : σ} (j : Fin n) (hαγ : α ≠ γ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (hw : IntegralDifferentialBasis w)
    (T : Finset (PrimeLocalAnalysis.padic_matrix_set_transform p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : weighted_atlas_transform.TranscendentalParameter (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (PrimeLocalAnalysis.padic_matrix_set_transform p) p) W.M, c.transcendental_parameter_condition ∧
      c.coefficient_bound_of_algebraic_independence ≤ paired_integrals_eq_diagonal n κ (fun i => coordinate_pair_weight α γ j (α, i)) - paired_integrals_eq_diagonal n κ (fun i => coordinate_pair_weight α γ j (γ, i)) ∧
      isi_100 c = isi_100 (ξ Z w (coordinate_pair_weight α γ j)) ∧ ∀ t ∈ T,
        dist (c.exi_113 t) (ξ Z (witt_row_operation α γ (WittVector.teichmuller p t) w) (coordinate_pair_weight α γ j)) ≤ ε ∧
        isi_100 (ξ Z w (coordinate_pair_weight α γ j)) ^ 2 ≤ c.estimate_of_single_depth_weight t (c.exi_113 t) := by
  obtain ⟨E, hE, mab_100⟩ := trace_bound_of_entry_bounds (I := T) (τ := fun _ => σ) Z w
    (fun t => witt_row_operation α γ (WittVector.teichmuller p t.1) 1) (fun _ => coordinate_pair_weight α γ j) int_109 hw
    (fun _ => lifted_basis_row_operation hαγ _ lifted_field_basis_one)
  obtain ⟨c, fin, dg, B, hB, fib⟩ := exists_uniformization_lattice E α γ j T hαγ hE
  obtain ⟨Φ, -, hΦ, -, -, h⟩ := mab_100 ε hε
  have exists_homogeneous_filtration_family : ∀ t ∉ B, c.exi_113 t = ξ E (witt_row_operation α γ (WittVector.teichmuller p t) 1) (coordinate_pair_weight α γ j) ∧
      isi_100 (ξ E 1 (coordinate_pair_weight α γ j)) ^ 2 ≤
        c.estimate_of_single_depth_weight t (ξ E (witt_row_operation α γ (WittVector.teichmuller p t) 1) (coordinate_pair_weight α γ j)) :=
    fun t ht => fib t ht _ (WittVector.teichmuller_coeff_zero p t)
  have h_loc_22440 : isi_100 (ξ E 1 (coordinate_pair_weight α γ j)) = isi_100 (ξ Z w (coordinate_pair_weight α γ j)) :=
    witt_matrix_residue_comparison hR E Z 1 w _ hE int_109 lifted_field_basis_one hw
  have Dg := ideal_tuple_condition_hom_le Φ (hΦ Unit) c
  refine ⟨c.hom Φ (hΦ Unit), ne_top_of_le_ne_top fin Dg, (ENNReal.toReal_mono fin Dg).trans dg, ?_,
    fun t ht => ⟨?_, ?_⟩⟩
  · obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset B
    have iso : ∀ x : W.M.F, isi_100 (Fin_101.map_mem_cone_of_maps_generators Φ (hΦ Unit) x) = isi_100 x := fun x => by
      have d := (Fin_101.isometry_cone_map Φ (hΦ Unit)).dist_eq x 0
      rw [Fin_101.cone_map_zero] at d
      exact d
    rw [← weighted_atlas_transform.TranscendentalParameter.integrality_invariant_under_modification_1 _ (t₀ : OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)), weighted_atlas_transform.TranscendentalParameter.hom_apply_fiber, iso, (exists_homogeneous_filtration_family t₀ ht₀).1]
    exact witt_matrix_residue_comparison hR E Z _ w _ hE int_109 (lifted_basis_row_operation hαγ _ lifted_field_basis_one) hw
  · have d := dist_le_of_near_nonneg_pairing lim hε.le (h ⟨t, ht⟩)
    rw [weighted_atlas_transform.TranscendentalParameter.hom_apply_fiber, (exists_homogeneous_filtration_family t (Finset.disjoint_right.1 hB ht)).1]
    simpa only [row_operation_one_mul] using d
  · rw [weighted_atlas_transform.TranscendentalParameter.hom_apply_fiber, weighted_atlas_transform.TranscendentalParameter.depth_weight_map, ← h_loc_22440]
    have f := exists_homogeneous_filtration_family t (Finset.disjoint_right.1 hB ht)
    rw [f.1]
    exact f.2

theorem tendsto_const_div_succ (C : ℝ) : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat C)
  simpa only [Nat.cast_add, Nat.cast_one] using h

theorem exists_eventual_residue_bound (lim : prime_measure_square_corner_bounds) (trace_bound_of_entry_bounds : residue_independence_condition ξ) (hR : SumPullbackCompatibility ζ ξ κ) (exists_uniformization_lattice : local_measure_bound_1 ξ κ)
    {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → characteristic_locus → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_ring p)) {α γ : σ} (j : Fin n) (F : Finset (PrimeLocalAnalysis.padic_matrix_set_transform p)) (hαγ : α ≠ γ)
    (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (hw : IntegralDifferentialBasis w) : ∃ c, PadicRowComparison ξ κ Z w α γ (coordinate_pair_weight α γ j) F c := by
  have := countable_padic_transform (p := p)
  have : Denumerable (PrimeLocalAnalysis.padic_matrix_set_transform p) := (nonempty_denumerable _).some
  have := Mri_100.exists_field_model_of_saturation (L := weighted_atlas_transform.IterateGrowthBounds (weighted_atlas_transform.ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring (PrimeLocalAnalysis.padic_matrix_set_transform p) p) W.M)
  set q : ℕ ≃ PrimeLocalAnalysis.padic_matrix_set_transform p := (Denumerable.eqv (PrimeLocalAnalysis.padic_matrix_set_transform p)).symm
  set e := coordinate_pair_weight α γ j
  set D := paired_integrals_eq_diagonal n κ (fun i => e (α, i)) - paired_integrals_eq_diagonal n κ (fun i => e (γ, i))
  set r := isi_100 (ξ Z w e)
  set z : PrimeLocalAnalysis.padic_matrix_set_transform p → W.M.F := fun t => ξ Z (witt_row_operation α γ (WittVector.teichmuller p t) w) e
  set T : ℕ → Finset (PrimeLocalAnalysis.padic_matrix_set_transform p) := fun k => (Finset.range (k + 1)).map q.toEmbedding
  have hr : 0 ≤ r := matrix_norm_nonneg _
  have hz : ∀ t, isi_100 (z t) = r := fun t => witt_matrix_residue_comparison hR Z Z _ w e int_109 int_109 (lifted_basis_row_operation hαγ _ hw) hw
  have mem_of_commutator_vanishes : ∀ t k, q.symm t ≤ k → t ∈ T k := fun t k h =>
    Finset.mem_map.2 ⟨q.symm t, Finset.mem_range.2 (by omega), q.apply_symm_apply t⟩
  choose c fin dg norm mab_100 using fun k : ℕ =>
    witt_matrix_estimate lim trace_bound_of_entry_bounds hR exists_uniformization_lattice Z w j hαγ int_109 hw (T k) (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  have con : ∀ k, ∀ t ∈ T k, r ^ 2 - r / ((k : ℝ) + 1) ≤ (c k).estimate_of_single_depth_weight t (z t) := fun k t ht => by
    have l := weighted_atlas_transform.TranscendentalParameter.weight_sub_le_dist_mul_sqrt (c k) (t : OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)) ((c k).exi_113 t) (z t)
    have d := mul_le_mul_of_nonneg_right (mab_100 k t ht).1 (matrix_norm_nonneg (c k))
    rw [norm k] at d l
    have : 1 / ((k : ℝ) + 1) * r = r / ((k : ℝ) + 1) := by ring
    linarith [(mab_100 k t ht).2]
  have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans (dg 0)
  have analytic_bound_half_ball : CauchySeq c := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * √((2 * r + 2 * D) / ((N : ℝ) + 1))) (fun k l N hk hl => ?_) ?_
    · have card : ((T N).card : ℝ) = (N : ℝ) + 1 := by simp [T]
      have bound : ∀ m, N ≤ m → dist (c m) (((T N).card : ℝ≥0)⁻¹ • PrimeLocalAnalysis.linear_relation_space p ((T N).map
          ⟨((↑) : PrimeLocalAnalysis.padic_matrix_set_transform p → OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)), OnePoint.coe_injective⟩) (projective_extension z)) ≤
            √((2 * r + 2 * D) / ((N : ℝ) + 1)) := fun m hm => by
        refine Real.le_sqrt_of_sq_le ?_
        have le := constant_radius_family_estimate (T N) ⟨q 0, mem_of_commutator_vanishes _ N (by simp)⟩ z hr (fun t _ => hz t) (fin m) (dg m) (norm m)
          (δ := r / ((N : ℝ) + 1)) fun t ht => by
            have mono : r / ((m : ℝ) + 1) ≤ r / ((N : ℝ) + 1) :=
              div_le_div_of_nonneg_left hr (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
            have sub : T N ⊆ T m := Finset.map_subset_map.2 fun x hx => by
              simp only [Finset.mem_range] at hx ⊢; omega
            linarith [con m t (sub ht)]
        rw [card] at le
        have : 2 * (r / ((N : ℝ) + 1)) + 2 * D / ((N : ℝ) + 1) = (2 * r + 2 * D) / ((N : ℝ) + 1) := by ring
        linarith
      linarith [dist_triangle_right (c k) (c l) (((T N).card : ℝ≥0)⁻¹ • PrimeLocalAnalysis.linear_relation_space p ((T N).map
          ⟨((↑) : PrimeLocalAnalysis.padic_matrix_set_transform p → OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)), OnePoint.coe_injective⟩) (projective_extension z)), bound k hk,
        bound l hl]
    · have h := ((Real.continuous_sqrt.tendsto 0).comp (tendsto_const_div_succ (2 * r + 2 * D))).const_mul 2
      simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using h
  obtain ⟨c', lim'⟩ := cauchySeq_tendsto_of_complete analytic_bound_half_ball
  have Dg : c'.ideal_tuple_condition ≤ ENNReal.ofReal D := by
    refine (weighted_atlas_transform.TranscendentalParameter.ideal_tuple_le_liminf c' c lim').trans (Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_))
    rw [← ENNReal.ofReal_toReal (fin k)]
    exact ENNReal.ofReal_le_ofReal (dg k)
  have arithmetic_matrix_domain_of_action : c'.transcendental_parameter_condition := ne_top_of_le_ne_top ENNReal.ofReal_ne_top Dg
  have h_loc_16405 := tendsto_iff_dist_tendsto_zero.1 lim'
  have h_loc_16698 : ∀ s : OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p), Tendsto (fun k => (c k).exi_113 s) atTop (𝓝 (c'.exi_113 s)) := fun s =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => weighted_atlas_transform.TranscendentalParameter.controlled_differential_dist_le _ _ s) h_loc_16405)
  have h_loc_6007 : ∀ t : PrimeLocalAnalysis.padic_matrix_set_transform p, c'.exi_113 t = z t := fun t => by
    refine dist_le_zero.1 (le_of_tendsto_of_tendsto ((h_loc_16698 t).dist tendsto_const_nhds) (tendsto_const_div_succ 1)
      (eventually_atTop.2 ⟨q.symm t, fun k hk => (mab_100 k t (mem_of_commutator_vanishes t k hk)).1⟩))
  have h_loc_8464 : ∀ t : PrimeLocalAnalysis.padic_matrix_set_transform p, r ^ 2 ≤ c'.estimate_of_single_depth_weight t (z t) := fun t => by
    have exists_related_test_points : Tendsto (fun k : ℕ => r ^ 2 - r / ((k : ℝ) + 1) - r * dist (c k) c') atTop (𝓝 (r ^ 2 - 0 - r * 0)) :=
      (tendsto_const_nhds.sub (tendsto_const_div_succ r)).sub (h_loc_16405.const_mul r)
    rw [sub_zero, mul_zero, sub_zero] at exists_related_test_points
    refine le_of_tendsto exists_related_test_points (eventually_atTop.2 ⟨q.symm t, fun k hk => ?_⟩)
    have l := weighted_atlas_transform.TranscendentalParameter.depth_weight_lipschitz_bound (c k) c' (t : OnePoint (PrimeLocalAnalysis.padic_matrix_set_transform p)) (z t)
    rw [hz] at l
    linarith [con k t (mem_of_commutator_vanishes t k hk)]
  refine ⟨c', arithmetic_matrix_domain_of_action, ENNReal.toReal_le_of_le_ofReal hD Dg, ∅, Finset.disjoint_empty_left F, fun t _ t' ht => ?_⟩
  rw [residue_matrix_entry_comparison lim trace_bound_of_entry_bounds exists_uniformization_lattice Z w j hαγ int_109 hw t t' ht]
  exact ⟨h_loc_6007 t, h_loc_8464 t⟩

end Rule

end modular_matrix_witness
theorem exists_modular_matrix : modular_matrix_witness := by
  intro lim p _ _ W n ζ ξ κ _ _ _ _ trace_bound_of_entry_bounds hR exists_uniformization_lattice A σ _ _ _ _ Z w α γ j F hαγ int_109 hw
  exact modular_matrix_witness.exists_eventual_residue_bound lim trace_bound_of_entry_bounds hR exists_uniformization_lattice Z w j F hαγ int_109 hw

end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition
