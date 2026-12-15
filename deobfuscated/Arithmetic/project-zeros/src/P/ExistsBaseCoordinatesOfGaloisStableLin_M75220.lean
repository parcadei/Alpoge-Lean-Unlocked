module

public import P.DistLeOfRareResidueError_M97387
public import P.PolarConeSmulAdd_M19620
public import P.ExistsMaximalIdealOfValuation_M27479
public import P.SquareCornerBounds_M41576
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.FiltrationSumProjection_M65838
public import P.ResidueWeightEqSucc_M71103

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantResidueModel.GaloisExtensions
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

def extension_test_set (h : Ext L) (K : Finset prime_measure_index) : Set h.W.M.F := {x | mem_polar_cone_1 x ∧ supported_on_variables K x}

def extension_set_of_finset (h : Ext L) (K : Finset prime_measure_index) : Set h.W.M.F := {x | supported_on_variables K x}

theorem extension_test_box_cone (K : Finset prime_measure_index) : BoxCone (extension_test_set h K) where
  zero := ⟨fun p _ => (MetricCone.bilinear_form_zero_left p).le, (supported_box_cone_and_closed K).1.zero⟩
  smul c x hx := ⟨hx.1.smul c, (supported_box_cone_and_closed K).1.smul c x hx.2⟩
  box x hx y hy := ⟨(Ext.polar_cone_smul_add h).2.1 x y hx.1 hy.1, (supported_box_cone_and_closed K).1.box x hx.2 y hy.2⟩

theorem box_cone_extension_set (K : Finset prime_measure_index) : BoxCone (extension_set_of_finset h K) := (supported_box_cone_and_closed K).1

theorem extension_test_set_mono {K K' : Finset prime_measure_index} (hK : K ⊆ K') {x : h.W.M.F} (hx : x ∈ extension_test_set h K) : x ∈ extension_test_set h K' :=
  ⟨hx.1, hx.2.mono hK⟩

theorem galois_weight_family_estimate {K K' : Finset prime_measure_index} (hd : Disjoint K K') : ∀ x ∈ extension_test_set h K, ∀ y ∈ extension_set_of_finset h K', matrix_family_bilinear_form x y = 0 := by
  haveI := h.is_dense_of_hypotheses
  intro x hx y hy
  exact bilinear_eq_zero_of_disjoint_support hd hx.1 hx.2 hy

theorem witt_filtration_finset_prod {K K' : Finset prime_measure_index} (hd : Disjoint K K') {x x' y y' : h.W.M.F} (hx : x ∈ extension_test_set h K)
    (hx' : x' ∈ extension_test_set h K) (hy : y ∈ extension_set_of_finset h K') (hy' : y' ∈ extension_set_of_finset h K') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
      matrix_family_bilinear_form (x ⊞₂ y) (x' ⊞₂ y') = matrix_family_bilinear_form x x' + matrix_family_bilinear_form y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  dist_add_le_on_compact (extension_test_box_cone K) (box_cone_extension_set K') (galois_weight_family_estimate hd) hx hx' hy hy'

theorem zero_box_add (x : h.W.M.F) : (0 : h.W.M.F) ⊞₂ x = x := by
  rw [binary_sum_comm, box_zero_eq_top]

theorem invariant_smul (g : residue_coordinate_space) (x : h.W.M.F) : isi_100 (g • x) = isi_100 x := by
  unfold isi_100
  conv_lhs => rw [← pri_109 (X := h.W.M.F) g]
  exact _root_.dist_smul g x 0

structure DisjointConjugateSupports (h : Ext L) (I' : Finset prime_measure_index) (y : h.W.M.F) where
  σ : ℕ → residue_coordinate_space
  J : ℕ → Finset prime_measure_index
  support_condition : ∀ j, supported_on_variables (J j) (σ j • y)
  off : ∀ j, Disjoint (J j) I'
  disjoint_span_image_1 : Pairwise fun j j' => Disjoint (J j) (J j')
  exists_polynomial_lift_with_support : ∀ j, ∃ K : Finset prime_measure_index, Renaming (σ j).1 K ∧ Disjoint I' K

theorem finsupp_dual_coordinate_relation {I I' : Finset prime_measure_index} (hd : Disjoint I I') {y : h.W.M.F} (hy : supported_on_variables I y) :
    Nonempty (DisjointConjugateSupports h I' y) := by
  obtain ⟨σ, J, hc, -⟩ := exists_flat_measure_of_even_prime_power (I := I') (I₁ := I) hd.symm ∅
  have blo_104 : ∀ j, Disjoint (J j) I' := fun j =>
    Finset.disjoint_of_subset_right Finset.subset_union_left (hc.scaled_box_comparison j)
  refine ⟨⟨σ, J, fun j => ?_, blo_104, hc.disjoint_span_image_1, fun j => ⟨I ∪ J j, (residue_index_sets_compatible.renaming (hc.exists_coordinate_basis_extension j)).1, ?_⟩⟩⟩
  · have := supported_on_variables.exists_coordinate_basis_extension (I := ∅) (by rwa [Finset.empty_union]) (hc.exists_coordinate_basis_extension j) (Finset.disjoint_empty_left _)
    rwa [Finset.empty_union] at this
  · exact Finset.disjoint_union_right.2 ⟨hc.disjoint_left_1, (blo_104 j).symm⟩

namespace DisjointConjugateSupports
variable {I' : Finset prime_measure_index} {y : h.W.M.F} (F : DisjointConjugateSupports h I' y)

theorem exists_base_coordinates_of_galois_stable_line {X : Type} [MulAction residue_coordinate_space X] {x : X} (hx : supported_on_variables I' x) (j : ℕ) : F.σ j • x = x := by
  obtain ⟨K, hK, hd⟩ := F.exists_polynomial_lift_with_support j
  exact hx (F.σ j) K hK hd

def c (j : ℕ) : h.W.M.F := F.σ j • y

def K (n : ℕ) : Finset prime_measure_index := (Finset.range n).biUnion F.J

def P (n : ℕ) : h.W.M.F := PrimeLocalAnalysis.large_parameter_bound_add F.c n

def s (z : h.W.M.F) (n : ℕ) : h.W.M.F := F.P n ⊞₂ (n : ℝ≥0) • z

def a (z : h.W.M.F) (n : ℕ) : h.W.M.F := F.c n ⊞₂ z

theorem sum_filtration_increments_zero_1 : F.P 0 = 0 := rfl

theorem partial_sum_succ_2 (n : ℕ) : F.P (n + 1) = F.P n ⊞₂ F.c n := rfl

theorem succ_set_eq_union (n : ℕ) : F.K (n + 1) = F.J n ∪ F.K n := by
  unfold K
  rw [Finset.range_add_one, Finset.biUnion_insert]

theorem stage_subset_succ (n : ℕ) : F.K n ⊆ F.K (n + 1) := by
  rw [succ_set_eq_union]; exact Finset.subset_union_right

theorem block_subset_succ (n : ℕ) : F.J n ⊆ F.K (n + 1) := by
  rw [succ_set_eq_union]; exact Finset.subset_union_left

theorem stage_disjoint_external (n : ℕ) : Disjoint (F.K n) I' :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun j _ => F.off j

theorem disjoint_stage_blocks (n : ℕ) : Disjoint (F.K n) (F.J n) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun j hj => F.disjoint_span_image_1 (Finset.mem_range.1 hj).ne

theorem integrality_test_coeff_eq (n : ℕ) : isi_100 (F.c n) = isi_100 y := invariant_smul _ _

theorem coefficient_mem_extension (n : ℕ) : F.c n ∈ extension_set_of_finset h (F.J n) := F.support_condition n

variable (h_le_2894 : mem_polar_cone_1 y)
include h_le_2894

theorem derivation_variable_mem_supported (n : ℕ) : F.c n ∈ extension_test_set h (F.J n) := ⟨h_le_2894.g (F.σ n), F.support_condition n⟩

theorem cone_of_nonnegative_family (n : ℕ) : F.P n ∈ extension_test_set h (F.K n) := by
  induction n with
  | zero => exact (extension_test_box_cone _).zero
  | succ n ih =>
    rw [partial_sum_succ_2]
    exact (extension_test_box_cone _).box _ (extension_test_set_mono (F.stage_subset_succ n) ih) _ (extension_test_set_mono (F.block_subset_succ n) (F.derivation_variable_mem_supported h_le_2894 n))

theorem norm_sq_sequence (n : ℕ) : isi_100 (F.P n) ^ 2 = n * isi_100 y ^ 2 := by
  induction n with
  | zero => simp [sum_filtration_increments_zero_1, isi_100]
  | succ n ih =>
    have := (witt_filtration_finset_prod (F.disjoint_stage_blocks n) (F.cone_of_nonnegative_family h_le_2894 n) (F.cone_of_nonnegative_family h_le_2894 n) (F.coefficient_mem_extension n) (F.coefficient_mem_extension n)).2.1
    rw [← pairing_self_eq_norm_sq, partial_sum_succ_2]
    change matrix_family_bilinear_form (F.P n ⊞₂ F.c n) (F.P n ⊞₂ F.c n) = _
    rw [this, pairing_self_eq_norm_sq, pairing_self_eq_norm_sq, ih, F.integrality_test_coeff_eq]
    push_cast; ring

variable {z : h.W.M.F} (hz : supported_on_variables I' z)
include hz

theorem partial_sum_succ (n : ℕ) : F.s z (n + 1) = F.s z n ⊞₂ F.a z n := by
  have hd := F.stage_disjoint_external (n + 1)
  have e := (witt_filtration_finset_prod hd (extension_test_set_mono (F.stage_subset_succ n) (F.cone_of_nonnegative_family h_le_2894 n)) (extension_test_set_mono (F.block_subset_succ n) (F.derivation_variable_mem_supported h_le_2894 n))
    ((box_cone_extension_set I').smul (n : ℝ≥0) z hz) hz).2.2
  unfold s a
  rw [e, ← partial_sum_succ_2]
  congr 1
  rw [show ((n + 1 : ℕ) : ℝ≥0) = (n : ℝ≥0) + 1 by push_cast; ring, ← smul_add_smul_same, one_smul]

theorem partial_sum_pairing_eq_mul_sq (n : ℕ) : matrix_family_bilinear_form (F.s z n) (F.a z n) = n * isi_100 z ^ 2 := by
  have hd := F.stage_disjoint_external (n + 1)
  have e := (witt_filtration_finset_prod hd (extension_test_set_mono (F.stage_subset_succ n) (F.cone_of_nonnegative_family h_le_2894 n)) (extension_test_set_mono (F.block_subset_succ n) (F.derivation_variable_mem_supported h_le_2894 n))
    ((box_cone_extension_set I').smul (n : ℝ≥0) z hz) hz).2.1
  unfold s a
  rw [e, galois_weight_family_estimate (F.disjoint_stage_blocks n) _ (F.cone_of_nonnegative_family h_le_2894 n) _ (F.coefficient_mem_extension n), bilinear_form_smul_left, pairing_self_eq_norm_sq]
  simp

theorem peel (n : ℕ) (t : ℝ≥0) : F.P (n + 1) ⊞₂ t • z = F.c n ⊞₂ (F.P n ⊞₂ t • z) := by
  have hd := F.stage_disjoint_external (n + 1)
  have e := (witt_filtration_finset_prod hd (extension_test_set_mono (F.block_subset_succ n) (F.derivation_variable_mem_supported h_le_2894 n)) (extension_test_set_mono (F.stage_subset_succ n) (F.cone_of_nonnegative_family h_le_2894 n))
    (box_cone_extension_set I').zero ((box_cone_extension_set I').smul t z hz)).2.2
  rw [box_zero_eq_top, zero_box_add] at e
  rw [e, binary_sum_comm (F.c n), partial_sum_succ_2]

theorem supported_add_smul_union (n : ℕ) (t : ℝ≥0) : supported_on_variables (F.K n ∪ I') (F.P n ⊞₂ t • z) :=
  (supported_box_cone_and_closed _).1.box _ ((F.cone_of_nonnegative_family h_le_2894 n).2.mono Finset.subset_union_left) _
    (((box_cone_extension_set I').smul t z hz).mono Finset.subset_union_right)

theorem scaled_norm_sq_eq_mul (N : ℕ) : dist (F.s z N) ((N : ℝ≥0) • z) ^ 2 = N * isi_100 y ^ 2 := by
  have e := (witt_filtration_finset_prod (F.stage_disjoint_external N) (F.cone_of_nonnegative_family h_le_2894 N) (extension_test_box_cone _).zero
    ((box_cone_extension_set I').smul (N : ℝ≥0) z hz) ((box_cone_extension_set I').smul (N : ℝ≥0) z hz)).1
  rw [zero_box_add, dist_self] at e
  unfold s
  rw [e, ← F.norm_sq_sequence h_le_2894 N]
  simp [isi_100]

omit h_le_2894 in
theorem mem_closure_of_inverse_and_coordinates (n : ℕ) : F.a z n = F.σ n • (y ⊞₂ z) := by
  rw [smul_box_add, F.exists_base_coordinates_of_galois_stable_line hz]; rfl

omit h_le_2894 hz in
theorem scalar_eq_one_of_eval_eq (z : h.W.M.F) : F.s z 1 = F.a z 0 := by
  unfold s a
  rw [show F.P 1 = F.P 0 ⊞₂ F.c 0 from rfl, sum_filtration_increments_zero_1, zero_box_add]
  simp

omit h_le_2894 hz in
theorem bounded_product_ring_average {z : h.W.M.F} {r o : ℝ} (h_le_1430 : BoundedProductRing h r o y) (h_le_1608 : BoundedProductRing h r o z) {n : ℕ} (hn : 1 ≤ n) :
    BoundedProductRing h (2 * r) (2 * o) (((n : ℝ≥0)⁻¹) • F.s z n) := by
  obtain ⟨y₀, hy₀, hdy⟩ := h_le_1430
  obtain ⟨z₀, hz₀, h_lt_573⟩ := h_le_1608
  set Q : ℕ → h.W.M.F := PrimeLocalAnalysis.large_parameter_bound_add fun j => F.σ j • y₀ with hQ
  have hQR : ∀ k : ℕ, filtration_level_condition (Q k) (k * r) := by
    intro k
    induction k with
    | zero =>
      have := hy₀.smul 0
      rw [MetricCone.nnreal_zero_smul] at this
      simpa [hQ, PrimeLocalAnalysis.large_parameter_bound_add] using this
    | succ k ih =>
      have hk : filtration_level_condition (F.σ k • y₀) r := by
        rw [NormalizedMeasureAction.smul_eq_left_mul_matrix]; exact ArithmeticMeasure_6.filtration_level_action h _ hy₀
      have := ih.box hk
      rw [show ((k + 1 : ℕ) : ℝ) * r = k * r + r by push_cast; ring]
      exact this
  have h_loc_7783 : ∀ k : ℕ, dist (F.P k) (Q k) ≤ k * o := by
    intro k
    induction k with
    | zero => simp [sum_filtration_increments_zero_1, hQ, PrimeLocalAnalysis.large_parameter_bound_add]
    | succ k ih =>
      calc dist (F.P (k + 1)) (Q (k + 1)) ≤ dist (F.P k) (Q k) + dist (F.c k) (F.σ k • y₀) :=
            dist_translate_scaled_sum _ _ _ _
        _ ≤ k * o + o := by
            have : dist (F.c k) (F.σ k • y₀) = dist y y₀ := _root_.dist_smul _ _ _
            linarith
        _ = ((k + 1 : ℕ) : ℝ) * o := by push_cast; ring
  have form_nonneg_of_mem : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨((n : ℝ≥0)⁻¹) • (Q n ⊞₂ (n : ℝ≥0) • z₀), ?_, ?_⟩
  · have := ((hQR n).box (hz₀.smul (n : ℝ≥0))).smul ((n : ℝ≥0)⁻¹)
    convert this using 1
    push_cast
    field_simp
    ring
  · rw [MetricCone.dist_smul_smul]
    have h1 : dist (F.s z n) (Q n ⊞₂ (n : ℝ≥0) • z₀) ≤ n * o + n * o := by
      unfold s
      calc _ ≤ dist (F.P n) (Q n) + dist ((n : ℝ≥0) • z) ((n : ℝ≥0) • z₀) := dist_translate_scaled_sum _ _ _ _
        _ ≤ n * o + n * o := by
            rw [MetricCone.dist_smul_smul]
            have := h_loc_7783 n
            push_cast
            nlinarith [dist_nonneg (x := z) (y := z₀), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (F.s z n) (Q n ⊞₂ (n : ℝ≥0) • z₀)
        ≤ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (n * o + n * o) := by gcongr
      _ = 2 * o := by push_cast; field_simp; ring

end DisjointConjugateSupports

end ExtendedRiemannHypothesis_1.EquivariantResidueModel.GaloisExtensions
