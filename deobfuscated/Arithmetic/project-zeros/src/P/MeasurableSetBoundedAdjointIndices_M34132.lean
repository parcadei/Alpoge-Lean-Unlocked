module
public import P.NonnegativeBoundProfile_M19487
public import P.OptionalResidueWeightCongr_M30889
public import P.PairingResidueWeights_M05742
public import P.UniformizationRowSum_M01645
public import P.HomogeneousFormBound_M62594
public import P.ConeOfNonnegativeFamily_M90789
public import P.DenMulMatrixEqOne_M29024
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.EventuallyNormSubFderivLeSecondVariabl_M94378
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.ResidueCones

open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels Ari_102.Pri_101 MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

theorem box_sum_closure_mono_1 {G G' : Set W.M.F} (h : G ⊆ G') {y : W.M.F} (hy : BoxSumClosure G y) : BoxSumClosure G' y := by
  induction hy with
  | pt hx => exact BoxSumClosure.pt (h hx)
  | box _ _ ih₁ ih₂ => exact BoxSumClosure.box ih₁ ih₂

theorem theta_interval_set_mono {J J' : Set ℝ} (h : J ⊆ J') : theta_interval_set S n Z J ⊆ theta_interval_set S n Z J' := by
  rintro x ⟨t, u, ht, htJ, rfl⟩
  exact ⟨t, u, ht, fun i j μ hμ => htJ i j μ fun h_arg_6527 => hμ (h h_arg_6527), rfl⟩

theorem bounded_of_box_sum_closure {Γ : Type} {V : characteristic_locus → Γ} {G : Set W.M.F} (hG : ∀ x ∈ G, bou_100 V x) {y : W.M.F}
    (hy : BoxSumClosure G y) : bou_100 V y := by
  induction hy with
  | pt hx => exact hG _ hx
  | box _ _ ih₁ ih₂ => exact bounded_parameter_set_add ih₁ ih₂

theorem bounded_of_theta_box_sum_closure (int_109 : siegel_uniformization_1 Z) {J : Set ℝ} {y : W.M.F} (hy : BoxSumClosure (theta_interval_set S n Z J) y) :
    bou_100 Z y :=
  bounded_of_box_sum_closure (G := theta_interval_set S n Z J) (fun _ ⟨_, u, ht, _, hx⟩ => hx ▸ bounded_optional_residue_weight S ht int_109 u) hy

theorem bounded_parameter_of_box_sum_closure (int_109 : siegel_uniformization_1 Z) {J : Set ℝ} {q : W.M.F} (hq : admissible_point q) {y : W.M.F}
    (hy : BoxSumClosure (theta_interval_set S n Z J ∪ {q}) y) : bou_100 Z y := by
  refine bounded_of_box_sum_closure (fun x hx => ?_) hy
  rcases hx with ⟨_, u, ht, _, hx⟩ | hx
  · exact hx ▸ bounded_optional_residue_weight S ht int_109 u
  · rw [Set.mem_singleton_iff] at hx
    exact hx ▸ hq.exists_base_coordinates_of_galois_stable_line Z

theorem optional_residue_pairing_nonneg_1 (int_109 : siegel_uniformization_1 Z) {t : SignOrderData r} (ht : sign_order_condition_1 n t) (u : marked_geometric_fiber) {Y : W.M.F}
    (hY : bou_100 Z Y) : 0 ≤ matrix_family_bilinear_form (optional_residue_weight S n t Z u) Y :=
  residue_pairing_nonneg S ht int_109 u (hY.parameter_condition_of_local int_109.1)

theorem prime_projection_indicator_bound {I : Set ℝ} (hI : MeasurableSet I) (c : ℝ≥0) :
    nonnegative_function_family_bound n (pri_103 n (I.indicator fun _ => c)) :=
  projection_bound_of_measurable (measurable_const.indicator hI)
    ⟨c, fun _ => Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => by positivity)⟩ le_rfl

theorem valuation_matrix_eq_homogeneous_projection (hW : pri_102) (int_109 : siegel_uniformization_1 Z) :
    witt_lift_matrix_condition W Z = homogeneous_mem_span_of_degree_gt S n (fun _ => pri_103 n 1) Z := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hc : ∀ α, siegel_uniformization_1 fun ω => Z ω α := fun α => ((joint_iff_marginals_and_independence (E := fun α ω => Z ω α)).1 int_109).1 α
  rw [valuation_condition_joint_eq_sum (e := fun α ω => Z ω α) int_109 Finset.univ fun ω ω' => by simp [funext_iff]]
  simp only [homogeneous_mem_span_of_degree_gt]
  refine finset_sum_character_congr_1 fun α _ => ?_
  rw [rare_error_matrix_condition S hW le_rfl (hc α)]
  congr 1
  funext ω
  exact (ZMod.natCast_zmod_val _).symm

theorem projection_indicator_add_compl (I : Set ℝ) :
    (fun _ : Fin (r + 1) => pri_103 n (1 : ℝ → ℝ≥0)) =
      (fun _ => pri_103 n (I.indicator fun _ => 1)) + fun _ => pri_103 n (Iᶜ.indicator fun _ => 1) := by
  funext α m μ
  simp only [Pi.add_apply, pri_103]
  split_ifs
  · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
  · simp

theorem complement_projection_distance {I : Set ℝ} {t : SignOrderData r} (ht : sign_order_condition Iᶜ t) :
    sign_order_distance p n (fun _ => pri_103 n 1) t = sign_order_distance p n (fun _ => pri_103 n (Iᶜ.indicator fun _ => 1)) t := by
  unfold sign_order_distance sum_100
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m hm => ?_
  have hm' : m < n := Finset.mem_range.1 hm
  unfold pri_101
  congr 1
  funext μ
  simp only [pri_103, if_pos hm', com_125.mat_100, Set.indicator_apply]
  by_cases hμ : μ ∈ I
  · have h0 : t i m μ = 0 := ht i m μ (by simpa using hμ)
    simp [h0]
  · simp only [Set.indicator]
    split_ifs <;> simp_all

theorem pairing_nonpos_of_le {F a b Y : W.M.F} (hF : F = a ⊞₂ b) (h : matrix_family_bilinear_form F Y ≤ matrix_family_bilinear_form b Y) : matrix_family_bilinear_form a Y ≤ 0 := by
  have h2 := pairing_box_add_of_opposite Y a b
  rw [← hF, matrix_family_pairing_comm Y a, matrix_family_pairing_comm Y b, matrix_family_pairing_comm Y F] at h2
  linarith

theorem indicator_projection_degree (hW : pri_102) (int_109 : siegel_uniformization_1 Z) {I : Set ℝ} (hI : MeasurableSet I)
    {q : W.M.F} (hq : admissible_point q) {Y : W.M.F} (hY : BoxSumClosure (theta_interval_set S n Z Iᶜ ∪ {q}) Y) :
    matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n (fun _ : Fin (r + 1) => pri_103 n (I.indicator fun _ => 1)) Z) Y ≤ 0 := by
  have h_loc_14671 := prime_projection_indicator_bound (n := n) hI 1
  have h_mem_1359 := prime_projection_indicator_bound (n := n) hI.compl 1
  have h1 : nonnegative_function_family_bound n (pri_103 n (1 : ℝ → ℝ≥0)) :=
    projection_bound_of_measurable measurable_const ⟨1, fun _ => le_rfl⟩ le_rfl
  have h_loc_24037 : sign_order_condition_1 n (fun _ : Fin (r + 1) => pri_103 n (1 : ℝ → ℝ≥0)) := fun _ => h1
  have h_le_3236 : sign_order_condition_1 n (fun _ : Fin (r + 1) => pri_103 n (Iᶜ.indicator fun _ => (1 : ℝ≥0))) := fun _ => h_mem_1359
  have hF : witt_lift_matrix_condition W Z = homogeneous_mem_span_of_degree_gt S n (fun _ : Fin (r + 1) => pri_103 n (I.indicator fun _ => 1)) Z ⊞₂
      homogeneous_mem_span_of_degree_gt S n (fun _ : Fin (r + 1) => pri_103 n (Iᶜ.indicator fun _ => 1)) Z := by
    rw [valuation_matrix_eq_homogeneous_projection S hW int_109, projection_indicator_add_compl I]
    exact weighted_construction_add S (fun _ => h_loc_14671) (fun _ => h_mem_1359) int_109
  have key : ∀ {y : W.M.F}, BoxSumClosure (theta_interval_set S n Z Iᶜ ∪ {q}) y → bou_100 Z y ∧
      matrix_family_bilinear_form (witt_lift_matrix_condition W Z) y ≤ matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n (fun _ : Fin (r + 1) => pri_103 n (Iᶜ.indicator fun _ => 1)) Z) y := by
    intro y hy
    induction hy with
    | pt hx =>
      rcases hx with ⟨t, u, ht, h_mem_796, rfl⟩ | hx
      · refine ⟨bounded_optional_residue_weight S ht int_109 u, le_of_eq ?_⟩
        rw [valuation_matrix_eq_homogeneous_projection S hW int_109, ← residue_weight_eq_of_constant_order S h_loc_24037 (fun _ => rfl) int_109 u,
          ← residue_weight_eq_of_constant_order S h_le_3236 (fun _ => rfl) int_109 u, pairing_residue_weights S h_loc_24037 ht int_109 u, pairing_residue_weights S h_le_3236 ht int_109 u]
        exact complement_projection_distance h_mem_796
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        refine ⟨hq.exists_base_coordinates_of_galois_stable_line Z, ?_⟩
        have hN : matrix_family_bilinear_form (witt_lift_matrix_condition W Z) q ≤ 0 := by
          rw [valuation_matrix_eq_homogeneous_projection S hW int_109, ← residue_weight_eq_of_constant_order S h_loc_24037 (fun _ => rfl) int_109 none]
          exact residue_weight_mem_polar_cone S h_loc_24037 int_109 none q hq
        have hP : 0 ≤ matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n (fun _ : Fin (r + 1) => pri_103 n (Iᶜ.indicator fun _ => 1)) Z) q := by
          rw [← residue_weight_eq_of_constant_order S h_le_3236 (fun _ => rfl) int_109 none]
          exact optional_residue_pairing_nonneg_1 S int_109 h_le_3236 none (hq.exists_base_coordinates_of_galois_stable_line Z)
        linarith
    | box _ _ ih₁ ih₂ =>
      refine ⟨bounded_parameter_set_add ih₁.1 ih₂.1, ?_⟩
      rw [bilinear_form_add int_109 ih₁.1 ih₂.1]
      exact (add_le_add ih₁.2 ih₂.2).trans (pairing_box_add_of_opposite _ _ _)
  exact pairing_nonpos_of_le hF (key hY).2

theorem complement_interval_box_sum_bound (hW : pri_102) (int_109 : siegel_uniformization_1 Z) {I : Set ℝ} (hI : MeasurableSet I)
    {t : SignOrderData r} (ht : sign_order_condition_1 n t) (h_mem_796 : sign_order_condition I t) (u : marked_geometric_fiber) {q : W.M.F} (hq : admissible_point q) {Y : W.M.F}
    (hY : BoxSumClosure (theta_interval_set S n Z Iᶜ ∪ {q}) Y) :
    matrix_family_bilinear_form (optional_residue_weight S n t Z u) Y ≤ 0 := by
  choose B hB using fun i => (ht i).2.1
  set c : ℝ≥0 := ∑ i, B i with hc
  have hη := prime_projection_indicator_bound (n := n) hI c
  have hle : ∀ i m μ, t i m μ ≤ pri_103 n (I.indicator fun _ => c) m μ := by
    intro i m μ
    simp only [pri_103]
    split_ifs with hm
    · by_cases hμ : μ ∈ I
      · rw [Set.indicator_of_mem hμ]
        exact (hB i m μ).trans (Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_univ i))
      · rw [h_mem_796 i m μ hμ]
        positivity
    · simp [(ht i).2.2.2 m (not_lt.1 hm)]
  have h_loc_8052 := bounded_parameter_of_box_sum_closure S int_109 hq hY
  have h1 := OrthogonalCoordinateConditions.local_parameter_bound S int_109 ht hη hle u int_109.1 h_loc_8052
  have eval2_smul_of_is_homogeneous : homogeneous_mem_span_of_degree_gt S n (fun _ : Fin (r + 1) => pri_103 n (I.indicator fun _ => c)) Z =
      c • homogeneous_mem_span_of_degree_gt S n (fun _ : Fin (r + 1) => pri_103 n (I.indicator fun _ => 1)) Z := by
    rw [← weighted_span_nnreal_smul S (fun _ => prime_projection_indicator_bound hI 1) c int_109]
    congr 1
    funext α m μ
    simp only [Pi.smul_apply, smul_eq_mul, pri_103]
    split_ifs
    · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
    · simp
  rw [eval2_smul_of_is_homogeneous, bilinear_form_smul_left] at h1
  exact h1.trans (mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg
    (indicator_projection_degree S hW int_109 hI hq hY))

theorem add_assoc_of_pairing_eq {x y z : W.M.F} (h : matrix_family_bilinear_form x (y ⊞₂ z) ≤ matrix_family_bilinear_form x y + matrix_family_bilinear_form x z) :
    (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hu : isi_100 ((x ⊞₂ y) ⊞₂ z) ^ 2 =
      isi_100 x ^ 2 + isi_100 y ^ 2 + 2 * matrix_family_bilinear_form x y + isi_100 z ^ 2 + 2 * matrix_family_bilinear_form (x ⊞₂ y) z := by
    rw [norm_add_sq_1, norm_add_sq_1]
  have wed_100 : isi_100 (x ⊞₂ (y ⊞₂ z)) ^ 2 =
      isi_100 x ^ 2 + (isi_100 y ^ 2 + isi_100 z ^ 2 + 2 * matrix_family_bilinear_form y z) + 2 * matrix_family_bilinear_form x (y ⊞₂ z) := by
    rw [norm_add_sq_1, norm_add_sq_1]
  have homogeneous_component_eq_self_1 : ∀ a : W.M.F, matrix_family_bilinear_form a a = isi_100 a ^ 2 := fun a => by simp only [MetricCone.matrix_family_bilinear_form, dist_self]; ring
  have h1 := pairing_box_add_of_opposite ((x ⊞₂ y) ⊞₂ z) x (y ⊞₂ z)
  have h2 := pairing_box_add_of_opposite ((x ⊞₂ y) ⊞₂ z) y z
  have h3 := pairing_box_add_of_opposite x (x ⊞₂ y) z
  have h_loc_24669 := pairing_box_add_of_opposite x x y
  have h4 := pairing_box_add_of_opposite y (x ⊞₂ y) z
  have h_loc_2751 := pairing_box_add_of_opposite y y x
  have h5 := pairing_box_add_of_opposite z (x ⊞₂ y) z
  rw [binary_sum_comm y x] at h_loc_2751
  have hd : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 = isi_100 ((x ⊞₂ y) ⊞₂ z) ^ 2 +
      isi_100 (x ⊞₂ (y ⊞₂ z)) ^ 2 - 2 * matrix_family_bilinear_form ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) := by
    simp only [MetricCone.matrix_family_bilinear_form]; ring
  have hc1 := matrix_family_pairing_comm ((x ⊞₂ y) ⊞₂ z) x
  have nor_101 := matrix_family_pairing_comm ((x ⊞₂ y) ⊞₂ z) y
  have hc3 := matrix_family_pairing_comm ((x ⊞₂ y) ⊞₂ z) z
  have hlo_110 := matrix_family_pairing_comm y x
  have h_loc_9592 := matrix_family_pairing_comm (x ⊞₂ y) z
  have hxx := homogeneous_component_eq_self_1 x
  have h_loc_7969 := homogeneous_component_eq_self_1 y
  have h_loc_20426 := homogeneous_component_eq_self_1 z
  have hle : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 ≤ 0 := by linarith
  have h0 : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)

theorem polar_cone_mem_add (hW : pri_102) (int_109 : siegel_uniformization_1 Z) {I : Set ℝ} (hI : MeasurableSet I) {x y : W.M.F}
    (hx : x ∈ theta_interval_set S n Z I) (hy : y = 0 ∨ BoxSumClosure (theta_interval_set S n Z Iᶜ) y) (h_le_2894 : mem_polar_cone_1 y) :
    mem_polar_cone_1 (x ⊞₂ y) := by
  obtain ⟨t, u, ht, h_mem_796, rfl⟩ := hx
  intro q hq
  have hw : BoxSumClosure (theta_interval_set S n Z Iᶜ ∪ {q}) (y ⊞₂ q) := by
    rcases hy with rfl | hy
    · rw [zero_box_add_1]
      exact BoxSumClosure.pt (Set.mem_union_right _ (Set.mem_singleton q))
    · exact BoxSumClosure.box (box_sum_closure_mono_1 Set.subset_union_left hy)
        (BoxSumClosure.pt (Set.mem_union_right _ (Set.mem_singleton q)))
  have h1 := complement_interval_box_sum_bound S hW int_109 hI ht h_mem_796 u hq hw
  have hxq := optional_residue_pairing_nonneg_1 S int_109 ht u (hq.exists_base_coordinates_of_galois_stable_line Z)
  have hxy : 0 ≤ matrix_family_bilinear_form (optional_residue_weight S n t Z u) y := by
    rcases hy with rfl | hy
    · simp
    · exact optional_residue_pairing_nonneg_1 S int_109 ht u (bounded_of_theta_box_sum_closure S int_109 hy)
  have polynomial_descent_of_dehomogenization := h_le_2894 q hq
  have h_loc_20502 := add_assoc_of_pairing_eq (x := optional_residue_weight S n t Z u) (y := y) (z := q) (by linarith)
  have e1 := norm_add_sq_1 (optional_residue_weight S n t Z u ⊞₂ y) q
  have e2 := norm_add_sq_1 (optional_residue_weight S n t Z u) (y ⊞₂ q)
  have spe_100 := norm_add_sq_1 (optional_residue_weight S n t Z u) y
  have finite_prime_condition_of_max_valuation_diff := norm_add_sq_1 y q
  rw [h_loc_20502] at e1
  linarith

theorem measurable_parameter_region (a : ℝ) : MeasurableSet (real_parameter_region a) := measurableSet_Ici

theorem measurable_set_bounded_adjoint_indices (a : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    MeasurableSet (bou_104 a B e) :=
  (hB.diff (measurable_parameter_region a)).inter
    (measurableSet_lt (by fun_prop : Continuous fun μ : ℝ => |a - e * μ|).measurable
      (by fun_prop : Continuous fun μ : ℝ => μ / 3).measurable)

theorem measurable_set_scale_transform (a lo : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (scale_set_transform a lo B) :=
  ((measurable_parameter_region a).union
    (Finset.measurableSet_biUnion _ fun e _ => measurable_set_bounded_adjoint_indices a hB e)).compl

theorem disjoint_bounded_adjoint_indices (a : ℝ) (B : Set ℝ) {e e' : ℕ} (h : e ≠ e') :
    Disjoint (bou_104 a B e) (bou_104 a B e') := by
  rw [Set.disjoint_left]
  rintro μ ⟨-, h1⟩ ⟨-, h2⟩
  simp only [Set.mem_setOf_eq] at h1 h2
  obtain ⟨h_le_8729, h1b⟩ := abs_lt.1 h1
  obtain ⟨h_loc_13632, h2b⟩ := abs_lt.1 h2
  have hμ : 0 < μ := by linarith
  rcases lt_or_gt_of_ne h with h' | h'
  · have h'' : (e : ℝ) + 1 ≤ e' := by exact_mod_cast h'
    nlinarith [mul_le_mul_of_nonneg_right h'' hμ.le]
  · have h'' : (e' : ℝ) + 1 ≤ e := by exact_mod_cast h'
    nlinarith [mul_le_mul_of_nonneg_right h'' hμ.le]

theorem sign_order_support_mono {I I' : Set ℝ} (h : I ⊆ I') {t : SignOrderData r} (ht : sign_order_condition I t) : sign_order_condition I' t :=
  fun i j μ hμ => ht i j μ fun h_le_5281 => hμ (h h_le_5281)

theorem sign_order_real_region_condition (a : ℝ) (b c : ℕ → ℝ → ℝ≥0) : sign_order_condition (real_parameter_region a) (sign_order_data_of_two_families r a b c) := by
  intro i j μ hμ
  simp [sign_order_data_of_two_families, Set.indicator, hμ]

theorem sign_order_comparison (a : ℝ) (c : ℕ → ℝ → ℝ≥0) (Gen_100 : ℕ) (B : Set ℝ) (e : ℕ) :
    sign_order_condition (bou_104 a B e) (sign_order_data_of_real_set r a c Gen_100 B e) := by
  intro i j μ hμ
  simp [sign_order_data_of_real_set, Set.indicator, hμ]

theorem sign_order_scale_transform_condition (a lo : ℝ) (b c : ℕ → ℝ → ℝ≥0) (B : Set ℝ) : sign_order_condition (scale_set_transform a lo B) (sign_order_data_of_bound_families r a lo b c B) := by
  intro i j μ hμ
  simp [sign_order_data_of_bound_families, Set.indicator, hμ]

theorem fold_zero_or_box_sum {ι : Type} (t : ι → SignOrderData r) (ht : ∀ k, sign_order_condition_1 n (t k)) (u : ι → marked_geometric_fiber) (J : Set ℝ)
    (l : List ι) (hl : ∀ k ∈ l, sign_order_condition J (t k)) :
    (l.map fun k => optional_residue_weight S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0 = 0 ∨
      BoxSumClosure (theta_interval_set S n Z J) ((l.map fun k => optional_residue_weight S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons k l ih =>
    have hk : optional_residue_weight S n (t k) Z (u k) ∈ theta_interval_set S n Z J := ⟨t k, u k, ht k, hl k (by simp), rfl⟩
    right
    simp only [List.map_cons, List.foldr_cons]
    rcases ih fun j hj => hl j (by simp [hj]) with h | h
    · rw [h, box_zero_eq_top]
      exact BoxSumClosure.pt hk
    · exact BoxSumClosure.box (BoxSumClosure.pt hk) h

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.ResidueCones
