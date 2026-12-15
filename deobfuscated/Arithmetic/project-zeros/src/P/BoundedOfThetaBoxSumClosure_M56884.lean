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

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.OrthogonalCoordinateConditions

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

theorem bounded_of_theta_box_sum_closure (int_109 : siegel_uniformization_1 Z) {J : Set ℝ} {y : W.M.F} (hy : BoxSumClosure (theta_interval_set S n Z J) y) :
    bou_100 Z y := by
  induction hy with
  | pt hx =>
    obtain ⟨t, u, ht, -, rfl⟩ := hx
    exact bounded_optional_residue_weight S ht int_109 u
  | box _ _ ih₁ ih₂ => exact bounded_parameter_set_add ih₁ ih₂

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
    {Y : W.M.F} (hY : BoxSumClosure (theta_interval_set S n Z Iᶜ) Y) :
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
  have key : ∀ {y : W.M.F}, BoxSumClosure (theta_interval_set S n Z Iᶜ) y → bou_100 Z y ∧
      matrix_family_bilinear_form (witt_lift_matrix_condition W Z) y ≤ matrix_family_bilinear_form (homogeneous_mem_span_of_degree_gt S n (fun _ : Fin (r + 1) => pri_103 n (Iᶜ.indicator fun _ => 1)) Z) y := by
    intro y hy
    induction hy with
    | pt hx =>
      obtain ⟨t, u, ht, h_mem_796, rfl⟩ := hx
      refine ⟨bounded_optional_residue_weight S ht int_109 u, le_of_eq ?_⟩
      rw [valuation_matrix_eq_homogeneous_projection S hW int_109, ← residue_weight_eq_of_constant_order S h_loc_24037 (fun _ => rfl) int_109 u,
        ← residue_weight_eq_of_constant_order S h_le_3236 (fun _ => rfl) int_109 u, pairing_residue_weights S h_loc_24037 ht int_109 u, pairing_residue_weights S h_le_3236 ht int_109 u]
      exact complement_projection_distance h_mem_796
    | box _ _ ih₁ ih₂ =>
      refine ⟨bounded_parameter_set_add ih₁.1 ih₂.1, ?_⟩
      rw [bilinear_form_add int_109 ih₁.1 ih₂.1]
      exact (add_le_add ih₁.2 ih₂.2).trans (pairing_box_add_of_opposite _ _ _)
  exact pairing_nonpos_of_le hF (key hY).2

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

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.OrthogonalCoordinateConditions

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

theorem theta_complement_closure_bound (hW : com_125.pri_102) (hn : 1 ≤ n) (int_109 : siegel_uniformization_1 Z) {I : Set ℝ}
    (hI : MeasurableSet I) {t : SignOrderData r} (ht : sign_order_condition_1 n t) (h_mem_796 : sign_order_condition I t) (u : marked_geometric_fiber) {Y : W.M.F}
    (hY : BoxSumClosure (theta_interval_set S n Z Iᶜ) Y) :
    matrix_family_bilinear_form (optional_residue_weight S n t Z u) Y ≤ 0 := by
  choose B hB using fun i => (ht i).2.1
  set c : ℝ≥0 := ∑ i, B i with hc
  have hη := OrthogonalCoordinateConditions.prime_projection_indicator_bound (n := n) hI c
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
  have h_loc_8052 := OrthogonalCoordinateConditions.bounded_of_theta_box_sum_closure S int_109 hY
  have h1 := OrthogonalCoordinateConditions.local_parameter_bound S int_109 ht hη hle u int_109.1 h_loc_8052
  have eval2_smul_of_is_homogeneous : homogeneous_mem_span_of_degree_gt S n (fun _ : Fin (r + 1) => pri_103 n (I.indicator fun _ => c)) Z =
      c • homogeneous_mem_span_of_degree_gt S n (fun _ : Fin (r + 1) => pri_103 n (I.indicator fun _ => 1)) Z := by
    rw [← weighted_span_nnreal_smul S (fun _ => OrthogonalCoordinateConditions.prime_projection_indicator_bound hI 1) c int_109]
    congr 1
    funext α m μ
    simp only [Pi.smul_apply, smul_eq_mul, pri_103]
    split_ifs
    · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
    · simp
  rw [eval2_smul_of_is_homogeneous, bilinear_form_smul_left] at h1
  exact h1.trans (mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg
    (OrthogonalCoordinateConditions.indicator_projection_degree S hW int_109 hI hY))

theorem sign_order_family_bound_2 (hW : com_125.pri_102) (hn : 1 ≤ n) (int_109 : siegel_uniformization_1 Z) {κ : Type} (s : Finset κ)
    (I : κ → Set ℝ) (hI : ∀ k, MeasurableSet (I k)) (hdis : Set.PairwiseDisjoint (s : Set κ) I)
    (t : κ → SignOrderData r) (ht : ∀ k, sign_order_condition_1 n (t k)) (h_mem_796 : ∀ k, sign_order_condition (I k) (t k)) (u : κ → marked_geometric_fiber) :
    isi_100 (prime_power_fiber_scaling_finset_sum s fun k => optional_residue_weight S n (t k) Z (u k)) ^ 2 = ∑ k ∈ s, isi_100 (optional_residue_weight S n (t k) Z (u k)) ^ 2 := by
  classical
  have h_loc_15247 : ∀ (l : List κ) (J : Set ℝ), l ≠ [] → (∀ k ∈ l, sign_order_condition J (t k)) →
      BoxSumClosure (theta_interval_set S n Z J) ((l.map fun k => optional_residue_weight S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := by
    intro l J
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons k l ih =>
      intro _ hl
      have hk : optional_residue_weight S n (t k) Z (u k) ∈ theta_interval_set S n Z J := ⟨t k, u k, ht k, hl k (by simp), rfl⟩
      by_cases eva_108 : l = []
      · subst eva_108
        simpa using BoxSumClosure.pt hk
      · exact BoxSumClosure.box (BoxSumClosure.pt hk) (ih eva_108 fun j hj => hl j (by simp [hj]))
  have h_loc_3471 : ∀ l : List κ, l.Nodup → (∀ k ∈ l, k ∈ s) →
      isi_100 ((l.map fun k => optional_residue_weight S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) ^ 2 =
        (l.map fun k => isi_100 (optional_residue_weight S n (t k) Z (u k)) ^ 2).sum := by
    intro l
    induction l with
    | nil => intro _ _; simp [isi_100]
    | cons k l ih =>
      intro hnd hs
      have h_loc_135 := List.nodup_cons.1 hnd
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      rw [norm_add_sq_1, ih h_loc_135.2 fun j hj => hs j (by simp [hj])]
      have h0 : matrix_family_bilinear_form (optional_residue_weight S n (t k) Z (u k))
          ((l.map fun k => optional_residue_weight S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) = 0 := by
        by_cases eva_108 : l = []
        · subst eva_108
          simp
        · have hon : ∀ j ∈ l, sign_order_condition (I k)ᶜ (t j) := by
            intro j hj i m μ hμ
            have hjk : j ≠ k := fun h => h_loc_135.1 (h ▸ hj)
            have hd : Disjoint (I j) (I k) :=
              hdis (Finset.mem_coe.2 (hs j (by simp [hj]))) (Finset.mem_coe.2 (hs k (by simp))) hjk
            exact h_mem_796 j i m μ fun h_loc_6509 => Set.disjoint_left.1 hd h_loc_6509 (by simpa using hμ)
          have hw := h_loc_15247 l (I k)ᶜ eva_108 hon
          exact le_antisymm (theta_complement_closure_bound S hW hn int_109 (hI k) (ht k) (h_mem_796 k) (u k) hw)
            (OrthogonalCoordinateConditions.optional_residue_pairing_nonneg_1 S int_109 (ht k) (u k) (OrthogonalCoordinateConditions.bounded_of_theta_box_sum_closure S int_109 hw))
      rw [h0]
      ring
  rw [prime_power_fiber_scaling_finset_sum, h_loc_3471 s.toList (Finset.nodup_toList s) fun k hk => Finset.mem_toList.1 hk,
    Finset.sum_map_toList]

theorem three_disjoint_sets_estimate (hW : com_125.pri_102) (hn : 1 ≤ n) (int_109 : siegel_uniformization_1 Z) {I J K : Set ℝ}
    (hI : MeasurableSet I) (blo_104 : MeasurableSet J) (hK : MeasurableSet K) (hIJ : Disjoint I J)
    (hIK : Disjoint I K) (hJK : Disjoint J K) {x y z : W.M.F} (hx : x ∈ theta_interval_set S n Z I)
    (hy : BoxSumClosure (theta_interval_set S n Z J) y) (hz : BoxSumClosure (theta_interval_set S n Z K) z) :
    (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨t, u, ht, h_mem_796, rfl⟩ := hx
  have hyI := OrthogonalCoordinateConditions.box_sum_closure_mono_1 (OrthogonalCoordinateConditions.theta_interval_set_mono S fun μ hμ => Set.disjoint_right.1 hIJ hμ) hy
  have hzI := OrthogonalCoordinateConditions.box_sum_closure_mono_1 (OrthogonalCoordinateConditions.theta_interval_set_mono S fun μ hμ => Set.disjoint_right.1 hIK hμ) hz
  refine OrthogonalCoordinateConditions.add_assoc_of_pairing_eq ?_
  have h1 := theta_complement_closure_bound S hW hn int_109 hI ht h_mem_796 u (BoxSumClosure.box hyI hzI)
  have h2 := OrthogonalCoordinateConditions.optional_residue_pairing_nonneg_1 S int_109 ht u (OrthogonalCoordinateConditions.bounded_of_theta_box_sum_closure S int_109 hy)
  have h3 := OrthogonalCoordinateConditions.optional_residue_pairing_nonneg_1 S int_109 ht u (OrthogonalCoordinateConditions.bounded_of_theta_box_sum_closure S int_109 hz)
  linarith

theorem two_disjoint_sets_estimate (hW : com_125.pri_102) (hn : 1 ≤ n) (int_109 : siegel_uniformization_1 Z) {Δ : Type} {Z' : characteristic_locus → Δ}
    (h_loc_13163 : Indep Z Z') {I J : Set ℝ} (hI : MeasurableSet I) (blo_104 : MeasurableSet J) (hIJ : Disjoint I J)
    {x y w : W.M.F} (hx : BoxSumClosure (theta_interval_set S n Z I) x) (hy : BoxSumClosure (theta_interval_set S n Z J) y) (hw : bou_100 Z' w)
    (h_le_5601 : mem_polar_cone_1 w) :
    (x ⊞₂ y) ⊞₂ w = x ⊞₂ (y ⊞₂ w) := by
  have e := (indep_dist_and_assoc h_loc_13163.symm h_le_5601 hw (OrthogonalCoordinateConditions.bounded_of_theta_box_sum_closure S int_109 hy) (OrthogonalCoordinateConditions.bounded_of_theta_box_sum_closure S int_109 hx)).2
  calc (x ⊞₂ y) ⊞₂ w = w ⊞₂ (y ⊞₂ x) := by rw [binary_sum_comm, binary_sum_comm x y]
    _ = (w ⊞₂ y) ⊞₂ x := e
    _ = x ⊞₂ (y ⊞₂ w) := by rw [binary_sum_comm, binary_sum_comm w y]

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure
