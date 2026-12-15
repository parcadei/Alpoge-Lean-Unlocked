module
public import P.SignOrderDataOfWeights_M46995
public import P.ResidueFrameEstimate_M00577
public import P.FactorialBoundUniformization_M57454
public import P.SignOrderBoundOfSection_M37129
public import P.WittMatrixEstimate_M91437
public import P.ConeDistanceSqEqSum_M58749
public import P.AbsAdjointWeightLeHalf_M66721

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegrals
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.IntegrableProduct

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r : ℕ}

private theorem projection_affine_apply (X Y : ℝ → ℝ≥0) (i : Fin (r + 1)) :
    sign_order_data_of_weights r (com_125.Cone.pri_103 1 X) (com_125.Cone.pri_103 1 Y) i = com_125.Cone.pri_103 1 ((r - (i : ℕ)) • X + Y) := by
  funext m
  simp only [sign_order_data_of_weights, com_125.Cone.pri_103]
  split_ifs <;> simp

private theorem pairing_prime_projection_one {X Y : ℝ → ℝ≥0} (hX : measurable_weight_condition X) (hY : measurable_weight_condition Y) :
    sign_order_condition_1 1 (sign_order_data_of_weights r (com_125.Cone.pri_103 1 X) (com_125.Cone.pri_103 1 Y)) := by
  intro i
  rw [projection_affine_apply]
  obtain ⟨hXm, is_degree_bound, hBX⟩ := hX
  obtain ⟨h_le_4947, ternary_matrix, scale_eq⟩ := hY
  refine com_125.Cone.projection_bound_of_measurable ((hXm.const_smul _).add h_le_4947) ⟨(r - (i : ℕ)) • is_degree_bound + ternary_matrix, fun μ => ?_⟩ le_rfl
  simp only [Pi.add_apply, Pi.smul_apply]
  exact add_le_add (by gcongr; exact hBX μ) (scale_eq μ)

private theorem subspace_comparison_nonneg (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ com_125.Cone.subspace_comparison p n a b :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

private theorem sum_projective_coefficients {κ : Type} [Fintype κ] (U : κ → Set ℝ) (μ : κ → ℝ) {a : SignOrderData r}
    (f : Fin (r + 1) → ℝ → ℝ≥0) (ha : ∀ i, a i = com_125.Cone.pri_103 1 (f i)) (i : Fin (r + 1)) :
    ∑ k, eq_zero_of_forall_lie_eq_zero (projective_coefficient a (μ k)) (U k) i =
      com_125.Cone.pri_103 1 (∑ k, (f i (μ k) / (μ k).toNNReal) • recursive_weight_bound (U k)) := by
  funext m x
  simp only [Finset.sum_apply, eq_zero_of_forall_lie_eq_zero, projective_coefficient, ha, com_125.Cone.pri_103]
  split_ifs <;> simp [Finset.sum_apply]

private theorem sum_recursive_weight_bound {κ : Type} [Fintype κ] (U : κ → Set ℝ) (μ : κ → ℝ) (X Y : ℝ → ℝ≥0) (k : ℕ) :
    ∑ j, ((k • X + Y) (μ j) / (μ j).toNNReal) • recursive_weight_bound (U j) =
      k • ∑ j, (X (μ j) / (μ j).toNNReal) • recursive_weight_bound (U j) + ∑ j, (Y (μ j) / (μ j).toNNReal) • recursive_weight_bound (U j) := by
  funext x
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
    Pi.natCast_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [add_div, add_mul, mul_div_assoc, mul_assoc]

private theorem exists_polynomial_of_sized (hW : com_125.pri_102) (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hω : ∀ v, measurable_weight_condition (ω v)) (hc : ∀ v, measurable_weight_condition (c v)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (κ : Type) (_ : Fintype κ) (U : κ → Set ℝ) (a b : OnePoint (ZMod p) → κ → ℝ≥0),
      (∀ k, IsOpen (U k) ∧ U k ⊆ ima_100 p ∧ ∃ lam : ℝ≥0, AffineRelationSystem p (recursive_weight_bound (U k)) lam) ∧
      Pairwise (Function.onFun Disjoint U) ∧
      (∀ v, ∑ i, com_125.Cone.subspace_comparison p 1 (sign_order_data_of_weights r (com_125.Cone.pri_103 1 (ω v)) (com_125.Cone.pri_103 1 (c v)) i)
        (sign_order_data_of_weights r (com_125.Cone.pri_103 1 (∑ k, a v k • recursive_weight_bound (U k))) (com_125.Cone.pri_103 1 (∑ k, b v k • recursive_weight_bound (U k))) i) ≤ δ) ∧
      (∀ v, com_125.Cone.subspace_comparison p 1 (com_125.Cone.pri_103 1 (ω v)) (com_125.Cone.pri_103 1 (∑ k, a v k • recursive_weight_bound (U k))) ≤ δ) ∧
      (∀ v, com_125.Cone.subspace_comparison p 1 (com_125.Cone.pri_103 1 (c v)) (com_125.Cone.pri_103 1 (∑ k, b v k • recursive_weight_bound (U k))) ≤ δ) := by
  let A : Fin 3 × OnePoint (ZMod p) → SignOrderData r := fun j =>
    if j.1 = 0 then sign_order_data_of_weights r (com_125.Cone.pri_103 1 (ω j.2)) (com_125.Cone.pri_103 1 (c j.2))
    else if j.1 = 1 then fun _ => com_125.Cone.pri_103 1 (ω j.2) else fun _ => com_125.Cone.pri_103 1 (c j.2)
  have h_ne_zero_861 : ∀ v, A (0, v) = sign_order_data_of_weights r (com_125.Cone.pri_103 1 (ω v)) (com_125.Cone.pri_103 1 (c v)) := fun v => by
    simp [A]
  have hA1 : ∀ v, A (1, v) = fun _ => com_125.Cone.pri_103 1 (ω v) := fun v => by simp [A]
  have hA2 : ∀ v, A (2, v) = fun _ => com_125.Cone.pri_103 1 (c v) := fun v => by simp [A]
  have hst : ∀ {X : ℝ → ℝ≥0}, measurable_weight_condition X → com_125.nonnegative_function_family_bound 1 (com_125.Cone.pri_103 1 X) := fun hX =>
    com_125.Cone.projection_bound_of_measurable hX.1 hX.2 le_rfl
  have hA : ∀ j, sign_order_condition_1 1 (A j) := by
    rintro ⟨t, v⟩
    fin_cases t
    · simp only [Fin.zero_eta]; rw [h_ne_zero_861]; exact pairing_prime_projection_one (hω v) (hc v)
    · simp only [Fin.mk_one]; rw [hA1]; exact fun _ => hst (hω v)
    · rw [show ((⟨2, by omega⟩ : Fin 3), v) = ((2 : Fin 3), v) from rfl, hA2]; exact fun _ => hst (hc v)
  obtain ⟨κ, hκ, U, μ, hU, hdisj, -, -, happ⟩ := witt_matrix_estimate (p := p) hW A hA hδ
  refine ⟨κ, hκ, U, fun v k => ω v (μ k) / (μ k).toNNReal, fun v k => c v (μ k) / (μ k).toNNReal,
    hU, hdisj, fun v => ?_, fun v => ?_, fun v => ?_⟩
  · beta_reduce
    have h := happ (0, v)
    have e : ∀ i, ∑ k, eq_zero_of_forall_lie_eq_zero (projective_coefficient (sign_order_data_of_weights r (com_125.Cone.pri_103 1 (ω v)) (com_125.Cone.pri_103 1 (c v))) (μ k)) (U k) i =
        sign_order_data_of_weights r (com_125.Cone.pri_103 1 (∑ k, (ω v (μ k) / (μ k).toNNReal) • recursive_weight_bound (U k)))
          (com_125.Cone.pri_103 1 (∑ k, (c v (μ k) / (μ k).toNNReal) • recursive_weight_bound (U k))) i := fun i => by
      rw [sum_projective_coefficients U μ (fun i => (r - (i : ℕ)) • ω v + c v) (fun i => projection_affine_apply _ _ i),
        projection_affine_apply, sum_recursive_weight_bound]
    rw [h_ne_zero_861] at h
    simp only [e] at h
    exact h
  · beta_reduce
    have h := happ (1, v)
    have e : ∀ i, ∑ k, eq_zero_of_forall_lie_eq_zero (projective_coefficient (fun _ : Fin (r + 1) => com_125.Cone.pri_103 1 (ω v)) (μ k)) (U k) i =
        com_125.Cone.pri_103 1 (∑ k, (ω v (μ k) / (μ k).toNNReal) • recursive_weight_bound (U k)) := fun i =>
      sum_projective_coefficients U μ (fun _ => ω v) (fun _ => rfl) i
    rw [hA1] at h
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have h0 := subspace_comparison_nonneg (p := p) 1 (com_125.Cone.pri_103 1 (ω v))
      (com_125.Cone.pri_103 1 (∑ k, (ω v (μ k) / (μ k).toNNReal) • recursive_weight_bound (U k)))
    have hr : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    push_cast at h
    nlinarith
  · beta_reduce
    have h := happ (2, v)
    have e : ∀ i, ∑ k, eq_zero_of_forall_lie_eq_zero (projective_coefficient (fun _ : Fin (r + 1) => com_125.Cone.pri_103 1 (c v)) (μ k)) (U k) i =
        com_125.Cone.pri_103 1 (∑ k, (c v (μ k) / (μ k).toNNReal) • recursive_weight_bound (U k)) := fun i =>
      sum_projective_coefficients U μ (fun _ => c v) (fun _ => rfl) i
    rw [hA2] at h
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have h0 := subspace_comparison_nonneg (p := p) 1 (com_125.Cone.pri_103 1 (c v))
      (com_125.Cone.pri_103 1 (∑ k, (c v (μ k) / (μ k).toNNReal) • recursive_weight_bound (U k)))
    have hr : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    push_cast at h
    nlinarith

omit [Fact p.Prime] in
private theorem cone_closed_weighted_sum (hW : com_125.pri_102) {κ : Type} [Fintype κ] (U : κ → Set ℝ)
    (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ ima_100 p) (a : κ → ℝ≥0) : measurable_weight_condition (∑ k, a k • recursive_weight_bound (U k)) := by
  refine ⟨?_, ∑ k, a k * (p : ℝ≥0), fun μ => ?_⟩
  · have h := Finset.measurable_sum (f := fun k => a k • recursive_weight_bound (U k)) Finset.univ fun k _ =>
      (measurable_real_toNNReal.indicator (hU k).1.measurableSet).const_smul (a k)
    convert h using 1
    funext μ
    simp [Finset.sum_apply]
  rw [Finset.sum_apply]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, recursive_weight_bound]
  gcongr
  by_cases h : μ ∈ U k
  · have h' := (hU k).2 h
    rw [hW.1 p] at h'
    rw [Set.indicator_of_mem h, Real.toNNReal_le_iff_le_coe]
    exact_mod_cast h'.2.le
  · rw [Set.indicator_of_notMem h]
    exact bot_le

private theorem height_bound_nonneg (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (j : ℕ) :
    0 ≤ bound p r N ω c j :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fact p.Prime] in
private theorem local_mean_sub (f g : ℝ → ℝ≥0) : com_125.mat_100 p (f - g) = com_125.mat_100 p f - com_125.mat_100 p g := by
  funext μ
  simp only [com_125.mat_100, Set.indicator, Pi.sub_apply]
  split_ifs <;> simp

omit [W.IsDense] in
private theorem optional_weight_congr {n : ℕ} {a b : SignOrderData r} (h : ∀ i m, com_125.mat_100 p (a i m) = com_125.mat_100 p (b i m))
    (Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)) (v : marked_geometric_fiber) : optional_residue_weight S n a Z v = optional_residue_weight S n b Z v := by
  have hc : ∀ (c d : ℕ → ℝ → ℝ≥0), (∀ m, com_125.mat_100 p (c m) = com_125.mat_100 p (d m)) → ∀ E : characteristic_locus → ZMod (p ^ n),
      com_125.sum_filtration_increments S n c E = com_125.sum_filtration_increments S n d E := by
    intro c d hcd E
    have e : ∀ m, com_125.mat_100 p (c m - c (m + 1)) = com_125.mat_100 p (d m - d (m + 1)) := fun m => by
      rw [local_mean_sub, local_mean_sub, hcd, hcd]
    simp only [com_125.sum_filtration_increments, e]
  have hm : ∀ (c d : SignOrderData r), (∀ i m, com_125.mat_100 p (c i m) = com_125.mat_100 p (d i m)) →
      ∀ E : characteristic_locus → Fin (r + 1) → ZMod (p ^ n), com_125.Cone.homogeneous_mem_span_of_degree_gt S n c E = com_125.Cone.homogeneous_mem_span_of_degree_gt S n d E := by
    intro c d hcd E
    simp only [com_125.Cone.homogeneous_mem_span_of_degree_gt]
    congr 1
    funext i
    exact hc _ _ (hcd i) _
  cases v with
  | none => exact hm _ _ (fun i m => h (Fin.rev i) m) _
  | some v => exact hm _ _ h _

omit [Fact p.Prime] in
private theorem local_mean_square_estimate_1 (X Y : ℝ → ℝ≥0) (i : Fin (r + 1)) (m : ℕ) :
    com_125.mat_100 p (sign_order_data_of_weights r (com_125.Cone.pri_103 1 X) (com_125.Cone.pri_103 1 Y) i m) =
      com_125.mat_100 p (sign_order_data_of_weights r (com_125.Cone.pri_103 1 (com_125.mat_100 p X)) (com_125.Cone.pri_103 1 (com_125.mat_100 p Y)) i m) := by
  funext μ
  simp only [sign_order_data_of_weights, com_125.Cone.pri_103, com_125.mat_100, Set.indicator]
  split_ifs <;> simp_all

omit [Fact p.Prime] in
private theorem local_mean_mem_cone (hW : com_125.pri_102) {f : ℝ → ℝ≥0} (hf : measurable_bounded_on_fundamental_interval p f) :
    measurable_weight_condition (com_125.mat_100 p f) := by
  obtain ⟨hm, B, hB⟩ := hf
  refine ⟨hm.indicator (by rw [hW.1 p]; exact measurableSet_Ioo), B, fun μ => ?_⟩
  simp only [com_125.mat_100, Set.indicator]
  split_ifs with h
  · rw [hW.1 p] at h
    exact hB ⟨μ, ⟨h.1.le, h.2⟩, rfl⟩
  · exact bot_le

private theorem prime_projection_bound_1 (hW : com_125.pri_102) (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) :
    bound p r N (fun v => com_125.Cone.pri_103 1 (ω v)) (fun v => com_125.Cone.pri_103 1 (c v)) 0 =
      bound p r N (fun v => com_125.Cone.pri_103 1 (com_125.mat_100 p (ω v)))
        (fun v => com_125.Cone.pri_103 1 (com_125.mat_100 p (c v))) 0 := by
  unfold bound
  refine setIntegral_congr_fun (by rw [hW.1 p]; exact measurableSet_Ioo) fun μ hμ => ?_
  simp [com_125.Cone.fin_112, com_125.Cone.pri_103, com_125.mat_100, Set.indicator_of_mem hμ]

private theorem sign_order_comparison_1 (N : Finset (OnePoint (ZMod p))) (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → marked_geometric_fiber)
    (y : OnePoint (ZMod p) → W.M.F) (s : OnePoint (ZMod p)) {a a' : OnePoint (ZMod p) → SignOrderData r}
    (ha : ∀ v, sign_order_condition_1 1 (a v)) (ha' : ∀ v, sign_order_condition_1 1 (a' v)) {δ : ℝ}
    (h : ∀ v, ∑ i, com_125.Cone.subspace_comparison p 1 (a v i) (a' v i) ≤ δ) :
    isi_100 (real_place_factor p N (fun v => optional_residue_weight S 1 (a v) (residue_sample_1 ι r) (ℓ v) ⊞₂ y v) s) ≤
      isi_100 (real_place_factor p N (fun v => optional_residue_weight S 1 (a' v) (residue_sample_1 ι r) (ℓ v) ⊞₂ y v) s) + N.card * √δ := by
  have int_109 : siegel_uniformization_1 (residue_sample_1 (p := p) ι r) := PrimeUltrascale.factorial_bound_uniformization
  have hd : dist (real_place_factor p N (fun v => optional_residue_weight S 1 (a v) (residue_sample_1 ι r) (ℓ v) ⊞₂ y v) s)
      (real_place_factor p N (fun v => optional_residue_weight S 1 (a' v) (residue_sample_1 ι r) (ℓ v) ⊞₂ y v) s) ≤ N.card * √δ := by
    refine (PrimeMeasureEstimates_1.dist_real_place_factor_le_sum N _ _ s).trans ?_
    calc ∑ v ∈ N, dist (optional_residue_weight S 1 (a v) (residue_sample_1 ι r) (ℓ v) ⊞₂ y v) (optional_residue_weight S 1 (a' v) (residue_sample_1 ι r) (ℓ v) ⊞₂ y v)
        ≤ ∑ _v ∈ N, √δ := Finset.sum_le_sum fun v _ => by
          refine (dist_translate_scaled_sum _ _ _ _).trans ?_
          rw [dist_self, add_zero]
          have e := ArithmeticMatrixMeasure.cone_distance_sq_eq_sum S int_109 (ha v) (ha' v) (ℓ v)
          rw [← Real.sqrt_sq dist_nonneg, e]
          exact Real.sqrt_le_sqrt (h v)
      _ = N.card * √δ := by simp
  have e1 : ∀ x : W.M.F, isi_100 x = dist x 0 := fun x => rfl
  rw [e1, e1]
  linarith [dist_triangle (real_place_factor p N (fun v => optional_residue_weight S 1 (a v) (residue_sample_1 ι r) (ℓ v) ⊞₂ y v) s)
    (real_place_factor p N (fun v => optional_residue_weight S 1 (a' v) (residue_sample_1 ι r) (ℓ v) ⊞₂ y v) s) 0]

private theorem le_of_le_add_mul_pos {a b C : ℝ} (hC : 0 ≤ C) (h : ∀ δ : ℝ, 0 < δ → a ≤ b + C * δ) :
    a ≤ b := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hδ : 0 < ε / (C + 1) := by positivity
  have h1 := h _ hδ
  have h2 : C * (ε / (C + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

private theorem exists_quartic_duplication_matrix (hW : com_125.pri_102) (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, measurable_weight_condition (ω v)) (hc : ∀ v, measurable_weight_condition (c v))
    (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → marked_geometric_fiber) (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v)
    {Δ : Type} {Z' : characteristic_locus → Δ} (hZ' : (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (0 + 1)) ι (r + 1))).filtered_generator_condition Z')
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, bou_100 Z' (y v)) (s : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p N (fun v => optional_residue_weight S 1 (sign_order_data_of_weights r (com_125.Cone.pri_103 1 (ω v)) (com_125.Cone.pri_103 1 (c v)))
            (residue_sample_1 ι r) (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      bound p r N (fun v => com_125.Cone.pri_103 1 (ω v)) (fun v => com_125.Cone.pri_103 1 (c v)) 0 +
        isi_100 (real_place_factor p N y s) ^ 2 := by
  set F := isi_100 (real_place_factor p N (fun v => optional_residue_weight S 1 (sign_order_data_of_weights r (com_125.Cone.pri_103 1 (ω v)) (com_125.Cone.pri_103 1 (c v)))
        (residue_sample_1 ι r) (ℓ v) ⊞₂ y v) s) with hF
  set G := bound p r N (fun v => com_125.Cone.pri_103 1 (ω v)) (fun v => com_125.Cone.pri_103 1 (c v)) 0 with hG
  set Y := isi_100 (real_place_factor p N y s) ^ 2 with hY
  have hF0 : 0 ≤ F := dist_nonneg
  have hne_106 : 0 ≤ G := height_bound_nonneg N _ _ 0
  have h_mem_1528 : 0 ≤ Y := sq_nonneg _
  set K : ℝ := 4 * ((r : ℝ) + 1) ^ 3 * (N.card : ℝ) ^ 2 with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have key : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      F ^ 2 ≤ (1 + ε) ^ 2 * G + (1 + ε) * Y + ((1 + ε) * (1 + ε⁻¹) * K + (1 + ε⁻¹) * (N.card : ℝ) ^ 2) * δ := by
    intro ε hε δ hδ
    obtain ⟨κ, _, U, a, b, hU, hdisj, hT, hA, hB⟩ := exists_polynomial_of_sized (r := r) hW ω c hω hc hδ
    have hA' : ∀ v, measurable_weight_condition (∑ k, a v k • recursive_weight_bound (U k)) := fun v =>
      cone_closed_weighted_sum hW U (fun k => ⟨(hU k).1, (hU k).2.1⟩) (a v)
    have hB' : ∀ v, measurable_weight_condition (∑ k, b v k • recursive_weight_bound (U k)) := fun v =>
      cone_closed_weighted_sum hW U (fun k => ⟨(hU k).1, (hU k).2.1⟩) (b v)
    have h1 := sign_order_comparison_1 S N ι ℓ y s
      (a := fun v => sign_order_data_of_weights r (com_125.Cone.pri_103 1 (ω v)) (com_125.Cone.pri_103 1 (c v)))
      (a' := fun v => sign_order_data_of_weights r (com_125.Cone.pri_103 1 (∑ k, a v k • recursive_weight_bound (U k)))
        (com_125.Cone.pri_103 1 (∑ k, b v k • recursive_weight_bound (U k))))
      (fun v => pairing_prime_projection_one (hω v) (hc v)) (fun v => pairing_prime_projection_one (hA' v) (hB' v)) hT
    have h2 := disjoint_open_family_prime_bound S hW U hU hdisj N a b ι ℓ hℓ hZ' hy s
    have h3 := integrable_family_error (r := r) hW N hω hc hA' hB' hA hB hε
    have h4 := (pow_le_pow_left₀ hF0 h1 2).trans (add_sq_le_weighted _ _ hε)
    have h5 : ((N.card : ℝ) * √δ) ^ 2 = (N.card : ℝ) ^ 2 * δ := by rw [mul_pow, Real.sq_sqrt hδ.le]
    rw [h5] at h4
    have congruent_one_pow : 0 ≤ 1 + ε := by linarith
    have abv_100 := mul_le_mul_of_nonneg_left h2 congruent_one_pow
    have h7 := mul_le_mul_of_nonneg_left h3 congruent_one_pow
    linarith
  have step : ∀ ε : ℝ, 0 < ε → F ^ 2 ≤ (1 + ε) ^ 2 * G + (1 + ε) * Y := fun ε hε => by
    have h_loc_13060 : 0 ≤ 1 + ε⁻¹ := by have := inv_pos.2 hε; linarith
    exact le_of_le_add_mul_pos (add_nonneg (mul_nonneg (mul_nonneg (by linarith) h_loc_13060) hK0)
      (mul_nonneg h_loc_13060 (sq_nonneg _))) (key ε hε)
  have h_loc_23661 : 0 ≤ 3 * G + Y := by linarith
  refine le_of_le_add_mul_pos h_loc_23661 fun ε hε => ?_
  have hm0 : 0 < min ε 1 := lt_min hε one_pos
  have hm1 : min ε 1 ≤ 1 := min_le_right _ _
  have par_101 : min ε 1 ≤ ε := min_le_left _ _
  have h := step _ hm0
  have h_loc_9582 := mul_le_mul_of_nonneg_right par_101 h_loc_23661
  have h_loc_102 := mul_le_mul_of_nonneg_right hm1 (mul_nonneg hm0.le hne_106)
  linarith

theorem marked_projective_fiber_bound (hW : com_125.pri_102) (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, measurable_bounded_on_fundamental_interval p (ω v)) (hc : ∀ v, measurable_bounded_on_fundamental_interval p (c v))
    (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → marked_geometric_fiber) (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v)
    {Δ : Type} {Z' : characteristic_locus → Δ} (hZ' : (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (0 + 1)) ι (r + 1))).filtered_generator_condition Z')
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, bou_100 Z' (y v)) (s : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p N (fun v => optional_residue_weight S 1 (sign_order_data_of_weights r (com_125.Cone.pri_103 1 (ω v)) (com_125.Cone.pri_103 1 (c v)))
            (residue_sample_1 ι r) (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      bound p r N (fun v => com_125.Cone.pri_103 1 (ω v)) (fun v => com_125.Cone.pri_103 1 (c v)) 0 +
        isi_100 (real_place_factor p N y s) ^ 2 := by
  have hL : (fun v => optional_residue_weight S 1 (sign_order_data_of_weights r (com_125.Cone.pri_103 1 (ω v)) (com_125.Cone.pri_103 1 (c v)))
        (residue_sample_1 ι r) (ℓ v) ⊞₂ y v) = (fun v => optional_residue_weight S 1 (sign_order_data_of_weights r (com_125.Cone.pri_103 1 (com_125.mat_100 p (ω v)))
        (com_125.Cone.pri_103 1 (com_125.mat_100 p (c v)))) (residue_sample_1 ι r) (ℓ v) ⊞₂ y v) := funext fun v => by
    rw [optional_weight_congr S (local_mean_square_estimate_1 (ω v) (c v))]
  rw [hL, prime_projection_bound_1 hW N ω c]
  exact exists_quartic_duplication_matrix S hW N _ _ (fun v => local_mean_mem_cone hW (hω v)) (fun v => local_mean_mem_cone hW (hc v)) ι ℓ hℓ hZ' hy s

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegrals
