module

public import P.PairedIntegralsEqDiagonal_M44762
public import P.DistLeOfObservableFamilyClose_M80661
import P.UniformizationRowSum_M01645
import P.ConeOfNonnegativeFamily_M90789
import P.ModularEstimateOfDomination_M58996
import P.MatrixFamilyPairingComm_M10674
import P.ExistsSeqLiftWithAlgebraicExtension_M03765
import P.BinarySumComm_M19347
import P.FinsetSumCharacterCongr_M94857
import P.ExistsBaseCoordinatesOfGaloisStableLin_M82133
import P.EventuallyNormSubFderivLeSecondVariabl_M94378
import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.IsSaturated_1.SaturatedPrimeMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

section Geometry
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X]

private theorem lipschitz_orthogonal_sum_right (g : X) : LipschitzWith 1 fun x : X => x ⊞₂ g := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have := dist_translate_scaled_sum x g y g
  simp only [dist_self, add_zero] at this
  simpa using this

private theorem orthogonal_sum_assoc_of_pairing_eq {𝒦 : Set X} (h_loc_5357 : AdditivePairingCone 𝒦) {e f f' g : X} (he : e ∈ 𝒦) (hf' : f' ∈ 𝒦)
    (hg : g ∈ 𝒦) (hfg : f ⊞₂ g = f' ⊞₂ g) (hn : isi_100 f = isi_100 f') (hef : matrix_family_bilinear_form e f = matrix_family_bilinear_form e f') :
    e ⊞₂ f ⊞₂ g = e ⊞₂ (f' ⊞₂ g) := by
  have a1 : matrix_family_bilinear_form (e ⊞₂ g) (f' ⊞₂ g) = matrix_family_bilinear_form e f' + matrix_family_bilinear_form e g + matrix_family_bilinear_form f' g + matrix_family_bilinear_form g g := by
    rw [h_loc_5357.add _ hf' _ hg _ (h_loc_5357.box _ he _ hg), matrix_family_pairing_comm _ f', matrix_family_pairing_comm _ g, h_loc_5357.add _ he _ hg _ hf',
      h_loc_5357.add _ he _ hg _ hg, matrix_family_pairing_comm f' e, matrix_family_pairing_comm f' g, matrix_family_pairing_comm g e]
    ring
  have a2 : matrix_family_bilinear_form e (f' ⊞₂ g) = matrix_family_bilinear_form e f' + matrix_family_bilinear_form e g := h_loc_5357.add _ hf' _ hg _ he
  have h_loc_2441 : matrix_family_bilinear_form f g = matrix_family_bilinear_form f' g := by
    have h1 := norm_add_sq_1 f g
    rw [hfg, norm_add_sq_1, hn] at h1
    linarith
  have hd : dist (e ⊞₂ g) (f ⊞₂ g) = dist e f := by
    rw [hfg]
    have s1 := dist_sq_eq_symm_integral (e ⊞₂ g) (f' ⊞₂ g)
    have s2 := dist_sq_eq_symm_integral e f
    rw [norm_add_sq_1, norm_add_sq_1, a1, ← pairing_self_eq_norm_sq g] at s1
    rw [hn, hef] at s2
    have : dist (e ⊞₂ g) (f' ⊞₂ g) ^ 2 = dist e f ^ 2 := by rw [s1, s2]; ring
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 this
  have hm := map_interpolation (lipschitz_orthogonal_sum_right g) hd (t := 1 / 2) (by norm_num)
  have hm' : ((1 / 2 : ℝ≥0) • (e ⊞₂ f)) ⊞₂ g = (1 / 2 : ℝ≥0) • ((e ⊞₂ g) ⊞₂ (f' ⊞₂ g)) := by
    have m1 : exists_iterate_stable_prime_subset e f (1 / 2) = (1 / 2 : ℝ≥0) • (e ⊞₂ f) := by rw [← midpoint_eq_half_smul_sum]; rfl
    have dot_product_singleton_words : exists_iterate_stable_prime_subset (e ⊞₂ g) (f ⊞₂ g) (1 / 2) = (1 / 2 : ℝ≥0) • ((e ⊞₂ g) ⊞₂ (f ⊞₂ g)) := by
      rw [← midpoint_eq_half_smul_sum]; rfl
    rw [m1, dot_product_singleton_words, hfg] at hm
    exact hm
  have hq : matrix_family_bilinear_form (e ⊞₂ f) g = matrix_family_bilinear_form e g + matrix_family_bilinear_form f g := by
    have h1 := congrArg (fun x => isi_100 x ^ 2) hm'
    simp only [norm_add_sq_1, gauss_valuation_smul, bilinear_form_smul_left, mul_pow] at h1
    rw [a1, pairing_self_eq_norm_sq g] at h1
    have hn2 : isi_100 f ^ 2 = isi_100 f' ^ 2 := by rw [hn]
    push_cast at h1
    rw [h_loc_2441]
    linarith
  refine add_of_eventual_residue_model ?_ ?_
  · refine le_of_eq ((pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 ?_)
    rw [norm_add_sq_1, norm_add_sq_1, norm_add_sq_1, norm_add_sq_1, a2, hq, hn, hef, h_loc_2441]
    ring
  · have evr_100 : matrix_family_bilinear_form e (e ⊞₂ f) + matrix_family_bilinear_form e g ≤ matrix_family_bilinear_form (e ⊞₂ f ⊞₂ g) e := by
      rw [matrix_family_pairing_comm _ e]; exact pairing_box_add_of_opposite e _ g
    have blm_100 : matrix_family_bilinear_form (f' ⊞₂ g) (e ⊞₂ f) + matrix_family_bilinear_form (f' ⊞₂ g) g ≤ matrix_family_bilinear_form (e ⊞₂ f ⊞₂ g) (f' ⊞₂ g) := by
      rw [matrix_family_pairing_comm _ (f' ⊞₂ g)]; exact pairing_box_add_of_opposite _ _ g
    have def_100 : matrix_family_bilinear_form (e ⊞₂ f) f + matrix_family_bilinear_form (e ⊞₂ f) g ≤ matrix_family_bilinear_form (f' ⊞₂ g) (e ⊞₂ f) := by
      rw [← hfg, matrix_family_pairing_comm (f ⊞₂ g)]; exact pairing_box_add_of_opposite _ f g
    have c1 : matrix_family_bilinear_form e (e ⊞₂ f) = isi_100 e ^ 2 + matrix_family_bilinear_form e f := ContinuousWeights.pairing_add_self e f
    have c2 : matrix_family_bilinear_form (e ⊞₂ f) f = isi_100 f ^ 2 + matrix_family_bilinear_form f e := by
      rw [matrix_family_pairing_comm, binary_sum_comm]; exact ContinuousWeights.pairing_add_self f e
    have curve_point_vanishing_of_fiber_hypotheses : matrix_family_bilinear_form (f' ⊞₂ g) g = isi_100 g ^ 2 + matrix_family_bilinear_form g f := by
      rw [← hfg, matrix_family_pairing_comm, binary_sum_comm]; exact ContinuousWeights.pairing_add_self g f
    rw [norm_add_sq_1, norm_add_sq_1, a2]
    rw [hq] at def_100
    have hn2 : isi_100 f ^ 2 = isi_100 f' ^ 2 := by rw [hn]
    have ist_101 := matrix_family_pairing_comm f e
    have ite_101 := matrix_family_pairing_comm g f
    linarith

end Geometry

section prime_family_estimate

private theorem nonnegative_family_bound_sub {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) {c : ℝ → ℝ≥0}
    (hc : Measurable c) : com_125.nonnegative_function_family_bound n fun i μ => a i μ - c μ := by
  obtain ⟨m, ⟨B, hB⟩, d, z⟩ := ha
  refine ⟨fun i => (m i).sub hc, ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
    fun i μ => tsub_le_tsub_right (d i μ) _, fun i hi => ?_⟩
  funext μ
  simp [z i hi]

private theorem nonnegative_family_min {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) {c : ℝ → ℝ≥0}
    (hc : Measurable c) : com_125.nonnegative_function_family_bound n fun i μ => min (a i μ) (c μ) := by
  obtain ⟨m, ⟨B, hB⟩, d, z⟩ := ha
  refine ⟨fun i => (m i).min hc, ⟨B, fun i μ => (min_le_left _ _).trans (hB i μ)⟩,
    fun i μ => min_le_min_right _ (d i μ), fun i hi => ?_⟩
  funext μ
  simp [z i hi]

variable {a b c : ℝ≥0}

private theorem min_sub_identities (height_linear_forms_le : b - c ≤ a - c) (h_loc_3218 : min a c ≤ min b c) :
    max a b = a - c + min b c ∧ min a b = b - c + min a c ∧ (a - c) * min a c = (a - c) * min b c ∧
      (b - c) * min b c = (b - c) * min a c := by
  rcases le_total c a with h | h
  · have hcb : c ≤ b := by rw [min_eq_right h] at h_loc_3218; exact (le_min_iff.1 h_loc_3218).1
    have hba : b ≤ a := (tsub_le_tsub_iff_right h).1 height_linear_forms_le
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [max_eq_left hba, min_eq_right hba, min_eq_right hcb, min_eq_right h,
      tsub_add_cancel_of_le h, tsub_add_cancel_of_le hcb]
  · have hbc : b ≤ c := by rw [tsub_eq_zero_of_le h] at height_linear_forms_le; exact tsub_eq_zero_iff_le.1 (le_zero_iff.1 height_linear_forms_le)
    have hab : a ≤ b := by rw [min_eq_left h, min_eq_left hbc] at h_loc_3218; exact h_loc_3218
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [max_eq_right hab, min_eq_left hab, min_eq_left hbc, min_eq_left h,
      tsub_eq_zero_of_le h, tsub_eq_zero_of_le hbc]

end prime_family_estimate

section Cones
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem uniform_of_surjective_image {Γ₀ Γ₁ : Type} [Fintype Γ₀] [Fintype Γ₁] [AddCommGroup Γ₀] [AddCommGroup Γ₁]
    {X : characteristic_locus → Γ₀} (hX : siegel_uniformization_1 X) (f : Γ₀ →+ Γ₁) (hf : Function.Surjective f) {Y : characteristic_locus → Γ₁}
    (hY : ∀ ω, Y ω = f (X ω)) : siegel_uniformization_1 Y := by
  have h_finite_23 : Y = f ∘ X := funext hY
  rw [h_finite_23]
  exact hX.comp (prime_condition_of_surjective f hf)

private theorem uniform_trace_coordinate {X Y : characteristic_locus → σ → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 X Y)) (α : σ) :
    siegel_uniformization_1 (exi_114 (fun ω => X ω α) fun ω => Y ω α) :=
  h.comp (prime_condition_of_surjective ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)) fun q => ⟨(fun _ => q.1, fun _ => q.2), rfl⟩)

private theorem uniform_sum_elim {X Y : characteristic_locus → σ → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 X Y)) :
    siegel_uniformization_1 fun ω (x : σ ⊕ σ) => Sum.elim (X ω) (Y ω) x :=
  h.comp (uniform_fibers_of_equiv (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm)

private theorem siegel_uniformization_fst_of_prod_1 {X Y : characteristic_locus → σ → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 X Y)) : siegel_uniformization_1 X :=
  uniform_of_surjective_image h (AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))) (fun x => ⟨(x, 0), rfl⟩)
    fun _ => rfl

private theorem normalized_action_comparison_1 {X Y : characteristic_locus → σ → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 X Y)) :
    ∃ ℒ : Set W.M.F, AdditivePairingCone ℒ ∧
      (∀ α (a : ℕ → ℝ → ℝ≥0), com_125.nonnegative_function_family_bound n a → com_125.sum_filtration_increments S n a (fun ω => X ω α) ∈ ℒ) ∧
      (∀ α (a : ℕ → ℝ → ℝ≥0), com_125.nonnegative_function_family_bound n a → com_125.sum_filtration_increments S n a (fun ω => Y ω α) ∈ ℒ) ∧
      witt_lift_matrix_condition W X ∈ ℒ ∧ witt_lift_matrix_condition W Y ∈ ℒ := by
  obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ := S.exists_additive_pairing_cone_2 (E := fun x ω => Sum.elim (X ω) (Y ω) x) (uniform_sum_elim h)
  have hX : siegel_uniformization_1 X := siegel_uniformization_fst_of_prod_1 h
  have hY : siegel_uniformization_1 Y := uniform_of_surjective_image h (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    (fun x => ⟨(0, x), rfl⟩) fun _ => rfl
  refine ⟨ℒ, h_arg_13434, fun α a ha => hmem (Sum.inl α) _ (com_125.Cone.cone_of_nonnegative_family S ha),
    fun α a ha => hmem (Sum.inr α) _ (com_125.Cone.cone_of_nonnegative_family S ha), ?_, ?_⟩
  · rw [valuation_condition_joint_eq_sum (e := fun α ω => X ω α) hX Finset.univ fun ω ω' => by simp [funext_iff]]
    exact h_arg_13434.finset_sum_mem_cone fun α _ => hmem (Sum.inl α) _ (Cone.gen (Or.inr (Or.inr rfl)))
  · rw [valuation_condition_joint_eq_sum (e := fun α ω => Y ω α) hY Finset.univ fun ω ω' => by simp [funext_iff]]
    exact h_arg_13434.finset_sum_mem_cone fun α _ => hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))

omit [W.IsDense] [DecidableEq σ] in
private theorem family_bound_of_component_bounds {ℒ : Set W.M.F} (h_arg_13434 : AdditivePairingCone ℒ) {X : characteristic_locus → σ → ZMod (p ^ n)}
    (hm : ∀ α (a : ℕ → ℝ → ℝ≥0), com_125.nonnegative_function_family_bound n a → com_125.sum_filtration_increments S n a (fun ω => X ω α) ∈ ℒ)
    {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, com_125.nonnegative_function_family_bound n (a α)) : com_125.Cone.homogeneous_mem_span_of_degree_gt S n a X ∈ ℒ :=
  h_arg_13434.finset_sum_mem_cone fun α _ => hm α _ (ha α)

private theorem unit_twist_uniformization {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, com_125.nonnegative_function_family_bound n (a α))
    (hb : ∀ α, com_125.nonnegative_function_family_bound n (b α)) (hab : ∀ α m, ∀ μ ∈ ima_100 p, a α m μ ≤ b α m μ)
    {X Y Z : characteristic_locus → σ → ZMod (p ^ n)} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (int_109 : ∀ ω α, Z ω α = β * X ω α + χ * Y ω α) (hXY : siegel_uniformization_1 (exi_114 X Y)) (h_le_5853 : siegel_uniformization_1 (exi_114 Z Y)) :
    com_125.Cone.homogeneous_mem_span_of_degree_gt S n a Z ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n b Y = com_125.Cone.homogeneous_mem_span_of_degree_gt S n a X ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n b Y := by
  obtain ⟨ℒ, h_arg_13434, hX, hY, -⟩ := normalized_action_comparison_1 S hXY
  obtain ⟨ℒ', h_arg_4608, hZ', hY', -⟩ := normalized_action_comparison_1 S h_le_5853
  simp only [com_125.Cone.homogeneous_mem_span_of_degree_gt]
  rw [← h_arg_4608.pair_finset_sum (fun α _ => hZ' α _ (ha α)) (fun α _ => hY' α _ (hb α)),
    ← h_arg_13434.pair_finset_sum (fun α _ => hX α _ (ha α)) (fun α _ => hY α _ (hb α))]
  refine finset_sum_character_congr_1 fun α _ => ?_
  have hle : ∀ m, ∀ μ ∈ ima_100 p, a α (m + ((0 : Fin 2) : ℕ)) μ ≤ b α m μ := fun m μ hμ => by
    simpa using hab α m μ hμ
  have key := com_125.Cone.filtration_sum_of_shift_le S (ha α) (hb α) 0 hle β χ (uniform_trace_coordinate hXY α)
  have hz : (fun ω => Z ω α) = fun ω => β * X ω α + (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * χ * Y ω α := by
    funext ω
    simp [int_109]
  rw [hz]
  exact key

private theorem cone_sum_elim {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, com_125.nonnegative_function_family_bound n (a α))
    (hb : ∀ α, com_125.nonnegative_function_family_bound n (b α)) {X Y : characteristic_locus → σ → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 X Y)) :
    com_125.Cone.homogeneous_mem_span_of_degree_gt S n (Sum.elim a b) (fun ω => Sum.elim (X ω) (Y ω)) =
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n a X ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n b Y :=
  com_125.Cone.sum_type_family_decomposition S (by rintro (α | α); exacts [ha α, hb α]) (uniform_sum_elim h)

private theorem bilinear_form_of_indep {a b a' b' : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, com_125.nonnegative_function_family_bound n (a α))
    (hb : ∀ α, com_125.nonnegative_function_family_bound n (b α)) (ha' : ∀ α, com_125.nonnegative_function_family_bound n (a' α)) (hb' : ∀ α, com_125.nonnegative_function_family_bound n (b' α))
    {X Y : characteristic_locus → σ → ZMod (p ^ n)} (h : siegel_uniformization_1 (exi_114 X Y)) :
    matrix_family_bilinear_form (com_125.Cone.homogeneous_mem_span_of_degree_gt S n a X ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n b Y) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n a' X ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n b' Y) =
      ∑ α, com_125.Cone.sum_100 p n (a α) (a' α) + ∑ α, com_125.Cone.sum_100 p n (b α) (b' α) := by
  have hs : ∀ x, com_125.nonnegative_function_family_bound n (Sum.elim a b x) := by rintro (α | α); exacts [ha α, hb α]
  have hs' : ∀ x, com_125.nonnegative_function_family_bound n (Sum.elim a' b' x) := by rintro (α | α); exacts [ha' α, hb' α]
  rw [← cone_sum_elim S ha hb h, ← cone_sum_elim S ha' hb' h,
    com_125.Cone.bilinear_form_eq_sum S (A := Sum.elim a b) (B := Sum.elim a' b') hs hs' (uniform_sum_elim h), Fintype.sum_sum_type]
  rfl

omit [W.IsDense] [DecidableEq σ] in
private theorem cone_evaluation_congr {a b : σ → ℕ → ℝ → ℝ≥0} (h : ∀ α m, ∀ μ ∈ ima_100 p, a α m μ = b α m μ)
    (X : characteristic_locus → σ → ZMod (p ^ n)) : com_125.Cone.homogeneous_mem_span_of_degree_gt S n a X = com_125.Cone.homogeneous_mem_span_of_degree_gt S n b X := by
  unfold com_125.Cone.homogeneous_mem_span_of_degree_gt com_125.sum_filtration_increments
  refine finset_sum_character_congr_1 fun α _ => finset_sum_character_congr_1 fun m _ => ?_
  congr 1
  funext μ
  simp only [com_125.mat_100, Set.indicator]
  split_ifs with hμ
  · simp [h α m μ hμ, h α (m + 1) μ hμ]
  · rfl

omit [W.IsDense] [DecidableEq σ] in
private theorem cone_inner_congr_right {a b b' : ℕ → ℝ → ℝ≥0} (h : ∀ i, ∀ μ ∈ ima_100 p, a i μ * b i μ = a i μ * b' i μ) :
    com_125.Cone.sum_100 p n a b = com_125.Cone.sum_100 p n a b' := by
  unfold com_125.Cone.sum_100
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold pri_101
  congr 1
  funext μ
  simp only [com_125.mat_100, Set.indicator]
  split_ifs with hμ
  · exact_mod_cast h i μ hμ
  · simp

end Cones

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem paired_weight_uniform_bound (hW : com_125.pri_102) {ξ₁ ξ₂ : σ → ℕ → ℝ → ℝ≥0} (h₁ : ∀ α, com_125.nonnegative_function_family_bound n (ξ₁ α))
    (h₂ : ∀ α, com_125.nonnegative_function_family_bound n (ξ₂ α)) {K : ℝ≥0} (hK₁ : ∀ α i, ∀ μ ∈ ima_100 p, ξ₁ α i μ ≤ K)
    (hK₂ : ∀ α i, ∀ μ ∈ ima_100 p, ξ₂ α i μ ≤ K) {c : σ → ℝ → ℝ≥0} (hc : ∀ α, Measurable (c α))
    (height_linear_forms_le : ∀ α i, ∀ μ ∈ ima_100 p, ξ₂ α i μ - c α μ ≤ ξ₁ α i μ - c α μ)
    (h_loc_3218 : ∀ α i, ∀ μ ∈ ima_100 p, min (ξ₁ α i μ) (c α μ) ≤ min (ξ₂ α i μ) (c α μ))
    {A Δ : characteristic_locus → σ → ZMod (p ^ n)} (h_le_4847 : siegel_uniformization_1 (exi_114 A Δ)) :
    (com_125.Cone.homogeneous_mem_span_of_degree_gt S n ξ₁ A ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n ξ₂ (fun ω => A ω - Δ ω)) ⊞₂ K • witt_lift_matrix_condition W Δ =
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ)) A ⊞₂
        (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ ⊞₂ K • witt_lift_matrix_condition W Δ) := by
  classical
  obtain ⟨e₁, he₁⟩ : ∃ e : σ → ℕ → ℝ → ℝ≥0, e = fun α i μ => ξ₁ α i μ - c α μ := ⟨_, rfl⟩
  obtain ⟨f₁, hf₁⟩ : ∃ f : σ → ℕ → ℝ → ℝ≥0, f = fun α i μ => min (ξ₁ α i μ) (c α μ) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e : σ → ℕ → ℝ → ℝ≥0, e = fun α i μ => ξ₂ α i μ - c α μ := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ f : σ → ℕ → ℝ → ℝ≥0, f = fun α i μ => min (ξ₂ α i μ) (c α μ) := ⟨_, rfl⟩
  have h_loc_6055 : ∀ α, com_125.nonnegative_function_family_bound n (e₁ α) := by rw [he₁]; exact fun α => nonnegative_family_bound_sub (h₁ α) (hc α)
  have h_loc_4508 : ∀ α, com_125.nonnegative_function_family_bound n (f₁ α) := by rw [hf₁]; exact fun α => nonnegative_family_min (h₁ α) (hc α)
  have h_loc_10856 : ∀ α, com_125.nonnegative_function_family_bound n (e₂ α) := by rw [he₂]; exact fun α => nonnegative_family_bound_sub (h₂ α) (hc α)
  have h_loc_2481 : ∀ α, com_125.nonnegative_function_family_bound n (f₂ α) := by rw [hf₂]; exact fun α => nonnegative_family_min (h₂ α) (hc α)
  set B : characteristic_locus → σ → ZMod (p ^ n) := fun ω => A ω - Δ ω with hB
  let h_loc_12798 := AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))
  let h_loc_7216 := AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))
  have h_loc_24769 : siegel_uniformization_1 (exi_114 A B) := uniform_of_surjective_image h_le_4847 (h_loc_12798.prod (h_loc_12798 - h_loc_7216))
    (by rintro ⟨u, v⟩; exact ⟨(u, u - v), by simp [h_loc_12798, h_loc_7216]⟩) fun ω => by simp [exi_114, h_loc_12798, h_loc_7216, hB]
  have h_loc_19197 : siegel_uniformization_1 (exi_114 B A) := uniform_of_surjective_image h_le_4847 ((h_loc_12798 - h_loc_7216).prod h_loc_12798)
    (by rintro ⟨u, v⟩; exact ⟨(v, v - u), by simp [h_loc_12798, h_loc_7216]⟩) fun ω => by simp [exi_114, h_loc_12798, h_loc_7216, hB]
  have h_loc_10866 : siegel_uniformization_1 (exi_114 Δ A) := uniform_of_surjective_image h_le_4847 (h_loc_7216.prod h_loc_12798)
    (by rintro ⟨u, v⟩; exact ⟨(v, u), by simp [h_loc_12798, h_loc_7216]⟩) fun ω => by simp [exi_114, h_loc_12798, h_loc_7216]
  have h_loc_11425 : siegel_uniformization_1 (exi_114 Δ B) := uniform_of_surjective_image h_le_4847 (h_loc_7216.prod (h_loc_12798 - h_loc_7216))
    (by rintro ⟨u, v⟩; exact ⟨(u + v, u), by simp [h_loc_12798, h_loc_7216]⟩) fun ω => by simp [exi_114, h_loc_12798, h_loc_7216, hB]
  have h_loc_4394 : siegel_uniformization_1 (exi_114 B Δ) := uniform_of_surjective_image h_le_4847 ((h_loc_12798 - h_loc_7216).prod h_loc_7216)
    (by rintro ⟨u, v⟩; exact ⟨(u + v, v), by simp [h_loc_12798, h_loc_7216]⟩) fun ω => by simp [exi_114, h_loc_12798, h_loc_7216, hB]
  have eval_det_mul_det_mem : siegel_uniformization_1 A := siegel_uniformization_fst_of_prod_1 h_le_4847
  have h_loc_23199 : siegel_uniformization_1 B := siegel_uniformization_fst_of_prod_1 h_loc_19197
  have uD : siegel_uniformization_1 Δ := siegel_uniformization_fst_of_prod_1 h_loc_10866
  obtain ⟨h_arg_8723, h_arg_3652, h_arg_7174, h_arg_11561, -, -⟩ := normalized_action_comparison_1 S h_loc_24769
  obtain ⟨h_arg_321, h_arg_7066, h_arg_13970, h_arg_639, -, h_arg_12579⟩ := normalized_action_comparison_1 S h_le_4847
  obtain ⟨h_arg_4688, h_arg_3401, h_arg_4086, h_arg_13706, h_arg_11605, -⟩ := normalized_action_comparison_1 S h_loc_11425
  have hG₂ : K • witt_lift_matrix_condition W Δ ∈ h_arg_321 := h_arg_7066.smul K _ h_arg_12579
  have h_loc_14710 : K • witt_lift_matrix_condition W Δ ∈ h_arg_4688 := h_arg_3401.smul K _ h_arg_11605
  have h_loc_16821 : com_125.Cone.homogeneous_mem_span_of_degree_gt S n ξ₁ A = com_125.Cone.homogeneous_mem_span_of_degree_gt S n e₁ A ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₁ A := by
    rw [← com_125.Cone.weighted_construction_add S h_loc_6055 h_loc_4508 eval_det_mul_det_mem]
    congr 1
    funext α i μ
    simp [he₁, hf₁, tsub_add_min]
  have h_loc_21874 : com_125.Cone.homogeneous_mem_span_of_degree_gt S n ξ₂ B = com_125.Cone.homogeneous_mem_span_of_degree_gt S n e₂ B ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₂ B := by
    rw [← com_125.Cone.weighted_construction_add S h_loc_10856 h_loc_2481 h_loc_23199]
    congr 1
    funext α i μ
    simp [he₂, hf₂, tsub_add_min]
  have hq : com_125.Cone.homogeneous_mem_span_of_degree_gt S n ξ₁ A ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n ξ₂ B =
      (com_125.Cone.homogeneous_mem_span_of_degree_gt S n e₁ A ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n e₂ B) ⊞₂
        (com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₁ A ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₂ B) := by
    rw [h_loc_16821, h_loc_21874]
    exact h_arg_3652.partial_add_interchange (family_bound_of_component_bounds S h_arg_3652 h_arg_7174 h_loc_6055) (family_bound_of_component_bounds S h_arg_3652 h_arg_7174 h_loc_4508) (family_bound_of_component_bounds S h_arg_3652 h_arg_11561 h_loc_10856)
      (family_bound_of_component_bounds S h_arg_3652 h_arg_11561 h_loc_2481)
  have bra_100 : com_125.Cone.homogeneous_mem_span_of_degree_gt S n e₁ A ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n e₂ B =
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n e₁ A ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n e₂ Δ := by
    have h := unit_twist_uniformization S h_loc_10856 h_loc_6055 (fun α m μ hμ => by simp only [he₁, he₂]; exact height_linear_forms_le α m μ hμ)
      (X := B) (Y := A) (Z := Δ) (-1) 1 (fun ω α => by simp only [hB, Pi.sub_apply, Units.val_neg, Units.val_one]; ring)
      h_loc_19197 h_loc_10866
    rw [binary_sum_comm, ← h, binary_sum_comm]
  have bracket_cartan_lowering : com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₁ A ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₂ B =
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₁ Δ ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₂ B :=
    (unit_twist_uniformization S h_loc_4508 h_loc_2481 (fun α m μ hμ => by simp only [hf₁, hf₂]; exact h_loc_3218 α m μ hμ)
      (X := A) (Y := B) (Z := Δ) 1 (-1) (fun ω α => by simp only [hB, Pi.sub_apply, Units.val_one]; ring) h_loc_24769 h_loc_11425).symm
  have hff : (com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₁ Δ ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₂ B) ⊞₂ K • witt_lift_matrix_condition W Δ =
      (com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₂ A ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₁ Δ) ⊞₂ K • witt_lift_matrix_condition W Δ := by
    have hle := com_125.Cone.family_le_scaled_matrix S h_loc_2481 (ϱ := K)
      (fun α μ hμ => by simp only [hf₂]; exact (min_le_left _ _).trans (hK₂ α 0 μ hμ)) B Δ h_loc_4394
    have hBD : (fun ω => B ω + Δ ω) = A := funext fun ω => by simp [hB]
    beta_reduce at hle
    rw [hBD] at hle
    rw [h_arg_3401.indep_pair_reassoc (family_bound_of_component_bounds S h_arg_3401 h_arg_4086 h_loc_4508) (family_bound_of_component_bounds S h_arg_3401 h_arg_13706 h_loc_2481) h_loc_14710, ← hle,
      ← h_arg_7066.indep_pair_reassoc (family_bound_of_component_bounds S h_arg_7066 h_arg_639 h_loc_4508) (family_bound_of_component_bounds S h_arg_7066 h_arg_13970 h_loc_2481) hG₂,
      binary_sum_comm (com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₁ Δ)]
  have hn : isi_100 (com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₁ Δ ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₂ B) =
      isi_100 (com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₂ A ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₁ Δ) := by
    have ist_101 := bilinear_form_of_indep S h_loc_4508 h_loc_2481 h_loc_4508 h_loc_2481 h_loc_11425
    have ite_101 := bilinear_form_of_indep S h_loc_2481 h_loc_4508 h_loc_2481 h_loc_4508 h_le_4847
    rw [pairing_self_eq_norm_sq] at ist_101 ite_101
    exact (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 (by rw [ist_101, ite_101]; ring)
  have hef : matrix_family_bilinear_form (com_125.Cone.homogeneous_mem_span_of_degree_gt S n e₁ A ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n e₂ Δ)
      (com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₁ Δ ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₂ B) =
      matrix_family_bilinear_form (com_125.Cone.homogeneous_mem_span_of_degree_gt S n e₁ A ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n e₂ Δ)
        (com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₂ A ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₁ Δ) := by
    conv_lhs => rw [← bra_100, ← bracket_cartan_lowering]
    rw [bilinear_form_of_indep S h_loc_6055 h_loc_10856 h_loc_4508 h_loc_2481 h_loc_24769, bilinear_form_of_indep S h_loc_6055 h_loc_10856 h_loc_2481 h_loc_4508 h_le_4847]
    congr 1 <;> refine Finset.sum_congr rfl fun α _ => cone_inner_congr_right fun i μ hμ => ?_
    · simp only [he₁, hf₁, hf₂]
      exact (min_sub_identities (height_linear_forms_le α i μ hμ) (h_loc_3218 α i μ hμ)).2.2.1
    · simp only [he₂, hf₁, hf₂]
      exact (min_sub_identities (height_linear_forms_le α i μ hμ) (h_loc_3218 α i μ hμ)).2.2.2
  have he : com_125.Cone.homogeneous_mem_span_of_degree_gt S n e₁ A ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n e₂ Δ ∈ h_arg_321 :=
    h_arg_7066.box _ (family_bound_of_component_bounds S h_arg_7066 h_arg_13970 h_loc_6055) _ (family_bound_of_component_bounds S h_arg_7066 h_arg_639 h_loc_10856)
  have hf' : com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₂ A ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₁ Δ ∈ h_arg_321 :=
    h_arg_7066.box _ (family_bound_of_component_bounds S h_arg_7066 h_arg_13970 h_loc_2481) _ (family_bound_of_component_bounds S h_arg_7066 h_arg_639 h_loc_4508)
  have h_loc_9143 := orthogonal_sum_assoc_of_pairing_eq h_arg_7066 he hf' hG₂ hff hn hef
  have hmax : com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ)) A =
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n e₁ A ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₂ A := by
    rw [← com_125.Cone.weighted_construction_add S h_loc_6055 h_loc_2481 eval_det_mul_det_mem]
    refine cone_evaluation_congr S (fun α m μ hμ => ?_) A
    simp only [he₁, hf₂, Pi.add_apply]
    exact (min_sub_identities (height_linear_forms_le α m μ hμ) (h_loc_3218 α m μ hμ)).1
  have stable_subspace_of_commuting_span : com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ =
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n e₂ Δ ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n f₁ Δ := by
    rw [← com_125.Cone.weighted_construction_add S h_loc_10856 h_loc_4508 uD]
    refine cone_evaluation_congr S (fun α m μ hμ => ?_) Δ
    simp only [he₂, hf₁, Pi.add_apply]
    exact (min_sub_identities (height_linear_forms_le α m μ hμ) (h_loc_3218 α m μ hμ)).2.1
  rw [hq, bra_100, bracket_cartan_lowering, h_loc_9143, hmax, stable_subspace_of_commuting_span, ← h_arg_7066.indep_pair_reassoc he hf' hG₂,
    ← h_arg_7066.indep_pair_reassoc (h_arg_7066.box _ (family_bound_of_component_bounds S h_arg_7066 h_arg_13970 h_loc_6055) _ (family_bound_of_component_bounds S h_arg_7066 h_arg_13970 h_loc_2481))
      (h_arg_7066.box _ (family_bound_of_component_bounds S h_arg_7066 h_arg_639 h_loc_10856) _ (family_bound_of_component_bounds S h_arg_7066 h_arg_639 h_loc_4508)) hG₂,
    h_arg_7066.partial_add_interchange (family_bound_of_component_bounds S h_arg_7066 h_arg_13970 h_loc_6055) (family_bound_of_component_bounds S h_arg_7066 h_arg_639 h_loc_10856) (family_bound_of_component_bounds S h_arg_7066 h_arg_13970 h_loc_2481)
      (family_bound_of_component_bounds S h_arg_7066 h_arg_639 h_loc_4508)]

end ExtendedRiemannHypothesis_1.IsSaturated_1.SaturatedPrimeMeasure
