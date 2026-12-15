module
public import P.NumberFieldPolynomialConditionHolds_M47933
public import P.ExistsIndependentLinearProjections_M04877
public import P.ArithmeticPolynomialBoundHolds_M70880
public import P.MapAevalInt_M97096
public import P.NumberFieldPolynomialConditionHolds_M23946
public import P.FgAdjoinAndIsTranscendenceBasis_M19469
public import P.NumberFieldPolynomialCriterion_M94796
public import P.ProjectivePointConditionMono_M65644
public import P.LogHeightEqSumOfUnitsOutside_M19130

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_relation_1
open NumberFieldPolynomials_2 AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V.ValuationIntegralityCriterion

def rhs (S : System) {F : Type} [Field F] [NumberField F] (ε C : ℝ) (x : S.σ ⊕ S.ν → F) : ℝ :=
  ∑ s, fib_104 S.β x (S.β (.inl s)) + ε * ∑ b, fib_104 S.β x b + (Real.log |(discr F : ℝ)| + C)

def derivation_scalar_integrality (S : System) (d : ℕ) (ε : ℝ) (e : ℕ) (C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.CubicSplittingHeightData x v → S.Exceptional_1 e x ∨ logHeight (S.min_115 v) ≤ rhs S ε C x

variable {d : ℕ} (h_le_6571 : admissible_error_bound {d} fun C L => L + C)
include h_le_6571

open Fra_100 in
theorem exists_uniform_number_field_height_bound (S : System) (lead : S.B → S.σ) (M : S.ProjectiveImageCriterion lead) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : Finset M.P.K) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : FieldValuedPoint M.P.K F), S.CubicSplittingHeightData x v →
        (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
        ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
          (∀ w, S.evaluate_indexed_coordinates lead x v (a w) ≠ 0 ∧ ∀ t, S.triple_frame_value lead x (a w) t ≠ 0) →
          (∀ w, S.evaluate_indexed_coordinates lead x v (b w) ≠ 0 ∧ ∀ t, S.triple_frame_value lead x (b w) t ≠ 0) →
          adelic_height (S.evaluate_indexed_coordinates lead x v) (S.triple_frame_value lead x) a b ≤
            ε * logHeight (fun i => z.val (M.P.x i)) + (Real.log |(discr F : ℝ)| + C) := by
  classical
  obtain ⟨G₀, hG₀⟩ := h_le_6571 M.P
    {k : S.Frame // (∀ i, exists_embedding_tensor_retraction M k i ≠ 0) ∧ M.P.der_117 (exists_embedding_tensor_retraction M k) ≠ 0} (fun k => exists_embedding_tensor_retraction M k.1)
    (fun k => k.2.1) (fun k => k.2.2) ε hε
  obtain ⟨C, hC⟩ := hG₀ d rfl
  refine ⟨G₀ ∪ Finset.univ.image (fun l => (M.X l)⁻¹) ∪
    Finset.univ.image (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.aev_100 p.1 (M.X p.2)) ∪
    Finset.univ.image (fun p : S.Frame × Fin M.P.n => (exists_embedding_tensor_retraction M p.1 p.2)⁻¹), C, ?_⟩
  intro F _ _ hd x v z hx hG hq hX a b ha hb
  have h_loc_5661 : ∀ l, has_value_at z (M.X l) (x l) := hX
  have hinv : ∀ l, (M.X l)⁻¹ ∈ z.A := fun l => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))))
  have h_mem_1793 : ∀ j l, M.P.aev_100 j (M.X l) ∈ z.A := fun j l => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.aev_100 p.1 (M.X p.2)) (Finset.mem_univ (j, l)))))
  have hUinv : ∀ k i, (exists_embedding_tensor_retraction M k i)⁻¹ ∈ z.A := fun k i => hG _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun p : S.Frame × Fin M.P.n => (exists_embedding_tensor_retraction M p.1 p.2)⁻¹) (Finset.mem_univ (k, i))))
  have has_deriv_at_radial_eval : ∀ j l, has_value_at z (M.P.aev_100 j (M.X l)) (v (M.free j).1 l) := by
    intro j
    have hw : (fun l => z.φ ⟨_, h_mem_1793 j l⟩) = v (M.free j).1 := by
      refine tangent_vector_unique S hx _ _ (fun t => ?_) (fun i => ?_)
      · have e := M.dual j t
        by_cases h : (M.free j).1 = t
        · rw [if_pos h] at e
          have e' : (⟨_, h_mem_1793 j (.inl t)⟩ : z.A) = 1 := Subtype.ext e
          simp only [e', map_one, if_pos h]
        · rw [if_neg h] at e
          have e' : (⟨_, h_mem_1793 j (.inl t)⟩ : z.A) = 0 := Subtype.ext e
          simp only [e', map_zero, if_neg h]
      · have wed_100 := has_value_at.pol_100 Finset.univ fun l =>
          (has_value_at.aeval h_loc_5661 (pderiv l (S.ρ i))).mul (has_value_at.weight_parity_of_finite_steps (z := z) ⟨_, h_mem_1793 j l⟩)
        rw [← derivation_mv_polynomial_aeval, M.zero i, map_zero] at wed_100
        rw [← wed_100.integral_frame_root_estimate]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    exact fun l => ⟨h_mem_1793 j l, congrFun hw l⟩
  have hU : ∀ k i, has_value_at z (exists_embedding_tensor_retraction M k i) (S.triple_frame_value lead x k (M.free i)) := by
    intro k i
    simp only [exists_embedding_tensor_retraction, System.triple_frame_value, div_eq_mul_inv]
    exact ((h_loc_5661 _).mul ((h_loc_5661 _).exi_104 (hinv _))).add (has_value_at.natCast _)
  have blo_104 : ∀ k, has_value_at z (M.P.der_117 (exists_embedding_tensor_retraction M k)) (S.evaluate_indexed_coordinates lead x v k) := by
    intro k
    have h := has_value_at.det (z := z) (M := Matrix.of fun i j => M.P.aev_100 j (exists_embedding_tensor_retraction M k i) / exists_embedding_tensor_retraction M k i)
      fun i j => derivation_inverse_quotient_value (M.P.aev_100 j) (k.2.2 (M.free i) : ℕ) (h_loc_5661 _) (h_loc_5661 _) (hinv _) (has_deriv_at_radial_eval j _)
        (has_deriv_at_radial_eval j _) (hUinv k i)
    refine h.has_value_at_congr ?_
    rw [System.evaluate_indexed_coordinates, ← Matrix.det_submatrix_equiv_self M.free, ← Matrix.det_transpose]
    rfl
  have h_ne_zero_1097 : ∀ k, (S.evaluate_indexed_coordinates lead x v k ≠ 0 ∧ ∀ t, S.triple_frame_value lead x k t ≠ 0) →
      (∀ i, exists_embedding_tensor_retraction M k i ≠ 0) ∧ M.P.der_117 (exists_embedding_tensor_retraction M k) ≠ 0 := by
    rintro k ⟨hj, hu⟩
    refine ⟨fun i h0 => hu (M.free i) ?_, fun h0 => hj ?_⟩
    · have h := hU k i
      rw [h0] at h
      exact h.integral_frame_root_estimate
    · have h := blo_104 k
      rw [h0] at h
      exact h.integral_frame_root_estimate
  have key := hC F hd z (fun g hg => hG g (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ hg)))) hq (fun w => ⟨a w, h_ne_zero_1097 _ (ha w)⟩) (fun w => ⟨b w, h_ne_zero_1097 _ (hb w)⟩)
  refine le_trans (le_of_eq ?_) key
  unfold adelic_height
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · exact Finset.sum_congr rfl fun w _ => by dsimp only; rw [(blo_104 (a w)).transfer_of_surjective_reindexing]
  · refine finsum_congr fun w => ?_
    dsimp only
    have hiff : (∃ t, w (S.triple_frame_value lead x (b w) t) ≠ 1) ↔ ∃ i, w (z.val (exists_embedding_tensor_retraction M (b w) i)) ≠ 1 := by
      have wed_100 : ∀ i, z.val (exists_embedding_tensor_retraction M (b w) i) = S.triple_frame_value lead x (b w) (M.free i) := fun i => (hU (b w) i).transfer_of_surjective_reindexing
      simp only [wed_100]
      exact ⟨fun ⟨t, h⟩ => ⟨M.free.symm t, by simpa using h⟩, fun ⟨i, h⟩ => ⟨_, h⟩⟩
    rw [(blo_104 (b w)).transfer_of_surjective_reindexing]
    by_cases h : ∃ t, w (S.triple_frame_value lead x (b w) t) ≠ 1
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (mt hiff.2 h)]

theorem height_bound_of_cubic_splitting (S : System) (lead : S.B → S.σ) (hl : S.valid_leading_assignment lead) {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : ℕ) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.CubicSplittingHeightData x v → S.leading_coordinate_condition_1 lead x →
        S.Exceptional_1 e x ∨ logHeight (S.min_115 v) ≤ rhs S ε C x := by
  obtain ⟨k, M, hcov⟩ := arithmetic_polynomial_bound_holds_2 exists_independent_linear_projections exit S lead hl
  choose G ChainMatrixConditions hCf using fun j => exists_uniform_number_field_height_bound h_le_6571 S lead (M j) hε
  obtain ⟨e, H, hH, h_loc_18716, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := hcov G
  obtain ⟨c, hc⟩ := exists_number_field_model S lead hl
  refine ⟨e, ∑ j, |ChainMatrixConditions j| + c * d, ?_⟩
  intro F _ _ hd x v hyp hn
  by_cases hx : aeval (x ∘ Sum.inl) H = 0
  · exact Or.inl ⟨H, hH, h_loc_18716, hx⟩
  right
  obtain ⟨j, z, h_loc_9730, h_loc_12673, hzx⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings F x v hyp hn hx
  obtain ⟨a, b, ha, hb, mat_106⟩ := hc F x v hyp hn
  have hfr := hCf j F hd x v z hyp h_loc_9730 h_loc_12673 hzx a b ha hb
  have com_102 : ∀ (y : (M j).P.K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => dif_pos h
  have bounded_field_representation_one : z.val 1 = 1 := by
    rw [com_102 1 z.A.one_mem]
    exact map_one z.φ
  have hy : logHeight (fun i => z.val ((M j).P.x i)) ≤ ∑ b, fib_104 S.β x b := by
    refine number_field_polynomial_condition_holds_4 (S.σ ⊕ S.ν) S.B F S.β x (M j).P.M _ ?_ ?_ ?_
    · simp only [(M j).P.x_zero, bounded_field_representation_one]
    · intro i
      rcases (M j).coordinate_inl_eq_ratio i with h | ⟨l, h⟩
      · left
        simp only [h, bounded_field_representation_one]
      · right
        obtain ⟨hl', hφ⟩ := hzx l
        exact ⟨l, by simp only [h, com_102 _ hl', hφ]⟩
    · intro l hxl
      by_cases hs : ∃ s, S.β (.inl s) = S.β l
      · obtain ⟨s, hs⟩ := hs
        exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
      · push_neg at hs
        exact absurd (number_field_polynomial_condition_holds_11 S F x v hyp l hs) hxl
  have h1 : ChainMatrixConditions j ≤ ∑ i, |ChainMatrixConditions i| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (ChainMatrixConditions i)) (Finset.mem_univ j))
  have h2 := mul_le_mul_of_nonneg_left hy hε.le
  rw [hd] at mat_106
  simp only [rhs]
  linarith

open NumberFieldHypersurfaces in
theorem exists_lipschitz_remainder (S : System) {ε : ℝ} (hε : 0 < ε) : ∃ (e : ℕ) (C : ℝ), derivation_scalar_integrality S d ε e C := by
  by_cases hσ : IsEmpty S.σ
  ·
    refine ⟨0, 0, fun F _ _ _ x v _ => Or.inr ?_⟩
    have : Subsingleton {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} :=
      ⟨fun a b => Subtype.ext (funext fun s => (hσ.false s).elim)⟩
    rw [logHeight_eq_zero_of_subsingleton]
    simp only [rhs, Finset.univ_eq_empty, Finset.sum_empty, zero_add, add_zero]
    exact add_nonneg (mul_nonneg hε.le (Finset.sum_nonneg fun b _ => logHeight_nonneg _)) (log_abs_number_field_discr_nonneg_1 F)
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ b, ∃ s, (∃ t, S.β (.inl t) = b) → S.β (.inl s) = b := fun b => by
    by_cases h : ∃ t, S.β (.inl t) = b
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.valid_leading_assignment lead := fun s => hlead _ ⟨s, rfl⟩
  obtain ⟨e, C, hB⟩ := height_bound_of_cubic_splitting h_le_6571 S lead hL hε
  refine ⟨max e 1, C, fun F _ _ hd x v hx => ?_⟩
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, projective_condition_variable_1 _ (le_max_right e 1) s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun b => (x (.inl (lead b)))⁻¹ with h_arg_3144
  have hc : ∀ b, c b ≠ 0 := fun b => inv_ne_zero (hz _)
  choose k hk using S.homogeneous
  have has_deriv_at_radial_eval : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (monomial_value c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (weighted_derivative_scaling (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have h_loc_1195 : S.CubicSplittingHeightData (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [eval_weighted_homogeneous_smul (hk i), h1, mul_zero]
    · have hM : (Matrix.of fun i j => aeval (fun l => c (S.β l) * x l) (pderiv (.inr j) (S.ρ i))) =
          Matrix.diagonal (fun i => monomial_value c (k i)) * (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))) *
            Matrix.diagonal (fun j => (c (S.β (.inr j)))⁻¹) := by
        ext i j
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, has_deriv_at_radial_eval]
        ring
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => monomial_value_ne_zero hc _) h2)
        (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hc _))
    · beta_reduce
      rw [h3]
      split_ifs with h
      · subst h
        simp [hc]
      · simp
    · beta_reduce
      have h_loc_5629 : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l * aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
          ((c (S.β (.inl s)))⁻¹ * monomial_value c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) := fun l => by
        rw [has_deriv_at_radial_eval]
        have := hc (S.β l)
        field_simp
      rw [Finset.sum_congr rfl fun l _ => h_loc_5629 l, ← Finset.mul_sum, h4, mul_zero]
  have h_loc_23042 : S.leading_coordinate_condition_1 lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, h_arg_3144]
    exact inv_mul_cancel₀ (hz _)
  rcases hB F hd _ _ h_loc_1195 h_loc_23042 with hE | hle
  ·
    obtain ⟨H, h_ne_zero_173, hHs, h_loc_9833⟩ := hE
    refine Or.inl ⟨H, h_ne_zero_173, projective_point_condition_mono_1 (le_max_left e 1) hHs, ?_⟩
    obtain ⟨trace_projected_ad_mul_ad, h_loc_3057⟩ := hHs.1
    have hs := eval_weighted_homogeneous_smul (β := S.β ∘ Sum.inl) h_loc_3057 c (x ∘ Sum.inl)
    have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H = monomial_value c trace_projected_ad_mul_ad * aeval (x ∘ Sum.inl) H := hs
    rw [h_loc_9833] at hs'
    exact (mul_eq_zero.mp hs'.symm).resolve_left (monomial_value_ne_zero hc _)
  · right
    have hP : S.min_115 (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) = S.min_115 v := by
      funext I
      have hM : (Matrix.of fun s t => c (S.β (I.1 t)) / c (S.β (.inl s)) * v s (I.1 t)) =
          Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I.1 t)) *
            Matrix.diagonal (fun t => c (S.β (.inl t))) := by
        ext s t
        have hI : S.β (I.1 t) = S.β (.inl t) := congrFun I.2 t
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hI]
        ring
      simp only [System.min_115]
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm,
        ← mul_assoc, ← Finset.prod_mul_distrib]
      simp [hc]
    have hH : ∀ b, fib_104 S.β (fun l => c (S.β l) * x l) b = fib_104 S.β x b := fun b => by
      simp only [fib_104]
      rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) = c b • fun l : {l // S.β l = b} => x l.1 from
        funext fun l => by simp [l.2]]
      exact logHeight_smul_eq_logHeight _ (hc b)
    have hR : rhs S ε C (fun l => c (S.β l) * x l) = rhs S ε C x := by
      simp only [rhs, hH]
    rw [← hP, ← hR]
    exact hle

end w_arith.V.number_field_polynomial_relation_1
