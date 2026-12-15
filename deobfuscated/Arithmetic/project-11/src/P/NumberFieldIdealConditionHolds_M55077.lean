import P.IntegralFieldCondition_M92319
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1.Subspace_1
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
private theorem infinite_norm_nonneg_1 (w : InfinitePlace K) (x : Fin n → K) : 0 ≤ infiniteNorm_1 w x :=
  Real.iSup_nonneg fun i => apply_nonneg w (x i)

private theorem finite_place_vector_value_nonneg (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finite_place_vector_value v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

omit [NumberField K] in
private theorem apply_le_infinite_norm (w : InfinitePlace K) (x : Fin n → K) (i : Fin n) :
    w (x i) ≤ infiniteNorm_1 w x :=
  le_ciSup (Finite.bddAbove_range fun i => w (x i)) i

private theorem place_apply_le_vector_value (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ finite_place_vector_value v x :=
  le_ciSup (Finite.bddAbove_range fun i => v (x i)) i

omit [NumberField K] in
private theorem infinite_norm_smul (w : InfinitePlace K) (x : Fin n → K) (μ : K) :
    infiniteNorm_1 w (μ • x) = w μ * infiniteNorm_1 w x := by
  unfold infiniteNorm_1
  rw [Real.mul_iSup_of_nonneg (apply_nonneg w μ)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

private theorem finite_place_vector_value_smul (v : FinitePlace K) (x : Fin n → K) (μ : K) :
    finite_place_vector_value v (μ • x) = v μ * finite_place_vector_value v x := by
  unfold finite_place_vector_value
  rw [Real.mul_iSup_of_nonneg (apply_nonneg v μ)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

omit [NumberField K] in
private theorem infinite_norm_pos_2 (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < infiniteNorm_1 w x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hi) (apply_le_infinite_norm w x i)

private theorem finite_vector_value_pos (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) : 0 < finite_place_vector_value v x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi) (place_apply_le_vector_value v x i)

private theorem finite_place_vector_has_finite_mul_support {x : Fin n → K} (hx : x ≠ 0) :
    (fun v : FinitePlace K => finite_place_vector_value v x).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hS : (⋃ i ∈ {i : Fin n | x i ≠ 0},
      Function.mulSupport fun v : FinitePlace K => v (x i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hS.subset ?_
  intro v wed_100
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Function.mem_mulSupport, not_exists,
    not_not] at h
  apply wed_100
  refine le_antisymm (Real.iSup_le (fun i => ?_) zero_le_one) ((h i₀ hi₀).symm.le.trans
    (place_apply_le_vector_value v x i₀))
  by_cases hi : x i = 0
  · simp [hi]
  · exact (h i hi).le

private theorem relative_log_height_pos {x : Fin n → K} (hx : x ≠ 0) : 0 < relativeLogHeight_1 x := by
  unfold relativeLogHeight_1
  refine mul_pos (Finset.prod_pos fun w _ => pow_pos (infinite_norm_pos_2 w hx) _) ?_
  exact finprod_induction (fun t : ℝ => 0 < t) zero_lt_one (fun _ _ => mul_pos)
    fun v => finite_vector_value_pos v hx

private theorem relative_height_smul {x : Fin n → K} {μ : K} (hμ : μ ≠ 0) (hx : x ≠ 0) :
    relativeLogHeight_1 (μ • x) = relativeLogHeight_1 x := by
  have hI : ∀ w : InfinitePlace K, infiniteNorm_1 w (μ • x) = w μ * infiniteNorm_1 w x :=
    fun w => infinite_norm_smul w x μ
  have hF : ∀ v : FinitePlace K, finite_place_vector_value v (μ • x) = v μ * finite_place_vector_value v x := fun v => finite_place_vector_value_smul v x μ
  unfold relativeLogHeight_1
  simp_rw [hI, hF, mul_pow, Finset.prod_mul_distrib]
  rw [finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hμ) (finite_place_vector_has_finite_mul_support hx)]
  have hP := prod_abs_eq_one hμ
  calc _ = ((∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ᶠ v : FinitePlace K, v μ) *
        ((∏ w : InfinitePlace K, infiniteNorm_1 w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finite_place_vector_value v x) := by
          ring
    _ = _ := by rw [hP, one_mul]

private theorem affine_height_smul_1 (x : Fin n → K) {μ : K} (hμ : μ ≠ 0) : affineHeight_1 (μ • x) = affineHeight_1 x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  · unfold affineHeight_1
    rw [relative_height_smul hμ hx]

private theorem one_le_relative_height_of_coord_one (x : Fin n → K) (i₀ : Fin n) (h1 : x i₀ = 1) : 1 ≤ relativeLogHeight_1 x := by
  unfold relativeLogHeight_1
  have hI : ∀ w : InfinitePlace K, 1 ≤ infiniteNorm_1 w x := fun w => by
    simpa [h1] using apply_le_infinite_norm w x i₀
  have hF : ∀ v : FinitePlace K, 1 ≤ finite_place_vector_value v x := fun v => by
    simpa [h1] using place_apply_le_vector_value v x i₀
  exact one_le_mul_of_one_le_of_one_le
    (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (hI w)) (one_le_finprod hF)

private theorem affine_height_nonneg {x : Fin n → K} (hx : x ≠ 0) : 0 ≤ affineHeight_1 x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  rw [← affine_height_smul_1 x (inv_ne_zero hi₀)]
  unfold affineHeight_1
  refine div_nonneg (Real.log_nonneg (one_le_relative_height_of_coord_one _ i₀ ?_)) (Nat.cast_nonneg _)
  exact inv_mul_cancel₀ hi₀

private theorem affine_height_restrict_le {m : ℕ} (x : Fin n → K) (e : Fin m ↪ Fin n)
    (hy : (fun i => x (e i)) ≠ 0) : affineHeight_1 (fun i => x (e i)) ≤ affineHeight_1 x := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hy rfl
  have hI : ∀ w : InfinitePlace K, infiniteNorm_1 w (fun i => x (e i)) ≤ infiniteNorm_1 w x := fun w =>
    Real.iSup_le (fun i => apply_le_infinite_norm w x (e i)) (infinite_norm_nonneg_1 w x)
  have hF : ∀ v : FinitePlace K, finite_place_vector_value v (fun i => x (e i)) ≤ finite_place_vector_value v x := fun v =>
    Real.iSup_le (fun i => place_apply_le_vector_value v x (e i)) (finite_place_vector_value_nonneg v x)
  have hR : relativeLogHeight_1 (fun i => x (e i)) ≤ relativeLogHeight_1 x := by
    unfold relativeLogHeight_1
    refine mul_le_mul (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infinite_norm_nonneg_1 w _) _)
      fun w _ => pow_le_pow_left₀ (infinite_norm_nonneg_1 w _) (hI w) _) ?_
      (finprod_nonneg fun v => finite_place_vector_value_nonneg v _)
      (Finset.prod_nonneg fun w _ => pow_nonneg (infinite_norm_nonneg_1 w x) _)
    exact finprod_le_finprod₀ (finite_place_vector_has_finite_mul_support hy) (fun v => finite_place_vector_value_nonneg v _)
      (finite_place_vector_has_finite_mul_support hx) hF
  unfold affineHeight_1
  exact div_le_div_of_nonneg_right (Real.log_le_log (relative_log_height_pos hy) hR) (Nat.cast_nonneg _)

private theorem affine_height_le_of_house {x : Fin n → K} {h : ℝ} (hx : x ≠ 0)
    (hint : ∀ j, IsIntegral ℤ (x j)) (hh : ∀ j, house (x j) ≤ Real.exp h) :
    affineHeight_1 x ≤ h := by
  have hI : ∀ w : InfinitePlace K, infiniteNorm_1 w x ≤ Real.exp h := fun w =>
    Real.iSup_le (fun i => ((InfinitePlace.norm_embedding_eq w (x i)).symm.le.trans
      (norm_embedding_le_house (x i) w.embedding)).trans (hh i)) (Real.exp_pos h).le
  have hF : ∀ v : FinitePlace K, finite_place_vector_value v x ≤ 1 := fun v => by
    refine Real.iSup_le (fun i => ?_) zero_le_one
    let a : 𝓞 K := ⟨x i, hint i⟩
    have ha : v (a : K) ≤ 1 := by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one K v.maximalIdeal a
    exact ha
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hR : relativeLogHeight_1 x ≤ Real.exp ((Module.finrank ℚ K : ℝ) * h) := by
    unfold relativeLogHeight_1
    have h1 : ∏ᶠ v : FinitePlace K, finite_place_vector_value v x ≤ 1 :=
      (finprod_induction (fun t : ℝ => 0 ≤ t ∧ t ≤ 1) ⟨zero_le_one, le_rfl⟩
        (fun _ _ ha hb => ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩)
        fun v => ⟨finite_place_vector_value_nonneg v x, hF v⟩).2
    have h2 : ∏ w : InfinitePlace K, infiniteNorm_1 w x ^ w.mult ≤
        ∏ w : InfinitePlace K, Real.exp h ^ w.mult :=
      Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infinite_norm_nonneg_1 w x) _)
        fun w _ => pow_le_pow_left₀ (infinite_norm_nonneg_1 w x) (hI w) _
    have h3 : ∏ w : InfinitePlace K, Real.exp h ^ w.mult =
        Real.exp ((Module.finrank ℚ K : ℝ) * h) := by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, Real.exp_nat_mul]
    calc _ ≤ (∏ w : InfinitePlace K, Real.exp h ^ w.mult) * 1 :=
          mul_le_mul h2 h1 (finprod_nonneg fun v => finite_place_vector_value_nonneg v x)
            (Finset.prod_nonneg fun w _ => pow_nonneg (Real.exp_pos h).le _)
      _ = _ := by rw [mul_one, h3]
  unfold affineHeight_1
  rw [div_le_iff₀ hd]
  have := (Real.log_le_iff_le_exp (relative_log_height_pos hx)).mpr hR
  linarith

private theorem log_abs_discriminant_nonneg : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero (K := K))
  rw [← Int.cast_abs]
  exact_mod_cast h

private theorem one_le_finite_weight (T : Finset (FinitePlace K)) : 1 ≤ finite_place_finset_weight T := by
  unfold finite_place_finset_weight
  refine Finset.prod_induction _ (fun t : ℝ => 1 ≤ t)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl ?_
  intro v _
  have h : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

private theorem form_height_nonneg (l : Fin n → K) : 0 ≤ formHeight_1 l := by
  unfold formHeight_1
  refine affine_height_nonneg fun h => ?_
  have h0 := congr_fun h 0
  simp at h0

private theorem frame_vector_bound_1 {R : ℕ} {L : Fin R → Fin n → K} {T : Finset (FinitePlace K)}
    {h_loc_6440 : InfinitePlace K → Fin n → Fin R} {arithmetic_parameter_bound_3 : FinitePlace K → Fin n → Fin R}
    (hF : Fra_100 L T h_loc_6440 arithmetic_parameter_bound_3) (b : InfinitePlace K → Fin n → ℝ) {z : Fin n → K} (hz : z ≠ 0) :
    0 < weighted_theta_height (DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3) b z := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hu : IsUnit (Matrix.of fun i j => L (h_loc_6440 w i) j) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp (hF.1 w)
  have hM : (Matrix.of fun i j => L (h_loc_6440 w i) j) *ᵥ z ≠ 0 := fun h =>
    hz (Matrix.mulVec_injective_iff_isUnit.mpr hu (h.trans (Matrix.mulVec_zero _).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hM
  have hpos : 0 < Real.exp (-b w i) * w (((Matrix.of fun i j => L (h_loc_6440 w i) j) *ᵥ z) i) :=
    mul_pos (Real.exp_pos _) (InfinitePlace.pos_iff.mpr hi)
  unfold weighted_theta_height
  refine lt_of_lt_of_le hpos ?_
  refine le_ciSup_of_le (Finite.bddAbove_range _) w ?_
  exact le_ciSup (Finite.bddAbove_range fun i =>
    Real.exp (-b w i) * w (((DerivationEmbeddingInvariance.relations_of_local_forms L T h_loc_6440 arithmetic_parameter_bound_3).inf w *ᵥ z) i)) i

theorem number_field_ideal_condition_holds_1 : integral_field_condition_1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ n x μ hμ
    exact affine_height_smul_1 x hμ
  · intro K _ _ n R L T h_loc_6440 arithmetic_parameter_bound_3 x μ hμ
    have hI : ∀ (w : InfinitePlace K) (i : Fin n),
        w (L (h_loc_6440 w i) ⬝ᵥ (μ • x)) / infiniteNorm_1 w (μ • x) = w (L (h_loc_6440 w i) ⬝ᵥ x) / infiniteNorm_1 w x := by
      intro w i
      rw [infinite_norm_smul, dotProduct_smul, smul_eq_mul, map_mul]
      exact mul_div_mul_left _ _ (InfinitePlace.pos_iff.mpr hμ).ne'
    have hF : ∀ (v : FinitePlace K) (i : Fin n),
        v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ (μ • x)) / finite_place_vector_value v (μ • x) = v (L (arithmetic_parameter_bound_3 v i) ⬝ᵥ x) / finite_place_vector_value v x := by
      intro v i
      rw [finite_place_vector_value_smul, dotProduct_smul, smul_eq_mul, map_mul]
      exact mul_div_mul_left _ _ (FinitePlace.pos_iff.mpr hμ).ne'
    unfold lhs
    simp_rw [hI, hF]
  · intro K _ _ n x hx
    exact ⟨relative_log_height_pos hx, affine_height_nonneg hx⟩
  · intro K _ _ m n x e hy
    exact affine_height_restrict_le x e hy
  · intro K _ _ n x h hx hint hh
    exact affine_height_le_of_house hx hint hh
  · intro K _ _ n R L r hr
    refine ⟨?_, le_ciSup (Finite.bddAbove_range fun r => formHeight_1 (L r)) r⟩
    have hc : (fun i => (Fin.cons 1 (L r) : Fin (n + 1) → K) (Fin.succEmb n i)) = L r := by
      funext i
      simp
    have := affine_height_restrict_le (Fin.cons 1 (L r) : Fin (n + 1) → K) (Fin.succEmb n)
      (by rw [hc]; exact hr)
    rw [hc] at this
    exact this
  · intro K _ _ n R L T
    have h1 : 0 ≤ Real.log |(discr K : ℝ)| := log_abs_discriminant_nonneg
    have h2 : 0 ≤ Real.log (finite_place_finset_weight T) := Real.log_nonneg (one_le_finite_weight T)
    have h3 : 0 ≤ listHeight_1 L := Real.iSup_nonneg fun r => form_height_nonneg (L r)
    refine ⟨h1, h2, h3, ?_⟩
    unfold transfer_derivation_bounds
    linarith
  · intro K _ _ n R L T h_loc_6440 arithmetic_parameter_bound_3 hF a b x lam hS
    obtain ⟨hli, szp_100⟩ := hS
    refine ⟨fun k => ?_, fun k k' hk => ?_⟩
    · rw [(szp_100 k).2.1]
      exact frame_vector_bound_1 hF b (hli.ne_zero k)
    · rw [(szp_100 k').2.1]
      refine (szp_100 k).2.2 (x k') (szp_100 k').1 ?_
      exact hli.notMem_span_image (s := {j : Fin n | j.val < k.val}) (Nat.not_lt.mpr hk)

end ExplicitBounds_1.EffectiveSubspace_1
