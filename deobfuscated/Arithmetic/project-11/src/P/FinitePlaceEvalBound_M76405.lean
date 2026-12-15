import P.RationalMatrixWeightedBound_M46662
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.SubmoduleEstimates
open w_arith w_arith.Roth_1.Subspace_1
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem infinite_norm_nonneg (w : InfinitePlace K) (x : Fin n → K) : 0 ≤ infiniteNorm_1 w x :=
  Real.iSup_nonneg fun i => apply_nonneg w (x i)

theorem finite_place_vector_value_nonneg_1 (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finite_place_vector_value v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

omit [NumberField K] in
theorem coordinate_le_infinite_norm_cons (w : InfinitePlace K) (x : Fin n → K) (i : Fin n) : w (x i) ≤ infiniteNorm_1 w x :=
  le_ciSup (Finite.bddAbove_range fun i => w (x i)) i

theorem finite_value_le_vector_value (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ finite_place_vector_value v x :=
  le_ciSup (Finite.bddAbove_range fun i => v (x i)) i

theorem finite_place_vector_has_finite_mul_support {x : Fin n → K} (hx : x ≠ 0) :
    (Function.mulSupport fun v : FinitePlace K => finite_place_vector_value v x).Finite := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hS : (⋃ i ∈ {i : Fin n | x i ≠ 0},
      Function.mulSupport fun v : FinitePlace K => v (x i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hS.subset ?_
  intro v wed_100
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, Function.mem_mulSupport, not_exists,
    not_not] at h
  apply wed_100
  refine le_antisymm (Real.iSup_le (fun i => ?_) zero_le_one) ((h i₀ hi₀).symm.le.trans
    (finite_value_le_vector_value v x i₀))
  by_cases hi : x i = 0
  · simp [hi]
  · exact (h i hi).le

theorem finite_place_eval_bound (v : FinitePlace K) {x : K} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  let a : 𝓞 K := ⟨x, hx⟩
  have ha : v (a : K) ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal a
  exact ha

theorem infinite_place_apply_le_house (w : InfinitePlace K) (x : K) : w x ≤ house x :=
  (InfinitePlace.norm_embedding_eq w x).symm.le.trans (norm_embedding_le_house x w.embedding)

theorem finite_vector_le_one (v : FinitePlace K) {x : Fin n → K} (hx : ∀ i, IsIntegral ℤ (x i)) :
    finite_place_vector_value v x ≤ 1 :=
  Real.iSup_le (fun i => finite_place_eval_bound v (hx i)) zero_le_one

theorem prod_pow_mult_le {c : ℝ} (hc : 1 ≤ c) (s : Finset (InfinitePlace K)) :
    ∏ w ∈ s, c ^ w.mult ≤ c ^ Module.finrank ℚ K := by
  rw [Finset.prod_pow_eq_pow_sum, ← InfinitePlace.sum_mult_eq]
  exact pow_le_pow_right₀ hc (Finset.sum_le_sum_of_subset (Finset.subset_univ s))

theorem exists_common_product_support {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) {y : K} (hy : y ≠ 0)
    (B : Finset (FinitePlace K)) :
    ∃ F : Finset (FinitePlace K), B ⊆ F ∧ (∏ᶠ v : FinitePlace K, v y) = ∏ v ∈ F, v y ∧
      (∏ᶠ v : FinitePlace K, finite_place_vector_value v x) = ∏ v ∈ F, finite_place_vector_value v x := by
  classical
  have h1 : (Function.mulSupport fun v : FinitePlace K => v y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have h2 := finite_place_vector_has_finite_mul_support hx
  refine ⟨B ∪ h1.toFinset ∪ h2.toFinset, fun v wed_100 => by simp [wed_100], ?_, ?_⟩
  · exact finprod_eq_prod_of_mulSupport_subset _ fun v wed_100 => by simp [wed_100]
  · exact finprod_eq_prod_of_mulSupport_subset _ fun v wed_100 => by simp [wed_100]

open Classical in
theorem adelic_product_comparison {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) {y : K} (hy : y ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) (hinf : ∀ w : InfinitePlace K, w y ≤ c * infiniteNorm_1 w x)
    (hfin : ∀ v : FinitePlace K, v y ≤ finite_place_vector_value v x) (A : Finset (InfinitePlace K))
    (B : Finset (FinitePlace K)) :
    (∏ w ∈ A, infiniteNorm_1 w x ^ w.mult) * ∏ v ∈ B, finite_place_vector_value v x ≤
      ((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
        ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * relativeLogHeight_1 x) := by
  classical
  obtain ⟨F, automorphic_norm_condition_holds, h_lt_369, h_ne_zero_818⟩ := exists_common_product_support hx hy B
  have hP := prod_abs_eq_one hy
  rw [h_lt_369, ← Finset.prod_sdiff automorphic_norm_condition_holds, ← Finset.prod_sdiff (Finset.subset_univ A)] at hP
  have hR : relativeLogHeight_1 x = ((∏ w ∈ Finset.univ \ A, infiniteNorm_1 w x ^ w.mult) * ∏ w ∈ A, infiniteNorm_1 w x ^ w.mult) *
      ((∏ v ∈ F \ B, finite_place_vector_value v x) * ∏ v ∈ B, finite_place_vector_value v x) := by
    rw [relativeLogHeight_1, h_ne_zero_818, Finset.prod_sdiff automorphic_norm_condition_holds, Finset.prod_sdiff (Finset.subset_univ A)]
  have polynomial_differentiation : ∏ w ∈ Finset.univ \ A, w y ^ w.mult ≤
      (∏ w ∈ Finset.univ \ A, c ^ w.mult) * ∏ w ∈ Finset.univ \ A, infiniteNorm_1 w x ^ w.mult := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w y) _)
      fun w _ => by rw [← mul_pow]; exact pow_le_pow_left₀ (apply_nonneg w y) (hinf w) _
  have hb2 : ∏ v ∈ F \ B, v y ≤ ∏ v ∈ F \ B, finite_place_vector_value v x :=
    Finset.prod_le_prod₀ (fun v _ => apply_nonneg v y) fun v _ => hfin v
  have hX1 : 0 ≤ (∏ w ∈ A, infiniteNorm_1 w x ^ w.mult) * ∏ v ∈ B, finite_place_vector_value v x :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (infinite_norm_nonneg w x) _)
      (Finset.prod_nonneg fun v _ => finite_place_vector_value_nonneg_1 v x)
  have harnack_imaginary_part : 0 ≤ ∏ w ∈ A, w y ^ w.mult := Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w
      y) _
  have hb1 : 0 ≤ ∏ v ∈ B, v y := Finset.prod_nonneg fun v _ => apply_nonneg v y
  have nor_101 : 0 ≤ ∏ w ∈ Finset.univ \ A, c ^ w.mult := Finset.prod_nonneg fun w _ => pow_nonneg hc _
  have hX2 : 0 ≤ ∏ w ∈ Finset.univ \ A, infiniteNorm_1 w x ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (infinite_norm_nonneg w x) _
  have h1 : (1 : ℝ) ≤ ((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
      ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ((∏ w ∈ Finset.univ \ A, infiniteNorm_1 w x ^ w.mult) *
        ∏ v ∈ F \ B, finite_place_vector_value v x)) := by
    calc (1 : ℝ) = ((∏ w ∈ Finset.univ \ A, w y ^ w.mult) * ∏ w ∈ A, w y ^ w.mult) *
          ((∏ v ∈ F \ B, v y) * ∏ v ∈ B, v y) := hP.symm
      _ ≤ (((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ∏ w ∈ Finset.univ \ A, infiniteNorm_1 w x ^ w.mult) *
            ∏ w ∈ A, w y ^ w.mult) * ((∏ v ∈ F \ B, finite_place_vector_value v x) * ∏ v ∈ B, v y) :=
          mul_le_mul (mul_le_mul_of_nonneg_right polynomial_differentiation harnack_imaginary_part) (mul_le_mul_of_nonneg_right hb2 hb1)
            (mul_nonneg (Finset.prod_nonneg fun v _ => apply_nonneg v y) hb1)
            (mul_nonneg (mul_nonneg nor_101 hX2) harnack_imaginary_part)
      _ = _ := by ring
  calc (∏ w ∈ A, infiniteNorm_1 w x ^ w.mult) * ∏ v ∈ B, finite_place_vector_value v x
      = ((∏ w ∈ A, infiniteNorm_1 w x ^ w.mult) * ∏ v ∈ B, finite_place_vector_value v x) * 1 := (mul_one _).symm
    _ ≤ ((∏ w ∈ A, infiniteNorm_1 w x ^ w.mult) * ∏ v ∈ B, finite_place_vector_value v x) *
        (((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
          ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ((∏ w ∈ Finset.univ \ A, infiniteNorm_1 w x ^ w.mult) *
            ∏ v ∈ F \ B, finite_place_vector_value v x))) := mul_le_mul_of_nonneg_left h1 hX1
    _ = _ := by rw [hR]; ring

omit [NumberField K] in
theorem infinite_norm_singleton_one (w : InfinitePlace K) : infiniteNorm_1 w (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [infiniteNorm_1]

theorem finite_place_value_singleton_one (v : FinitePlace K) : finite_place_vector_value v (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [finite_place_vector_value]

theorem relative_height_one : relativeLogHeight_1 (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [relativeLogHeight_1, infinite_norm_singleton_one, finite_place_value_singleton_one]

open Classical in
theorem one_le_place_product_1 {z : K} (hz : z ≠ 0) (hzi : IsIntegral ℤ z) {c : ℝ}
    (hc : 0 ≤ c) (hinf : ∀ w : InfinitePlace K, w z ≤ c) (A : Finset (InfinitePlace K))
    (B : Finset (FinitePlace K)) :
    1 ≤ ((∏ w ∈ A, w z ^ w.mult) * ∏ v ∈ B, v z) * ∏ w ∈ Finset.univ \ A, c ^ w.mult := by
  have h := adelic_product_comparison (x := fun _ : Fin 1 => (1 : K)) (fun h => one_ne_zero
      (congrFun h 0)) hz hc
    (fun w => by rw [infinite_norm_singleton_one, mul_one]; exact hinf w)
    (fun v => by rw [finite_place_value_singleton_one]; exact finite_place_eval_bound v hzi) A B
  simpa [infinite_norm_singleton_one, finite_place_value_singleton_one, relative_height_one] using h

theorem relative_height_le_partial_product {m : ℕ} {x : Fin m → K} (hx : x ≠ 0)
    (hxi : ∀ i, IsIntegral ℤ (x i)) (B : Finset (FinitePlace K)) :
    relativeLogHeight_1 x ≤ (∏ w, infiniteNorm_1 w x ^ w.mult) * ∏ v ∈ B, finite_place_vector_value v x := by
  classical
  obtain ⟨F, automorphic_norm_condition_holds, -, h_ne_zero_818⟩ := exists_common_product_support hx one_ne_zero B
  rw [relativeLogHeight_1, h_ne_zero_818, ← Finset.prod_sdiff automorphic_norm_condition_holds]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun w _ => pow_nonneg (infinite_norm_nonneg w x) _)
  calc (∏ v ∈ F \ B, finite_place_vector_value v x) * ∏ v ∈ B, finite_place_vector_value v x ≤ 1 * ∏ v ∈ B, finite_place_vector_value v x :=
        mul_le_mul_of_nonneg_right (Finset.prod_le_one₀ (fun v _ => finite_place_vector_value_nonneg_1 v x)
          fun v _ => finite_vector_le_one v hxi) (Finset.prod_nonneg fun v _ => finite_place_vector_value_nonneg_1 v x)
    _ = _ := one_mul _


omit [NumberField K] in
theorem invertible_frame_estimate {R : ℕ} {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ} (wed_100 : abs_sum_le_card_factor_mul v κ)
    (hκ : ∀ m, 0 ≤ κ m) (L : Fin R → Fin n → K) (f : Fin n → Fin R)
    (hB : (Matrix.of fun i j => L (f i) j).det ≠ 0) (x : Fin n → Fin n → K) (α β : Fin n → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hG : ∀ i j, v (((Matrix.of fun i j => L (f i) j) *ᵥ x j) i) ≤ α i * β j)
    {c : ℝ} (hc : 0 ≤ c) (hL : ∀ r l, v (L r l) ≤ c) {k : ℕ} (hk : k ≤ n)
    (hω : plucker_coordinates (first_rows x k hk) ≠ 0) (y : Fin (n.choose k) → K)
    (hy : ∀ J : Fin k → Fin R, selected_row_minors L J ⬝ᵥ plucker_coordinates (first_rows x k hk) = 0 →
      selected_row_minors L J ⬝ᵥ y = 0) (I : Fin (n.choose k)) :
    ∃ J : Fin (n.choose k),
      selected_row_minors L (fun a => f (subset_index_embedding n k J a)) ⬝ᵥ plucker_coordinates (first_rows x k hk) ≠ 0 ∧
      v (Matrix.of fun i j => L (f i) j).det ^ k *
          v ((compound_matrix k (adjugate (Matrix.of fun i j => x j i)) *ᵥ y) I) *
          v (selected_row_minors L (fun a => f (subset_index_embedding n k J a)) ⬝ᵥ plucker_coordinates (first_rows x k hk)) ≤
        (κ (n.choose k) ^ 2 * κ k.factorial ^ 3 * κ n.factorial ^ k * c ^ k) *
          ((∏ i, α i) * ∏ j, β j) ^ k * (⨆ l, v (y l)) *
          ((∏ b : Fin k, β (Fin.castLE hk b)) * (∏ b, β (subset_index_embedding n k I b))⁻¹) := by
  classical
  set B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => L (f i) j with h_arg_4920
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with h_loc_21112
  set ω := plucker_coordinates (first_rows x k hk) with h_arg_2217
  set Y := ⨆ l, v (y l) with h_loc_21456
  have hY : 0 ≤ Y := Real.iSup_nonneg fun l => v.nonneg _
  have h_loc_7960 : ∀ l, v (y l) ≤ Y := fun l => le_ciSup (Finite.bddAbove_range fun l => v (y l)) l
  have hBX : ∀ i j, v ((B * X) i j) ≤ α i * β j := by
    intro i j
    have : (B * X) i j = (B *ᵥ x j) i := by
      simp [h_arg_4920, h_loc_21112, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [this]
    exact hG i j
  have hθ : ∀ J, selected_row_minors L (fun a => f (subset_index_embedding n k J a)) ⬝ᵥ ω = (compound_matrix k B *ᵥ ω) J :=
    fun J => (compound_mul_vec_eq_minors_dot L f k ω J).symm
  have hPα : ∀ J : Fin (n.choose k), 0 < ∏ b, α (subset_index_embedding n k J b) :=
    fun J => Finset.prod_pos fun b _ => hα _
  have h_le_4358 : ∀ J : Fin (n.choose k), 0 < ∏ b, β (subset_index_embedding n k J b) :=
    fun J => Finset.prod_pos fun b _ => hβ _
  have eva_108 : (Finset.univ.filter fun J : Fin (n.choose k) => (compound_matrix k B *ᵥ ω) J ≠
      0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hω (compound_mul_vec_eq_zero hB
      (funext fun J => by simpa using h (Finset.mem_univ J)))
  obtain ⟨J₀, hJ₀, stable_subspace_of_commuting_span⟩ := Finset.exists_min_image _ (fun J => ∏ b, α (subset_index_embedding n k J b)) eva_108
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ₀ stable_subspace_of_commuting_span
  refine ⟨J₀, by rw [hθ]; exact hJ₀, ?_⟩
  have hz : ∀ J, v ((compound_matrix k B *ᵥ y) J) ≤ κ (n.choose k) * (κ k.factorial * c ^ k) * Y := by
    intro J
    rw [compound_mul_vec_eq_minors_dot, dotProduct]
    have h := wed_100 (Fin (n.choose k))
      (fun I' => selected_row_minors L (fun a => f (subset_index_embedding n k J a)) I' * y I') ((κ k.factorial * c ^ k) * Y)
      (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg hc _)) hY) (fun I' => by
        rw [map_mul]
        refine mul_le_mul ?_ (h_loc_7960 I') (v.nonneg _) (mul_nonneg (hκ _) (pow_nonneg hc _))
        have := rational_matrix_weighted_bound wed_100
          (Matrix.of fun a b => L (f (subset_index_embedding n k J b)) (subset_index_embedding n k I' a)) (fun _ => c) (fun _ => 1)
          (fun _ => hc) (fun _ => zero_le_one) (fun a b => by simpa using hL _ _)
        simpa [selected_row_minors, plucker_coordinates] using this)
    simpa [Fintype.card_fin, mul_assoc] using h
  set E := κ n.factorial * ((∏ r, α r) * ∏ c, β c) with hE
  have h_loc_1940 : 0 ≤ E := mul_nonneg (hκ _) (mul_nonneg (Finset.prod_nonneg fun r _ => (hα r).le)
    (Finset.prod_nonneg fun c _ => (hβ c).le))
  set adjoint_relation_of_local_coordinates := (κ k.factorial * E ^ k * ((∏ a, β (subset_index_embedding n k I a))⁻¹ * (∏ b, α (subset_index_embedding n k J₀ b))⁻¹)) *
    (κ (n.choose k) * (κ k.factorial * c ^ k) * Y) with adj_101
  have h_loc_8855 : 0 ≤ adjoint_relation_of_local_coordinates :=
    mul_nonneg (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg h_loc_1940 _))
      (mul_nonneg (inv_nonneg.mpr (h_le_4358 I).le) (inv_nonneg.mpr (hPα J₀).le)))
      (mul_nonneg (mul_nonneg (hκ _) (mul_nonneg (hκ _) (pow_nonneg hc _))) hY)
  have h_loc_5629 : ∀ J, v (compound_matrix k (adjugate (B * X)) I J * (compound_matrix k B *ᵥ y) J) ≤ adjoint_relation_of_local_coordinates := by
    intro J
    by_cases blo_104 : (compound_matrix k B *ᵥ ω) J = 0
    · have h0 : (compound_matrix k B *ᵥ y) J = 0 := by
        rw [compound_mul_vec_eq_minors_dot]
        exact hy _ (by rw [hθ]; exact blo_104)
      rw [h0, mul_zero, map_zero]
      exact h_loc_8855
    · rw [map_mul]
      refine mul_le_mul ?_ (hz J) (v.nonneg _)
        (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg h_loc_1940 _))
          (mul_nonneg (inv_nonneg.mpr (h_le_4358 I).le) (inv_nonneg.mpr (hPα J₀).le)))
      refine (compound_entry_bound wed_100 hκ (B * X) α β hα hβ hBX k I J).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
        (inv_nonneg.mpr (h_le_4358 I).le)) (mul_nonneg (hκ _) (pow_nonneg h_loc_1940 _))
      exact inv_anti₀ (hPα J₀) (stable_subspace_of_commuting_span J blo_104)
  have hδ : B.det ^ k * (compound_matrix k (adjugate X) *ᵥ y) I =
      ∑ J, compound_matrix k (adjugate (B * X)) I J * (compound_matrix k B *ᵥ y) J := by
    have h := congrArg (fun M => (M *ᵥ y) I) (det_pow_smul_compound_adjugate k B X)
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec] at h
    rw [h]
    simp [Matrix.mulVec, dotProduct]
  have hsum : v (B.det ^ k * (compound_matrix k (adjugate X) *ᵥ y) I) ≤ κ (n.choose k) * adjoint_relation_of_local_coordinates := by
    rw [hδ]
    simpa [Fintype.card_fin] using wed_100 (Fin (n.choose k)) _ adjoint_relation_of_local_coordinates h_loc_8855 h_loc_5629
  have h_loc_12994 : v ((compound_matrix k B *ᵥ ω) J₀) ≤
      κ k.factorial * ((∏ a, α (subset_index_embedding n k J₀ a)) * ∏ b : Fin k, β (Fin.castLE hk b)) := by
    rw [h_arg_2217, ← (matrix_ring_property K n k B B).2.2 (first_rows x k hk)]
    exact rational_matrix_weighted_bound wed_100 _ (fun a => α (subset_index_embedding n k J₀ a)) (fun b => β (Fin.castLE hk b))
      (fun _ => (hα _).le) (fun _ => (hβ _).le) (fun a b => by simpa [first_rows] using hG _ _)
  have h_loc_14636 := (hPα J₀).ne'
  have h_mem_2042 := (h_le_4358 I).ne'
  calc v B.det ^ k * v ((compound_matrix k (adjugate X) *ᵥ y) I) *
        v (selected_row_minors L (fun a => f (subset_index_embedding n k J₀ a)) ⬝ᵥ ω)
      = v (B.det ^ k * (compound_matrix k (adjugate X) *ᵥ y) I) * v ((compound_matrix k B *ᵥ ω) J₀) := by
        rw [hθ, map_mul, map_pow]
    _ ≤ (κ (n.choose k) * adjoint_relation_of_local_coordinates) *
        (κ k.factorial * ((∏ a, α (subset_index_embedding n k J₀ a)) * ∏ b : Fin k, β (Fin.castLE hk b))) :=
        mul_le_mul hsum h_loc_12994 (v.nonneg _) (mul_nonneg (hκ _) h_loc_8855)
    _ = _ := by
        rw [adj_101, hE]
        field_simp
        ring

end ExplicitBounds_1.EffectiveSubspace_1.SubmoduleEstimates
