import P.ExistsComplementaryRankMinor_M34914
import P.ExistsCombinedThetaData_M84038

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ} {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ}

theorem symmetric_coordinates_add_smul (ξ v : Sym2 (Fin g) ⊕ Fin g → ℂ) (t : ℂ) :
    symmetric_coordinate_matrix M (ξ + t • v) = symmetric_coordinate_matrix M ξ + t • symmetric_coordinate_matrix M v := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change exists_pos_period_on M (ξ ∘ .inl + t • v ∘ .inl) + _ = _
    rw [period_map_affine]
    ext i j
    simp only [symmetric_coordinate_matrix, Prod.fst_add, Prod.smul_fst, Matrix.add_apply, Matrix.smul_apply, diagonal_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  · simp only [symmetric_coordinate_matrix, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem symmetric_coordinate_matrix_is_symmetric (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) : (symmetric_coordinate_matrix M ξ).1.IsSymm := by
  exact (period_matrix_is_symm _).add (isSymm_diagonal _)

private noncomputable def symmetric_coordinate_map (g M : ℕ) : (Sym2 (Fin g) ⊕ Fin g → ℂ) →ₗ[ℂ] genus_index_1 g where
  toFun := symmetric_coordinate_matrix M
  map_add' ξ v := by simpa using symmetric_coordinates_add_smul ξ v 1
  map_smul' t v := by
    have h0 : symmetric_coordinate_matrix M (0 : Sym2 (Fin g) ⊕ Fin g → ℂ) = 0 := by
      ext <;> simp [symmetric_coordinate_matrix, exists_pos_period_on]
    simpa [h0] using symmetric_coordinates_add_smul (M := M) 0 v t

private theorem period_quadratic_positive :
    Adj_101 (symmetric_coordinate_matrix M ξ).1 ↔ ∀ x : Fin g → ℝ, x ≠ 0 → 0 < period_quadratic_value (symmetric_coordinate_matrix M ξ).1 x := by
  refine ⟨fun h x hx => by simpa [period_quadratic_value] using h.2.dotProduct_mulVec_pos hx, fun h => ⟨symmetric_coordinate_matrix_is_symmetric ξ, ?_⟩⟩
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => by simpa [period_quadratic_value] using h x hx
  exact isHermitian_iff_isSymm.2 ((symmetric_coordinate_matrix_is_symmetric ξ).map _)

private theorem quadratic_value_shift (t : ℂ) (x : Fin g → ℝ) :
    period_quadratic_value (symmetric_coordinate_matrix M fun j => ξ j + t).1 x = period_quadratic_value (symmetric_coordinate_matrix M ξ).1 x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x))) := by
  have e : (symmetric_coordinate_matrix M fun j => ξ j + t).1.map Complex.im = (symmetric_coordinate_matrix M ξ).1.map Complex.im +
      (t.im * M ^ 2) • (of (fun _ _ => 1) + ((g : ℝ) + 3) • (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    ext i j
    simp only [symmetric_coordinate_matrix, exists_pos_period_on, map_apply, of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      diagonal_apply, Function.comp_apply, smul_eq_mul, hM, Complex.add_im, Complex.im_ofReal_mul,
      Finset.sum_add_distrib]
    split_ifs
    · rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul]
      simp
      ring
    · simp
      ring
  have e1 : x ⬝ᵥ (of fun _ _ => (1 : ℝ)) *ᵥ x = (∑ i, x i) ^ 2 := by
    simp [dotProduct, mulVec, sq, Finset.sum_mul]
  rw [period_quadratic_value, period_quadratic_value, e, add_mulVec, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_add, dotProduct_smul, e1]
  simp only [smul_eq_mul]
  ring

private theorem matrix_form_translate (t : ℂ) (x : Fin g → ℝ) :
    matrix_form_value (symmetric_coordinate_matrix M fun j => ξ j + t) x = matrix_form_value (symmetric_coordinate_matrix M ξ) x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x) + 2 * ∑ i, x i)) := by
  have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [matrix_form_value, matrix_form_value, quadratic_value_shift]
  simp only [symmetric_coordinate_matrix, hM, Complex.im_ofReal_mul, Complex.add_im, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  ring

theorem eq_zero_of_symmetric_matrix_eq_zero (hM : M ≠ 0) (h : symmetric_coordinate_matrix M ξ = 0) : ξ = 0 := by
  have h2 : ∀ i, ξ (.inr i) = 0 := fun i => by simpa [symmetric_coordinate_matrix, hM] using congrFun (congrArg Prod.snd h) i
  have h1 : exists_pos_period_on M (ξ ∘ .inl) = 0 := by simpa [symmetric_coordinate_matrix, h2] using congrArg Prod.fst h
  funext j
  rcases j with j | i
  · exact congrFun (eq_zero_of_period_zero hM h1) j
  · exact h2 i

theorem exists_symmetric_coordinates (hM : M ≠ 0) {P : genus_index_1 g} (h : P.1.IsSymm) : ∃ ξ, symmetric_coordinate_matrix M ξ = P := by
  have hM' : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  obtain ⟨η, hη⟩ := exists_period_of_symmetric hM (h.sub (isSymm_diagonal P.2))
  refine ⟨Sum.elim η fun i => P.2 i / M ^ 2, ?_⟩
  simp only [symmetric_coordinate_matrix, Sum.elim_comp_inl, Sum.elim_inr, mul_div_cancel₀ _ hM', hη, sub_add_cancel]

theorem is_open_symmetric_matrix_domain : IsOpen {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ | Adj_101 (symmetric_coordinate_matrix M ξ).1} := by
  refine isOpen_iff_eventually.2 fun ξ h => ?_
  have hc : Continuous fun z : (Sym2 (Fin g) ⊕ Fin g → ℂ) × (Fin g → ℝ) => period_quadratic_value (symmetric_coordinate_matrix M z.1).1 z.2 := by
    have h1 : Continuous fun z : (Sym2 (Fin g) ⊕ Fin g → ℂ) × (Fin g → ℝ) => (symmetric_coordinate_matrix M z.1).1 :=
      ((symmetric_coordinate_map g M).continuous_of_finiteDimensional.comp continuous_fst).fst
    exact continuous_snd.dotProduct ((h1.matrix_map Complex.continuous_im).matrix_mulVec continuous_snd)
  have h2 := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := ξ)
    (P := fun η x => 0 < period_quadratic_value (symmetric_coordinate_matrix M η).1 x) fun x hx =>
      hc.continuousAt.eventually (lt_mem_nhds (period_quadratic_positive.1 h x (by rintro rfl; simp at hx)))
  filter_upwards [h2] with η hη
  refine period_quadratic_positive.2 fun x hx => ?_
  have tendsto_inv_pow_at_top_zero : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  have h3 := hη (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
  simp only [period_quadratic_value, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h3
  exact (mul_pos_iff_of_pos_left tendsto_inv_pow_at_top_zero).1 ((mul_pos_iff_of_pos_left tendsto_inv_pow_at_top_zero).1 h3)

theorem is_preconnected_symmetric_matrix_domain : IsPreconnected {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ | Adj_101 (symmetric_coordinate_matrix M ξ).1} := by
  refine Convex.isPreconnected fun ξ hξ η hη a b ha hb hab => period_quadratic_positive.2 fun x hx => ?_
  have e : (symmetric_coordinate_matrix M (a • ξ + b • η)).1.map Complex.im =
      a • (symmetric_coordinate_matrix M ξ).1.map Complex.im + b • (symmetric_coordinate_matrix M η).1.map Complex.im := by
    have e1 : symmetric_coordinate_matrix M (a • ξ + b • η) = (a : ℂ) • symmetric_coordinate_matrix M ξ + (b : ℂ) • symmetric_coordinate_matrix M η := by
      have := (symmetric_coordinate_map g M).map_add ((a : ℂ) • ξ) ((b : ℂ) • η)
      rwa [map_smul, map_smul] at this
    rw [e1]
    ext i j
    simp
  rw [period_quadratic_value, e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
  exact (convex_Ioi (0 : ℝ)) (period_quadratic_positive.1 hξ x hx) (period_quadratic_positive.1 hη x hx) ha hb hab

theorem is_compact_preimage_symmetric_matrix (hM : M ≠ 0) {K : Set (genus_index_1 g)} (hK : IsCompact K) :
    IsCompact {ξ | symmetric_coordinate_matrix M ξ ∈ K} := by
  exact ((symmetric_coordinate_map g M).isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot'.2 fun _ h => eq_zero_of_symmetric_matrix_eq_zero hM h)).isCompact_preimage hK

theorem symmetric_matrix_domain_add (h : Adj_101 (symmetric_coordinate_matrix M ξ).1) {t : ℂ} (ht : 0 ≤ t.im) :
    Adj_101 (symmetric_coordinate_matrix M fun j => ξ j + t).1 := by
  refine period_quadratic_positive.2 fun x hx => ?_
  rw [quadratic_value_shift]
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact add_pos_of_pos_of_nonneg (period_quadratic_positive.1 h x hx) (by positivity)

theorem ThetaQuadraticLowerBound.exists_combined_theta_data {R : ℕ} (hR : R ≠ 0) (h : ThetaQuadraticLowerBound M R (symmetric_coordinate_matrix M ξ)) : Adj_101 (symmetric_coordinate_matrix M ξ).1 := by
  have hR' : (0 : ℝ) < 1 / R := one_div_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hR))
  refine period_quadratic_positive.2 fun x hx => lt_of_lt_of_le (mul_pos hR' ?_) (h.reciprocal_radius_condition x)
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)

theorem ThetaQuadraticLowerBound.exists_auxiliary_constant {R : ℕ} (hR : R ≠ 0) {P : genus_index_1 g} (h : ThetaQuadraticLowerBound M R P) : ThetaQuadraticLowerBound M (2 * R) P := by
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 (Nat.pos_of_ne_zero hR)
  refine ⟨fun x => le_trans ?_ (h.reciprocal_radius_condition x), fun l => le_trans ?_ (h.le l)⟩
  · have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    push_cast
    gcongr
    linarith
  · push_cast
    gcongr <;> linarith

theorem ThetaQuadraticLowerBound.shift {R B : ℕ} (hR : R ≠ 0) (hB : M ^ 2 * (4 * g + 8) * R ≤ B) (h : ThetaQuadraticLowerBound M R (symmetric_coordinate_matrix M ξ))
    {t : ℂ} (ht : t.im = -1 / B) : ThetaQuadraticLowerBound M (2 * R) (symmetric_coordinate_matrix M fun j => ξ j + t) := by
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hR)
  have hR' : (0 : ℝ) < R := one_pos.trans_le hR1
  have h3 : (M : ℝ) ^ 2 / B ≤ 1 / ((4 * g + 8) * R) := by
    rcases Nat.eq_zero_or_pos B with rfl | h0
    · simp only [Nat.cast_zero, div_zero]
      positivity
    · rw [div_le_div_iff₀ (Nat.cast_pos.2 h0) (by positivity), one_mul, ← mul_assoc]
      exact_mod_cast hB
  have h4 : ∀ {s q c : ℝ}, 0 ≤ s → 0 ≤ c → q ≤ (2 * g + 4) * (s + c) →
      -((s + c) / (2 * R)) ≤ t.im * (M ^ 2 * q) := fun {s q c} hs hc hq => by
    have h5 : (M : ℝ) ^ 2 / B * q ≤ (s + c) / (2 * R) :=
      calc _ ≤ (M : ℝ) ^ 2 / B * ((2 * g + 4) * (s + c)) := by gcongr
        _ ≤ 1 / ((4 * g + 8) * R) * ((2 * g + 4) * (s + c)) := by gcongr
        _ = _ := by
          field_simp
          ring
    rw [ht]
    calc _ ≤ -((M : ℝ) ^ 2 / B * q) := neg_le_neg h5
      _ = _ := by ring
  have h1 : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ x := fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h2 : ∀ x : Fin g → ℝ, (∑ i, x i) ^ 2 ≤ g * (x ⬝ᵥ x) := fun x => by
    simpa [dotProduct, sq] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  have h_loc_2946 : ∀ s : ℝ, s / R = s / (2 * R) + s / (2 * R) := fun s => by
    field_simp
    ring
  refine ⟨fun x => ?_, fun l => ?_⟩
  · have abv_100 := h4 (q := (∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x)) (h1 x) le_rfl (by linarith [h1 x, h2 x])
    have h7 : 1 / (R : ℝ) * (x ⬝ᵥ x) ≤ period_quadratic_value (symmetric_coordinate_matrix M ξ).1 x := h.reciprocal_radius_condition x
    change _ ≤ period_quadratic_value _ x
    rw [quadratic_value_shift]
    rw [one_div_mul_eq_div, h_loc_2946] at h7
    rw [add_zero] at abv_100
    rw [one_div_mul_eq_div]
    push_cast
    linarith
  · have h7 := h.le l
    generalize hx : (fun i => (l i : ℝ) / M) = x at h7 ⊢
    have e : ∑ i, ((l i : ℝ) / M) ^ 2 = x ⬝ᵥ x := by simp [← hx, dotProduct, sq]
    have h_loc_9582 : 2 * ∑ i, x i ≤ x ⬝ᵥ x + g := by
      have : ∑ i, 2 * x i ≤ ∑ i, (x i * x i + 1) := Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - 1)]
      simpa [← Finset.mul_sum, Finset.sum_add_distrib, dotProduct] using this
    have abv_100 := h4 (q := (∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x) + 2 * ∑ i, x i) (h1 x) zero_le_one
      (by linarith [h2 x, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
    have h_loc_102 : 1 / (2 * (R : ℝ)) ≤ R := (div_le_one (by positivity)).2 (by linarith) |>.trans hR1
    rw [e, h_loc_2946] at h7
    rw [add_div] at abv_100
    rw [e, matrix_form_translate]
    push_cast
    linarith

end NumberFieldEmbeddings_1
