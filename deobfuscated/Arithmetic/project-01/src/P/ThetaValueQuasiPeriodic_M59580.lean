module
public import P.PeriodNeighborhood_M54826

public section

noncomputable section

namespace w_arith.AbelianHeights_1.ContinuousIntegration_1

open Complex Matrix MeasureTheory

variable {g M : ℕ}

private def theta_series_lattice_term (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Der_100 g M) (n : Fin g → ℤ) : ℂ :=
  exp (Real.pi * I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
      τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) +
    2 * Real.pi * I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
      fun j => z j + ((c.2 j : ℕ) : ℂ) / M))

private lemma theta_deformation_eq_tsum (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Der_100 g M) : the_102 M τ z c = ∑' n, theta_series_lattice_term M τ z c n :=
  rfl

private lemma theta_exponent_translation {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u m z B P : Fin g → ℂ) (k : ℤ) (hk : u ⬝ᵥ P - m ⬝ᵥ B = k) :
    exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ (z + (P + τ *ᵥ m) + B))) =
      exp (-(Real.pi * I * (m ⬝ᵥ τ *ᵥ m)) - 2 * Real.pi * I * (m ⬝ᵥ z)) *
        exp (Real.pi * I * ((u + m) ⬝ᵥ τ *ᵥ (u + m)) +
          2 * Real.pi * I * ((u + m) ⬝ᵥ (z + B))) := by
  have hsym : m ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ m := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]
  rw [← exp_add]
  have he : Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ (z + (P + τ *ᵥ m) + B)) =
      (-(Real.pi * I * (m ⬝ᵥ τ *ᵥ m)) - 2 * Real.pi * I * (m ⬝ᵥ z) +
        (Real.pi * I * ((u + m) ⬝ᵥ τ *ᵥ (u + m)) +
          2 * Real.pi * I * ((u + m) ⬝ᵥ (z + B)))) + k * (2 * Real.pi * I) := by
    simp only [dotProduct_add, add_dotProduct, mulVec_add]
    linear_combination (2 * Real.pi * I) * hk - (Real.pi * I) * hsym
  rw [he, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private lemma theta_shift_pairing_integral (hM : 0 < M) (c : Der_100 g M) (n p q : Fin g → ℤ) :
    (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ (fun j => (M : ℂ) * p j) -
        (fun j => (M : ℂ) * q j) ⬝ᵥ (fun j => ((c.2 j : ℕ) : ℂ) / M) =
      ((∑ j, (M * n j * p j + (c.1 j : ℕ) * p j - q j * (c.2 j : ℕ)) : ℤ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp only [dotProduct, ← Finset.sum_sub_distrib]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

private lemma theta_summand_period_shift_1 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : 0 < M) (p q : Fin g → ℤ) (z : Fin g → ℂ) (c : Der_100 g M) (n : Fin g → ℤ) :
    theta_series_lattice_term M τ (z + period_lattice_vector_3 τ M p q) c n =
      exp (-(Real.pi * I * ((fun j => (M : ℂ) * q j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * q j)) -
          2 * Real.pi * I * ((fun j => (M : ℂ) * q j) ⬝ᵥ z)) *
        theta_series_lattice_term M τ z c (n + fun j => (M : ℤ) * q j) := by
  have h := theta_exponent_translation hτ (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M)
    (fun j => (M : ℂ) * q j) z (fun j => ((c.2 j : ℕ) : ℂ) / M) (fun j => (M : ℂ) * p j) _
    (theta_shift_pairing_integral hM c n p q)
  have hu : ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + fun j => (M : ℂ) * q j) =
      fun j => (((n + fun j => (M : ℤ) * q j) j : ℤ) : ℂ) + ((c.1 j : ℕ) : ℂ) / M := by
    funext j
    simp only [Pi.add_apply]
    push_cast
    ring
  rw [hu] at h
  unfold theta_series_lattice_term period_lattice_vector_3
  convert h using 3

theorem theta_value_quasi_periodic {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hM : 0 < M) (p q : Fin g → ℤ) (z : Fin g → ℂ) :
    ∃ E : ℂ, E ≠ 0 ∧ ∀ c : Der_100 g M,
      the_102 M τ (z + period_lattice_vector_3 τ M p q) c = E * the_102 M τ z c := by
  refine ⟨exp (-(Real.pi * I * ((fun j => (M : ℂ) * q j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * q j)) -
    2 * Real.pi * I * ((fun j => (M : ℂ) * q j) ⬝ᵥ z)), exp_ne_zero _, fun c => ?_⟩
  rw [theta_deformation_eq_tsum, theta_deformation_eq_tsum]
  simp_rw [theta_summand_period_shift_1 hτ hM p q z c]
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.addRight (fun j => (M : ℤ) * q j)).tsum_eq (theta_series_lattice_term M τ z c)

private def period_linear_map (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((Fin g → ℝ) × (Fin g → ℝ)) →ₗ[ℝ] (Fin g → ℂ) where
  toFun binary_component := (fun j => (binary_component.1 j : ℂ)) + τ *ᵥ fun j => (binary_component.2 j : ℂ)
  map_add' a b := by
    ext j
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r a := by
    ext j
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.real_smul]
    exact Finset.sum_congr rfl fun k _ => by ring

private lemma lattice_vector_eq_add_period_mul_vec (τ : Matrix (Fin g) (Fin g) ℂ)
    (binary_component : (Fin g → ℝ) × (Fin g → ℝ)) :
    period_linear_map τ binary_component = (fun j => (binary_component.1 j : ℂ)) + τ *ᵥ fun j => (binary_component.2 j : ℂ) :=
  rfl

private lemma im_period_matrix_mul_vec (τ : Matrix (Fin g) (Fin g) ℂ) (y : Fin g → ℝ) (j : Fin g) :
    ((τ *ᵥ fun k => (y k : ℂ)) j).im = ((τ.map Complex.im) *ᵥ y) j := by
  simp [Matrix.mulVec, dotProduct, Complex.im_sum]

private lemma siegel_map_injective {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    Function.Injective (period_linear_map τ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x, y⟩ h
  have hy : y = 0 := by
    by_contra hy
    have hpos := hτ.2.dotProduct_mulVec_pos hy
    have has_fderiv_at_im_of_has_deriv_at : (τ.map Complex.im) *ᵥ y = 0 := by
      ext j
      have := congrArg (fun v => (v j).im) h
      simpa [lattice_vector_eq_add_period_mul_vec, im_period_matrix_mul_vec] using this
    simp [has_fderiv_at_im_of_has_deriv_at] at hpos
  subst hy
  have hx : x = 0 := by
    ext j
    have := congrArg (fun v => (v j).re) h
    simpa [lattice_vector_eq_add_period_mul_vec, Matrix.mulVec, dotProduct] using this
  simp [hx]

private lemma siegel_map_surjective {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    Function.Surjective (period_linear_map τ) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]; ring)).mp
    (siegel_map_injective hτ)

private lemma sub_lattice_vector_mem_domain (τ : Matrix (Fin g) (Fin g) ℂ) {M : ℕ}
    (hM : 0 < M) (x y : Fin g → ℝ) :
    period_linear_map τ (x, y) - period_lattice_vector_3 τ M (fun j => ⌊x j / M⌋) (fun j => ⌊y j / M⌋)
      ∈ period_neighborhood τ M := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨fun j => x j - M * ⌊x j / M⌋, fun j => y j - M * ⌊y j / M⌋,
    fun j => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · have := Int.floor_le (x j / M)
    rw [le_div_iff₀ hM'] at this
    linarith
  · have := Int.lt_floor_add_one (x j / M)
    rw [div_lt_iff₀ hM'] at this
    linarith
  · have := Int.floor_le (y j / M)
    rw [le_div_iff₀ hM'] at this
    linarith
  · have := Int.lt_floor_add_one (y j / M)
    rw [div_lt_iff₀ hM'] at this
    linarith
  · ext j
    simp only [period_lattice_vector_3, lattice_vector_eq_add_period_mul_vec, Matrix.mulVec, dotProduct,
      Pi.add_apply, Pi.sub_apply]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring

private lemma floor_div_mem_icc {M : ℕ} (hM : 0 < M) {t R : ℝ} (ht : |t| ≤ R) :
    ⌊t / M⌋ ∈ Set.Icc (-⌈R / M⌉) ⌈R / M⌉ := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1 : -R / M ≤ t / M := div_le_div_of_nonneg_right (by linarith [neg_abs_le t]) hM'.le
  have h2 : t / M ≤ R / M := div_le_div_of_nonneg_right (le_trans (le_abs_self t) ht) hM'.le
  constructor
  · calc -⌈R / M⌉ = ⌊-(R / M)⌋ := Int.floor_neg.symm
      _ ≤ ⌊t / M⌋ := Int.floor_mono (by rw [neg_div] at h1; exact h1)
  · exact (Int.floor_le_ceil _).trans (Int.ceil_mono h2)

theorem period_neighborhood_compact_bound {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    {M : ℕ} (hM : 0 < M) {f : (Fin g → ℂ) → ENNReal}
    (hper : ∀ p q, ∀ᵐ z, f (z + period_lattice_vector_3 τ M p q) = f z)
    (hD : ∫⁻ z in period_neighborhood τ M, f z < ⊤) {K : Set (Fin g → ℂ)} (hK : IsCompact K) :
    ∫⁻ z in K, f z < ⊤ := by
  let e := (LinearEquiv.ofBijective (period_linear_map τ)
    ⟨siegel_map_injective hτ, siegel_map_surjective hτ⟩).toContinuousLinearEquiv
  have hK' : IsCompact (e ⁻¹' K) := e.toHomeomorph.isCompact_preimage.2 hK
  obtain ⟨R, hR⟩ := hK'.isBounded.exists_norm_le
  let N : ℤ := ⌈R / M⌉
  let S : Finset ((Fin g → ℤ) × (Fin g → ℤ)) :=
    Finset.Icc (fun _ => -N) (fun _ => N) ×ˢ Finset.Icc (fun _ => -N) (fun _ => N)
  let T : S → Set (Fin g → ℂ) := fun exists_coordinate_slice_degree_lt_three =>
    (fun z => z - period_lattice_vector_3 τ M exists_coordinate_slice_degree_lt_three.1.1 exists_coordinate_slice_degree_lt_three.1.2) ⁻¹' period_neighborhood τ M
  have hcover : K ⊆ ⋃ exists_coordinate_slice_degree_lt_three, T exists_coordinate_slice_degree_lt_three := by
    intro z hz
    obtain ⟨⟨x, y⟩, rfl⟩ := siegel_map_surjective hτ z
    have hxy : ‖(x, y)‖ ≤ R := hR _ (by exact hz)
    have hx : ∀ j, |x j| ≤ R := fun j =>
      ((norm_le_pi_norm x j).trans (norm_fst_le (x, y))).trans hxy
    have hy : ∀ j, |y j| ≤ R := fun j =>
      ((norm_le_pi_norm y j).trans (norm_snd_le (x, y))).trans hxy
    refine Set.mem_iUnion.2 ⟨⟨(fun j => ⌊x j / M⌋, fun j => ⌊y j / M⌋), ?_⟩,
      sub_lattice_vector_mem_domain τ hM x y⟩
    simp only [S, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨fun j => (floor_div_mem_icc hM (hx j)).1, fun j => (floor_div_mem_icc hM (hx j)).2⟩,
      ⟨fun j => (floor_div_mem_icc hM (hy j)).1, fun j => (floor_div_mem_icc hM (hy j)).2⟩⟩
  have hT : ∀ exists_coordinate_slice_degree_lt_three, ∫⁻ z in T exists_coordinate_slice_degree_lt_three, f z = ∫⁻ z in period_neighborhood τ M, f z := by
    intro exists_coordinate_slice_degree_lt_three
    set v := period_lattice_vector_3 τ M exists_coordinate_slice_degree_lt_three.1.1 exists_coordinate_slice_degree_lt_three.1.2
    have h_loc_6245 := (MeasurableEquiv.subRight v).measurableEmbedding
    have hmp : MeasurePreserving (fun z => z - v) volume volume := measurePreserving_sub_right _ v
    calc ∫⁻ z in T exists_coordinate_slice_degree_lt_three, f z = ∫⁻ z in T exists_coordinate_slice_degree_lt_three, (fun w => f (w + v)) (z - v) := by
          simp only [sub_add_cancel]
      _ = ∫⁻ w in period_neighborhood τ M, f (w + v) :=
          hmp.setLIntegral_comp_preimage_emb h_loc_6245 (fun w => f (w + v)) (period_neighborhood τ M)
      _ = ∫⁻ w in period_neighborhood τ M, f w := lintegral_congr_ae (ae_restrict_of_ae (hper _ _))
  calc ∫⁻ z in K, f z ≤ ∫⁻ z in ⋃ exists_coordinate_slice_degree_lt_three, T exists_coordinate_slice_degree_lt_three, f z := lintegral_mono_set hcover
    _ ≤ ∑' exists_coordinate_slice_degree_lt_three, ∫⁻ z in T exists_coordinate_slice_degree_lt_three, f z := lintegral_iUnion_le _ _
    _ < ⊤ := by
      rw [tsum_fintype]
      exact ENNReal.sum_lt_top.2 fun exists_coordinate_slice_degree_lt_three _ => by rw [hT exists_coordinate_slice_degree_lt_three]; exact hD

end w_arith.AbelianHeights_1.ContinuousIntegration_1
