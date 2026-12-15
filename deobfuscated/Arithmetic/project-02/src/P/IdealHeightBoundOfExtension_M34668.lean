import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.GradedScalingLift
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def ideal_height_bound_of_extension (C : FixedPairDecomposition R g) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : FixedPairDecomposition R g :=
  ⟨C.card_mul_error_le, fun j => ((μ ^ (j : ℤ) : Rˣ) : R) • Φ (C.f j)⟩

variable {C : FixedPairDecomposition R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}

private theorem unit_zpow_mul_pow (μ : Rˣ) (a b : ℤ) :
    ((μ ^ a : Rˣ) : R) * ((μ ^ b : Rˣ) : R) = ((μ ^ (a + b) : Rˣ) : R) := by
  rw [← Units.val_mul, ← zpow_add]

theorem coeff_rescaled_family (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (j : ℕ) (n : ℤ) :
    ((ideal_height_bound_of_extension C μ Φ).f j).coeff n = ((μ ^ ((j : ℤ) + n) : Rˣ) : R) * (C.f j).coeff n := by
  simp only [ideal_height_bound_of_extension, HahnSeries.coeff_smul, smul_eq_mul, hcoeff, ← mul_assoc, unit_zpow_mul_pow]

theorem scale_hierarchy_of_coeff_scaling (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    C.ScaleHierarchy μ (ideal_height_bound_of_extension C μ Φ) := by
  refine ⟨rfl, fun j w => ?_⟩
  simp only [FixedPairDecomposition.c, coeff_rescaled_family hcoeff, add_sub_cancel]

private theorem finite_support_negative_coeff_mul_2 (y : R⸨X⸩) (F : ℕ → R) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * F l).Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  simp only [Function.mem_support] at hl
  have h0 : y.coeff (-(l : ℤ)) ≠ 0 := left_ne_zero_of_mul hl
  have : ¬ (-(l : ℤ) < y.order) := fun h => h0 (HahnSeries.coeff_eq_zero_of_lt_order h)
  simp only [Set.mem_Iic]
  omega


theorem normalized_gap_basis_rescale (hC : C.theta_value_entry_nonvanishing) (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    (ideal_height_bound_of_extension C μ Φ).theta_value_entry_nonvanishing := by
  have hgen : ∀ y ∈ Submodule.span R (Set.range C.f), Φ y ∈ Submodule.span R (Set.range (ideal_height_bound_of_extension C μ Φ).f) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      have : Φ (C.f l) = ((μ ^ (-(l : ℤ)) : Rˣ) : R) • (ideal_height_bound_of_extension C μ Φ).f l := by
        simp only [ideal_height_bound_of_extension, smul_smul, unit_zpow_mul_pow, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [series_equiv_map_smul]; exact Submodule.smul_mem _ _ hx
  refine ⟨hC.card, hC.range, ?_, fun j hj => ?_, fun j hj i hi => ?_, fun i j => ?_⟩
  · simp [ideal_height_bound_of_extension, hC.one]
  · simp [ideal_height_bound_of_extension, hC.zero j hj]
  · rw [coeff_rescaled_family hcoeff, hC.exists_optimal_coeff_minor j hj i hi]
    split_ifs with h
    · subst h; simp
    · simp
  · have : (ideal_height_bound_of_extension C μ Φ).f i * (ideal_height_bound_of_extension C μ Φ).f j =
        (((μ ^ (i : ℤ) : Rˣ) : R) * ((μ ^ (j : ℤ) : Rˣ) : R)) • Φ (C.f i * C.f j) := by
      simp only [ideal_height_bound_of_extension, map_mul, laurent_series_smul_eq_mul]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ (hgen _ (hC.mul i j))

theorem map_ring_eq_rescaled_ring : C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = (ideal_height_bound_of_extension C μ Φ).ring := by
  rw [FixedPairDecomposition.ring, AlgHom.map_adjoin, FixedPairDecomposition.ring]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    have : (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (C.f l) = ((μ ^ (-(l : ℤ)) : Rˣ) : R) • (ideal_height_bound_of_extension C μ Φ).f l := by
      simp only [ideal_height_bound_of_extension, smul_smul, unit_zpow_mul_pow, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
      rfl
    rw [this]
    exact smul_mem_subalgebra _ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    exact smul_mem_subalgebra _ _ (Algebra.subset_adjoin ⟨C.f l, ⟨l, rfl⟩, rfl⟩)

theorem block_normal_form_rescale (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (h : C.BlockNormalForm) :
    (ideal_height_bound_of_extension C μ Φ).BlockNormalForm := by
  intro j w hw
  rw [(scale_hierarchy_of_coeff_scaling hcoeff).2, h j w hw, mul_zero]

theorem map_single_eq_smul_single (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (n : ℤ) :
    Φ (single n 1) = ((μ ^ n : Rˣ) : R) • single n 1 := by
  ext m
  rw [hcoeff, HahnSeries.coeff_smul, HahnSeries.coeff_single]
  split_ifs with h
  · subst h; simp
  · simp

theorem related_matrix_images_rescale (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (h : C.RelatedMatrixImages) :
    (ideal_height_bound_of_extension C μ Φ).RelatedMatrixImages := by
  refine ⟨?_, fun k hk h_lt_130 => ?_⟩
  · change ((μ ^ ((2 * g : ℕ) : ℤ) : Rˣ) : R) • Φ (C.f (2 * g)) = _
    rw [h.1, map_single_eq_smul_single hcoeff, smul_smul, unit_zpow_mul_pow]
    simp
  · change ((ideal_height_bound_of_extension C μ Φ).f (C.top + 2 * g - k)).coeff (-(C.top : ℤ)) = 0
    rw [coeff_rescaled_family hcoeff, h.2 k hk h_lt_130, mul_zero]

theorem laurent_derivative_rescale (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (y : R⸨X⸩) :
    LaurentSeries.derivative R (Φ y) = (μ : R) • Φ (LaurentSeries.derivative R y) := by
  ext m
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, hcoeff, HahnSeries.coeff_smul,
    smul_eq_mul, Nat.cast_one]
  rw [zpow_add_one, Units.val_mul, zsmul_eq_mul, zsmul_eq_mul]
  ring

theorem dual_coefficient_rescale (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (i : ℕ) (e : ℤ)
    (Y : R⸨X⸩) : (ideal_height_bound_of_extension C μ Φ).conjugate_dual_list_criterion i (((μ ^ e : Rˣ) : R) • Φ Y) =
      ((μ ^ (e - i) : Rˣ) : R) * C.conjugate_dual_list_criterion i Y := by
  have key : ∀ l : ℕ, (((μ ^ e : Rˣ) : R) • Φ Y).coeff (-(l : ℤ)) * ((ideal_height_bound_of_extension C μ Φ).f l).coeff (-(i : ℤ)) =
      ((μ ^ (e - i) : Rˣ) : R) * (Y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))) := by
    intro l
    rw [HahnSeries.coeff_smul, smul_eq_mul, hcoeff, coeff_rescaled_family hcoeff]
    have : ((μ ^ e : Rˣ) : R) * ((μ ^ (-(l : ℤ)) : Rˣ) : R) * ((μ ^ ((l : ℤ) + -(i : ℤ)) : Rˣ) : R) =
        ((μ ^ (e - i) : Rˣ) : R) := by
      rw [unit_zpow_mul_pow, unit_zpow_mul_pow]
      congr 2
      ring
    linear_combination (Y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))) * this
  unfold FixedPairDecomposition.conjugate_dual_list_criterion
  rw [finsum_congr key, ← mul_finsum' _ _ (finite_support_negative_coeff_mul_2 Y _), HahnSeries.coeff_smul, smul_eq_mul,
    hcoeff, ← mul_assoc, unit_zpow_mul_pow, ← sub_eq_add_neg]
  ring

theorem basis_derivative_rescale (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (h' k : ℕ) :
    single (2 * g + 1 : ℤ) 1 * (ideal_height_bound_of_extension C μ Φ).f h' * LaurentSeries.derivative R ((ideal_height_bound_of_extension C μ Φ).f k) =
      ((μ ^ ((h' : ℤ) + k - 2 * g) : Rˣ) : R) •
        Φ (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f k)) := by
  have hs : (single (2 * g + 1 : ℤ) 1 : R⸨X⸩) =
      ((μ ^ (-(2 * g + 1 : ℤ)) : Rˣ) : R) • Φ (single (2 * g + 1 : ℤ) 1) := by
    rw [map_single_eq_smul_single hcoeff, smul_smul, unit_zpow_mul_pow, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  have hu : ((μ ^ ((h' : ℤ) + k - 2 * g) : Rˣ) : R) = ((μ ^ (-(2 * g + 1 : ℤ)) : Rˣ) : R) *
      (((μ ^ (h' : ℤ) : Rˣ) : R) * (((μ ^ (k : ℤ) : Rˣ) : R) * (μ : R))) := by
    rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add_one, ← zpow_add, ← zpow_add]
    congr 2
    ring
  conv_lhs => rw [hs]
  rw [hu]
  simp only [ideal_height_bound_of_extension, map_smul, laurent_derivative_rescale hcoeff, map_mul]
  simp only [laurent_series_smul_eq_mul, map_mul]
  ring

theorem section_derivative_matrix_rescale (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    (ideal_height_bound_of_extension C μ Φ).exists_section_derivative_matrix = C.exists_section_derivative_matrix := by
  unfold FixedPairDecomposition.exists_section_derivative_matrix
  set M := Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.card_mul_error_le} => C.conjugate_dual_list_criterion C.top
    (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * LaurentSeries.derivative R (C.f (C.top + 2 * g - h.1))) with hM
  have hentry : (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.card_mul_error_le} => (ideal_height_bound_of_extension C μ Φ).conjugate_dual_list_criterion
      (ideal_height_bound_of_extension C μ Φ).top (single (2 * g + 1 : ℤ) 1 * (ideal_height_bound_of_extension C μ Φ).f h'.1 *
        LaurentSeries.derivative R ((ideal_height_bound_of_extension C μ Φ).f ((ideal_height_bound_of_extension C μ Φ).top + 2 * g - h.1)))) =
      Matrix.of fun h h' => ((μ ^ (h'.1.1 : ℤ) : Rˣ) : R) *
        (Matrix.of fun h h' => ((μ ^ (-(h.1.1 : ℤ)) : Rˣ) : R) * M h h') h h' := by
    ext h h'
    have hh : h.1.1 ≤ C.top + 2 * g := by have := h.1.isLt; omega
    simp only [Matrix.of_apply, hM, show (ideal_height_bound_of_extension C μ Φ).top = C.top from rfl]
    rw [basis_derivative_rescale hcoeff, dual_coefficient_rescale hcoeff, ← mul_assoc, unit_zpow_mul_pow, Nat.cast_sub hh]
    congr 3
    push_cast
    ring
  change Matrix.det (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.card_mul_error_le} => _) = M.det
  rw [hentry, Matrix.det_mul_row, Matrix.det_mul_column, ← mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun x _ => by rw [unit_zpow_mul_pow, add_neg_cancel, zpow_zero, Units.val_one], one_mul]

theorem exists_weight_filtration_lift (hC : C.theta_value_entry_nonvanishing) (hΦ : has_unit_multiplier μ Φ)
    (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    ∃ C' : FixedPairDecomposition R g, C'.theta_value_entry_nonvanishing ∧ C.ScaleHierarchy μ C' ∧ C.OrderedFamilyIso C' μ Φ ∧ C'.exists_section_derivative_matrix = C.exists_section_derivative_matrix ∧ (C.RelatedMatrixImages → C'.RelatedMatrixImages) ∧
      (C.BlockNormalForm → C'.BlockNormalForm) :=
  ⟨ideal_height_bound_of_extension C μ Φ, normalized_gap_basis_rescale hC hcoeff, scale_hierarchy_of_coeff_scaling hcoeff, ⟨hΦ, map_ring_eq_rescaled_ring⟩, section_derivative_matrix_rescale hcoeff,
    related_matrix_images_rescale hcoeff, block_normal_form_rescale hcoeff⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.GradedScalingLift
