import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.BaseChange
open HahnSeries (single)

variable {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ}

def laurent_scalar_extension (ρ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map ρ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (ρ : R →ₙ+* R')
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

theorem map_series_eq (ρ : R →+* R') (y : R⸨X⸩) : laurent_scalar_extension ρ y = y.map ρ := rfl

theorem submodule_map_smul (ρ : R →+* R') (a : R) (y : R⸨X⸩) : (a • y).map ρ = ρ a • y.map ρ := by
  ext n; simp

theorem map_single_1 (ρ : R →+* R') (n : ℤ) (a : R) : (single n a).map ρ = single n (ρ a) := by
  ext m; simp [HahnSeries.coeff_single]; split_ifs <;> simp

theorem map_power_series_derivative (ρ : R →+* R') (y : R⸨X⸩) :
    (LaurentSeries.derivative R y).map ρ = LaurentSeries.derivative R' (y.map ρ) := by
  ext n; simp

theorem map_injective_1 {R₀ : Type} [CommRing R₀] {ρ : R₀ →+* R} (hρ : Function.Injective ρ) :
    Function.Injective fun y : R₀⸨X⸩ => y.map ρ := by
  intro y z h
  ext n
  exact hρ (by simpa using congrArg (fun w : R⸨X⸩ => w.coeff n) h)

theorem finite_nonpositive_support (y : R⸨X⸩) : {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  have hl' : y.coeff (-(l : ℤ)) ≠ 0 := hl
  simp only [Set.mem_Iic]
  by_contra h
  exact hl' (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

theorem theta_character_torsion_relation (ρ : R →+* R') (C : FixedPairDecomposition R g) (i : ℕ) (y : R⸨X⸩) :
    (C.map ρ).conjugate_dual_list_criterion i (y.map ρ) = ρ (C.conjugate_dual_list_criterion i y) := by
  simp only [FixedPairDecomposition.conjugate_dual_list_criterion, map_sub, HahnSeries.map_coeff, FixedPairDecomposition.map]
  rw [map_finsum ρ]
  · simp [map_mul]
  · exact (finite_nonpositive_support y).subset fun l hl => by
      simp only [Function.mem_support] at hl
      exact left_ne_zero_of_mul hl

theorem map_section_derivative_matrix (ρ : R →+* R') (C : FixedPairDecomposition R g) : (C.map ρ).exists_section_derivative_matrix = ρ C.exists_section_derivative_matrix := by
  rw [FixedPairDecomposition.exists_section_derivative_matrix, FixedPairDecomposition.exists_section_derivative_matrix, RingHom.map_det]
  congr 1
  ext h h'
  show _ = ρ (C.conjugate_dual_list_criterion C.top _)
  rw [← theta_character_torsion_relation]
  rw [← map_series_eq, map_mul, map_mul, map_series_eq, map_series_eq, map_series_eq,
    map_single_1, map_power_series_derivative, ρ.map_one]
  rfl

theorem map_mem_span_range_3 (ρ : R →+* R') {s : Set R⸨X⸩} {y : R⸨X⸩} (hy : y ∈ Submodule.span R s) :
    y.map ρ ∈ Submodule.span R' ((fun z : R⸨X⸩ => z.map ρ) '' s) := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [← map_series_eq, map_zero]; exact zero_mem _
  | add x z _ _ hx hz => rw [← map_series_eq, map_add]; exact add_mem hx hz
  | smul a x _ hx => rw [submodule_map_smul]; exact Submodule.smul_mem _ _ hx

theorem normalized_gap_basis_map (ρ : R →+* R') {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) : (C.map ρ).theta_value_entry_nonvanishing where
  card := hC.card
  range := hC.range
  one := by
    show (C.f 0).map ρ = 1
    rw [hC.one, ← map_series_eq, map_one]
  zero j hj := by
    show (C.f j).map ρ = 0
    rw [hC.zero j hj, ← map_series_eq, map_zero]
  exists_optimal_coeff_minor j hj i hi := by
    show ((C.f j).map ρ).coeff _ = _
    rw [HahnSeries.map_coeff, hC.exists_optimal_coeff_minor j hj i hi]
    split_ifs <;> simp
  mul i j := by
    have h := map_mem_span_range_3 ρ (hC.mul i j)
    rw [← Set.range_comp] at h
    show (C.f i).map ρ * (C.f j).map ρ ∈ _
    rw [← map_series_eq, ← map_series_eq, ← map_mul]
    exact h

theorem related_matrix_images_map (ρ : R →+* R') {C : FixedPairDecomposition R g} (h : C.RelatedMatrixImages) : (C.map ρ).RelatedMatrixImages := by
  refine ⟨?_, fun k hk h_lt_130 => ?_⟩
  · show (C.f (2 * g)).map ρ = _
    rw [h.1, map_single_1, map_one]
  · show ((C.f (C.top + 2 * g - k)).map ρ).coeff _ = 0
    rw [HahnSeries.map_coeff]
    exact (congrArg ρ (h.2 k hk h_lt_130)).trans (map_zero ρ)

theorem map_mem_decomposition_ring (ρ : R →+* R') {C : FixedPairDecomposition R g} {y : R⸨X⸩} (hy : y ∈ C.ring) :
    y.map ρ ∈ (C.map ρ).ring := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Algebra.subset_adjoin ⟨j, rfl⟩
  | algebraMap r =>
    rw [algebra_map_eq_single_zero_3, map_single_1, ← algebra_map_eq_single_zero_3]
    exact Subalgebra.algebraMap_mem _ _
  | add x z _ _ hx hz => rw [← map_series_eq, map_add]; exact add_mem hx hz
  | mul x z _ _ hx hz => rw [← map_series_eq, map_mul]; exact mul_mem hx hz

theorem ordered_family_iso_map (ρ : R →+* R') {C C' : FixedPairDecomposition R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    {Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩} (h : C.OrderedFamilyIso C' μ Φ) (h_analytic_55 : has_unit_multiplier (Units.map (ρ : R →* R') μ) Φ')
    (hcomm : ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) :
    (C.map ρ).OrderedFamilyIso (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ' := by
  refine ⟨h_analytic_55, le_antisymm ?_ ?_⟩
  · rw [Subalgebra.map_le, FixedPairDecomposition.ring, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    show Φ' ((C.f j).map ρ) ∈ (C'.map ρ).ring
    rw [hcomm]
    apply map_mem_decomposition_ring
    rw [← h.2]
    exact Subalgebra.mem_map.2 ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  · rw [FixedPairDecomposition.ring, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have hj : C'.f j ∈ C'.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    rw [← h.2] at hj
    obtain ⟨y, hy, h_loc_23498⟩ := Subalgebra.mem_map.1 hj
    refine Subalgebra.mem_map.2 ⟨y.map ρ, map_mem_decomposition_ring ρ hy, ?_⟩
    show Φ' (y.map ρ) = (C'.f j).map ρ
    rw [hcomm]
    exact congrArg (fun w : R⸨X⸩ => w.map ρ) h_loc_23498

open Classical in
def torus_approximation_of_linear_maps {R₀ : Type} [CommRing R₀] (ρ : R₀ →+* R) (y : R⸨X⸩) : R₀⸨X⸩ where
  coeff n := if y.coeff n = 0 then 0 else Function.invFun ρ (y.coeff n)
  isPWO_support' := y.isPWO_support.mono fun n hn => by
    by_contra h
    have h0 : y.coeff n = 0 := by simpa using h
    exact hn (by simp [h0])

open Classical in
theorem map_laurent_lift {R₀ : Type} [CommRing R₀] (ρ : R₀ →+* R) {y : R⸨X⸩} (hy : ∀ n, y.coeff n ∈ ρ.range) :
    (torus_approximation_of_linear_maps ρ y).map ρ = y := by
  ext n
  show ρ (if y.coeff n = 0 then 0 else Function.invFun ρ (y.coeff n)) = y.coeff n
  split_ifs with h
  · rw [map_zero, h]
  · exact Function.invFun_eq (hy n)

theorem exists_gap_basis_descent {R₀ : Type} [CommRing R₀] (ρ : R₀ →+* R) (hρ : Function.Injective ρ)
    {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (h_mem_1416 : ∀ y, y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l)
    (hc : ∀ j w, C.c j w ∈ ρ.range) :
    ∃ C₀ : FixedPairDecomposition R₀ g, C₀.theta_value_entry_nonvanishing ∧ C₀.map ρ = C ∧ (C.RelatedMatrixImages → C₀.RelatedMatrixImages) ∧ (C.BlockNormalForm → C₀.BlockNormalForm) := by
  have hrange : ∀ j n, (C.f j).coeff n ∈ ρ.range := fun j n => by
    simpa [FixedPairDecomposition.c] using hc j (n + j)
  let C₀ : FixedPairDecomposition R₀ g := ⟨C.card_mul_error_le, fun j => torus_approximation_of_linear_maps ρ (C.f j)⟩
  have hf : ∀ j, (C₀.f j).map ρ = C.f j := fun j => map_laurent_lift ρ (hrange j)
  have hinj := map_injective_1 hρ
  have hcoeff : ∀ j n, ρ ((C₀.f j).coeff n) = (C.f j).coeff n := fun j n => by
    rw [← HahnSeries.map_coeff, hf]
  have is_unit_of_matrix_base_change : C₀.map ρ = C := by
    show FixedPairDecomposition.mk C.card_mul_error_le (fun j => (torus_approximation_of_linear_maps ρ (C.f j)).map ρ) = C
    simp only [map_laurent_lift ρ (hrange _)]
  refine ⟨C₀, ⟨hC.card, hC.range, ?_, fun j hj => ?_, fun j hj i hi => ?_, fun i j => ?_⟩, is_unit_of_matrix_base_change, fun hN => ?_,
    fun hE j w hw => ?_⟩
  · apply hinj
    simp only [hf, hC.one]
    rw [← map_series_eq, map_one]
  · apply hinj
    simp only [hf, hC.zero j hj]
    rw [← map_series_eq, map_zero]
  · apply hρ
    rw [hcoeff, hC.exists_optimal_coeff_minor j hj i hi]
    split_ifs <;> simp
  · set P₀ := C₀.f i * C₀.f j
    have hP : P₀.map ρ = C.f i * C.f j := by
      rw [← map_series_eq, map_mul, map_series_eq, map_series_eq, hf, hf]
    have hmem : C.f i * C.f j ∈ C.ring :=
      mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) (Algebra.subset_adjoin ⟨j, rfl⟩)
    have hfin : (Function.support fun l : ℕ => P₀.coeff (-(l : ℤ)) • C₀.f l).Finite :=
      (finite_nonpositive_support P₀).subset fun l hl => by
        simp only [Function.mem_support] at hl
        exact fun h0 => hl (by rw [h0, zero_smul])
    have h_loc_24913 : P₀ = ∑ᶠ l : ℕ, P₀.coeff (-(l : ℤ)) • C₀.f l := by
      apply hinj
      show P₀.map ρ = (∑ᶠ l : ℕ, P₀.coeff (-(l : ℤ)) • C₀.f l).map ρ
      rw [← map_series_eq, ← map_series_eq, map_finsum (laurent_scalar_extension ρ) hfin]
      simp only [map_series_eq, submodule_map_smul, hf]
      rw [hP, (h_mem_1416 _).1 hmem]
      congr 1
      ext1 l
      rw [← HahnSeries.map_coeff, hP]
    rw [h_loc_24913, finsum_eq_sum _ hfin]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · refine ⟨hinj ?_, fun k hk h_lt_130 => hρ ?_⟩
    · show (C₀.f (2 * g)).map ρ = (single (-(2 * g : ℕ) : ℤ) (1 : R₀)).map ρ
      rw [hf, hN.1, map_single_1, ρ.map_one]
    · show ρ ((C₀.f (C.top + 2 * g - k)).coeff (-(C.top : ℤ))) = ρ 0
      rw [hcoeff, map_zero]
      exact hN.2 k hk h_lt_130
  · apply hρ
    show ρ ((C₀.f j).coeff (w - j)) = ρ 0
    rw [hcoeff, map_zero]
    exact hE j w hw

end w_arith.PolynomialLinearAlgebra_1.Genus_1.BaseChange
