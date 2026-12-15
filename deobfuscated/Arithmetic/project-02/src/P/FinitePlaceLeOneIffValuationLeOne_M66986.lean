import P.GermEmbedding_M47192

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.CartierDivisor.NumberFieldPrime

open w_arith.PolynomialLinearAlgebra_1 w_arith.PolynomialLinearAlgebra_1.Genus_1 w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization

private theorem finite_place_le_one_iff_valuation_le_one_2 {F : Type} [Field F] [NumberField F] (w : NumberField.FinitePlace F)
    (a : F) : w a ≤ 1 ↔ (NumberField.FinitePlace.maximalIdeal w).valuation F a ≤ 1 := by
  rw [← NumberField.FinitePlace.norm_embedding_eq, NumberField.FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem laurent_subalgebra_norm_bound (cells : CoreHypotheses) {F : Type} [Field F] [NumberField F] {g : ℕ} (hg : 0 < g)
    {A : Subalgebra F F⸨X⸩} (hA : laurent_genus_condition g A) {w : FinitePlace F} {ι : A →ₐ[F] F⸨X⸩} {μ : F}
    {O : Subring F} {B : Subalgebra O A} (hB : laurent_embedding_bound_2 g w.1 ι μ B) :
    ∃ E : FixedPairDecomposition F g, E.theta_value_entry_nonvanishing ∧ E.ring = ι.range ∧ ∀ l n, w ((E.f l).coeff n) ≤ 1 := by
  obtain ⟨-, h_loc_11950, h_loc_11985⟩ := hA
  obtain ⟨⟨hμ, h_arg_4068, h_monic_17⟩, hO, hB, hlo_136, -⟩ := hB
  have specializes_to_endomorphism_polynomial := cells.specializes_to_endomorphism_polynomial
  have h_loc_14139 : O = ((NumberField.FinitePlace.maximalIdeal w).valuation F).integer := by
    ext a
    exact (hO a).trans (finite_place_le_one_iff_valuation_le_one_2 w a)
  have : IsDiscreteValuationRing O := h_loc_14139 ▸ inferInstance
  have : IsFractionRing O F := h_loc_14139 ▸ inferInstance
  have h_le_7896 : ∀ f ∈ ι.range, f.order ≤ 0 := by
    intro f hf
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hf
    rw [(h_arg_4068 a).1]
    exact h_loc_11950 a.1 a.2
  have h_loc_13264 : {k : ℕ | ∀ f ∈ ι.range, f.order ≠ -k}.encard = g := by
    rw [← h_loc_11985]
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h f hf
      have := h (ι ⟨f, hf⟩) (AlgHom.mem_range_self _ _)
      rwa [(h_arg_4068 _).1] at this
    · intro h f hf
      obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hf
      rw [(h_arg_4068 a).1]
      exact h a.1 a.2
  obtain ⟨C', h_loc_10454, -, h_arg_222⟩ := (specializes_to_endomorphism_polynomial.polynomial_linear_independence F g ι.range).1 h_le_7896 h_loc_13264
  have hm1 : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 := fun x y hx hy0 hy => by nlinarith
  have h_loc_21911 : ∀ (c : F) (y : A), ι (c • y) = c • ι y := fun c y => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, laurent_series_smul_eq_mul]
  have h_loc_21964 : ∀ (x : A) (n : ℤ), x ∈ B → w ((ι x).coeff n) ≤ 1 := fun x n hx => (hB x).1 hx n
  have h_loc_17476 : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C'.ring, laurent_series_condition j y ∧
      BoundedFiltration (algebraMap O F).range y := by
    intro j hj
    obtain ⟨f, hf, hfo, hfl, hfw⟩ := h_monic_17 j hj
    have hfR : f ∈ ι.range := by
      clear hfo hfl hfw
      induction hf using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, rfl⟩ := hy
        exact AlgHom.mem_range_self _ _
      | zero => exact Subalgebra.zero_mem _
      | add y z _ _ hy hz => exact Subalgebra.add_mem _ hy hz
      | smul c y _ hy => exact smul_mem_subalgebra _ c hy
    refine ⟨f, h_arg_222 ▸ hfR, ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hfo ▸ hn)⟩,
      fun n => ⟨⟨f.coeff n, (hO _).2 (hfw n)⟩, rfl⟩⟩
    rw [← hfo, ← HahnSeries.leadingCoeff_eq, hfl]
  have hint : ∀ x : A, ∃ a : F, a ≠ 0 ∧ w a ≤ 1 ∧ ∀ n, w ((a • ι x).coeff n) ≤ 1 := by
    intro x
    have hx : x ∈ Submodule.span F (B : Set A) := hlo_136 ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨1, one_ne_zero, by simp, fun n => by simpa using h_loc_21964 y n hy⟩
    | zero => exact ⟨1, one_ne_zero, by simp, fun n => by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha0, harnack_imaginary_part, ha⟩ := hy
      obtain ⟨c, hc0, hc1, hc⟩ := hz
      refine ⟨a * c, mul_ne_zero ha0 hc0, ?_, fun n => ?_⟩
      · rw [map_mul]
        exact hm1 _ _ harnack_imaginary_part (by positivity) hc1
      · have he : ((a * c) • ι (y + z)).coeff n = c * (a • ι y).coeff n + a * (c • ι z).coeff n := by
          simp only [map_add, HahnSeries.coeff_smul, HahnSeries.coeff_add, smul_eq_mul]
          ring
        rw [he]
        refine (NumberField.FinitePlace.add_le w _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
        · exact hm1 _ _ hc1 (by positivity) (ha n)
        · exact hm1 _ _ harnack_imaginary_part (by positivity) (hc n)
    | smul c y _ hy =>
      obtain ⟨a, ha0, harnack_imaginary_part, ha⟩ := hy
      by_cases hc : w c ≤ 1
      · refine ⟨a, ha0, harnack_imaginary_part, fun n => ?_⟩
        have he : (a • ι (c • y)).coeff n = c * (a • ι y).coeff n := by
          simp only [h_loc_21911, HahnSeries.coeff_smul, smul_eq_mul]
          ring
        rw [he, map_mul]
        exact hm1 _ _ hc (by positivity) (ha n)
      · have hc0 : c ≠ 0 := by
          rintro rfl
          simp at hc
        refine ⟨a * c⁻¹, mul_ne_zero ha0 (inv_ne_zero hc0), ?_, fun n => ?_⟩
        · rw [map_mul, map_inv₀]
          exact hm1 _ _ harnack_imaginary_part (by positivity) (inv_le_one_of_one_le₀ (le_of_not_ge hc))
        · have he : ((a * c⁻¹) • ι (c • y)).coeff n = (a • ι y).coeff n := by
            simp only [h_loc_21911, HahnSeries.coeff_smul, smul_eq_mul]
            field_simp
          rw [he]
          exact ha n
  have eval_weighted_homogeneous_smul_1 : ∀ h < 2 * g, ∃ a ≠ (0 : F),
      BoundedFiltration (algebraMap O F).range (a • C'.f h) := by
    intro h _
    have hmem : C'.f h ∈ ι.range := h_arg_222 ▸ Algebra.subset_adjoin ⟨h, rfl⟩
    obtain ⟨x, hx⟩ := (AlgHom.mem_range ι).1 hmem
    obtain ⟨a, ha0, -, ha⟩ := hint x
    exact ⟨a, ha0, fun n => ⟨⟨_, (hO _).2 (hx ▸ ha n)⟩, rfl⟩⟩
  obtain ⟨D, h_loc_17076, h_le_487, -⟩ := cells.model O F g C' hg h_loc_10454 h_loc_17476 eval_weighted_homogeneous_smul_1
  have h_loc_1773 := (specializes_to_endomorphism_polynomial.core_identity_2 O g D h_loc_17076).2.2.2.2.2.1 F (algebraMap O F)
  refine ⟨D.map (algebraMap O F), h_loc_1773.1, h_le_487.trans h_arg_222, fun l n => ?_⟩
  change w (((D.f l).map (algebraMap O F)).coeff n) ≤ 1
  rw [HahnSeries.map_coeff]
  exact (hO _).1 ((D.f l).coeff n).2

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.CartierDivisor.NumberFieldPrime
