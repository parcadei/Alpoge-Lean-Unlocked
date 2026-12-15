import P.ParameterFamilyControl_M62577

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.number_field_integrality_condition_34
open MvPolynomial NumberField w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.is_arithmetic_degree_bound.NumberFieldPolynomials_3 (exists_linear_substitution_coeffs sum_elim_mul)
open Fintype (card)

namespace solution_degree_bound

theorem house_one_le {F : Type} [Field F] [NumberField F] : house (1 : F) ≤ 1 := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  simp

theorem translated_modular_norm_one {F : Type} [Field F] [NumberField F] : w_arith.translated_modular_norm.lie_hom_of_commutator (1 : 𝓞 F) = 0 := by
  rw [w_arith.translated_modular_norm.lie_hom_of_commutator, show ((1 : 𝓞 F) : F) = 1 by simp]
  rw [max_eq_left house_one_le, Real.log_one]

theorem exists_nonzero_max_valuation {F ι : Type} [Field F] [Fintype ι] (v : F → ℝ) (wed_100 : ∀ a, 0 < v a ↔ a ≠ 0)
    (μ : ι → F) (I₀ : ι) (h₀ : μ I₀ ≠ 0) : ∃ I, μ I ≠ 0 ∧ ∀ I', v (μ I') ≤ v (μ I) := by
  obtain ⟨I, -, hI⟩ := Finset.exists_max_image Finset.univ (fun I => v (μ I)) ⟨I₀, Finset.mem_univ _⟩
  refine ⟨I, fun house_zero_2 => ?_, fun I' => hI I' (Finset.mem_univ _)⟩
  have hle := hI I₀ (Finset.mem_univ _)
  have hzero' : ¬ 0 < v 0 := fun h => (wed_100 0).1 h rfl
  rw [house_zero_2] at hle
  exact hzero' (lt_of_lt_of_le ((wed_100 _).2 h₀) hle)

end solution_degree_bound

open solution_degree_bound in
theorem solution_degree_estimate : solution_degree_bound := by
  intro F γ σ _ _ _ _ _ r 𝓛 c₀ x V A h_loc_14065 ρ hρ 𝒮 c t ϑ _ h_loc_18213 hA z' Λ hΛ hlo_136 hdir
  choose L hL using fun l => exists_linear_substitution_coeffs 𝒮 c t ϑ l
  have hx := h_loc_14065.ne_zero
  have h_loc_18930 : ∀ j l, A j l = x l * L l (.inr j) := by
    intro j l
    have h := hA j l
    rw [hL, sum_elim_mul] at h
    simp [Pi.single_apply] at h
    rw [h, mul_div_cancel₀ _ (hx l)]
  have hsplit : ∀ (b : Fin (card σ)) (y : Fin 𝓛.s → F) l,
      x l * 𝒮.extended_substitution c t ϑ (Sum.elim (z' b) 0) l + Matrix.vecMul y A l =
        x l * 𝒮.extended_substitution c t ϑ (Sum.elim (z' b) y) l := by
    intro b y l
    simp only [Matrix.vecMul, dotProduct, hL, sum_elim_mul, h_loc_18930, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h_loc_8800 : ∀ I, 𝒮.row_100 c t ϑ I = (∏ i, (x (I i))⁻¹) * (A.submatrix id I).det := by
    intro I
    rw [← Matrix.det_mul_row]
    simp only [MonicPolynomialSystem.row_100]
    congr 1
    ext j i
    simp [hA, Matrix.submatrix, div_eq_inv_mul]
  have hI₀ : 𝒮.row_100 c t ϑ (fun i => .inl (𝓛.e i)) ≠ 0 := by
    have bounded_field_representation_one : A.submatrix id (fun i => .inl (𝓛.e i)) = 1 := by
      ext j i
      simp [Matrix.one_apply, h_loc_14065.exists_log_in_span]
    rw [h_loc_8800, bounded_field_representation_one, Matrix.det_one, mul_one]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)
  have dif_105 : ∀ I, 𝒮.row_100 c t ϑ I ≠ 0 → (A.submatrix id I).det ≠ 0 := fun I hI house_zero_2 =>
    hI (by rw [h_loc_8800, house_zero_2, mul_zero])
  have h_loc_5765 : ∀ b y (I : Fin 𝓛.s → σ ⊕ Fin r),
      (∀ j, ((fun l => x l * 𝒮.extended_substitution c t ϑ (Sum.elim (z' b) 0) l) + Matrix.vecMul y A) (I j) = 0) →
      ∀ j, 𝒮.extended_substitution c t ϑ (Sum.elim (z' b) y) (I j) = 0 := by
    intro b y I house_zero_2 j
    have h := house_zero_2 j
    simp only [Pi.add_apply] at h
    rw [hsplit] at h
    exact (mul_eq_zero.1 h).resolve_left (hx _)
  have hquot : ∀ b y l, ((fun l => x l * 𝒮.extended_substitution c t ϑ (Sum.elim (z' b) 0) l) + Matrix.vecMul y A) l / x l =
      𝒮.extended_substitution c t ϑ (Sum.elim (z' b) y) l := by
    intro b y l
    simp only [Pi.add_apply]
    rw [hsplit, mul_div_cancel_left₀ _ (hx l)]
  refine ⟨fun b i => ?_, fun mixed_monomial_coordinate => ?_, 1, one_ne_zero, by rw [translated_modular_norm_one]; exact hΛ, fun w => ?_, fun w => ?_⟩
  · have h := (hdir b).1 i
    simp only [h_loc_18213] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hρ i, pderiv_rename Sum.inr_injective]
    simp [w_arith.V.eval_nested_mv_polynomial, eval₂_rename, aeval_def, algebraMap_int_eq]
  · obtain ⟨y, y', h_loc_7969⟩ := hlo_136 fun i => mixed_monomial_coordinate i / x (.inl i)
    refine ⟨y, y', fun i => ?_⟩
    have h := h_loc_7969 i
    rw [hL, sum_elim_mul, div_eq_iff (hx _)] at h
    rw [h]
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, hL, sum_elim_mul, h_loc_18930, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_mul,
      Finset.mul_sum, add_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
  · obtain ⟨I, hI, h_loc_16466⟩ := exists_nonzero_max_valuation w (fun _ => FinitePlace.pos_iff) (𝒮.row_100 c t ϑ) _ hI₀
    refine ⟨I, dif_105 I hI, fun b y house_zero_2 l => ?_⟩
    have key := (((hdir b).2 I y hI (h_loc_5765 b y I house_zero_2) l).1 w h_loc_16466)
    rw [hquot]
    simpa using key
  · obtain ⟨I, hI, h_loc_16466⟩ := exists_nonzero_max_valuation w (fun _ => InfinitePlace.pos_iff) (𝒮.row_100 c t ϑ) _ hI₀
    refine ⟨I, dif_105 I hI, fun b y house_zero_2 l => ?_⟩
    rw [hquot]
    exact ((hdir b).2 I y hI (h_loc_5765 b y I house_zero_2) l).2 w h_loc_16466

end w_arith.Variants_1.FieldPointFunctor.number_field_integrality_condition_34
