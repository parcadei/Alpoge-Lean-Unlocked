import P.ReducedPeriodMatrix_M04187

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial NumberField Matrix w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.translated_modular_norm
open Fintype (card)

namespace integrality_condition_11

variable {γ σ F : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field F] {s r : ℕ}

theorem translated_modular_norm_one (K : Type) [Field K] [NumberField K] : lie_hom_of_commutator (1 : 𝓞 K) = 0 := by
  have h := house_intCast (K := K) 1
  simp only [Int.cast_one, abs_one] at h
  unfold lie_hom_of_commutator
  simp [h]

omit [Fintype σ] [DecidableEq σ] in
theorem exists_linear_fiber_sum (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    ∃ D : γ ⊕ Fin s → F, ∀ z, 𝒮.finsum_over_fiber_eq_base_add_ite c t ϑ z f = ∑ k, z k * D k := by
  refine ⟨fun k => eval_polynomial_mv_polynomial c t ϑ (f.sum fun n b => Polynomial.monomial n (pderiv k b)) -
    eval_polynomial_mv_polynomial c t ϑ (Polynomial.derivative f) *
      eval_polynomial_mv_polynomial c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b)) /
      eval_polynomial_mv_polynomial c t ϑ (Polynomial.derivative 𝒮.W), fun z => ?_⟩
  simp only [MonicPolynomialSystem.finsum_over_fiber_eq_base_add_ite, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem exists_linear_substitution_coeffs (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → F) (t : Fin s → F) (ϑ : F)
    (l : σ ⊕ Fin r) : ∃ L : γ ⊕ Fin s → F, ∀ z, 𝒮.extended_substitution c t ϑ z l = ∑ k, z k * L k := by
  obtain ⟨D, hD⟩ := exists_linear_fiber_sum 𝒮 c t ϑ (𝒮.A l)
  obtain ⟨D', hD'⟩ := exists_linear_fiber_sum 𝒮 c t ϑ 𝒮.B
  refine ⟨fun k => D k / eval_polynomial_mv_polynomial c t ϑ (𝒮.A l) - D' k / eval_polynomial_mv_polynomial c t ϑ 𝒮.B, fun z => ?_⟩
  simp only [MonicPolynomialSystem.extended_substitution, hD, hD', Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem extended_substitution_expand (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → F) (t : Fin s → F) (ϑ : F) (z : γ → F)
    (y : Fin s → F) (l : σ ⊕ Fin r) : 𝒮.extended_substitution c t ϑ (Sum.elim z y) l =
      𝒮.extended_substitution c t ϑ (Sum.elim z 0) l + ∑ j, y j * 𝒮.extended_substitution c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
  obtain ⟨L, hL⟩ := exists_linear_substitution_coeffs 𝒮 c t ϑ l
  simp only [hL, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, Pi.single_apply, ite_mul, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

omit [Fintype σ] [DecidableEq σ] in
theorem extended_substitution_sum_smul_1 {ι : Type} [Fintype ι] (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → F) (t : Fin s → F)
    (ϑ : F) (w : ι → F) (z : ι → γ → F) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution c t ϑ (Sum.elim (∑ b, w b • z b) 0) l =
      ∑ b, w b * 𝒮.extended_substitution c t ϑ (Sum.elim (z b) 0) l := by
  obtain ⟨L, hL⟩ := exists_linear_substitution_coeffs 𝒮 c t ϑ l
  simp only [hL, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype γ] in
theorem vec_mul_eq_of_jacobian_kernel {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {x : σ ⊕ Fin r → F}
    {V : Matrix σ (σ ⊕ Fin r) F} (hV : Tangent_1 ρ x V) (u : σ ⊕ Fin r → F)
    (hu : ∀ i, ∑ l, aeval x (pderiv l (ρ i)) * u l = 0) : (fun i => u (.inl i)) ᵥ* V = u := by
  set d : σ ⊕ Fin r → F := u - (fun i => u (.inl i)) ᵥ* V with hd
  have hme_109 : ∀ i, d (.inl i) = 0 := by
    intro i
    simp only [hd, Pi.sub_apply, Matrix.vecMul, dotProduct, hV.2.2.1, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
  have exists_det_difference_representation : ∀ i, ∑ l, aeval x (pderiv l (ρ i)) * d l = 0 := by
    intro i
    have hV' : ∑ l, aeval x (pderiv l (ρ i)) * ((fun j => u (.inl j)) ᵥ* V) l = 0 := by
      simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h := hV.2.2.2 k i
      calc ∑ l, aeval x (pderiv l (ρ i)) * (u (.inl k) * V k l)
          = u (.inl k) * ∑ l, V k l * aeval x (pderiv l (ρ i)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [h, mul_zero]
    simp only [hd, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hu i, hV', sub_self]
  have h_linIndep_45 : (fun j => d (.inr j)) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero hV.2.1 ?_
    funext i
    have h := exists_det_difference_representation i
    rw [Fintype.sum_sum_type] at h
    simp only [hme_109, mul_zero, Finset.sum_const_zero, zero_add] at h
    simpa [Matrix.mulVec, dotProduct] using h
  have house_zero_2 : d = 0 := by
    funext l
    rcases l with i | j
    · exact hme_109 i
    · exact congrFun h_linIndep_45 j
  exact (sub_eq_zero.1 house_zero_2).symm

theorem scaled_minor_formula (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → F) (t : Fin s → F) (ϑ : F) (x : σ ⊕ Fin r → F)
    (A : Matrix (Fin s) (σ ⊕ Fin r) F)
    (hA : ∀ i l, 𝒮.extended_substitution c t ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l) (I : Fin s → σ ⊕ Fin r) :
    𝒮.row_100 c t ϑ I = (∏ i, (x (I i))⁻¹) * (A.submatrix id I).det := by
  rw [← Matrix.det_mul_row]
  simp only [MonicPolynomialSystem.row_100]
  congr 1
  ext j i
  simp [hA, Matrix.submatrix, div_eq_inv_mul]

end integrality_condition_11

open integrality_condition_11 in
theorem monic_system_integrality : integrality_condition_11 := by
  intro F γ σ _ _ _ _ _ s r e 𝒮 ρ c t ϑ z V A Λ
  dsimp only
  set x := 𝒮.exists_geometric_bound_of_generators c t ϑ
  intro hΛ hx hV he hA hlo_136 h_loc_18716
  let Γ : Matrix (Fin (card σ)) σ F :=
    Matrix.of fun b i => x (.inl i) * 𝒮.extended_substitution c t ϑ (Sum.elim (z b) 0) (.inl i)
  have h_loc_7392 : ∀ b l, (Γ * V) b l = x l * 𝒮.extended_substitution c t ϑ (Sum.elim (z b) 0) l := by
    intro b l
    have h := vec_mul_eq_of_jacobian_kernel hV (fun l => x l * 𝒮.extended_substitution c t ϑ (Sum.elim (z b) 0) l) (h_loc_18716 b).1
    rw [← congrFun h l]
    simp [Γ, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hAx : ∀ j l, A j l = x l * 𝒮.extended_substitution c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
    intro j l
    rw [hA, mul_div_cancel₀ _ (hx l)]
  have hsplit : ∀ b (y : Fin s → F) l,
      ((Γ * V) b + y ᵥ* A) l = x l * 𝒮.extended_substitution c t ϑ (Sum.elim (z b) y) l := by
    intro b y l
    rw [Pi.add_apply, h_loc_7392, extended_substitution_expand 𝒮 c t ϑ (z b) y, mul_add]
    simp only [Matrix.vecMul, dotProduct, hAx, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hI₀ : 𝒮.row_100 c t ϑ (Sum.inl ∘ e) ≠ 0 := by
    rw [scaled_minor_formula 𝒮 c t ϑ x A hA, he, Matrix.det_one, mul_one]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)
  have dif_105 : ∀ I, 𝒮.row_100 c t ϑ I ≠ 0 → (A.submatrix id I).det ≠ 0 := fun I hI hd =>
    hI (by rw [scaled_minor_formula 𝒮 c t ϑ x A hA, hd, mul_zero])
  have h_loc_5765 : ∀ b y (I : Fin s → σ ⊕ Fin r), (∀ j, ((Γ * V) b + y ᵥ* A) (I j) = 0) →
      ∀ j, 𝒮.extended_substitution c t ϑ (Sum.elim (z b) y) (I j) = 0 := fun b y I h j => by
    have h' := h j
    rw [hsplit] at h'
    exact (mul_eq_zero.1 h').resolve_left (hx _)
  have hquot : ∀ b y l, ((Γ * V) b + y ᵥ* A) l / x l = 𝒮.extended_substitution c t ϑ (Sum.elim (z b) y) l := fun b y l => by
    rw [hsplit, mul_div_cancel_left₀ _ (hx l)]
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  refine ⟨card σ, Γ, 1, fun v => ?_, one_ne_zero, by rw [translated_modular_norm_one]; exact hΛ, fun w => ?_, fun w => ?_⟩
  · obtain ⟨y, y', h_loc_7969⟩ := hlo_136 fun i => v i / x (.inl i)
    refine ⟨y, y', funext fun i => ?_⟩
    have h := h_loc_7969 i
    rw [extended_substitution_expand, extended_substitution_sum_smul_1, div_eq_iff (hx _)] at h
    rw [h]
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id, Γ, Matrix.of_apply, hAx,
      add_mul, Finset.sum_mul]
    rw [add_comm]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  · obtain ⟨I, -, h_loc_16466⟩ := Finset.exists_max_image Finset.univ (fun I => w (𝒮.row_100 c t ϑ I))
      ⟨_, Finset.mem_univ (Sum.inl ∘ e)⟩
    have hI : 𝒮.row_100 c t ϑ I ≠ 0 := by
      intro hz
      have h := h_loc_16466 _ (Finset.mem_univ (Sum.inl ∘ e))
      rw [hz, map_zero] at h
      exact absurd (FinitePlace.pos_iff.2 hI₀) (not_lt.2 h)
    refine ⟨I, dif_105 I hI, fun b y house_zero_2 l => ?_⟩
    beta_reduce
    rw [h1, one_mul, hquot]
    exact ((h_loc_18716 b).2 I y hI (h_loc_5765 b y I house_zero_2) l).1 w fun I' => h_loc_16466 I' (Finset.mem_univ _)
  · obtain ⟨I, -, h_loc_16466⟩ := Finset.exists_max_image Finset.univ (fun I => w (𝒮.row_100 c t ϑ I))
      ⟨_, Finset.mem_univ (Sum.inl ∘ e)⟩
    have hI : 𝒮.row_100 c t ϑ I ≠ 0 := by
      intro hz
      have h := h_loc_16466 _ (Finset.mem_univ (Sum.inl ∘ e))
      rw [hz, map_zero] at h
      exact absurd (InfinitePlace.pos_iff.2 hI₀) (not_lt.2 h)
    refine ⟨I, dif_105 I hI, fun b y house_zero_2 l => ?_⟩
    beta_reduce
    rw [hquot]
    exact ((h_loc_18716 b).2 I y hI (h_loc_5765 b y I house_zero_2) l).2 w fun I' => h_loc_16466 I' (Finset.mem_univ _)

end w_arith.V.number_field_polynomial_2
