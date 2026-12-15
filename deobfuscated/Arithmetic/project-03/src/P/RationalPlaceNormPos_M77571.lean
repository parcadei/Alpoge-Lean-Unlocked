module
public import P.ExistsGeometricBoundOfGenerators_M09459
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.is_arithmetic_degree_bound.NumberFieldPolynomials_3
open MvPolynomial NumberField AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open w_arith.V.weighted_order_bound (rational_place_norm)
open Fintype (card)

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}

omit [Fintype σ] [DecidableEq σ] in
theorem exists_linear_fiber_sum {S : Type} [Field S] (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    ∃ D : γ ⊕ Fin s → S, ∀ z, 𝒮.finsum_over_fiber_eq_base_add_ite c t ϑ z f = ∑ k, z k * D k := by
  refine ⟨fun k => eval_polynomial_mv_polynomial c t ϑ (f.sum fun n b => Polynomial.monomial n (pderiv k b)) -
    eval_polynomial_mv_polynomial c t ϑ (Polynomial.derivative f) * eval_polynomial_mv_polynomial c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b)) /
      eval_polynomial_mv_polynomial c t ϑ (Polynomial.derivative 𝒮.W), fun z => ?_⟩
  simp only [MonicPolynomialSystem.finsum_over_fiber_eq_base_add_ite, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem exists_linear_substitution_coeffs {S : Type} [Field S] (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (l : σ ⊕ Fin r) : ∃ L : γ ⊕ Fin s → S, ∀ z, 𝒮.extended_substitution c t ϑ z l = ∑ k, z k * L k := by
  obtain ⟨D, hD⟩ := exists_linear_fiber_sum 𝒮 c t ϑ (𝒮.A l)
  obtain ⟨D', hD'⟩ := exists_linear_fiber_sum 𝒮 c t ϑ 𝒮.B
  refine ⟨fun k => D k / eval_polynomial_mv_polynomial c t ϑ (𝒮.A l) - D' k / eval_polynomial_mv_polynomial c t ϑ 𝒮.B, fun z => ?_⟩
  simp only [MonicPolynomialSystem.extended_substitution, hD, hD', Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem sum_elim_mul {S : Type} [CommRing S] (L : γ ⊕ Fin s → S) (u : γ → S) (y : Fin s → S) :
    ∑ k, Sum.elim u y k * L k = ∑ k, u k * L (.inl k) + ∑ j, y j * L (.inr j) := by
  rw [Fintype.sum_sum_type]; rfl

theorem rational_place_norm_pos_1 (w : Option Nat.Primes) {q : ℚ} (hq : q ≠ 0) : 0 < rational_place_norm w q := by
  rcases w with _ | p
  · simpa [rational_place_norm] using hq
  · have : Fact p.1.Prime := ⟨p.2⟩
    simp only [rational_place_norm, Option.elim]
    exact_mod_cast lt_of_le_of_ne (padicNorm.nonneg q) (padicNorm.nonzero hq).symm

theorem rational_place_norm_zero (w : Option Nat.Primes) : rational_place_norm w 0 = 0 := by
  rcases w with _ | p <;> simp [rational_place_norm]

theorem pointed_extension_system_condition (𝓛 : PointedFieldExtension σ r) (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (h_loc_14065 : 𝓛.EtaleSolution x V A) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (hρ : ∀ i, 𝓛.ρ i = rename .inr (ρ i)) (𝒮 : MonicPolynomialSystem γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : ℚ)
    (h_loc_18213 : 𝒮.exists_geometric_bound_of_generators c (fun i => x (.inl (𝓛.e i))) ϑ = x)
    (hA : ∀ j l, 𝒮.extended_substitution c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l)
    (z' : Fin (card σ) → γ → ℤ) (m₀ m₁ : ℕ) (h0 : 0 < m₀) (h1 : 0 < m₁) (Λ : ℝ) (hΛ : Real.log (m₀ * m₁) ≤ Λ)
    (hlo_136 : 𝒮.IntegralSubsetMonomials c (fun i => x (.inl (𝓛.e i))) ϑ fun b k => (z' b k : ℚ))
    (hdir : ∀ b, 𝒮.integral_parameter_condition ρ c (fun i => x (.inl (𝓛.e i))) ϑ (fun k => z' b k) ∧ ∀ w I v,
        𝒮.row_100 c (fun i => x (.inl (𝓛.e i))) ϑ I ≠ 0 →
        (∀ I', rational_place_norm w (𝒮.row_100 c (fun i => x (.inl (𝓛.e i))) ϑ I') ≤
          rational_place_norm w (𝒮.row_100 c (fun i => x (.inl (𝓛.e i))) ϑ I)) →
        (∀ j, 𝒮.extended_substitution c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim (fun k => z' b k) v) (I j) = 0) → ∀ l,
          rational_place_norm w (m₀ * 𝒮.extended_substitution c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim (fun k => z' b k) v) l) ≤
            w.elim (m₀ * m₁ : ℝ) fun _ => 1) :
    𝓛.RelatedMatrixImages x A (fun b l => x l * 𝒮.extended_substitution c (fun i => x (.inl (𝓛.e i))) ϑ
      (Sum.elim (fun k => (z' b k : ℚ)) 0) l) Λ := by
  set t : Fin 𝓛.s → ℚ := fun i => x (.inl (𝓛.e i)) with ht
  choose L hL using fun l => exists_linear_substitution_coeffs 𝒮 c t ϑ l
  have hx := h_loc_14065.ne_zero
  have h_loc_18930 : ∀ j l, A j l = x l * L l (.inr j) := by
    intro j l
    have h := hA j l
    rw [hL, sum_elim_mul] at h
    simp [Pi.single_apply] at h
    rw [h, mul_div_cancel₀ _ (hx l)]
  have hsplit : ∀ (b : Fin (card σ)) (y : Fin 𝓛.s → ℚ) l,
      x l * 𝒮.extended_substitution c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) 0) l + Matrix.vecMul y A l =
        x l * 𝒮.extended_substitution c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) y) l := by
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
  refine ⟨fun b i => ?_, fun mixed_monomial_coordinate => ?_, m₀, m₁, h0, h1, hΛ, fun w => ?_⟩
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
  · obtain ⟨I, -, h_loc_16466⟩ := Finset.exists_max_image Finset.univ (fun I => rational_place_norm w (𝒮.row_100 c t ϑ I))
      ⟨_, Finset.mem_univ (fun i => Sum.inl (𝓛.e i))⟩
    have hI : 𝒮.row_100 c t ϑ I ≠ 0 := by
      intro house_zero_2
      have h := h_loc_16466 _ (Finset.mem_univ (fun i => .inl (𝓛.e i)))
      simp only [house_zero_2, rational_place_norm_zero] at h
      exact absurd h (not_le.2 (rational_place_norm_pos_1 w hI₀))
    refine ⟨I, fun dif_105 => hI (by rw [h_loc_8800, dif_105, mul_zero]), fun b y house_zero_2 l => ?_⟩
    have key := (hdir b).2 w I y hI (fun I' => h_loc_16466 I' (Finset.mem_univ _)) (fun j => ?_) l
    · simp only [Pi.add_apply] at key ⊢
      rwa [hsplit, mul_div_cancel_left₀ _ (hx l)]
    · have h := house_zero_2 j
      simp only [Pi.add_apply] at h
      rw [hsplit] at h
      exact (mul_eq_zero.1 h).resolve_left (hx _)

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.is_arithmetic_degree_bound.NumberFieldPolynomials_3
