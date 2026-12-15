module
public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial Differential Matrix

namespace linear_independence_of_prime_coefficients

variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

def exi_114 {n : ℕ} (φ c : Fin n → K) (j m : ℕ) : K := ∑ i, D^[j] (φ i) * D^[m] (c i)

theorem trace_derivation_recurrence {n : ℕ} (φ c : Fin n → K) (j m : ℕ) :
    D (exi_114 D φ c j m) = exi_114 D φ c (j + 1) m + exi_114 D φ c j (m + 1) := by
  simp only [exi_114, map_sum, Derivation.leibniz, smul_eq_mul, Function.iterate_succ_apply',
    Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem dyadic_valuation_eq {n : ℕ} (φ c : Fin (n + 1) → K) (h0 : ∀ j < n, exi_114 D φ c j 0 = 0)
    (h1 : exi_114 D φ c n 0 = 1) :
    ∀ m j, j + m ≤ n → exi_114 D φ c j m = if j + m = n then (-1) ^ m else 0 := by
  intro m
  induction m with
  | zero =>
    intro j hj
    rcases hj.lt_or_eq with h | h
    · simp only [add_zero] at h ⊢
      rw [h0 j h]
      simp [h.ne]
    · simp only [add_zero] at h
      subst h
      simp [h1]
  | succ m ih =>
    intro j hj
    have e := trace_derivation_recurrence D φ c j m
    have eva_108 : ¬ j + m = n := by omega
    rw [ih j (by omega), ih (j + 1) (by omega)] at e
    simp only [eva_108, ↓reduceIte, map_zero] at e
    split_ifs at e ⊢ with h h' h' <;> first | omega | skip
    · rw [pow_succ]; linear_combination (-1 : K) * e
    · linear_combination (-1 : K) * e

end linear_independence_of_prime_coefficients

open linear_independence_of_prime_coefficients in
theorem prime_independence_condition_holds_1 : linear_independence_of_prime_coefficients := by
  intro hW K _ _ D k n φ hk hφ
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun j i : Fin (n + 1) => D^[j] (φ i)
  have dif_105 : M.det ≠ 0 := by
    refine (hW K D (n + 1) φ).1 fun c hc hs => ?_
    have := Fintype.linearIndependent_iff.1 hφ (fun i => ⟨c i, (hk _).1 (hc i)⟩) (by exact hs)
    funext i
    simpa using congrArg Subtype.val (this i)
  set c : Fin (n + 1) → K := M⁻¹ *ᵥ Pi.single (Fin.last n) 1 with hc
  have h_loc_10337 : M *ᵥ c = Pi.single (Fin.last n) 1 := by
    rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 dif_105),
      Matrix.one_mulVec]
  have h_loc_14654 : ∀ j (hj : j ≤ n),
      exi_114 D φ c j 0 = (Pi.single (Fin.last n) (1 : K) : Fin (n + 1) → K) ⟨j, by omega⟩ := by
    intro j hj
    rw [← h_loc_10337]
    simp [exi_114, Matrix.mulVec, dotProduct, M]
  have h0 : ∀ j < n, exi_114 D φ c j 0 = 0 := fun j hj => by
    rw [h_loc_14654 j hj.le]
    simp [Fin.ext_iff, hj.ne]
  have h1 : exi_114 D φ c n 0 = 1 := by
    rw [h_loc_14654 n le_rfl]
    simp [Pi.single_apply, Fin.ext_iff]
  have hP := dyadic_valuation_eq D φ c h0 h1
  refine ⟨c, fun j hj => ?_, ?_, ?_⟩
  · simpa [exi_114, mul_comm] using h0 j hj
  · simpa [exi_114, mul_comm] using h1.trans_ne one_ne_zero
  intro Ω _ _ γ hγ halg hsum
  set C : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i m : Fin (n + 1) => D^[n - m] (c i)
  have h_le_66 : ∀ j m : Fin (n + 1), (M * C) j m = exi_114 D φ c j (n - m) := fun j m => by
    simp [Matrix.mul_apply, M, C, exi_114]
  have hei_109 : (M * C).IsLowerTriangular := by
    intro j m h
    have h' : j < m := h
    rw [h_le_66, hP _ _ (by omega)]
    simp only [show ¬ (j : ℕ) + (n - m) = n by omega, ↓reduceIte]
  have h_loc_5442 : C.det ≠ 0 := by
    have h2 : (M * C).det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular _ hei_109]
      refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
      rw [h_le_66, hP _ _ (by omega)]
      simp only [show (j : ℕ) + (n - j) = n by omega, ↓reduceIte]
      exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
    rw [Matrix.det_mul] at h2
    exact right_ne_zero_of_mul h2
  set L : IntermediateField K Ω := IntermediateField.adjoin K (Set.range γ)
  have hint : ∀ i, IsIntegral K (γ i) := fun i => ((halg i).tower_top K).isIntegral
  have : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hint i)
  let : Differential K := ⟨D.restrictScalars ℤ⟩
  have h_loc_18421 : ∀ x : K, x′ = D x := fun _ => rfl
  let g : Fin (n + 1) → L := fun i => ⟨γ i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have h_loc_13552 : ∀ i, algebraMap L Ω (g i) = γ i := fun _ => rfl
  have hg' : ∀ i, (g i)′ = 0 := by
    intro i
    set p := minpoly k (γ i)
    set q : K[X] := p.map (algebraMap k K) with hq
    have h_mem_1223 : ∀ r : k[X],
        algebraMap L Ω (aeval (g i) (r.map (algebraMap k K))) = aeval (γ i) r := by
      intro r
      rw [← Polynomial.aeval_algebraMap_apply, h_loc_13552, Polynomial.aeval_map_algebraMap]
    have tan_101 : aeval (g i) q = 0 := by
      apply (algebraMap L Ω).injective
      rw [hq, h_mem_1223, minpoly.aeval, map_zero]
    have is_unit_of_matrix_base_change : mapCoeffs q = 0 := by
      ext j
      rw [coeff_mapCoeffs, hq, Polynomial.coeff_map, h_loc_18421, coeff_zero]
      exact (hk _).2 (SetLike.coe_mem _)
    have hsep : p.Separable := (minpoly.irreducible (halg i).isIntegral).separable
    have has_deriv_at_radial_eval : aeval (g i) (derivative q) ≠ 0 := by
      intro h0
      have := congrArg (algebraMap L Ω) h0
      rw [hq, Polynomial.derivative_map, h_mem_1223, map_zero] at this
      exact hsep.aeval_derivative_ne_zero (minpoly.aeval k (γ i)) this
    have e := deriv_aeval_eq (g i) q
    rw [tan_101, is_unit_of_matrix_base_change, map_zero, map_zero, zero_add] at e
    exact (mul_eq_zero.1 e.symm).resolve_left has_deriv_at_radial_eval
  have h_loc_4255 : ∀ m : ℕ, ∑ i, algebraMap K L (D^[m] (c i)) * g i = 0 := by
    intro m
    induction m with
    | zero =>
      apply (algebraMap L Ω).injective
      simpa [map_sum, ← IsScalarTower.algebraMap_apply, h_loc_13552] using hsum
    | succ m ih =>
      have e := congrArg (fun x : L => x′) ih
      simp only [map_sum, Derivation.leibniz, smul_eq_mul, hg', mul_zero, zero_add, map_zero,
        deriv_algebraMap, h_loc_18421] at e
      rw [← e]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Function.iterate_succ_apply', mul_comm]
  have wed_100 : g ᵥ* C.map (algebraMap K L) = 0 := by
    funext m
    simpa [Matrix.vecMul, dotProduct, C, mul_comm] using h_loc_4255 (n - m)
  have h_loc_11530 : (C.map (algebraMap K L)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (_root_.map_ne_zero _).2 h_loc_5442
  have hg0 : g ≠ 0 := by
    intro h
    apply hγ
    funext i
    rw [← h_loc_13552, h, Pi.zero_apply, map_zero, Pi.zero_apply]
  exact h_loc_11530 (Matrix.exists_vecMul_eq_zero_iff.1 ⟨g, hg0, wed_100⟩)

end w_arith.Deduction_1.RationalValues_1

end
