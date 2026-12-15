module
public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

namespace w_arith.Deduction_1.RationalValues_1

namespace wronskian_product_span_inclusion

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] (D : Derivation R K K)

def affine_combination_derivation {ι : Type} [Fintype ι] (φ : ι → K) (j : ℕ) (c : ι → K) : K :=
  ∑ i, c i * D^[j] (φ i)

theorem wronskian_mul_vec_apply {n : ℕ} (φ : Fin n → K) (c : Fin n → K) (j : Fin n) :
    (Matrix.of fun j i : Fin n => D^[j] (φ i)).mulVec c j = affine_combination_derivation D φ j c := by
  simp [Matrix.mulVec, dotProduct, affine_combination_derivation, mul_comm]

theorem derivation_affine_combination {ι : Type} [Fintype ι] (φ : ι → K) (j : ℕ) (c : ι → K) :
    D (affine_combination_derivation D φ j c) =
      affine_combination_derivation D φ j (fun i => D (c i)) + affine_combination_derivation D φ (j + 1) c := by
  simp only [affine_combination_derivation, map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.iterate_succ_apply']
  ring

theorem affine_combination_derivation_smul {ι : Type} [Fintype ι] (φ : ι → K) (j : ℕ) (a : K) (c : ι → K) :
    affine_combination_derivation D φ j (fun i => a * c i) = a * affine_combination_derivation D φ j c := by
  simp only [affine_combination_derivation, Finset.mul_sum, mul_assoc]

theorem affine_combination_derivation_succ {n : ℕ} (φ : Fin (n + 1) → K) (j : ℕ) (c : Fin (n + 1) → K) :
    affine_combination_derivation D φ j c =
      affine_combination_derivation D (fun i : Fin n => φ i.castSucc) j (fun i => c i.castSucc) +
      c (Fin.last n) * D^[j] (φ (Fin.last n)) := by
  simp only [affine_combination_derivation, Fin.sum_univ_castSucc]

theorem affine_combination_derivation_eq_zero {ι : Type} [Fintype ι] (φ : ι → K) (c : ι → K)
    (hc : ∀ i, D (c i) = 0)
    (h : ∑ i, c i * φ i = 0) (j : ℕ) : affine_combination_derivation D φ j c = 0 := by
  induction j with
  | zero => simpa [affine_combination_derivation] using h
  | succ j ih =>
    have := derivation_affine_combination D φ j c
    simp only [hc, ih, map_zero] at this
    simpa [affine_combination_derivation] using this.symm

theorem exists_affine_relation_of_det_eq_zero : ∀ (n : ℕ) (φ : Fin n → K),
    (Matrix.of fun j i : Fin n => D^[j] (φ i)).det = 0 →
      ∃ c : Fin n → K, (∀ i, D (c i) = 0) ∧ ∑ i, c i * φ i = 0 ∧ c ≠ 0
  | 0, φ, h => by simp [Matrix.det_isEmpty] at h
  | n + 1, φ, h => by
    set ψ : Fin n → K := fun i => φ i.castSucc
    by_cases hψ : (Matrix.of fun j i : Fin n => D^[j] (ψ i)).det = 0
    · obtain ⟨c, hc, hsum, eva_108⟩ := exists_affine_relation_of_det_eq_zero n ψ hψ
      refine ⟨Fin.snoc c 0, fun i => ?_, ?_, fun h0 => eva_108 (funext fun i => ?_)⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hc]
      · simpa [Fin.sum_univ_castSucc, ψ] using hsum
      · simpa using congr_fun h0 i.castSucc
    ·
      have key : ∀ d : Fin (n + 1) → K, d (Fin.last n) = 0 →
          (∀ j < n, affine_combination_derivation D φ j d = 0) → d = 0 := by
        intro d hl hd
        have hz : (fun i => d (Fin.castSucc i)) = 0 := by
          refine Matrix.eq_zero_of_mulVec_eq_zero hψ (funext fun j => ?_)
          rw [wronskian_mul_vec_apply D]
          simpa [affine_combination_derivation_succ, hl] using hd j j.2
        funext i
        refine Fin.lastCases hl (fun i => ?_) i
        simpa using congr_fun hz i
      obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
      have hv' : ∀ j < n + 1, affine_combination_derivation D φ j v = 0 := fun j hj => by
        have := congr_fun wed_100 ⟨j, hj⟩
        rwa [wronskian_mul_vec_apply D] at this
      have hlast : v (Fin.last n) ≠ 0 := fun hl =>
        height_cons_one_le_sum (key v hl fun j hj => hv' j (Nat.lt_succ_of_lt hj))
      set c : Fin (n + 1) → K := fun i => (v (Fin.last n))⁻¹ * v i with h_arg_12545
      have hc1 : c (Fin.last n) = 1 := inv_mul_cancel₀ hlast
      have hc' : ∀ j < n + 1, affine_combination_derivation D φ j c = 0 := fun j hj => by
        rw [h_arg_12545, affine_combination_derivation_smul, hv' j hj, mul_zero]
      have hdc : (fun i => D (c i)) = 0 := by
        refine key _ (by simp [hc1]) fun j hj => ?_
        have := derivation_affine_combination D φ j c
        rw [hc' j (Nat.lt_succ_of_lt hj), hc' (j + 1) (Nat.succ_lt_succ hj), map_zero] at this
        simpa using this.symm
      refine ⟨c, fun i => congr_fun hdc i, by simpa [affine_combination_derivation] using hc' 0 n.succ_pos,
        fun h0 => ?_⟩
      simp [h0] at hc1

end wronskian_product_span_inclusion

open wronskian_product_span_inclusion in
theorem linear_independence_of_constants_field : wronskian_product_span_inclusion := by
  intro K _ _ D n φ
  constructor
  · intro h dif_105
    obtain ⟨c, hc, hsum, eva_108⟩ := exists_affine_relation_of_det_eq_zero D n φ dif_105
    exact eva_108 (h c hc hsum)
  · intro dif_105 c hc hsum
    refine Matrix.eq_zero_of_mulVec_eq_zero dif_105 (funext fun j => ?_)
    rw [wronskian_mul_vec_apply D]
    exact affine_combination_derivation_eq_zero D φ c hc hsum j

end w_arith.Deduction_1.RationalValues_1
