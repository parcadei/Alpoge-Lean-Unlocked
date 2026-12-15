import P.Birational_M40524

noncomputable section

namespace w_arith.ProjectiveHeights_1

open IntermediateField Module

section complex_coordinate_relation_1

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def derivation_over_intermediate_field (L : IntermediateField F K) (δ : Derivation F K K) (h : ∀ a ∈ L, δ a = 0) :
    Derivation L K K where
  toFun := δ
  map_add' := δ.map_add
  map_smul' c x := by
    change δ ((c : K) * x) = (c : K) * δ x
    rw [δ.leibniz, h _ c.2]
    simp
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz

@[simp]
theorem derivation_over_intermediate_apply (L : IntermediateField F K) (δ : Derivation F K K) (h : ∀ a ∈ L, δ a = 0)
    (a : K) : derivation_over_intermediate_field L δ h a = δ a := rfl

theorem derivation_zero_on_algebraic_extension [CharZero F] (δ : Derivation F K K) {a : K}
    (ha : IsAlgebraic F a) : δ a = 0 := by
  have hs : (minpoly F a).Separable := (minpoly.irreducible ha.isIntegral).separable
  have h0 := δ.map_aeval (minpoly F a) a
  rw [minpoly.aeval, δ.map_zero] at h0
  exact (smul_eq_zero.1 h0.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval F a))

def constants_1 (δ : Derivation F K K) : IntermediateField F K where
  carrier := {a | δ a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    simp [δ.leibniz, ha, hb]
  one_mem' := δ.map_one_eq_zero
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    simp [ha, hb]
  zero_mem' := δ.map_zero
  algebraMap_mem' c := δ.map_algebraMap c
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at *
    simp [δ.leibniz_inv, ha]

theorem derivation_zero_of_transcendence_basis [CharZero F] {ι : Type} {z : ι → K}
    (hz : IsTranscendenceBasis F z) (δ : Derivation F K K) (h : ∀ i, δ (z i) = 0) : δ = 0 := by
  have hL : ∀ a ∈ adjoin F (Set.range z), δ a = 0 := fun a ha =>
    (adjoin_le_iff (T := constants_1 δ)).2 (by rintro _ ⟨i, rfl⟩; exact h i) ha
  have := hz.isAlgebraic_field
  ext a
  simpa using derivation_zero_on_algebraic_extension (derivation_over_intermediate_field _ δ hL) (Algebra.IsAlgebraic.isAlgebraic a)

end complex_coordinate_relation_1

section Dual

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def derivation_matrix_3 (b : Fin n → Derivation ℚ K K) (z : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun l j => b l (z j)

theorem derivation_matrix_det_ne_zero (b : Basis (Fin n) K (Derivation ℚ K K)) {z : Fin n → K}
    (hz : IsTranscendenceBasis ℚ z) : (derivation_matrix_3 b z).det ≠ 0 := by
  intro h
  obtain ⟨c, hc, wed_100⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  apply hc
  have hδ : (∑ l, c l • b l) = 0 := by
    apply derivation_zero_of_transcendence_basis hz
    intro j
    have := congrFun wed_100 j
    simpa [derivation_matrix_3, Matrix.vecMul, dotProduct] using this
  exact funext fun l => Fintype.linearIndependent_iff.1 b.linearIndependent c hδ l

def exists_dual_coordinate_expansion (b : Fin n → Derivation ℚ K K) (z : Fin n → K) : Fin n → Derivation ℚ K K :=
  fun i => ∑ l, (derivation_matrix_3 b z)⁻¹ i l • b l

theorem dual_derivation_matrix (b : Fin n → Derivation ℚ K K) (z u : Fin n → K) :
    derivation_matrix_3 (exists_dual_coordinate_expansion b z) u = (derivation_matrix_3 b z)⁻¹ * derivation_matrix_3 b u := by
  ext i j
  simp [derivation_matrix_3, exists_dual_coordinate_expansion, Matrix.mul_apply]

theorem dual_coordinate_matrix_eq_one (b : Basis (Fin n) K (Derivation ℚ K K)) {z : Fin n → K}
    (hz : IsTranscendenceBasis ℚ z) : derivation_matrix_3 (exists_dual_coordinate_expansion b z) z = 1 := by
  rw [dual_derivation_matrix]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (derivation_matrix_det_ne_zero b hz))

theorem det_dual_coordinate_change (b : Fin n → Derivation ℚ K K) (z u : Fin n → K) :
    (derivation_matrix_3 (exists_dual_coordinate_expansion b z) u).det = ((derivation_matrix_3 b z).det)⁻¹ * (derivation_matrix_3 b u).det := by
  rw [dual_derivation_matrix, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']

end Dual

end w_arith.ProjectiveHeights_1
