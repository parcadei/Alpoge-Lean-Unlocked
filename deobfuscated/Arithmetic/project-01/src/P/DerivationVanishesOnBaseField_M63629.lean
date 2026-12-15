import P.ModelLiftingPrinciples_M96061

namespace w_arith.dyadic_derivation_condition.RationalCoordinates

theorem derivation_commutes_of_transcendence_basis {L K ι : Type} [Field L] [CharZero L] [Field K] [CharZero K] (φ : L →+* K)
    (D : Derivation ℚ K K) (D' : Derivation ℚ L L) (x : ι → L) (hx : IsTranscendenceBasis ℚ x)
    (h : ∀ i, D (φ (x i)) = φ (D' (x i))) (y : L) : D (φ y) = φ (D' y) := by
  let δ : L → K := fun z => D (φ z) - φ (D' z)
  have log_height_add_le_of_finrank_le : ∀ a b, δ (a + b) = δ a + δ b := fun a b => by simp only [δ, map_add]; ring
  have hmul : ∀ a b, δ (a * b) = φ a * δ b + φ b * δ a := fun a b => by
    simp only [δ, map_mul, map_add, Derivation.leibniz, smul_eq_mul]; ring
  have hF : ∀ z ∈ IntermediateField.adjoin ℚ (Set.range x), δ z = 0 := by
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact sub_eq_zero.mpr (h i)
    | algebraMap q =>
      show D (φ (algebraMap ℚ L q)) - φ (D' (algebraMap ℚ L q)) = 0
      rw [D'.map_algebraMap, map_zero, sub_zero, eq_ratCast (algebraMap ℚ L), map_ratCast,
        ← eq_ratCast (algebraMap ℚ K), D.map_algebraMap]
    | add a b _ _ ha hb => rw [log_height_add_le_of_finrank_le, ha, hb, add_zero]
    | mul a b _ _ ha hb => rw [hmul, ha, hb, mul_zero, mul_zero, add_zero]
    | inv a _ ha =>
      rcases eq_or_ne a 0 with rfl | ha0
      · rw [inv_zero]; exact ha
      · have h1 := hmul a a⁻¹
        rw [mul_inv_cancel₀ ha0, ha, mul_zero, add_zero] at h1
        have h_loc_21736 : δ 1 = 0 := by simp [δ]
        rw [h_loc_21736] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (by simpa using ha0)
  set F := IntermediateField.adjoin ℚ (Set.range x)
  let _ : Algebra L K := φ.toAlgebra
  let _ : Algebra F K := (φ.comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let E : Derivation F L K :=
    { toFun := δ
      map_add' := log_height_add_le_of_finrank_le
      map_smul' := fun c a => by
        show δ ((c : L) * a) = φ c * δ a
        rw [hmul, hF c c.2, mul_zero, add_zero]
      map_one_eq_zero' := by simp [δ]
      leibniz' := hmul }
  have := hx.isAlgebraic_field
  have hs : (minpoly F y).Separable := Algebra.IsSeparable.isSeparable F y
  have h0 := E.map_aeval (minpoly F y) y
  rw [minpoly.aeval, map_zero, Algebra.smul_def, RingHom.algebraMap_toAlgebra] at h0
  have hE : δ y = 0 := (mul_eq_zero.mp h0.symm).resolve_left
    (by simpa using hs.aeval_derivative_ne_zero (minpoly.aeval F y))
  exact sub_eq_zero.mp hE

theorem derivation_eq_zero_of_integral_rat {K : Type} [Field K] [CharZero K]
    (D : Derivation ℚ K K) {y : K} (hy : IsIntegral ℚ y) : D y = 0 := by
  have hsep : (minpoly ℚ y).Separable := PerfectField.separable_of_irreducible (minpoly.irreducible hy)
  have h0 := D.map_aeval (minpoly ℚ y) y
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h0
  exact (mul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ y))

theorem derivation_vanishes_on_base_field {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]
    (D : Derivation ℚ K K) (a : k) : D (algebraMap k K a) = 0 :=
  derivation_eq_zero_of_integral_rat D
    ((Algebra.IsIntegral.isIntegral (R := ℚ) a).map (algebraMap k K).toRatAlgHom)

def derivation_over_number_field {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]
    (D : Derivation ℚ K K) : Derivation k K K where
  toFun := D
  map_add' := D.map_add
  map_smul' c y := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, D.leibniz, derivation_vanishes_on_base_field, smul_zero,
      add_zero, smul_eq_mul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem derivation_over_number_field_apply {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]
    (D : Derivation ℚ K K) (y : K) : derivation_over_number_field (k := k) D y = D y :=
  rfl

end w_arith.dyadic_derivation_condition.RationalCoordinates
