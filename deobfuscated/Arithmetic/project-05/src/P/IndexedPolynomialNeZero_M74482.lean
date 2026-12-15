module
public import P.ExistsChartForParameterFiber_M91011

@[expose] public section

noncomputable section

namespace Corollaries_1.intermediate_field_valuation_extension_condition

open AbcStatement_1 MvPolynomial

def variable_index_1 (m : ℕ) : Type := FractionRing (MvPolynomial (Fin m) ℚ)

instance (m : ℕ) : Field (variable_index_1 m) := inferInstanceAs (Field (FractionRing _))

instance (m : ℕ) : Algebra (MvPolynomial (Fin m) ℚ) (variable_index_1 m) :=
  inferInstanceAs (Algebra _ (FractionRing _))

instance (m : ℕ) : IsFractionRing (MvPolynomial (Fin m) ℚ) (variable_index_1 m) :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

instance (m : ℕ) : CharZero (variable_index_1 m) :=
  (RingHom.charZero_iff (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) (variable_index_1 m))).1
    inferInstance

def finite_variable_index (m : ℕ) : Fin (m + 1) → variable_index_1 m :=
  Fin.cons 1 fun i => algebraMap (MvPolynomial (Fin m) ℚ) (variable_index_1 m) (X i)

def IsSmoothForm_1 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ x : Fin n → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i F) = 0) → x = 0

theorem indexed_polynomial_ne_zero_2 (m : ℕ) (b : Fin (m + 1)) : finite_variable_index m b ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) b
  · simp [finite_variable_index]
  · simp only [finite_variable_index, Fin.cons_succ, ne_eq]
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact X_ne_zero i

def homogeneous_derivation_data (m N : ℕ)
    (aev_100 : Module.Basis (Fin m) (variable_index_1 m) (Derivation ℚ (variable_index_1 m) (variable_index_1 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (finite_variable_index m)) = ⊤)
    (h_loc_758 : aeval (finite_variable_index m) F ≠ 0) : Pair where
  K := variable_index_1 m
  M := m
  x := finite_variable_index m
  x_zero := rfl
  x_ne := indexed_polynomial_ne_zero_2 m
  integral_comparison_eq := hadj
  n := m
  aev_100 := aev_100
  r := 1
  g := fun _ => F
  deg := fun _ => N
  homogeneous := fun _ => hF
  proper := ⟨0, h_loc_758⟩

def frame_monomial_coefficient (m e : ℕ) (F : MvPolynomial (Fin (m + 1)) ℤ) (i : Fin (m + 1)) :
    variable_index_1 m :=
  finite_variable_index m i ^ e / aeval (finite_variable_index m) F

def differential_expression (P : Pair) (b : Fin (P.M + 1)) (G : MvPolynomial (Fin (P.M + 1)) ℤ) : P.exists_chart_for_parameter_fiber b :=
  aeval (fun i => (⟨P.x i / P.x b, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : P.exists_chart_for_parameter_fiber b)) G

def radical_lower_bound_on_primitive_eval : Prop :=
  ∀ n N : ℕ, 2 ≤ n → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → IsSmoothForm_1 F →
    ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∃ c > (0 : ℝ), ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → eval x F ≠ 0 → eval x G ≠ 0 →
        c * ((⨆ i, |x i| : ℤ) : ℝ) ^ ((N : ℝ) - n - ε) ≤ (naturalRadical_1 (eval x F).natAbs : ℝ)

def intermediate_polynomial_condition_39 : Prop :=
  ∀ n N : ℕ, 2 ≤ n → n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → IsSmoothForm_1 F →
    ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → (eval x F = 1 ∨ eval x F = -1) → eval x G = 0

def intermediate_field_mvpoly_condition : Prop := parameter_fiber_height_condition → radical_lower_bound_on_primitive_eval

def intermediate_field_mvpoly_property : Prop := parameter_fiber_height_condition → intermediate_polynomial_condition_39

def intermediate_field_polynomial_condition_87 : Prop :=
  ∀ m : ℕ, ∃ aev_100 : Module.Basis (Fin m) (variable_index_1 m)
      (Derivation ℚ (variable_index_1 m) (variable_index_1 m)),
    ∀ i j : Fin m, aev_100 j (finite_variable_index m i.succ) = if i = j then 1 else 0

def intermediate_field_polynomial_bound_1 : Prop :=
  ∀ m : ℕ, IntermediateField.adjoin ℚ (Set.range (finite_variable_index m)) = ⊤

def intermediate_field_polynomial_estimate_1 : Prop :=
  ∀ (m N : ℕ) (F : MvPolynomial (Fin (m + 1)) ℤ), F.IsHomogeneous N → F ≠ 0 →
    aeval (finite_variable_index m) F ≠ 0

def intermediate_field_degree_condition_26 : Prop :=
  ∀ (m : ℕ) (aev_100 : Module.Basis (Fin m) (variable_index_1 m)
      (Derivation ℚ (variable_index_1 m) (variable_index_1 m))),
    (∀ i j : Fin m, aev_100 j (finite_variable_index m i.succ) = if i = j then 1 else 0) → ∀ b : Fin (m + 1),
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        (Matrix.of fun l k => aev_100 k (finite_variable_index m (b.succAbove l) / finite_variable_index m b)).det =
          s * (finite_variable_index m b)⁻¹ ^ (m + 1)

def intermediate_field_height_condition_2 : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] (m : ℕ) (D : Fin m → Derivation ℚ K K) (t : Fin m → K)
    (P : Fin m → MvPolynomial (Fin m) ℚ), (∀ i, aeval t (P i) ≠ 0) →
      (Matrix.of fun i k => D k (aeval t (P i)) / aeval t (P i)).det =
        aeval t (Matrix.of fun i l => pderiv l (P i)).det *
          (Matrix.of fun l k => D k (t l)).det / ∏ i, aeval t (P i)

def intermediate_field_coordinate_condition : Prop :=
  ∀ (m N : ℕ) (aev_100 : Module.Basis (Fin m) (variable_index_1 m)
      (Derivation ℚ (variable_index_1 m) (variable_index_1 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (finite_variable_index m)) = ⊤)
    (h_loc_758 : aeval (finite_variable_index m) F ≠ 0), IsSmoothForm_1 F →
    ∀ (b : Fin (m + 1)) (q : PrimeSpectrum ((homogeneous_derivation_data m N aev_100 F hF hadj h_loc_758).exists_chart_for_parameter_fiber b)),
      differential_expression _ b F ∈ q.asIdeal →
        ∃ l : Fin m, differential_expression _ b (pderiv (b.succAbove l) F) ∉ q.asIdeal

def intermediate_polynomial_bound_1 : Prop :=
  ∀ (m N : ℕ) (aev_100 : Module.Basis (Fin m) (variable_index_1 m)
      (Derivation ℚ (variable_index_1 m) (variable_index_1 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (finite_variable_index m)) = ⊤)
    (h_loc_758 : aeval (finite_variable_index m) F ≠ 0),
    (∀ i j : Fin m, aev_100 j (finite_variable_index m i.succ) = if i = j then 1 else 0) → IsSmoothForm_1 F →
      m + 1 ≤ N → ∀ i : Fin (m + 1),
        (homogeneous_derivation_data m N aev_100 F hF hadj h_loc_758).is_regular_differential 1 0 (frame_monomial_coefficient m (N - (m + 1)) F i)

def intermediate_field_mvpoly_criterion : Prop :=
  intermediate_field_degree_condition_26 → intermediate_field_height_condition_2 → intermediate_field_coordinate_condition → intermediate_polynomial_bound_1

def intermediate_field_specialization_condition : Prop :=
  ∀ (m : ℕ) (A : Subalgebra ℚ (variable_index_1 m)), A.FG →
    ∃ (G : MvPolynomial (Fin (m + 1)) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ y : Fin (m + 1) → ℤ, eval y G ≠ 0 → y 0 ≠ 0 ∧ ∃ φ : A →ₐ[ℚ] ℚ,
        ∀ (i : Fin m) (h : finite_variable_index m i.succ ∈ A), φ ⟨_, h⟩ = (y i.succ : ℚ) / y 0

def intermediate_field_uniformity_condition_1 : Prop :=
  ∀ (m N : ℕ) (aev_100 : Module.Basis (Fin m) (variable_index_1 m)
      (Derivation ℚ (variable_index_1 m) (variable_index_1 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (finite_variable_index m)) = ⊤)
    (h_loc_758 : aeval (finite_variable_index m) F ≠ 0) (y : Fin (m + 1) → ℤ),
    Finset.univ.gcd y = 1 → y 0 ≠ 0 → eval y F ≠ 0 →
      (homogeneous_derivation_data m N aev_100 F hF hadj h_loc_758).projective_height_1 (F := ℚ)
          (fun i => (y i : ℚ) / y 0) = Real.log (naturalRadical_1 (eval y F).natAbs)

def log_height_of_scaled_coordinate_powers : Prop :=
  ∀ (n e : ℕ) (y : Fin (n + 1) → ℤ) (s : ℚ), Finset.univ.gcd y = 1 → y 0 ≠ 0 → s ≠ 0 →
    Height.logHeight (fun i => ((y i : ℚ) / y 0) ^ e * s) = e * Real.log ((⨆ i, |y i| : ℤ) : ℝ)

def intermediate_field_mvpoly_hypothesis : Prop :=
  parameter_fiber_height_condition → intermediate_field_polynomial_condition_87 → intermediate_field_polynomial_bound_1 → intermediate_field_polynomial_estimate_1 →
    intermediate_polynomial_bound_1 → intermediate_field_specialization_condition → intermediate_field_uniformity_condition_1 → log_height_of_scaled_coordinate_powers →
      radical_lower_bound_on_primitive_eval

def intermediate_field_mvpoly_relation : Prop := radical_lower_bound_on_primitive_eval → intermediate_polynomial_condition_39

end Corollaries_1.intermediate_field_valuation_extension_condition
