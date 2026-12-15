import P.WittCoordinatePoint_M59699

noncomputable section

namespace ExplicitBounds_1.multivariate_polynomial_hypothesis_3

open MvPolynomial MultivariatePolynomial_2

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def relative_degree_index {s : ℕ} (g : ℕ) (i₀ i : Fin s) : ℕ := if i = i₀ then 4 * g else 8 * g

def multiindex_coefficient_1 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (b : Fin s × Fin m →₀ ℕ) : ℤ :=
  x - α * Finsupp.weight (IntegralPolynomialModel.prime_local_pole_data p) b +
    ∑ i, (relative_degree_index g i₀ i : ℤ) * Finsupp.weight (IntegralPolynomialModel.relation_coefficient p i) b

def filtered_coordinate_coefficients {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : IntegralPolynomialModel.MultiplicativeAlgebraFiltration_1 K R s H)
    {m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (Q : IntegralPolynomialModel.polynomial_coordinate_ring R s m) : Prop :=
  ∀ b, (multiindex_coefficient_1 p g α i₀ x b < 0 → Q.coeff b = 0) ∧
    Q.coeff b ∈ Φ.space (multiindex_coefficient_1 p g α i₀ x b).toNat

section FiniteMeasureScaleBounds

variable {p} {s m : ℕ} (g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime]

private theorem multiindex_coefficient_add_1 (x y : ℤ) (b₁ b₂ : Fin s × Fin m →₀ ℕ) :
    multiindex_coefficient_1 p g α i₀ (x + y) (b₁ + b₂) = multiindex_coefficient_1 p g α i₀ x b₁ + multiindex_coefficient_1 p g α i₀ y b₂ := by
  simp only [multiindex_coefficient_1, map_add, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  ring

private theorem multiindex_coefficient_translate (x y : ℤ) (b : Fin s × Fin m →₀ ℕ) :
    multiindex_coefficient_1 p g α i₀ y b = multiindex_coefficient_1 p g α i₀ x b + (y - x) := by
  simp only [multiindex_coefficient_1]
  ring

private theorem multiindex_coefficient_zero (x : ℤ) : multiindex_coefficient_1 p g α i₀ x (0 : Fin s × Fin m →₀ ℕ) = x := by
  simp [multiindex_coefficient_1]

private theorem multiindex_coefficient_single (x : ℤ) (v : Fin s × Fin m) :
    multiindex_coefficient_1 p g α i₀ x (Finsupp.single v 1) =
      x - α * (((v.2 : ℕ) + 1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) +
        (relative_degree_index g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [multiindex_coefficient_1, Finsupp.weight_apply, Finsupp.sum_single_index, IntegralPolynomialModel.prime_local_pole_data,
      IntegralPolynomialModel.relation_coefficient]

end FiniteMeasureScaleBounds

section linear_form_valuation_bound

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
  (Φ : IntegralPolynomialModel.MultiplicativeAlgebraFiltration_1 K R s H) {m : ℕ} (g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime] [CharP K p]

private theorem constant_mem_coefficient_filtration {D : ℕ} {r : R} (hr : r ∈ Φ.space D) :
    filtered_coordinate_coefficients p K Φ g α i₀ D (C r : IntegralPolynomialModel.polynomial_coordinate_ring R s m) := by
  intro b
  rw [coeff_C]
  split_ifs with h
  · subst h
    rw [multiindex_coefficient_zero]
    exact ⟨fun h' => absurd h' (by omega), by simpa using hr⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

private theorem polynomial_condition_mul_1 {x y : ℤ} {P Q : IntegralPolynomialModel.polynomial_coordinate_ring R s m}
    (hP : filtered_coordinate_coefficients p K Φ g α i₀ x P) (hQ : filtered_coordinate_coefficients p K Φ g α i₀ y Q) :
    filtered_coordinate_coefficients p K Φ g α i₀ (x + y) (P * Q) := by
  intro c
  have key : ∀ c₁ c₂, c₁ + c₂ = c →
      (multiindex_coefficient_1 p g α i₀ (x + y) c < 0 → P.coeff c₁ * Q.coeff c₂ = 0) ∧
        P.coeff c₁ * Q.coeff c₂ ∈ Φ.space (multiindex_coefficient_1 p g α i₀ (x + y) c).toNat := by
    rintro c₁ c₂ rfl
    rw [multiindex_coefficient_add_1]
    by_cases h₁ : multiindex_coefficient_1 p g α i₀ x c₁ < 0
    · simp [(hP c₁).1 h₁]
    by_cases h₂ : multiindex_coefficient_1 p g α i₀ y c₂ < 0
    · simp [(hQ c₂).1 h₂]
    refine ⟨fun h => absurd h (by omega), ?_⟩
    rw [Int.toNat_add (by omega) (by omega)]
    exact Φ.mul_mem (hP c₁).2 (hQ c₂).2
  rw [coeff_mul]
  exact ⟨fun h => Finset.sum_eq_zero fun q hq => (key q.1 q.2 (by simpa using hq)).1 h,
    Submodule.sum_mem _ fun q hq => (key q.1 q.2 (by simpa using hq)).2⟩

end linear_form_valuation_bound

def coordinate_ring_filtration {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    (Φ : IntegralPolynomialModel.MultiplicativeAlgebraFiltration_1 K R s H) (m g α : ℕ) (i₀ : Fin s) :
    Mri_100 (IntegralPolynomialModel.polynomial_coordinate_ring R s m) where
  F x :=
    { carrier := {Q | filtered_coordinate_coefficients p K Φ g α i₀ x Q}
      add_mem' := fun h₁ h₂ b =>
        ⟨fun h => by simp [(h₁ b).1 h, (h₂ b).1 h], by simpa using add_mem (h₁ b).2 (h₂ b).2⟩
      zero_mem' := fun b => by simp
      neg_mem' := fun h b => ⟨fun hb => by simp [(h b).1 hb], by simpa using neg_mem (h b).2⟩ }
  one := show filtered_coordinate_coefficients p K Φ g α i₀ 0 1 by simpa using constant_mem_coefficient_filtration Φ g α i₀ (m := m) (D := 0) Φ.one_mem
  mul := polynomial_condition_mul_1 Φ g α i₀

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
  (Φ : IntegralPolynomialModel.MultiplicativeAlgebraFiltration_1 K R s H) (m g α : ℕ) (i₀ : Fin s)

omit [Fact p.Prime] [CharP K p]

theorem mem_coordinate_fiber_iff (x : ℤ) (Q : IntegralPolynomialModel.polynomial_coordinate_ring R s m) :
    Q ∈ (coordinate_ring_filtration p K Φ m g α i₀).F x ↔ filtered_coordinate_coefficients p K Φ g α i₀ x Q :=
  Iff.rfl

theorem relative_degree_filtration_monotone : Monotone (coordinate_ring_filtration p K Φ m g α i₀).F := by
  intro x y hxy Q hQ
  rw [mem_coordinate_fiber_iff] at hQ ⊢
  intro b
  have e := multiindex_coefficient_translate (p := p) g α i₀ x y b
  exact ⟨fun h => (hQ b).1 (by omega), Φ.mono (by omega) (hQ b).2⟩

theorem coordinate_mem_filtration (D : ℕ) (r : R) (hr : r ∈ Φ.space D) :
    (C r : IntegralPolynomialModel.polynomial_coordinate_ring R s m) ∈ (coordinate_ring_filtration p K Φ m g α i₀).F D :=
  constant_mem_coefficient_filtration Φ g α i₀ hr

theorem relative_generator_mem_filtration (v : Fin s × Fin m) :
    (X v : IntegralPolynomialModel.polynomial_coordinate_ring R s m) ∈ (coordinate_ring_filtration p K Φ m g α i₀).F
      ((α * ((v.2 : ℕ) + 1) - relative_degree_index g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
  rw [mem_coordinate_fiber_iff]
  intro b
  rw [coeff_X]
  split_ifs with h
  · subst h
    have e : multiindex_coefficient_1 p g α i₀
        ((α * ((v.2 : ℕ) + 1) - relative_degree_index g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        (Finsupp.single v 1) = 0 := by
      rw [multiindex_coefficient_single]
      ring
    rw [e]
    exact ⟨fun h' => absurd h' (lt_irrefl 0), by simpa using Φ.one_mem⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

end ExplicitBounds_1.multivariate_polynomial_hypothesis_3
