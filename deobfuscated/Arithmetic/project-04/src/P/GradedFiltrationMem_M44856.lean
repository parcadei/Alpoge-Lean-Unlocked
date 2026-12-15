module
public import P.PairCostLeOfMinimal_M14627

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
open MvPolynomial MultivariatePolynomial_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem multiindex_coefficient_add_1 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x y : ℤ) (b₁ b₂ : Fin s × Fin m →₀ ℕ) :
    multiindex_coefficient_1 p g α i₀ (x + y) (b₁ + b₂) = multiindex_coefficient_1 p g α i₀ x b₁ + multiindex_coefficient_1 p g α i₀ y b₂ := by
  simp only [multiindex_coefficient_1, map_add, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  ring

theorem multiindex_coefficient_translate {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x y : ℤ) (b : Fin s × Fin m →₀ ℕ) :
    multiindex_coefficient_1 p g α i₀ y b = multiindex_coefficient_1 p g α i₀ x b + (y - x) := by
  simp only [multiindex_coefficient_1]
  ring

theorem multiindex_coefficient_zero {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) :
    multiindex_coefficient_1 p g α i₀ x (0 : Fin s × Fin m →₀ ℕ) = x := by
  simp [multiindex_coefficient_1]

theorem multiindex_coefficient_single {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (v : Fin s × Fin m) :
    multiindex_coefficient_1 p g α i₀ x (Finsupp.single v 1) =
      x - α * (((v.2 : ℕ) + 1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) +
        (relative_degree_index g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [multiindex_coefficient_1, Finsupp.weight_apply, Finsupp.sum_single_index, siegel_family_bound, block_coordinate_index]

def graded_coordinate_subgroup {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialGrowthFiltration K R s H) (m g α : ℕ) (i₀ : Fin s)
    (x : ℤ) : AddSubgroup (GradedVanishingFiltration R s m) where
  carrier := {Q | filtered_coordinate_coefficients p K Φ g α i₀ x Q}
  zero_mem' := by
    intro b
    have e : (0 : GradedVanishingFiltration R s m).coeff b = 0 := by simp
    exact ⟨fun _ => e, by rw [e]; exact zero_mem _⟩
  add_mem' := by
    intro Q₁ Q₂ h₁ h₂ b
    have e : (Q₁ + Q₂).coeff b = Q₁.coeff b + Q₂.coeff b := by simp
    refine ⟨fun h => by rw [e, (h₁ b).1 h, (h₂ b).1 h, add_zero], ?_⟩
    rw [e]
    exact add_mem (h₁ b).2 (h₂ b).2
  neg_mem' := by
    intro Q h b
    have e : (-Q).coeff b = -Q.coeff b := by simp
    refine ⟨fun hb => by rw [e, (h b).1 hb, neg_zero], ?_⟩
    rw [e]
    exact neg_mem (h b).2

variable {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialGrowthFiltration K R s H) (m g α : ℕ) (i₀ : Fin s)

theorem graded_filtration_mem (x : ℤ) (Q : GradedVanishingFiltration R s m) :
    Q ∈ graded_coordinate_subgroup (p := p) Φ m g α i₀ x ↔ filtered_coordinate_coefficients p K Φ g α i₀ x Q :=
  Iff.rfl

theorem constant_mem_graded_filtration (D : ℕ) (r : R) (hr : r ∈ Φ.F D) :
    (C r : GradedVanishingFiltration R s m) ∈ graded_coordinate_subgroup (p := p) Φ m g α i₀ D := by
  rw [graded_filtration_mem]
  intro b
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h
    rw [multiindex_coefficient_zero]
    exact ⟨fun h' => absurd h' (by omega), by simpa using hr⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

theorem variable_mem_filtration (v : Fin s × Fin m) :
    (X v : GradedVanishingFiltration R s m) ∈ graded_coordinate_subgroup (p := p) Φ m g α i₀
      ((α * ((v.2 : ℕ) + 1) - relative_degree_index g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
  rw [graded_filtration_mem]
  intro b
  rw [coeff_X']
  split_ifs with h
  · subst h
    have e : multiindex_coefficient_1 p g α i₀ ((α * ((v.2 : ℕ) + 1) - relative_degree_index g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        (Finsupp.single v 1) = 0 := by
      rw [multiindex_coefficient_single]
      ring
    rw [e]
    exact ⟨fun h' => absurd h' (lt_irrefl 0), by simpa using Φ.one⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

theorem monotone_filtration : Monotone (graded_coordinate_subgroup (p := p) Φ m g α i₀) := by
  intro x y hxy Q hQ
  rw [graded_filtration_mem] at hQ ⊢
  intro b
  have e := multiindex_coefficient_translate (p := p) g α i₀ x y b
  exact ⟨fun h => (hQ b).1 (by omega),
    Φ.mono (by omega : (multiindex_coefficient_1 p g α i₀ x b).toNat ≤ (multiindex_coefficient_1 p g α i₀ y b).toNat) (hQ b).2⟩

theorem mul_mem_filtration {x y : ℤ} {a b : GradedVanishingFiltration R s m} (ha : a ∈ graded_coordinate_subgroup (p := p) Φ m g α i₀ x)
    (hb : b ∈ graded_coordinate_subgroup (p := p) Φ m g α i₀ y) : a * b ∈ graded_coordinate_subgroup (p := p) Φ m g α i₀ (x + y) := by
  rw [graded_filtration_mem] at ha hb ⊢
  intro c
  rw [MvPolynomial.coeff_mul]
  have key : ∀ q : (Fin s × Fin m →₀ ℕ) × (Fin s × Fin m →₀ ℕ), q.1 + q.2 = c → (multiindex_coefficient_1 p g α i₀ (x + y) c < 0 → a.coeff q.1 * b.coeff q.2 = 0) ∧
      a.coeff q.1 * b.coeff q.2 ∈ Φ.F (multiindex_coefficient_1 p g α i₀ (x + y) c).toNat := by
    rintro ⟨c₁, c₂⟩ hq
    dsimp only at hq ⊢
    subst hq
    rw [multiindex_coefficient_add_1]
    by_cases h₁ : multiindex_coefficient_1 p g α i₀ x c₁ < 0
    · rw [(ha c₁).1 h₁, zero_mul]
      exact ⟨fun _ => rfl, zero_mem _⟩
    by_cases h₂ : multiindex_coefficient_1 p g α i₀ y c₂ < 0
    · rw [(hb c₂).1 h₂, mul_zero]
      exact ⟨fun _ => rfl, zero_mem _⟩
    refine ⟨fun h => absurd h (by omega), ?_⟩
    have e : (multiindex_coefficient_1 p g α i₀ x c₁ + multiindex_coefficient_1 p g α i₀ y c₂).toNat =
        (multiindex_coefficient_1 p g α i₀ x c₁).toNat + (multiindex_coefficient_1 p g α i₀ y c₂).toNat := by omega
    rw [e]
    exact Φ.mul (ha c₁).2 (hb c₂).2
  exact ⟨fun h => Finset.sum_eq_zero fun q hq => (key q (by simpa using hq)).1 h,
    Submodule.sum_mem _ fun q hq => (key q (by simpa using hq)).2⟩

def graded_ring_complexity : Mri_100 (GradedVanishingFiltration R s m) where
  F := graded_coordinate_subgroup (p := p) Φ m g α i₀
  one := by
    simpa using constant_mem_graded_filtration (p := p) Φ m g α i₀ 0 1 Φ.one
  mul := mul_mem_filtration (p := p) Φ m g α i₀

theorem coordinate_ring_filtration : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], polynomial_degree_condition_21 p K := by
  intro p _ K _ _ s H m g α R _ _ Φ i₀
  exact ⟨graded_ring_complexity (p := p) Φ m g α i₀, monotone_filtration (p := p) Φ m g α i₀, fun x Q => Iff.rfl,
    fun D r hr => constant_mem_graded_filtration (p := p) Φ m g α i₀ D r hr, fun v => variable_mem_filtration (p := p) Φ m g α i₀ v⟩

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
