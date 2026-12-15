module
public import P.JacobianSystem_M69832
public import P.ExistsSubstitutionDifference_M31310

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 Fintype
open scoped Nat

variable {g M : ℕ}

theorem WeightedGeneratorSizeBound.exists_factorial_multiple_mem_span {G : ℕ → ℕ} (hG : polynomial_growth_condition_2 G) {P : WeightedGenerators g M} {s : ℕ}
    (hP : WeightedGeneratorSizeBound P s) : ∃ f : Fin (G s) → MvPolynomial P.sta_100 ℤ,
      (∀ j, f j ∈ P.valuation_approximation_of_dedekind ∧ Bounded_1 (G s) (f j)) ∧
        ∀ F ∈ P.valuation_approximation_of_dedekind, ∃ a : ℕ, (G s)! ^ a • F ∈ Ideal.span (Set.range f) := by
  obtain ⟨τ, _, y, h, hcard, hι, hw⟩ := hP.sized
  have extended_function_family : (FinitelyIndexedField.mk (period_scalar_algebra g) τ y h).Inv_100 s fun l => period_fraction_map g (P.standard_monomial l) := by
    refine ⟨hcard, ?_, fun l => hw (Sum.inl l)⟩
    rw [Fintype.card_sum] at hι
    exact le_trans (Nat.le_add_right _ _) hι
  obtain ⟨f, hf, hlo_136⟩ := hG.2.2.1 (FinitelyIndexedField.mk (period_scalar_algebra g) τ y h) s P.sta_100 (fun l => period_fraction_map g (P.standard_monomial l)) extended_function_family
  have hcomp : ∀ F : MvPolynomial P.sta_100 ℤ,
      aeval (fun l => period_fraction_map g (P.standard_monomial l)) F = period_fraction_map g (aeval P.standard_monomial F) := by
    intro F
    exact (comp_aeval_apply P.standard_monomial (period_fraction_map g).toIntAlgHom F).symm
  have hrel : witt_constraint_polynomials (fun l => period_fraction_map g (P.standard_monomial l)) = P.valuation_approximation_of_dedekind := by
    ext F
    rw [RingHom.mem_ker, WeightedGenerators.valuation_approximation_of_dedekind, RingHom.mem_ker]
    rw [hcomp]
    exact map_eq_zero_iff _ (period_fraction_map g).injective
  rw [hrel] at hf hlo_136
  exact ⟨f, hf, hlo_136⟩

theorem derivation_rank_substitution {η : Type} (σ : Der_100 g 2 → Der_100 g M) :
    (characteristic_variable_polynomial (η := η) σ).totalDegree ≤ 4 ^ g := by
  unfold characteristic_variable_polynomial
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_of_eq ?_
  calc ∑ i : Der_100 g 2, (X (Sum.inl (σ i)) : MvPolynomial (Der_100 g M ⊕ η) ℤ).totalDegree
      = ∑ _i : Der_100 g 2, 1 := by simp [totalDegree_X]
    _ = 4 ^ g := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Der_100,
        Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
      norm_num

private theorem iterate_fourfold_lower_bound (n : ℕ) : 4 ^ n * (2 * n + 1) ≤ (n + 2) ^ (n + 2) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num
  · rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) n) (by nlinarith)

theorem card_pow_le_rank_bound {G : ℕ → ℕ} (hG : Num_100 G) {s : ℕ} (hs : g ≤ s) : 4 ^ g ≤ G s := by
  have h := iterate_fourfold_lower_bound s
  calc 4 ^ g ≤ 4 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    _ ≤ 4 ^ s * (2 * s + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ (s + 2) ^ (s + 2) := h
    _ ≤ G s := hG.2 s

theorem card_characteristic_maps_le {G : ℕ → ℕ} (hG : Num_100 G) {s : ℕ} (hs : g + M ≤ s) :
    card (Der_100 g 2 → Der_100 g M) ≤ G (G s) := by
  set B := G s
  have hB : (s + 2) ^ (s + 2) ≤ B := hG.2 s
  have hsB : s ≤ B := le_trans (le_trans (Nat.le_add_right s 2) (Nat.le_self_pow (by omega) _)) hB
  have he : 2 * g * 4 ^ g ≤ B + 2 := by
    have h1 : 2 * g * 4 ^ g ≤ 4 ^ s * (2 * s + 1) := by
      calc 2 * g * 4 ^ g ≤ (2 * s + 1) * 4 ^ s :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = 4 ^ s * (2 * s + 1) := mul_comm _ _
    have := iterate_fourfold_lower_bound s
    omega
  have hcard : card (Der_100 g 2 → Der_100 g M) = M ^ (2 * g * 4 ^ g) := by
    simp only [Der_100, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← mul_pow]
    rw [← pow_two, ← pow_mul, ← pow_mul]
    ring_nf
  rw [hcard]
  calc M ^ (2 * g * 4 ^ g) ≤ (B + 2) ^ (2 * g * 4 ^ g) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) he
    _ ≤ G B := hG.2 B

end w_arith.AbelianHeights_1.PolynomialRelations_11
