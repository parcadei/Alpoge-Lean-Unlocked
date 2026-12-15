module
public import P.AffineRatioCover_M31523

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix
open Fintype (card)

private theorem genus_bound_succ_growth (a k : ℕ) :
    a * submodule_dimension_bound_of_span a k ≤ submodule_dimension_bound_of_span a (k + 1) ∧ 2 * submodule_dimension_bound_of_span a k ≤ submodule_dimension_bound_of_span a (k + 1) := by
  unfold submodule_dimension_bound_of_span
  rw [pow_succ]
  constructor
  · calc a * (1000 * (a + 1)) ^ k ≤ (1000 * (a + 1)) * (1000 * (a + 1)) ^ k :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1000 * (a + 1)) ^ k * (1000 * (a + 1)) := mul_comm _ _
  · calc 2 * (1000 * (a + 1)) ^ k ≤ (1000 * (a + 1)) * (1000 * (a + 1)) ^ k :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1000 * (a + 1)) ^ k * (1000 * (a + 1)) := mul_comm _ _

private theorem projective_point_field_condition_mono_1 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X)
    (hb : b ≤ b') (h : w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.projective_point_field_condition X b P) : w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.projective_point_field_condition X b' P := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨h₁.trans hb, h₂.trans (Nat.pow_le_pow_right hX hb)⟩

private theorem arithmetic_scale_of_bound_le {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.ArithmeticScaleConditions a X L k) (hL : L ≤ L') (hc : L' + submodule_dimension_bound_of_span a k' ≤ L + submodule_dimension_bound_of_span a k) :
    𝒢.ArithmeticScaleConditions a X L' k' := by
  obtain ⟨hs, h_ne_zero_72, hX, hH⟩ := h
  refine ⟨hs, h_ne_zero_72.trans hL, hX, fun H h_loc_107 hHs => hH H h_loc_107 (projective_point_field_condition_mono_1 (by omega) ?_ hHs)⟩
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hc)

private theorem equivariant_domain_map_list (hR : absolute_value_integral_condition) {𝒢 : Germ ℚ} {a X L : ℕ} {κ : Type}
    {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (h_le_2285 : 𝒢.ArithmeticScaleConditions a X L 4) (wed_100 : 𝒢.IndependentTriple X L v) {f : 𝒢.K}
    (hf : 𝒢.EquivariantDomainMap X L f) :
    ∀ ℓ : List κ, ℓ.length ≤ a → 𝒢.EquivariantDomainMap X (L + ℓ.length * submodule_dimension_bound_of_span a 2) (iterated_derivation v ℓ f)
  | [], _ => by simpa [iterated_derivation] using hf
  | i :: ℓ, hlen => by
    have hlen' : ℓ.length + 1 ≤ a := by simpa using hlen
    have ih := equivariant_domain_map_list hR h_le_2285 wed_100 hf ℓ (by omega)
    have hX : 1 ≤ X := by have := h_le_2285.2.2.1; omega
    have h23 : a * submodule_dimension_bound_of_span a 2 ≤ submodule_dimension_bound_of_span a 3 ∧ 2 * submodule_dimension_bound_of_span a 2 ≤ submodule_dimension_bound_of_span a 3 := genus_bound_succ_growth a 2
    have neg_three_quarters_lt_im : a * submodule_dimension_bound_of_span a 3 ≤ submodule_dimension_bound_of_span a 4 ∧ 2 * submodule_dimension_bound_of_span a 3 ≤ submodule_dimension_bound_of_span a 4 := genus_bound_succ_growth a 3
    have hmul : (ℓ.length + 1) * submodule_dimension_bound_of_span a 2 ≤ a * submodule_dimension_bound_of_span a 2 := Nat.mul_le_mul_right _ hlen'
    rw [add_mul, one_mul] at hmul
    have hr : 𝒢.ArithmeticScaleConditions a X (L + ℓ.length * submodule_dimension_bound_of_span a 2) 2 :=
      arithmetic_scale_of_bound_le h_le_2285 (by omega) (by omega)
    have h_loc_17048 : ∀ k, 𝒢.EquivariantDomainMap X (L + ℓ.length * submodule_dimension_bound_of_span a 2) (v i (𝒢.T k)) := fun k =>
      (hR ℚ 𝒢 a X L).1 X _ _ hX le_rfl (by omega) (wed_100.2 i k)
    have h := (hR ℚ 𝒢 a X (L + ℓ.length * submodule_dimension_bound_of_span a 2)).2.2.2.2.2.1 _ (v i) hr ih h_loc_17048
    have e : L + (i :: ℓ).length * submodule_dimension_bound_of_span a 2 = L + ℓ.length * submodule_dimension_bound_of_span a 2 + submodule_dimension_bound_of_span a 2 := by
      simp only [List.length_cons, add_mul, one_mul, add_assoc]
    rw [e]
    exact h

theorem prime_independence_condition_6 : prime_linear_independence_of_integrality := by
  intro hR h_loc_3778 𝒢 a X L j κ ν _ _ v Ψ h_le_2285 hν hj wed_100 hΨ
  have hX : 1 ≤ X := by have := h_le_2285.2.2.1; omega
  have h23 : a * submodule_dimension_bound_of_span a 2 ≤ submodule_dimension_bound_of_span a 3 ∧ 2 * submodule_dimension_bound_of_span a 2 ≤ submodule_dimension_bound_of_span a 3 := genus_bound_succ_growth a 2
  have neg_three_quarters_lt_im : a * submodule_dimension_bound_of_span a 3 ≤ submodule_dimension_bound_of_span a 4 ∧ 2 * submodule_dimension_bound_of_span a 3 ≤ submodule_dimension_bound_of_span a 4 := genus_bound_succ_growth a 3
  have hreg : ∀ ℓ : List κ, ℓ.length ≤ j → ∀ l,
      𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 3) (iterated_derivation v ℓ (Ψ l)) := by
    intro ℓ hℓ l
    have hmul : ℓ.length * submodule_dimension_bound_of_span a 2 ≤ a * submodule_dimension_bound_of_span a 2 := Nat.mul_le_mul_right _ (hℓ.trans hj)
    exact (hR ℚ 𝒢 a X _).1 X _ _ hX le_rfl (by omega)
      (equivariant_domain_map_list hR h_le_2285 wed_100 (hΨ l) ℓ (by omega))
  refine ⟨hreg, ?_⟩
  have h_loc_696 : 𝒢.ArithmeticScaleConditions a X (L + submodule_dimension_bound_of_span a 3) 2 := arithmetic_scale_of_bound_le h_le_2285 (by omega) (by omega)
  classical
  let S : Set (List κ) := {ℓ | ℓ.length < j}
  let _ : Fintype S := (List.finite_length_lt κ j).fintype
  have hS : ∀ (s : S) l, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 3) (iterated_derivation v s.1 (Ψ l)) :=
    fun s l => hreg s.1 (le_of_lt s.2) l
  let g : S → ν → ℚ := fun s => 𝒢.z.val ∘ iterated_derivation v s.1 ∘ Ψ
  let M : Matrix S ν 𝒢.K := Matrix.of fun s l => iterated_derivation v s.1 (Ψ l)
  have h_loc_15796 : factorial_bound_absorption v Ψ j = Submodule.span 𝒢.K (Set.range M.row) := by
    unfold factorial_bound_absorption
    congr 1
    ext x
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨⟨ℓ, hℓ⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, s.2, rfl⟩
  have h_loc_22591 : 𝒢.rational_relation_space v Ψ j = Submodule.span ℚ (Set.range g) := by
    unfold Germ.rational_relation_space
    congr 1
    ext x
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨⟨ℓ, hℓ⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, s.2, rfl⟩
  have h_loc_9062 : (M.map 𝒢.z.val).row = g := rfl
  obtain ⟨τ, e, he, hlo_136, hli⟩ := exists_linearIndependent' ℚ g
  have : Finite τ := Finite.of_injective e he
  let _ : Fintype τ := Fintype.ofFinite τ
  let q := (Fintype.equivFin τ).symm
  refine ⟨card τ, fun i => (e (q i)).1, fun i => (e (q i)).2, ?_, hli.comp q q.injective, ?_⟩
  · let N : Matrix (Fin (card τ)) ν 𝒢.K := Matrix.of fun i l => iterated_derivation v (e (q i)).1 (Ψ l)
    have h_linIndep_3 : LinearIndependent ℚ (N.map 𝒢.z.val).row := hli.comp q q.injective
    have h_loc_13893 : N.rank = card τ := by
      rw [← (h_loc_3778 ℚ 𝒢 a X _ h_loc_696).1 _ _ N hν (fun i l => hS _ l), h_linIndep_3.rank_matrix,
        Fintype.card_fin]
    have h_loc_10811 : M.rank = card τ := by
      rw [← (h_loc_3778 ℚ 𝒢 a X _ h_loc_696).1 _ _ M hν (fun s l => hS s l),
        rank_eq_finrank_span_row, h_loc_9062, ← hlo_136, finrank_span_eq_card hli]
    have hle : Submodule.span 𝒢.K (Set.range N.row) ≤ Submodule.span 𝒢.K (Set.range M.row) := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨e (q i), rfl⟩
    change Submodule.span 𝒢.K (Set.range N.row) = factorial_bound_absorption v Ψ j
    rw [h_loc_15796]
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [← rank_eq_finrank_span_row, ← rank_eq_finrank_span_row, h_loc_13893, h_loc_10811]
  · rw [h_loc_22591, ← hlo_136]
    congr 1
    exact q.surjective.range_comp (g ∘ e)

end w_arith.V.number_field_polynomial_2
