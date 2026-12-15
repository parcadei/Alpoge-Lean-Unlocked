module
public import P.Sized_M66245

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open Set

private theorem alg_111 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem add_two_le_majorant_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private theorem is_algebraic_adjoin_of_alg_of_size {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : K} (hx : Alg_102 g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (range y)) x := by
  obtain ⟨H, hH, -, hz⟩ := hx
  by_contra h
  have hi := (hy.option_iff_transcendental x).2 h
  refine hH (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_)
  refine hi ?_
  rw [map_zero, map_zero, ← hz]
  exact MvPolynomial.aeval_map_algebraMap ℚ _ H

private theorem algebraic_size_bound_1 {G : ℕ → ℕ} (hlo_138 : Pol_100.pol_104 G)
    (E : FinitelyIndexedField) {σ : Type} [Fintype σ] {y' : σ → E.K} (hy' : IsTranscendenceBasis ℚ y') {g : ℕ}
    (hτ : Fintype.card E.τ ≤ g) (hσ : Fintype.card σ + 1 ≤ g) (hs : ∀ k, Alg_102 g E.y (y' k))
    {x : E.K} (hx : Alg_102 g E.y x) : Alg_102 (G g) y' x := by
  refine hlo_138 E g (Option σ) (fun o => o.elim x y') ⟨hτ, by simpa using hσ, ?_⟩ ?_
  · rintro (_ | k)
    exacts [hx, hs k]
  · rw [hy'.1.option_iff_transcendental]
    exact fun h => h (hy'.isAlgebraic.isAlgebraic x)

private theorem is_algebraic_over_adjoin_coordinates {g : ℕ} {X : FieldWithFinitelyGeneratedSubfield} {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : Sized_1 g X y c w) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (range (Sum.elim c X.T))) X.K := by
  refine ⟨fun a => ?_⟩
  rw [← IntermediateField.isAlgebraic_adjoin_iff]
  have hle : (Algebra.adjoin X.κ (range X.T)).restrictScalars ℚ ≤
      (gen (Sum.elim c X.T)).toSubalgebra := by
    intro b hb
    replace hb : b ∈ Algebra.adjoin X.κ (range X.T) := hb
    change b ∈ gen (Sum.elim c X.T)
    induction hb using Algebra.adjoin_induction with
    | mem b hb =>
      obtain ⟨i, rfl⟩ := hb
      exact IntermediateField.subset_adjoin _ _ ⟨.inr i, rfl⟩
    | algebraMap r =>
      have hr : (r : X.K) ∈ gen c := hS.base ▸ r.2
      exact IntermediateField.adjoin.mono ℚ (range c) (range (Sum.elim c X.T))
        (fun _ ⟨j, hj⟩ => ⟨.inl j, hj⟩) hr
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂
  exact (X.basis.isAlgebraic.isAlgebraic a).tower_top_of_subalgebra_le hle

theorem lifted_place_bound_holds : lifted_place_bound := by
  classical
  intro G G' hG hL g X τ γ ι _ _ _ y c w D hS h_loc_1476 h_loc_10976 x hx
  obtain ⟨hAdd, -, hlo_138, -, -, -, -, h_loc_4808, -⟩ := hL
  have := is_algebraic_over_adjoin_coordinates hS
  obtain ⟨t, polynomial_criterion_of_level_bounds, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (range (Sum.elim c X.T))
  have : Fintype t := ((finite_range _).subset polynomial_criterion_of_level_bounds).fintype
  let E : FinitelyIndexedField := { K := X.K, τ := τ, y := y, indep := hS.indep }
  let E' : FinitelyIndexedField := { K := X.K, τ := t, y := Subtype.val, indep := ht.1 }
  have ht' : IsTranscendenceBasis ℚ E'.y := ht
  have hsize : ∀ k : E'.τ, Alg_102 g y (E'.y k) ∧ Alg_102 g y (D (E'.y k)) := by
    rintro ⟨_, hk⟩
    obtain ⟨j | i, rfl⟩ := polynomial_criterion_of_level_bounds hk
    exacts [⟨hS.size.1 j, h_loc_1476 j⟩, ⟨hS.size.2.2 i, h_loc_10976 i⟩]
  have hy : IsTranscendenceBasis ℚ E.y := hS.indep.isTranscendenceBasis_iff_isAlgebraic.2 <|
    (ht'.isAlgebraic_iff (S := Algebra.adjoin ℚ (range y))).2 fun k =>
      is_algebraic_adjoin_of_alg_of_size hS.indep (hsize k).1
  have hct : Fintype.card E'.τ ≤ g := by
    have := Fintype.card_le_of_injective (fun k : E'.τ => (polynomial_criterion_of_level_bounds k.2).choose) fun k l h =>
      Subtype.ext ((polynomial_criterion_of_level_bounds k.2).choose_spec.symm.trans
        ((congrArg (Sum.elim c X.T) h).trans (polynomial_criterion_of_level_bounds l.2).choose_spec))
    have := hS.card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at *
    omega
  have hτ : Fintype.card E.τ ≤ g := by have := hS.card_le; exact (by omega : Fintype.card τ ≤ g)
  have h₀ := add_two_le_majorant_1 hG.1 g
  have h₁ := add_two_le_majorant_1 hG.1 (G g)
  have h₂ := add_two_le_majorant_1 hG.1 (G (G g))
  have h₃ := add_two_le_majorant_1 hG.1 (G (G (G g)))
  have hbasis : ∀ {u}, Alg_102 (G g) y u → Alg_102 (G (G g)) E'.y u := fun hu =>
    algebraic_size_bound_1 hlo_138 E ht' (by omega) (by omega)
      (fun k => alg_111 (by omega) (hsize k).1) hu
  have hne_103 : Alg_102 (G (G (G g))) E'.y (D x) :=
    h_loc_4808 E' (G (G g)) D x
      ⟨by omega, by omega, fun k => hbasis (alg_111 (by omega) (hsize k).2)⟩
      (hbasis (alg_111 (by omega) hx))
  refine alg_111 ?_ (algebraic_size_bound_1 hlo_138 E' hy (by omega) (by omega)
    (fun i => alg_111 (by omega) (hbasis ((hAdd E g x x hx hx).2.2.2.2.1 i))) hne_103)
  exact (hG.1.1.monotone_iterate_of_le_map (by omega) (by norm_num : 4 ≤ 99)).trans (hG.2 g)

end w_arith.V.EffectiveForm_1.Field
