module
public import P.Sized_M66245

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V.ParametricPolynomialPresentation
open Fintype (card)

namespace lifted_place_bound

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hb, he⟩

theorem is_algebraic_adjoin_of_alg_of_size {τ K : Type} [Field K] [CharZero K] {y : τ → K} {x : K} {g : ℕ}
    (hy : AlgebraicIndependent ℚ y) (hx : Alg_102 g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, he⟩ := hx
  by_contra hT
  have hi : AlgebraicIndependent ℚ fun o : Option τ => o.elim x y :=
    AlgebraicIndependent.option_iff.mpr ⟨hy, hT⟩
  have hz : aeval (fun o : Option τ => o.elim x y) (map (algebraMap ℤ ℚ) H) = 0 := by
    rw [aeval_map_algebraMap]
    exact he
  exact hH (map_injective _ (algebraMap ℤ ℚ).injective_int (by
    rw [algebraicIndependent_iff.mp hi _ hz, map_zero]))

theorem transcendence_basis_of_bounded_algebraicity {τ ι K : Type} [Field K] [CharZero K] {y : τ → K} {b : ι → K} {g : ℕ}
    (hy : AlgebraicIndependent ℚ y) (hb : IsTranscendenceBasis ℚ b) (hbs : ∀ i, Alg_102 g y (b i)) :
    IsTranscendenceBasis ℚ y := by
  rw [hy.isTranscendenceBasis_iff_isAlgebraic, hb.isAlgebraic_iff]
  exact fun i => is_algebraic_adjoin_of_alg_of_size hy (hbs i)

theorem point_growth_bound {G : ℕ → ℕ} (hD : Pol_100.pol_104 G) (E : FinitelyIndexedField) {ι : Type} [Fintype ι] {b : ι → E.K}
    (hb : IsTranscendenceBasis ℚ b) {g : ℕ} {t : E.K} (hτ : card E.τ ≤ g) (hι : card ι + 1 ≤ g)
    (ht : Alg_102 g E.y t) (hbs : ∀ i, Alg_102 g E.y (b i)) : Alg_102 (G g) b t := by
  refine hD E g (Option ι) (fun o => o.elim t b) ⟨hτ, by simpa using hι, ?_⟩ ?_
  · rintro (_ | i)
    exacts [ht, hbs i]
  · intro hi
    have := hb.isAlgebraic
    exact (AlgebraicIndependent.option_iff.mp hi).2 (Algebra.IsAlgebraic.isAlgebraic t)

theorem exists_filtered_section_pair (X : FieldWithFinitelyGeneratedSubfield) {γ : Type} [Fintype γ] (c : γ → X.K) (hc : X.κ = gen c) :
    ∃ (m : ℕ) (j : Fin m → γ), m ≤ card γ ∧ IsTranscendenceBasis ℚ (Sum.elim X.T (c ∘ j)) := by
  have hmem : ∀ k, c k ∈ X.κ := fun k => hc ▸ IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩
  let f : γ → X.κ := fun k => ⟨c k, hmem k⟩
  have szp_100 : ∀ z : X.κ, z ∈ IntermediateField.adjoin ℚ (Set.range f) := by
    intro z
    have is_unit_of_matrix_base_change : (IntermediateField.adjoin ℚ (Set.range f)).map X.κ.val = gen c := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    have hz : (z : X.K) ∈ (IntermediateField.adjoin ℚ (Set.range f)).map X.κ.val := by
      rw [is_unit_of_matrix_base_change, ← hc]
      exact z.2
    obtain ⟨u, hu, he⟩ := (IntermediateField.mem_map _).mp hz
    rwa [show u = z from Subtype.ext he] at hu
  have : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range f)) X.κ :=
    ⟨fun z => isAlgebraic_algebraMap (⟨z, szp_100 z⟩ : IntermediateField.adjoin ℚ (Set.range f))⟩
  have := IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  obtain ⟨t, polynomial_criterion_of_level_bounds, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range f)
  choose j₀ degree_budget using fun z : t => polynomial_criterion_of_level_bounds z.2
  have hinj : Function.Injective j₀ := fun a a' h => Subtype.ext (by rw [← degree_budget a, ← degree_budget a', h])
  have : Finite t := Finite.of_injective j₀ hinj
  let e := Finite.equivFin t
  refine ⟨Nat.card t, j₀ ∘ e.symm, ?_, ?_⟩
  · rw [← Fintype.card_fin (Nat.card t)]
    exact Fintype.card_le_of_injective _ (hinj.comp e.symm.injective)
  · have hb := (ht.comp_equiv e.symm).sumElim_comp X.basis
    convert hb using 2
    funext k
    simp only [Function.comp_apply, IntermediateField.algebraMap_apply]
    rw [← degree_budget (e.symm k)]

end lifted_place_bound

open lifted_place_bound in
theorem lifted_place_bound_holds : lifted_place_bound := by
  intro G G' hGG' hL g X τ γ ι _ _ _ y c w D hS h_loc_1476 h_loc_10976 x hx
  obtain ⟨h_mem_1466, -, hlo_138, -, -, -, -, h_loc_4808, -⟩ := hL
  obtain ⟨hG, hG'⟩ := hGG'
  have h_le_7551 : ∀ n, n + 1 ≤ G n := fun n => by
    have := Nat.le_self_pow (by omega : n + 2 ≠ 0) (n + 2)
    have := hG.2 n
    omega
  obtain ⟨m, j, hm, hb⟩ := exists_filtered_section_pair X c hS.base
  have hcard := hS.card_le
  let E₀ : FinitelyIndexedField := { K := X.K, τ := τ, y := y, indep := hS.indep }
  let E₁ : FinitelyIndexedField := { K := X.K, τ := Fin X.s ⊕ Fin m, y := Sum.elim X.T (c ∘ j), indep := hb.1 }
  have hc₁ : card E₁.τ = X.s + m := by simp [E₁]
  have h₁ := h_le_7551 g
  have h₂ := h_le_7551 (G g)
  have h₃ := h_le_7551 (G (G g))
  have hbs : ∀ i, Alg_102 g y (E₁.y i) := by
    rintro (i | k)
    exacts [hS.size.2.2 i, hS.size.1 (j k)]
  have hy : ∀ i, Alg_102 (G g) y (y i) := fun i => (h_mem_1466 E₀ g x x hx hx).2.2.2.2.1 i
  have up : ∀ t, Alg_102 (G g) y t → Alg_102 (G (G g)) E₁.y t := fun t ht =>
    point_growth_bound hlo_138 E₀ hb (by change card τ ≤ G g; omega) (by simp; omega) ht
      fun i => alg_111 (by omega) (hbs i)
  have hne_103 : Alg_102 (G (G (G g))) E₁.y (D x) := by
    refine h_loc_4808 E₁ (G (G g)) D x ⟨by omega, by omega, ?_⟩ (up x (alg_111 (by omega) hx))
    rintro (i | k)
    exacts [up _ (alg_111 (by omega) (h_loc_10976 i)), up _ (alg_111 (by omega) (h_loc_1476 (j k)))]
  have h_mem_824 : IsTranscendenceBasis ℚ y := transcendence_basis_of_bounded_algebraicity hS.indep hb hbs
  have hlo_120 : Alg_102 (G (G (G (G g)))) y (D x) :=
    point_growth_bound hlo_138 E₁ h_mem_824 (by omega) (by omega) hne_103 fun i => alg_111 (by omega) (up _ (hy i))
  refine alg_111 ?_ hlo_120
  have local_valuation_transfer_of_variable_family : id ≤ G := fun n => by have := h_le_7551 n; simp only [id]; omega
  have h_loc_8702 := Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 95 (G^[4] g)
  rw [id, ← Function.iterate_add_apply] at h_loc_8702
  exact h_loc_8702.trans (hG' g)

end w_arith.V.EffectiveForm_1.Field
