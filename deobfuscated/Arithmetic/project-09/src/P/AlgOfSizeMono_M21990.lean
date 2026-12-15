module
public import P.DifferentialPointConfiguration_M63776
public import P.MemIffIsAlgebraic_M98464
public import P.PolynomialSizeSumLe_M91104

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open AbcStatement_1 MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.bombieri_lang_height_hypothesis
open Fintype (card)

private def extend_by_field_coordinates {E : FinitelyIndexedField} {γ : Type} (c : γ → E.K) (s : Finset E.τ) : γ ⊕ s → E.K :=
  Sum.elim c fun i => E.y i

private theorem lt_prime_power_window_2 {G : ℕ → ℕ} (hG : Num_100 G) (x : ℕ) : x < G x :=
  calc x < x + 2 := by omega
    _ ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G x := hG.2 x

private theorem linear_le_window_iterate {G : ℕ → ℕ} (hG : Num_100 G) (x : ℕ) : 2 * x + 2 ≤ G x :=
  calc 2 * x + 2 ≤ (x + 2) ^ 2 := by nlinarith
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G x := hG.2 x

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, hH, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right two_pos h)⟩, h3⟩

private theorem derivation_size_condition_of_subset_of_le {E : FinitelyIndexedField} {O : ValuationSubring E.K} {strict : Prop} {D : Derivation ℚ E.K E.K}
    {L L' : Set E.K} {g g' : ℕ} (h : derivation_size_condition E O strict D L g) (hL : L' ⊆ L) (hg : g' ≤ g) :
    derivation_size_condition E O strict D L' g' :=
  fun f hf hs => h f (hL hf) (alg_111 hg hs)

private theorem alg_of_size_of_siegel_family {E : FinitelyIndexedField} {g m : ℕ} {γ : Type} [Fintype γ] {c : γ → E.K} (hF : E.Inv_100 g c)
    (hm : 2 * g + 1 ≤ m) (s : Finset E.τ) (l : γ ⊕ s) : Alg_102 m E.y (extend_by_field_coordinates c s l) := by
  rcases l with i | ⟨j, -⟩
  · exact alg_111 (by omega) (hF.2.2 i)
  · exact alg_111 (by omega) (Pol_100.alg_size_arithmetic_closure.alg_of_size_coordinate_3 E.y j)

private theorem invariant_siegel_family_of_finset {E : FinitelyIndexedField} {g m : ℕ} {γ : Type} [Fintype γ] {c : γ → E.K} (hF : E.Inv_100 g c)
    (hm : 2 * g + 1 ≤ m) (s : Finset E.τ) : E.Inv_100 m (extend_by_field_coordinates c s) := by
  refine ⟨hF.1.trans (by omega), ?_, alg_of_size_of_siegel_family hF hm s⟩
  rw [Fintype.card_sum, Fintype.card_coe]
  have := hF.2.1
  have := hF.1
  have := Finset.card_le_univ s
  omega

private theorem invariant_siegel_family_insert {E : FinitelyIndexedField} {g m : ℕ} {γ : Type} [Fintype γ] {c : γ → E.K} (hF : E.Inv_100 g c)
    (hm : 2 * g + 1 ≤ m) [DecidableEq E.τ] {a : E.τ} {s : Finset E.τ} (ha : a ∉ s) :
    E.Inv_100 m (fun o : Option (γ ⊕ s) => o.elim (E.y a) (extend_by_field_coordinates c s)) := by
  refine ⟨hF.1.trans (by omega), ?_, ?_⟩
  · rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe]
    have := hF.2.1
    have := hF.1
    have h := Finset.card_le_univ (insert a s)
    rw [Finset.card_insert_of_notMem ha] at h
    omega
  · rintro (_ | l)
    · exact alg_111 (by omega) (Pol_100.alg_size_arithmetic_closure.alg_of_size_coordinate_3 E.y a)
    · exact alg_of_size_of_siegel_family hF hm s l

private theorem gen_le_gen_append {E : FinitelyIndexedField} {γ : Type} (c : γ → E.K) (s : Finset E.τ) :
    gen c ≤ gen (extend_by_field_coordinates c s) :=
  IntermediateField.adjoin_le_iff.2 fun _ ⟨i, hi⟩ =>
    IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, hi⟩

private theorem gen_append_empty_le {E : FinitelyIndexedField} {γ : Type} (c : γ → E.K) :
    gen (extend_by_field_coordinates c ∅) ≤ gen c := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i | ⟨j, hj⟩, rfl⟩
  · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  · exact absurd hj (Finset.notMem_empty j)

private theorem gen_insert_le_gen_option {E : FinitelyIndexedField} {γ : Type} (c : γ → E.K) [DecidableEq E.τ] (a : E.τ)
    (s : Finset E.τ) : gen (extend_by_field_coordinates c (insert a s)) ≤ gen (fun o : Option (γ ⊕ s) => o.elim (E.y a) (extend_by_field_coordinates c s)) := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i | ⟨j, hj⟩, rfl⟩
  · exact IntermediateField.subset_adjoin _ _ ⟨some (Sum.inl i), rfl⟩
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨some (Sum.inr ⟨j, hj⟩), rfl⟩

private theorem gen_insert_le_extension {E : FinitelyIndexedField} {γ : Type} (c : γ → E.K) [DecidableEq E.τ] {a : E.τ}
    {s : Finset E.τ} (ha : IsAlgebraic (gen (extend_by_field_coordinates c s)) (E.y a)) :
    gen (extend_by_field_coordinates c (insert a s)) ≤ intermediate_field_transform (gen (extend_by_field_coordinates c s)) := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i | ⟨j, hj⟩, rfl⟩
  · exact le_field_extension _ (IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩)
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact mem_iff_is_algebraic.2 ha
    · exact le_field_extension _ (IntermediateField.subset_adjoin _ _ ⟨Sum.inr ⟨j, hj⟩, rfl⟩)

private theorem is_algebraic_adjoin_of_alg_of_size {E : FinitelyIndexedField} {ι : Type} {w : ι → E.K} (hy : ∀ i, E.y i ∈ gen w) {g : ℕ}
    {f : E.K} (hf : Alg_102 g E.y f) : IsAlgebraic (gen w) f := by
  have h0 : IsAlgebraic (Algebra.adjoin ℚ (Set.range E.y)) f := by
    obtain ⟨H, h_ne_zero_173, -, hH⟩ := hf
    by_contra hna
    have hind : AlgebraicIndependent ℚ fun o : Option E.τ => o.elim f E.y :=
      AlgebraicIndependent.option_iff.2 ⟨E.indep, hna⟩
    have is_unit_of_matrix_base_change : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
      (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
    exact h_ne_zero_173 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using is_unit_of_matrix_base_change))
  have hle : Algebra.adjoin ℚ (Set.range E.y) ≤ (gen w).toSubalgebra :=
    Algebra.adjoin_le fun _ ⟨i, hi⟩ => hi ▸ hy i
  exact IsAlgebraic.tower_top_of_subalgebra_le hle h0

theorem absolute_value_restriction_2 : absolute_value_condition_of_theta_locus := by
  intro G G' blo_104 hA hS E _ O g γ _ c hq hF strict D hB
  classical
  have hG : Num_100 G := blo_104.1
  have hlt : ∀ x, x < G x := lt_prime_power_window_2 hG
  have key : ∀ s : Finset E.τ, ∀ ℓ, 2 * g + 1 ≤ ℓ → G^[2 * s.card] ℓ ≤ G' g →
      ∃ D₁ : Derivation ℚ E.K E.K, (∀ x ∈ gen c, D₁ x = D x) ∧
        derivation_size_condition E O strict D₁ (gen (extend_by_field_coordinates c s)) ℓ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro ℓ _ hℓ
      exact ⟨D, fun _ _ => rfl, derivation_size_condition_of_subset_of_le hB (gen_append_empty_le c) (by simpa using hℓ)⟩
    | insert a s ha ih =>
      intro ℓ h_arg_12652 hℓ
      have h1 : ℓ ≤ G ℓ := (hlt ℓ).le
      have h2 : G ℓ ≤ G (G ℓ) := (hlt _).le
      have h_le_4752 : G^[2 * s.card] (G (G ℓ)) ≤ G' g := by
        rw [Finset.card_insert_of_notMem ha, show 2 * (s.card + 1) = 2 * s.card + 1 + 1 by ring,
          Function.iterate_succ_apply, Function.iterate_succ_apply] at hℓ
        exact hℓ
      obtain ⟨D₁, h_le_6526, hB₁⟩ := ih (G (G ℓ)) (h_arg_12652.trans (h1.trans h2)) h_le_4752
      by_cases halg : IsAlgebraic (gen (extend_by_field_coordinates c s)) (E.y a)
      · refine ⟨D₁, h_le_6526, ?_⟩
        have hC := hA E O ℓ _ (extend_by_field_coordinates c s) hq (invariant_siegel_family_of_finset hF h_arg_12652 s) strict D₁ (derivation_size_condition_of_subset_of_le hB₁ le_rfl h2)
        exact derivation_size_condition_of_subset_of_le hC (fun x hx => mem_iff_is_algebraic.1 (gen_insert_le_extension c halg hx)) le_rfl
      · have hC := hA E O (G ℓ) _ (extend_by_field_coordinates c s) hq (invariant_siegel_family_of_finset hF (h_arg_12652.trans h1) s) strict D₁ hB₁
        obtain ⟨D₂, h_loc_679, hB₂⟩ := hS E O ℓ (γ ⊕ s) (fun o => o.elim (E.y a) (extend_by_field_coordinates c s))
          (invariant_siegel_family_insert hF h_arg_12652 ha) halg strict D₁ hC
        exact ⟨D₂, fun x hx => (h_loc_679 x (gen_le_gen_append c s hx)).trans (h_le_6526 x hx),
          derivation_size_condition_of_subset_of_le hB₂ (gen_insert_le_gen_option c a s) le_rfl⟩
  have hmono : Monotone fun n => G^[n] g := hG.1.monotone_iterate_of_le_map (hlt g).le
  have hn : card E.τ ≤ g := hF.1
  have hfin : G^[2 * (Finset.univ : Finset E.τ).card] (G (2 * g + 1)) ≤ G' g := by
    rw [Finset.card_univ, ← Function.iterate_succ_apply]
    calc G^[(2 * card E.τ).succ] (2 * g + 1) ≤ G^[(2 * card E.τ).succ] (G g) :=
          (hG.1.iterate _) (by have := linear_le_window_iterate hG g; omega)
      _ = G^[2 * card E.τ + 2] g := (Function.iterate_succ_apply _ _ _).symm
      _ ≤ G^[G^[99] g] g := hmono (by
          have h_loc_21002 : G^[1] g ≤ G^[99] g := hmono (by norm_num)
          have := linear_le_window_iterate hG g
          simp only [Function.iterate_one] at h_loc_21002
          omega)
      _ = jump_1 G g := rfl
      _ ≤ G' g := by simpa using blo_104.2 g
  obtain ⟨D₁, h_le_6526, hB₁⟩ := key Finset.univ (G (2 * g + 1)) (hlt _).le hfin
  have hC := hA E O (2 * g + 1) _ (extend_by_field_coordinates c Finset.univ) hq (invariant_siegel_family_of_finset hF le_rfl _) strict D₁ hB₁
  refine ⟨D₁, h_le_6526, fun f _ hf => hC f ?_ (alg_111 (by omega) hf)⟩
  exact is_algebraic_adjoin_of_alg_of_size
    (fun i => IntermediateField.subset_adjoin _ _ ⟨Sum.inr ⟨i, Finset.mem_univ i⟩, rfl⟩) hf

end w_arith.V.EffectiveHeightBounds.HeightTransfer_1
