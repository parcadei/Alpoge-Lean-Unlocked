module
public import P.RationalEvalOfProjectiveValuation_M45519
public import P.ExceptionalSingleton_M20375
public import P.EffectiveFormBoundMono_M78351
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.polynomial_bound_of_field_lift
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (M : ℕ) :
    M ≤ G M ∧ 2 * M + 1 ≤ G M ∧ (M + 1) ^ (M + 1) ≤ G M := by
  have h2 : (M + 2) ^ 2 ≤ (M + 2) ^ (M + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (M + 1) ^ (M + 1) ≤ (M + 2) ^ (M + 2) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have differential_eq := hG.2 M
  refine ⟨?_, ?_, h3.trans differential_eq⟩ <;> nlinarith

private theorem bounded_algebraic_size_of_exceptional {E : Type} [CommRing E] {M : ℕ} {w : E}
    (h : Exceptional_1 M fun _ : Unit => w) : Alg_102 M (fun i : Empty => i.elim) w := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (fun _ : Unit => (none : Option Empty)) := fun _ _ _ => rfl
  refine ⟨rename (fun _ => none) H, fun h0 => hH (rename_injective _ hinj (by rw [h0, map_zero])),
    hb.rename _, ?_⟩
  rw [aeval_rename]
  exact hz

theorem exceptional_polynomial_ratio {G : ℕ → ℕ} (hG : Num_100 G) (hT : GrowthDualityHypotheses G) {E : Type} [Field E] [CharZero E]
    {P : Type} (W : P → E) {M : ℕ} (hW : ∀ i, Exceptional_1 M fun _ : Unit => W i)
    {A B : MvPolynomial P ℤ}
    (hA : Bounded_1 M A) (hB : Bounded_1 M B) (hB0 : aeval W B ≠ 0) :
    Exceptional_1 (G^[2] M) fun _ : Unit => aeval W A / aeval W B := by
  let B₀ : FinitelyIndexedField := @FinitelyIndexedField.mk E _ _ Empty _ (fun i => i.elim) algebraicIndependent_empty_type
  have hx : Alg_102 (G M) B₀.y (aeval W A / aeval W B) :=
    (hT.1.2.1 B₀ M P).1 W _ (fun i => bounded_algebraic_size_of_exceptional (hW i))
      ⟨A, B, hA, hB, hB0, by field_simp⟩
  exact (lifted_polynomial_growth.exceptional_singleton hx).mono
    ((polynomial_presentation_property G hG).2.2.2.1 1 2 M M (by norm_num) le_rfl)

private def homogenize_at {A : Type} [CommRing A] {r : ℕ} (o : Fin (r + 1)) (N : ℕ)
    (q : MvPolynomial (Fin (r + 1)) A) : MvPolynomial (Fin (r + 1)) A :=
  ∑ j ∈ Finset.range (q.totalDegree + 1), X o ^ (N - j) * homogeneousComponent j q

private theorem homogenize_at_is_homogeneous {A : Type} [CommRing A] {r : ℕ} (o : Fin (r + 1))
    {N : ℕ} {q : MvPolynomial (Fin (r + 1)) A} (hN : q.totalDegree ≤ N) :
    (homogenize_at o N q).IsHomogeneous N := by
  apply IsHomogeneous.sum
  intro j hj
  have h_le_4657 : j ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hN
  have := ((isHomogeneous_X A o).pow (N - j)).mul (homogeneousComponent_isHomogeneous j q)
  rwa [one_mul, Nat.sub_add_cancel h_le_4657] at this

private theorem aeval_map_homogenize_at_one {A E R : Type} [CommRing A] [CommRing E] [CommRing R]
    [Algebra E R] {r : ℕ} (φ : A →+* E) (o : Fin (r + 1)) (N : ℕ) (q : MvPolynomial (Fin (r + 1)) A)
    (x : Fin (r + 1) → R) (hx : x o = 1) :
    aeval x (map φ (homogenize_at o N q)) = aeval x (map φ q) := by
  conv_rhs => rw [← sum_homogeneousComponent q]
  simp [homogenize_at, map_sum, hx]

private theorem homogeneous_shift_coeff_alternative {A : Type} [CommRing A] {r : ℕ} (o : Fin (r + 1)) (N : ℕ)
    (q : MvPolynomial (Fin (r + 1)) A) (α : Fin (r + 1) →₀ ℕ) (j : ℕ) :
    (X o ^ (N - j) * homogeneousComponent j q).coeff α = 0 ∨
      ∃ β, (X o ^ (N - j) * homogeneousComponent j q).coeff α = q.coeff β := by
  classical
  rw [X_pow_eq_monomial, coeff_monomial_mul', coeff_homogeneousComponent]
  split_ifs
  · exact Or.inr ⟨_, one_mul _⟩
  · exact Or.inl (mul_zero _)
  · exact Or.inl rfl

private theorem bounded_homogenization_coeff {P : Type} {r : ℕ} (o : Fin (r + 1)) (N : ℕ) {M : ℕ}
    {q : MvPolynomial (Fin (r + 1)) (MvPolynomial P ℤ)} (hq : ∀ β, Bounded_1 M (q.coeff β))
    (α : Fin (r + 1) →₀ ℕ) :
    Bounded_1 (M + (q.totalDegree + 1)) ((homogenize_at o N q).coeff α) := by
  rw [homogenize_at, coeff_sum]
  have h := Bounded_1.pol_100 (g := M) (Finset.range (q.totalDegree + 1))
    (fun j => (X o ^ (N - j) * homogeneousComponent j q).coeff α) fun j _ => by
      rcases homogeneous_shift_coeff_alternative o N q α j with h | ⟨β, h⟩
      · rw [h]; exact bounded_zero_1 M
      · rw [h]; exact hq β
  rwa [Finset.card_range] at h

private theorem total_degree_sum_equiv_le {σ τ : Type} {g : ℕ} {R : MvPolynomial (σ ⊕ τ) ℤ}
    (hR : Bounded_1 g R) :
    (sumAlgEquiv ℤ σ τ R).totalDegree ≤ g := by
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨n, hn⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hm)
  rw [Pol_100.PolynomialDescent_2.coeff_coeff_sum_alg_equiv] at hn
  refine le_trans ?_ ((le_totalDegree (mem_support_iff.mpr hn)).trans hR.1)
  rw [Pol_100.PolynomialDescent_2.sum_elim_total_degree]
  exact Nat.le_add_right _ _

private theorem card_support_le_of_homogeneous {E : Type} [CommRing E] {r N : ℕ} {f : MvPolynomial (Fin (r + 1)) E}
    (hf : f.IsHomogeneous N) : f.support.card ≤ (N + 1) ^ (r + 1) := by
  classical
  have hsub : f.support ⊆ (Finset.univ : Finset (Fin (r + 1) → Fin (N + 1))).image
      fun v => Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ) := by
    intro α hα
    refine Finset.mem_image.mpr ⟨fun i => ⟨α i, Nat.lt_succ_of_le ?_⟩, Finset.mem_univ _, ?_⟩
    · exact (monomial_le_degreeOf i hα).trans
        ((degreeOf_le_totalDegree f i).trans hf.totalDegree_le)
    · ext i; simp
  calc f.support.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = (N + 1) ^ (r + 1) := by simp

theorem exceptional_polynomial_substitution_bound {G : ℕ → ℕ} (hG : Num_100 G) (hT : GrowthDualityHypotheses G) {E : Type} [Field E]
    [CharZero E] {r : ℕ} {P : Type} (W : P → E) {M : ℕ}
    (hW : ∀ i, Exceptional_1 M fun _ : Unit => W i)
    (U : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ P) ℤ) (hU : ∀ l, Bounded_1 M (U l))
    (hr : r + 1 ≤ M)
    {filtered_power_submodule : MvPolynomial P ℤ} (h_loc_8730 : Bounded_1 M filtered_power_submodule) (hμ : aeval W filtered_power_submodule ≠ 0) (o : Fin (r + 1)) :
    ∃ (N : ℕ) (f : Fin (r + 1) → MvPolynomial (Fin (r + 1)) E) (V : Finset E),
      bounded_exceptional_finset (G^[3] M) V ∧
      (∀ l α, (f l).coeff α ∈ V) ∧ (∀ l, (f l).IsHomogeneous N) ∧
      ∀ (R : Type) [CommRing R] [Algebra E R] (x : Fin (r + 1) → R), x o = 1 → ∀ l,
        aeval x (f l) = algebraMap E R (aeval W filtered_power_submodule)⁻¹ *
          aeval (Sum.elim x fun i => algebraMap E R (W i)) (U l) := by
  classical
  obtain ⟨h_loc_5358, h_arg_8502, h_loc_16650⟩ := prime_power_window_bounds_1 hG M
  have h_le_7145 : G M ≤ G^[3] M := (polynomial_presentation_property G hG).2.2.2.1 1 3 M M (by norm_num) le_rfl
  have h_le_3407 : ∀ l, (sumAlgEquiv ℤ (Fin (r + 1)) P (U l)).totalDegree ≤ M := fun l =>
    total_degree_sum_equiv_le (hU l)
  obtain ⟨f, hfd⟩ : ∃ f : Fin (r + 1) → MvPolynomial (Fin (r + 1)) E, ∀ l, f l = C (aeval W filtered_power_submodule)⁻¹ *
      map (aeval (R := ℤ) W : MvPolynomial P ℤ →+* E)
        (homogenize_at o M (sumAlgEquiv ℤ (Fin (r + 1)) P (U l))) :=
    ⟨_, fun _ => rfl⟩
  have hf : ∀ l, (f l).IsHomogeneous M := fun l => by
    rw [hfd]; exact ((homogenize_at_is_homogeneous o (h_le_3407 l)).map _).C_mul _
  have hcoeff : ∀ l α, Exceptional_1 (G^[3] M) fun _ : Unit => (f l).coeff α := by
    intro l α
    have hb : Bounded_1 (G M) ((homogenize_at o M (sumAlgEquiv ℤ (Fin (r + 1)) P (U l))).coeff α) :=
      (bounded_homogenization_coeff o M
        (fun β => Pol_100.PolynomialDescent_2.bounded_sum_equiv_coeff_2 (hU l) β) α).mono
        (by have := h_le_3407 l; omega)
    have wed_100 : (f l).coeff α =
        aeval W ((homogenize_at o M (sumAlgEquiv ℤ (Fin (r + 1)) P (U l))).coeff α) /
          aeval W filtered_power_submodule := by
      rw [hfd, coeff_C_mul, coeff_map, inv_mul_eq_div]
      rfl
    rw [wed_100]
    exact exceptional_polynomial_ratio hG hT W (fun i => (hW i).mono h_loc_5358) hb (h_loc_8730.mono h_loc_5358) hμ
  refine ⟨M, f, insert 0 (Finset.univ.biUnion fun l => (f l).support.image fun α => (f l).coeff α),
    ⟨?_, ?_⟩, ?_, hf, ?_⟩
  · have ten_101 : (r + 1) * (M + 1) ^ (r + 1) + 1 ≤ (M + 1) ^ (M + 1) := by
      have h1 : 1 ≤ (M + 1) ^ M := Nat.one_le_pow _ _ (Nat.succ_pos M)
      have h2 : (M + 1) ^ (r + 1) ≤ (M + 1) ^ M := Nat.pow_le_pow_right (Nat.succ_pos M) hr
      calc (r + 1) * (M + 1) ^ (r + 1) + 1 ≤ M * (M + 1) ^ M + (M + 1) ^ M :=
            Nat.add_le_add (Nat.mul_le_mul hr h2) h1
        _ = (M + 1) ^ (M + 1) := by ring
    calc _ ≤ (Finset.univ.biUnion fun l => (f l).support.image fun α => (f l).coeff α).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (∑ l : Fin (r + 1), ((f l).support.image fun α => (f l).coeff α).card) + 1 := by
          gcongr; exact Finset.card_biUnion_le
      _ ≤ (∑ _l : Fin (r + 1), (M + 1) ^ (r + 1)) + 1 := by
          gcongr with l; exact Finset.card_image_le.trans (card_support_le_of_homogeneous (hf l))
      _ = (r + 1) * (M + 1) ^ (r + 1) + 1 := by simp
      _ ≤ G^[3] M := ten_101.trans (h_loc_16650.trans h_le_7145)
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · have h1 : 1 ≤ G^[3] M :=
        (Nat.lt_of_le_of_lt (Nat.zero_le M) ((polynomial_presentation_property G hG).1 M)).trans_le h_le_7145
      exact ⟨X (), X_ne_zero (), (degree_coeff_bound_variable ()).mono h1, by simp⟩
    · obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp hl
      exact hcoeff l α
  · intro l α
    by_cases hα : α ∈ (f l).support
    · exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hα⟩)
    · rw [notMem_support_iff.mp hα]
      exact Finset.mem_insert_self _ _
  · intro R _ _ x hx l
    rw [hfd, map_mul, aeval_C, aeval_map_homogenize_at_one _ o M _ x hx,
      Pol_100.PolynomialDescent_2.aeval_sum_alg_equiv_1]
    rfl

end Corollaries_1.LogCotangent_1.polynomial_bound_of_field_lift
