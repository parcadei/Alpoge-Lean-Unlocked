module
public import P.Specialise_M96793
public import P.LeSizeParameter_M94570
import P.FgAdjoinAndIsTranscendenceBasis_M56140
import P.AdjoinEqTopOfConsecutiveOrders_M71365

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1 EffectiveForm_1.PolynomialVariables_1

section OneVariable

private lemma aeval_unique_alg_equiv_1 {A : Type} [CommRing A] [Algebra ℤ A] (a : A)
    (Q : MvPolynomial Unit ℤ) :
    Polynomial.aeval a (uniqueAlgEquiv ℤ Unit Q) = aeval (fun _ => a) Q := by
  rw [Polynomial.aeval_def, MvPolynomial.aeval_def, eval₂_const_uniqueAlgEquiv]

private lemma derivative_unique_alg_equiv (Q : MvPolynomial Unit ℤ) :
    Polynomial.derivative (uniqueAlgEquiv ℤ Unit Q) = uniqueAlgEquiv ℤ Unit (pderiv () Q) := by
  have hX : uniqueAlgEquiv ℤ Unit (X ()) = Polynomial.X := by simp
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.derivative_add, hp, hq, map_add, map_add]
  | mul_X p u hp =>
    cases u
    rw [map_mul, Polynomial.derivative_mul, hp, hX, Polynomial.derivative_X, pderiv_mul,
      pderiv_X_self, map_add, map_mul, map_mul, hX, map_one]

end OneVariable

theorem exists_normalized_family_simple_root {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ}
    {h_arg_4678 : Type} [Fintype h_arg_4678] {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousMatrixFamily ρ}
    (hD : effective_coset_condition_1 g θ ρ ω) (F : Type) [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_ne_208 : z o = 1) :
    ∃ (ρ₀ : Option (Fin (r + 1)) → MvPolynomial (Option (Fin (r + 1))) ℤ) (P : Polynomial ℤ),
      w_arith.V.EffectiveForm_1.polynomial_coordinate_family_condition ((Finset.univ.erase o).map ⟨some, Option.some_injective _⟩) ρ₀
        (fun i => i.elim (algebraMap k F θ) z) ∧
      (∀ i, w_arith.V.EffectiveForm_1.Bounded_1 (EffectiveForm_1.local_reconstruction_weight g) (ρ₀ i)) ∧ ρ₀ (some o) = X (some o) - 1 ∧
      ρ₀ none = Polynomial.aeval (X none) P ∧
      (P.map (Int.castRingHom k)).derivative.eval θ ≠ 0 := by
  obtain ⟨μ, hμ0, h_loc_15469, h_arg_11062⟩ := hD.specialization_of_nonzero_coeff
  obtain ⟨H, ⟨⟩, h_loc_24104, h0, h1⟩ :=
    h_loc_15469.exists_auxiliary_of_eval_zero hμ0 h_arg_11062 (g' := EffectiveForm_1.local_reconstruction_weight g) (by unfold EffectiveForm_1.local_reconstruction_weight; nlinarith)
  set x : Option (Fin (r + 1)) → F := fun i => i.elim (algebraMap k F θ) z
  set T : Finset (Option (Fin (r + 1))) := (Finset.univ.erase o).map ⟨some, Option.some_injective _⟩
    with hT
  let ρ₀ : Option (Fin (r + 1)) → MvPolynomial (Option (Fin (r + 1))) ℤ :=
    fun i => i.elim (rename (fun _ : Unit => none) H) fun l => if l = o then X (some o) - 1 else 0
  have h_loc_9471 : ρ₀ (some o) = X (some o) - 1 := by simp [ρ₀]
  have h_loc_24594 : ρ₀ none = rename (fun _ : Unit => none) H := rfl
  have h_le_4595 : none ∉ T := by simp [hT]
  have h_loc_23778 : ∀ l, some l ∈ T ↔ l ≠ o := fun l => by simp [hT]
  have h_le_4905 : ∀ Q : MvPolynomial Unit ℤ, aeval x (rename (fun _ : Unit => none) Q) =
      algebraMap k F (aeval (fun _ : Unit => θ) Q) := fun Q => by
    rw [aeval_rename, ← aeval_algebraMap_apply]
    rfl
  refine ⟨ρ₀, uniqueAlgEquiv ℤ Unit H, ⟨fun i hi => ?_, fun v wed_100 exists_det_difference_representation => ?_⟩, fun i => ?_, h_loc_9471,
    ?_, ?_⟩
  · rcases i with _ | l
    · rw [h_loc_24594, h_le_4905, h0, map_zero]
    · change aeval x (if l = o then X (some o) - 1 else 0) = 0
      split_ifs with hl
      · rw [map_sub, aeval_X, map_one]
        change z o - 1 = 0
        rw [h_ne_208, sub_self]
      · exact map_zero _
  · have key : ∀ i ∉ T, directional_derivative_eval x v (ρ₀ i) = 0 := exists_det_difference_representation
    have hvo : v (some o) = 0 := by
      have h := key (some o) fun h => (h_loc_23778 o).mp h rfl
      rwa [h_loc_9471, directional_derivative_sub, directional_derivative_variable, directional_derivative_one_1, sub_zero] at h
    have h_loc_21870 : v none = 0 := by
      have h := key none h_le_4595
      rw [h_loc_24594, directional_derivative_rename_unit, h_le_4905] at h
      exact (mul_eq_zero.mp h).resolve_right ((map_ne_zero _).mpr h1)
    funext i
    rcases i with _ | l
    · exact h_loc_21870
    · by_cases hl : l = o
      · rw [hl]
        exact hvo
      · exact wed_100 _ ((h_loc_23778 l).mpr hl)
  · have hg2 : 2 ≤ EffectiveForm_1.local_reconstruction_weight g :=
      (by omega : 2 ≤ g + 2).trans (Nat.le_self_pow two_ne_zero _)
    rcases i with _ | l
    · rw [h_loc_24594]
      exact h_loc_24104.rename _
    · change w_arith.V.EffectiveForm_1.Bounded_1 (EffectiveForm_1.local_reconstruction_weight g) (if l = o then X (some o) - 1 else 0)
      split_ifs
      · exact ((degree_coeff_bound_variable _).fg_adjoin_and_is_transcendence_basis (bounded_of_variable_or_constant 1)).mono hg2
      · exact bounded_zero_1 _
  · rw [h_loc_24594, aeval_unique_alg_equiv_1, rename_eq_aeval]
    rfl
  · rw [Polynomial.derivative_map, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def,
      derivative_unique_alg_equiv, aeval_unique_alg_equiv_1]
    exact h1

end Corollaries_1.GeneratedCotangent_1
