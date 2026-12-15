module
public import P.WeightedPolynomialHom_M51505

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace modular_span_stable_1

noncomputable def modular_pullback (γ : SL(2, ℤ)) : (ℍ × ℂ → ℂ) →ₐ[ℂ] (ℍ × ℂ → ℂ) where
  toFun := jacobi_slash_action γ
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem weighted_polynomial_hom_slash (γ : SL(2, ℤ)) (k : ℕ) (f : ℍ → ℂ) :
    jacobi_slash_action γ (weighted_polynomial_hom k f) = weighted_polynomial_hom k (f ∣[(k : ℤ)] γ) := by
  funext x
  have hd : denom γ x.1 ≠ 0 := denom_ne_zero _ _
  simp only [jacobi_slash_action, weighted_polynomial_hom, ModularForm.SL_slash_apply, _root_.zpow_neg, zpow_natCast, div_pow,
    ← ModularGroup.denom_apply]
  field_simp

theorem weighted_polynomial_hom_add (k : ℕ) (f f' : ℍ → ℂ) : weighted_polynomial_hom k (f + f') = weighted_polynomial_hom k f + weighted_polynomial_hom k f' := by
  funext x; simp [weighted_polynomial_hom, mul_add]

theorem weighted_polynomial_hom_smul (k : ℕ) (c : ℂ) (f : ℍ → ℂ) : weighted_polynomial_hom k (c • f) = c • weighted_polynomial_hom k f := by
  funext x; simp [weighted_polynomial_hom]; ring

theorem weighted_polynomial_mem_of_span {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (i : ι) {f : ℍ → ℂ}
    (hf : f ∈ Submodule.span ℂ {f : ℍ → ℂ | ∃ j, k j = k i ∧ f = g j}) :
    weighted_polynomial_hom (k i) f ∈ weighted_modular_subalgebra k g := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j, hj, rfl⟩ := hf
    rw [← hj]
    exact Algebra.subset_adjoin ⟨Sum.inl j, rfl⟩
  | zero =>
    have h0 : weighted_polynomial_hom (k i) 0 = 0 := by funext x; simp [weighted_polynomial_hom]
    rw [h0]; exact zero_mem _
  | add f f' _ _ hf hf' => rw [weighted_polynomial_hom_add]; exact add_mem hf hf'
  | smul c f _ hf => rw [weighted_polynomial_hom_smul]; exact Subalgebra.smul_mem _ hf c

theorem eisenstein_four_slash_invariant (γ : SL(2, ℤ)) : (ModularForm.E₄ : ℍ → ℂ) ∣[((4 : ℕ) : ℤ)] γ = ModularForm.E₄ := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn ModularForm.E₄ _ ⟨γ, rfl⟩

theorem eisenstein_six_slash_invariant (γ : SL(2, ℤ)) : (ModularForm.E₆ : ℍ → ℂ) ∣[((6 : ℕ) : ℤ)] γ = ModularForm.E₆ := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn ModularForm.E₆ _ ⟨γ, rfl⟩

theorem modular_form_slash_of_mem_gamma {N : ℕ} {k : ℕ} (f : ModularForm (Gamma N) k) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma N) :
    (f : ℍ → ℂ) ∣[(k : ℤ)] γ = f := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)

end modular_span_stable_1

open modular_span_stable_1 in
theorem modular_span_stable : modular_span_stable_1 := by
  intro N ι _ k g _ hlo_136 F hF γ
  set A := weighted_modular_subalgebra k (fun i => g i)
  have hgen : ∀ j, jacobi_slash_action γ (augmented_weighted_family k (fun i => g i) j) ∈ A ∧
      (γ ∈ Gamma N → jacobi_slash_action γ (augmented_weighted_family k (fun i => g i) j) = augmented_weighted_family k (fun i => g i) j) := by
    rintro (i | j)
    · simp only [augmented_weighted_family, Sum.elim_inl, weighted_polynomial_hom_slash]
      exact ⟨weighted_polynomial_mem_of_span k _ i (hlo_136 i γ), fun hγ => by rw [modular_form_slash_of_mem_gamma _ hγ]⟩
    · fin_cases j
      · have h : augmented_weighted_family k (fun i => g i) (.inr 0) = weighted_polynomial_hom 4 ModularForm.E₄ := rfl
        simp only [Fin.zero_eta, h]
        rw [weighted_polynomial_hom_slash, eisenstein_four_slash_invariant]
        exact ⟨Algebra.subset_adjoin ⟨.inr 0, h⟩, fun _ => rfl⟩
      · have h : augmented_weighted_family k (fun i => g i) (.inr 1) = weighted_polynomial_hom 6 ModularForm.E₆ := rfl
        simp only [Fin.mk_one, h]
        rw [weighted_polynomial_hom_slash, eisenstein_six_slash_invariant]
        exact ⟨Algebra.subset_adjoin ⟨.inr 1, h⟩, fun _ => rfl⟩
  refine ⟨?_, fun hγ => ?_⟩
  · have hle : A ≤ A.comap (modular_pullback γ) := Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact (hgen j).1)
    exact hle hF
  · have hle : A ≤ AlgHom.equalizer (modular_pullback γ) (AlgHom.id ℂ _) :=
      Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact (hgen j).2 hγ)
    exact hle hF

end w_arith.Variants_1.is_surjective_mod_prime
