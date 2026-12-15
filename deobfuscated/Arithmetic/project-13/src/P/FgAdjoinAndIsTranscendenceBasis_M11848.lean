import P.VanishingOfOppositeLinearForms_M23309

section

noncomputable section
namespace w_arith.translated_modular_norm
open MvPolynomial NumberField
open Ari_102.Pri_101.PrimeSupport_2 (ex exp_div_mem_ball)

section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

def SymplecticLieConditions (f : MvPolynomial σ ℤ) (n : ℕ) : Prop := (∃ s, f = monomial s 1) ∧ f.totalDegree ≤ n
def has_normalized_inverse_data (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop := f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

theorem symplectic_lie_one : SymplecticLieConditions (1 : MvPolynomial σ ℤ) 0 := ⟨⟨0, by simp⟩, by simp⟩
theorem SymplecticLieConditions.mono (hf : SymplecticLieConditions f n) (h : n ≤ n') : SymplecticLieConditions f n' := ⟨hf.1, hf.2.trans h⟩
theorem SymplecticLieConditions.mul (hf : SymplecticLieConditions f n) (hg : SymplecticLieConditions g n') : SymplecticLieConditions (f * g) (n + n') := by
  refine ⟨?_, (totalDegree_mul _ _).trans (add_le_add hf.2 hg.2)⟩
  obtain ⟨s, rfl⟩ := hf.1
  obtain ⟨s', rfl⟩ := hg.1
  exact ⟨s + s', by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
theorem SymplecticLieConditions.pow (hf : SymplecticLieConditions f n) (e : ℕ) : SymplecticLieConditions (f ^ e) (e * n) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact symplectic_lie_one
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
theorem SymplecticLieConditions.norm_sq_mul_pow_le_sum_of_squares (hf : SymplecticLieConditions f n) (h : n ≤ n') : has_normalized_inverse_data f n' 1 := by
  classical
  refine ⟨hf.2.trans h, fun a => ?_⟩
  obtain ⟨s, rfl⟩ := hf.1
  rw [coeff_monomial]
  split_ifs <;> simp
theorem has_normalized_inverse_data.fg_adjoin_and_is_transcendence_basis (hf : has_normalized_inverse_data f n c) (hg : has_normalized_inverse_data g n c') : has_normalized_inverse_data (f - g) n (c + c') := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hf.1 hg.1), fun a => ?_⟩
  rw [MvPolynomial.coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))
theorem has_normalized_inverse_data.mono (hf : has_normalized_inverse_data f n c) (h : c ≤ c') : has_normalized_inverse_data f n c' := ⟨hf.1, fun a => (hf.2 a).trans h⟩
end Poly

section Field
variable {F : Type} [Field F] [NumberField F]

theorem integer_invariant_nonneg (x : 𝓞 F) : 0 ≤ lie_hom_of_commutator x := Real.log_nonneg (le_max_left _ _)
theorem arithmetic_product_nonneg (x : ℤ) : 0 ≤ derivation_finset_prod x := Real.log_nonneg (le_max_left _ _)

theorem abs_norm_le_house_pow (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤
    house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem norm_height_le_finrank_mul (x : 𝓞 F) : derivation_finset_prod (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * lie_hom_of_commutator x := by
  unfold derivation_finset_prod lie_hom_of_commutator
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity)
      (max_le (one_le_pow₀ (le_max_left _ _)) ((abs_norm_le_house_pow x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

end Field

end w_arith.translated_modular_norm
