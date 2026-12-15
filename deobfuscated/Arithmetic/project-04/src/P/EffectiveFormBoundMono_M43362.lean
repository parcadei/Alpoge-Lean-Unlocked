import P.PolynomialRelationCondition_M67927
import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644

noncomputable section

namespace w_arith.HeightTransfer_1

open MvPolynomial NumberField V.EffectiveForm_1

section
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

theorem effective_form_bound_mono (h : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P := (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

theorem degree_coeff_bound_variable (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) := (bombieri_lang_height_conjecture_holds_1 σ Unit 1 1 0 0).2.2.1 i

theorem bounded_of_variable_or_constant : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  simpa using (bombieri_lang_height_conjecture_holds_1 σ Unit g 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])

theorem mv_polynomial_mul_bounded_add (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ Unit g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_pow_1 (hP : Bounded_1 g P) (k : ℕ) : Bounded_1 (k * g) (P ^ k) :=
  (bombieri_lang_height_conjecture_holds_1 σ Unit g g P 0).2.2.2.2.2.2.2.1 hP k

theorem bounded_rename_of_le {τ : Type} (hP : Bounded_1 g P) (f : σ → τ) : Bounded_1 g (rename f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem exceptional_mono_1 {R : Type} [CommRing R] {t : σ → R} (h : g ≤ g') : Exceptional_1 g t → Exceptional_1 g' t :=
  Exists.imp fun _ p => ⟨p.1, effective_form_bound_mono h p.2.1, p.2.2⟩

theorem alg_111 {R : Type} [CommRing R] {t : σ → R} {a : R} (h : g ≤ g') : Alg_102 g t a → Alg_102 g' t a :=
  exceptional_mono_1 h

end

variable {M r N g g' : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ}
  {p : Fin N → MvPolynomial (Fin (M + 1)) ℤ}

theorem Data_1.pow (h : Data_1 g B e p) (j : ℕ) (hg : g ≤ g') (hj : j * g ≤ g') : Data_1 g' B e fun i => p i ^ j :=
  ⟨h.1.trans hg, fun l => ⟨(h.2.1 l).1, effective_form_bound_mono hg (h.2.1 l).2⟩, fun i => effective_form_bound_mono hj (bounded_pow_1 (h.2.2 i) j)⟩

theorem count_add_log_discr_nonneg {F : Type} [Field F] [NumberField F] (y : Fin (M + 1) → F) :
    0 ≤ count_1 B e y + Real.log |(discr F : ℝ)| :=
  add_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)

theorem log_height_aeval_pow {F : Type} [Field F] [NumberField F] (y : Fin (M + 1) → F) (j : ℕ) :
    Height.logHeight (fun i => aeval y (p i ^ j)) = j * Height.logHeight fun i => aeval y (p i) := by
  rw [← Height.logHeight_pow]
  congr 1
  funext i
  simp

namespace EquivariantResidueModel

variable (X : EquivariantResidueModel M)

abbrev reconstruction_field : FinitelyIndexedField := ⟨X.K, Fin X.n, X.x ∘ X.T, X.basis.1⟩

theorem independent_germ_family_bound : X.n ≤ M + 1 := by simpa using Fintype.card_le_of_injective _ X.basis.1.injective.of_comp

theorem parameter_coordinate_ne_zero (i : Fin X.n) : X.x (X.T i) ≠ 0 := X.basis.1.ne_zero i

theorem growth_factor_eq_inv_prod : X.hilbert_growth_and_card_bound (X.x ∘ X.T) = (∏ i, X.x (X.T i))⁻¹ := by
  rw [hilbert_growth_and_card_bound, ← Finset.prod_inv_distrib, ← Matrix.det_diagonal]
  congr 1
  ext i j
  by_cases h : i = j
  · simp [X.dual, h]
  · simp [X.dual, h, Ne.symm h]

variable {X}

theorem Pol_100.mono (h : X.Pol_100 g) (hg : g ≤ g') : X.Pol_100 g' := fun b => alg_111 hg (h b)

theorem Wei_100.pow {m k : ℕ} {f : X.K} (h : X.Wei_100 B m k f) (j : ℕ) :
    X.Wei_100 B (m * j) (k * j) (f ^ j) := fun O b a c d => (h O b a c d).imp fun u hu =>
  ⟨hu.1, by rw [pow_mul, pow_mul, ← mul_pow, ← div_pow]; exact pow_mem hu.2.1 j, hu.2.2⟩

end EquivariantResidueModel

end w_arith.HeightTransfer_1
