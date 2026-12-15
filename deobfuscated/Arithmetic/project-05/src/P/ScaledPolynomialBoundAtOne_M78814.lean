import P.UniformBoundOfPolynomialHeight_M57928
import P.CoeffHeightEqFinrankMul_M81979
import P.FieldPolynomialValueEqAeval_M09483

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.number_field_polynomial_height_condition_3
open NumberField Height MvPolynomial Module AmpleCotangent_1

private lemma height_le_mul_of_reciprocal_bound {m n : ℕ} {h R : ℝ} (hm : 0 < m) (hmn : 2 * m ≤ n) (h0 : 0 ≤ h)
    (hb : ((1 : ℕ) / m - 1 / (n + 1) : ℝ) * h ≤ R) : h ≤ n * R := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (2 * m : ℝ) ≤ n := by exact_mod_cast hmn
  have hn : (0 : ℝ) < n := by linarith
  have hs : 1 / (n : ℝ) ≤ 1 / m - 1 / (n + 1) := by
    rw [div_sub_div _ _ hm'.ne' (by positivity), div_le_div_iff₀ hn (by positivity)]
    nlinarith
  have hR : h / n ≤ R := by
    refine le_trans ?_ hb
    rw [Nat.cast_one, div_eq_mul_one_div h, mul_comm h]
    exact mul_le_mul_of_nonneg_right hs h0
  rw [div_le_iff₀ hn] at hR
  linarith

private lemma height_bound_nonneg {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] {ι σ : Type} [Finite ι] (ρ : ι → MvPolynomial σ k) {ι' σ' : Type} [Finite ι']
    (τ : ι' → MvPolynomial σ' k)
    (c a b e : ℕ) :
    0 ≤ (a : ℝ) * (finrank k F * (witt_homogeneous_certificate.coeffHeight_1 ρ + c * witt_homogeneous_certificate.coeffHeight_1 τ) + finrank ℚ F) +
      b * Real.log |(discr F : ℝ)| + e := by
  have h1 : 0 ≤ witt_homogeneous_certificate.coeffHeight_1 ρ := logHeight_nonneg _
  have h2 : 0 ≤ witt_homogeneous_certificate.coeffHeight_1 τ := logHeight_nonneg _
  have hd : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have h3 : 0 ≤ witt_homogeneous_certificate.coeffHeight_1 ρ + c * witt_homogeneous_certificate.coeffHeight_1 τ := by positivity
  positivity

theorem scaled_polynomial_bound_at_one {evaluation_at_injective_places : Prop} {𝒟 : Set ℕ} {A : ℕ → ℕ} {B C : ℕ → ℕ → ℕ}
    (h : witt_homogeneous_certificate.evaluation_bound_condition evaluation_at_injective_places 𝒟 A B C) :
    degree_family_bound 1 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟 := by
  intro n r k ι _ _ _ ρ g s hs hι hr hρ hmn F _ _ _ z hD hz hg
  rcases eq_or_ne z 0 with rfl | z0
  · rw [logHeight_zero]
    exact height_bound_nonneg ρ (fun p : Fin s.N × Fin (r + 1) => s.σ p.1 p.2) 1 _ _ _
  have hb := h n ι (Fin (r + 1)) F ∅ (fun i => map (algebraMap k F) (ρ i)) (empty_coset_polynomial_family s F) z hD
    (Or.inr rfl) hι (by simpa using hr)
    (fun i => (hρ i).imp fun δ hδ => ⟨hδ.1, hδ.2.map _⟩) (show s.m ≤ n by omega)
    (show s.M + s.m ≤ n by omega) (show 1 ≤ n by omega) (by simp)
    (fun i => by rw [eval_map, ← aeval_def]; exact hz i) (homogeneous_gluing_of_aeval s hs z z0 hz hg)
  have hσ : witt_homogeneous_certificate.coeffHeight_1 (empty_coset_polynomial_family s F).σ =
      finrank k F * witt_homogeneous_certificate.coeffHeight_1 (fun p : Fin s.N × Fin (r + 1) => s.σ p.1 p.2) :=
    coeff_height_eq_finrank_mul (fun p : Fin s.N × Fin (r + 1) => s.σ p.1 p.2)
  have hp : witt_homogeneous_certificate.affine_ratio_height (fun _ => ()) (∅ : Set (Fin (r + 1))) z = 0 := by
    simp [witt_homogeneous_certificate.affine_ratio_height]
  rw [hp, hσ, coeff_height_eq_finrank_mul] at hb
  have := height_le_mul_of_reciprocal_bound s.pos (by omega) (logHeight_nonneg z) hb
  convert this using 1
  push_cast
  ring

theorem scaled_polynomial_bound_at_zero {evaluation_at_injective_places : Prop} {𝒟 : Set ℕ} {A : ℕ → ℕ} {B C : ℕ → ℕ → ℕ}
    (h : NumberFieldTower_5.derivation_scalar_integrality evaluation_at_injective_places 𝒟 A B C) :
    degree_family_bound 0 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟 := by
  intro n r k ι _ _ _ ρ g s hs hι hr hρ hmn F _ _ _ z hD hz hg
  rcases eq_or_ne z 0 with rfl | z0
  · rw [logHeight_zero]
    exact height_bound_nonneg ρ (fun p : Fin s.N × Fin (r + 1) => s.σ p.1 p.2) 0 _ _ _
  have hb := h n ι (Fin (r + 1)) F ∅ (fun i => map (algebraMap k F) (ρ i)) (empty_coset_polynomial_family s F) z hD
    (Or.inr rfl) hι (by simpa using hr)
    (fun i => (hρ i).imp fun δ hδ => ⟨hδ.1, hδ.2.map _⟩) (show s.m ≤ n by omega)
    (show s.M + s.m ≤ n by omega) (show 1 ≤ n by omega) (polynomial_condition_base_change_1 s F) (by simp)
    (fun i => by rw [eval_map, ← aeval_def]; exact hz i) (homogeneous_gluing_of_aeval s hs z z0 hz hg)
  have hp : witt_homogeneous_certificate.affine_ratio_height (fun _ => ()) (∅ : Set (Fin (r + 1))) z = 0 := by
    simp [witt_homogeneous_certificate.affine_ratio_height]
  rw [hp, coeff_height_eq_finrank_mul] at hb
  have := height_le_mul_of_reciprocal_bound s.pos (by omega) (logHeight_nonneg z) hb
  convert this using 1
  push_cast
  ring

end w_arith.NumberFieldProjectiveHeights.number_field_polynomial_height_condition_3
