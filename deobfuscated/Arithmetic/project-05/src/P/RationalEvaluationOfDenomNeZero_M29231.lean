module
public import P.RationalEvalOfProjectiveValuation_M27743

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.uniform_bombieri_lang_height_bound

open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1

theorem rational_evaluation_of_denom_ne_zero (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K)
    (T : Fin P.n → Fin (P.M + 1)) (hT : AlgebraicIndependent ℚ (P.x ∘ T))
    (q : MvPolynomial (Fin (P.M + 1)) ℤ) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ)
    (hq : aeval P.x q ≠ 0) (hp : ∀ i, aeval P.x q * f i = aeval P.x (p i)) (e : ℕ) :
    ∃ U : P.CoordinateSubalgebra f, ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ),
      (∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), finrank ℚ F = d →
        Specialises_1 P.x y → ¬ Exceptional_1 e (y ∘ T) → logHeight (fun i => aeval y (p i)) / d ≤
          m * P.projective_height_1 y + (k + ε) * (logHeight y / d) + err (Real.log |(discr F : ℝ)|)) →
      P.coordinate_approximation_condition_1 m k U d ε err := by
  classical
  obtain ⟨U, h_mem_2319, hU⟩ := exists_coordinate_subalgebra P f T hT e hq
  refine ⟨U, fun d ε err H F _ _ hd φ => ?_⟩
  let g : Fin (P.M + 1) → U.A := fun i => ⟨P.x i, U.coordinate_mem_linear_filtration i⟩
  have com_102 (r : MvPolynomial (Fin (P.M + 1)) ℤ) : ((aeval g r : U.A) : P.K) = aeval P.x r := by
    simpa [g] using
      DFunLike.congr_fun (comp_aeval g (U.A.val : U.A →ₐ[ℚ] P.K).toRingHom.toIntAlgHom) r
  have hφ (r : MvPolynomial (Fin (P.M + 1)) ℤ) : aeval (fun i => φ (g i)) r = φ (aeval g r) := by
    simpa using (DFunLike.congr_fun (comp_aeval g (φ : U.A →+* F).toIntAlgHom) r).symm
  have aeval_smul_of_homogeneous_2 : (fun i => aeval (fun j => φ (g j)) (p i)) =
      φ ⟨aeval P.x q, h_mem_2319⟩ • fun i => φ ⟨f i, U.coeff_mem_ring i⟩ := by
    funext i
    rw [hφ, Pi.smul_apply, smul_eq_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [com_102, ← hp]
    rfl
  have hy := H F (fun j => φ (g j)) hd (point_specialization_of_base_change P U φ) (hU F φ).2
  rwa [aeval_smul_of_homogeneous_2, logHeight_smul_eq_logHeight _ (hU F φ).1] at hy

end w_arith.NumberFieldProjectiveHeights.uniform_bombieri_lang_height_bound
