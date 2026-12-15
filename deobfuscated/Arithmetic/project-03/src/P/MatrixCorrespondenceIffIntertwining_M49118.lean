import P.ComplexUniformization_M01729
import P.Core_M98206

namespace NumberFieldEmbeddings_1

open Matrix finite_place_sum.ControlledFiberMap CategoryTheory

section
open int_106 PairedCoreHypotheses ComplexArithmetic.K AlgebraicGeometry

variable {K : Equ_100} {A B : Abe_100 K} {e : Alg_100 →+* ℂ} {U : A.X.left.Opens} {U' : B.X.left.Opens}
  {t : Fin (dim A) → Γ(A.X.left, U)} {t' : Fin (dim B) → Γ(B.X.left, U')}
  {u : (Fin (dim A) → ℂ) →+ BoundedCoefficientFamily A e} {u' : (Fin (dim B) → ℂ) →+ BoundedCoefficientFamily B e}

theorem lefschetz_map_apply {φ : TranslatedThresholdFamily A →+ TranslatedThresholdFamily B} (h : CommutingLefschetzData φ) (x : AbelianUniformizationCondition (U := U) t u)
    (x' : AbelianUniformizationCondition (U := U') t' u') : ∃ T : Matrix _ _ ℂ, ∀ z, maximal_valuation_difference.ext h e rfl rfl (u z) = u' (T *ᵥ z) :=
  let ⟨_, k⟩ := finite_place_sum.ThetaLevelHypotheses.abelian_variety_embedding_compatibility h ⟨U, t, fun σ => finite_geometric_result _ _ _ _ _ σ _ x⟩
    ⟨U', t', fun σ => finite_geometric_result _ _ _ _ _ σ _ x'⟩
  ⟨_, k e _ _ rfl rfl u u' x x'⟩

theorem abelian_exponential_compatibility {V} {s : Fin (dim A) → _} {v : _ →+ BoundedCoefficientFamily A e} (x : AbelianUniformizationCondition (U := U) t u)
    (y : AbelianUniformizationCondition (U := V) s v) : ∃ T : Matrix _ _ ℂ, ∀ z, u z = v (T *ᵥ z) := by
  refine (lefschetz_map_apply (commuting_lefschetz_data_id A) x y).imp fun T h z => Eq.trans (WittCoordinateLift.ext ?_) (h z)
  have : maximal_valuation_difference.derivation_compatibility_of_realizations (commuting_lefschetz_data_id A) = Limits.pullback.fst _ _ := maximal_valuation_difference.algebraic_over_generated_field_1
    ((maximal_valuation_difference.lefschetz_map_comp_structure _).trans Limits.pullback.condition.symm) fun P => (maximal_valuation_difference.derivation_compatibility_natural _ P).trans (maximal_valuation_difference.pullback_lift_fst _ _ _).symm
  change _ = maximal_valuation_difference.valuation_bound_of_derivation_stability e rfl (u z) ≫ maximal_valuation_difference.derivation_compatibility_of_realizations (commuting_lefschetz_data_id A)
  rw [this, maximal_valuation_difference.pullback_lift_fst]

theorem abelian_uniformization_criterion [NumberField K] (x : AbelianUniformizationCondition (U := U) t u) (x' : AbelianUniformizationCondition (U := U') t' u')
    {T : Matrix (Fin (dim B)) (Fin (dim A)) ℂ} (k : ∀ z, u z = 0 → u' (T *ᵥ z) = 0) : ∃ φ : TranslatedThresholdFamily A →+ TranslatedThresholdFamily B,
      CommutingLefschetzData φ ∧ ∀ P z, WittCoordinateLift.map A e rfl P = u z → WittCoordinateLift.map B e rfl (φ P) = u' (T *ᵥ z) := by
  obtain ⟨ε, hε⟩ := finite_place_sum.K.exists_algebraic_lift_ex e
  obtain ⟨_, _, X, _, b⟩ := torsion_uniformization A hε rfl
  obtain ⟨_, _, Y, _, b'⟩ := torsion_uniformization B hε rfl
  obtain ⟨j, r, -⟩ := b.ana_103
  obtain ⟨j', r', -⟩ := b'.ana_103
  obtain ⟨_, _, v, N, y, -, hj⟩ := r.exp
  obtain ⟨_, _, v', N', y', N₀, hj'⟩ := r'.exp
  obtain ⟨J, blo_104⟩ := abelian_exponential_compatibility y x
  obtain ⟨J', hJ'⟩ := abelian_exponential_compatibility x' y'
  obtain ⟨f, hf⟩ : ∃ f : BoundedCoefficientFamily A e →+ BoundedCoefficientFamily B e, ∀ z, f (u z) = u' (T *ᵥ z) :=
    ⟨_, u.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv x.surj)
      ⟨u'.comp T.mulVecLin.toAddMonoidHom, k⟩⟩
  obtain ⟨φ, a, c⟩ := is_algebraic_of_mul_le_span_pow f fun σ s => r.map_sub_sum_zsmul r' Y.dyadic_quadratic_valuation_bound (N := N'⁻¹ * (J' * (T * (J * N)))) (fun a a' q => by
    rw [hj, blo_104, hf, hJ', hj', q, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      mul_nonsing_inv_cancel_left _ _ (Ne.isUnit N₀), Matrix.mul_assoc, Matrix.mul_assoc]) s
  exact ⟨φ, a, fun P z h => by rw [c, h, hf]⟩

theorem eq_of_agree_on_torsion {φ ψ : TranslatedThresholdFamily A →+ TranslatedThresholdFamily B} (h : CommutingLefschetzData φ) (k : CommutingLefschetzData ψ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = ψ P) : φ = ψ :=
  add_neg_eq_zero.1 (algebraic_of_adjoin_empty (h.add k.exi_106) fun P p => add_neg_eq_zero.2 (z P p))

end

open Eff_100

variable {g : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {P P' : Matrix (Fin g) κ ℂ} {j j' : Matrix κ κ ℝ}

omit [DecidableEq κ] in
private theorem complex_cast_mul_vec_2 (M : Matrix κ κ ℝ) (x : κ → ℝ) :
    (M.map ((↑) : ℝ → ℂ) *ᵥ fun i => (x i : ℂ)) = fun i => ((M *ᵥ x) i : ℂ) := by
  funext i
  simp [mulVec, dotProduct]

theorem matrix_correspondence_iff_intertwining (p : FlatGradedFrame P j) (p' : FlatGradedFrame P' j') {a : Matrix κ κ ℤ} :
    matrix_correspondence j j' a ↔ ∃ T : Matrix (Fin g) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  have cast : a.map ((↑) : ℤ → ℂ) = (a.map ((↑) : ℤ → ℝ)).map Complex.ofReal := by
    ext
    simp
  have mul : ∀ M N : Matrix κ κ ℝ, (M * N).map ((↑) : ℝ → ℂ) = M.map Complex.ofReal * N.map Complex.ofReal := fun M N =>
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [matrix_correspondence, cast]
  generalize a.map ((↑) : ℤ → ℝ) = c
  refine ⟨fun h => ?_, fun ⟨T, h⟩ => Matrix.ext_iff_mulVec.2 fun x => p'.2.1 ?_⟩
  · have key : ∀ x : κ → ℂ, P *ᵥ x = 0 → (P' * c.map Complex.ofReal) *ᵥ x = 0 := fun x hx => by
      have split : ∀ Q : Matrix (Fin g) κ ℂ, Q * j.map Complex.ofReal = Complex.I • Q →
          Q *ᵥ x = Q *ᵥ fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) := fun Q q => by
        have : (fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) : κ → ℂ) =
            (fun i => ((x i).re : ℂ)) + j.map Complex.ofReal *ᵥ fun i => ((x i).im : ℂ) := by
          rw [complex_cast_mul_vec_2]
          funext i
          simp
        rw [this, mulVec_add, mulVec_mulVec, q, smul_mulVec, ← mulVec_smul, ← mulVec_add]
        congr 1
        funext i
        simp [mul_comm Complex.I]
      rw [split _ (by rw [Matrix.mul_assoc, ← mul, h, mul, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul]),
        p.2.1 (a₂ := 0) (((split P p.1).symm.trans hx).trans (mulVec_zero P).symm)]
      exact mulVec_zero _
    choose R hR using fun k : Fin g => p.2.2 (Pi.single k 1)
    have right : P * (of fun i k => (R k i : ℂ)) = 1 := by
      ext i k
      exact (congrFun (hR k) i).trans (by simp [Pi.single_apply, one_apply])
    refine ⟨P' * c.map Complex.ofReal * of fun i k => (R k i : ℂ), Matrix.ext_iff_mulVec.2 fun x => sub_eq_zero.1 ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec _ (P' * _), ← mulVec_sub]
    exact key _ (by rw [mulVec_sub, mulVec_mulVec, right, one_mulVec, sub_self])
  · simp only [← complex_cast_mul_vec_2, mulVec_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul, mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← h, p'.1, Matrix.smul_mul, ← h, Matrix.mul_assoc, p.1, Matrix.mul_smul]

end NumberFieldEmbeddings_1
