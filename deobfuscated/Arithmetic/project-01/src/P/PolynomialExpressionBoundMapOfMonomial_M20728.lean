import P.MeasureEstimateOfContinuousGraph_M74162

set_option autoImplicit false
noncomputable section

namespace TorsionPoints_1.P.ParameterIdentities
open Matrix Eff_100 finite_place_sum.ControlledFiberMap CategoryTheory NumberFieldEmbeddings_1

theorem automorphy_of_analytic_transform {κ ι : Type} [Fintype κ] (M : Matrix ι κ ℝ) (x : κ → ℝ) :
    (M.map Complex.ofReal *ᵥ fun i => (x i : ℂ)) = fun i => ((M *ᵥ x) i : ℂ) := by
  funext i
  simp [mulVec, dotProduct]

theorem map_of_real_mul {α β γ : Type} [Fintype β] (M : Matrix α β ℝ) (N : Matrix β γ ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext i k
  simp [Matrix.mul_apply, Complex.ofReal_sum]

theorem graded_frame_matrix_comparison {κ ι : Type} [Fintype κ] [Fintype ι] {n n' : ℕ} {P : Matrix (Fin n) κ ℂ}
    {P' : Matrix (Fin n') ι ℂ} {j : Matrix κ κ ℝ} {j' : Matrix ι ι ℝ} (p : FlatGradedFrame P j) (p' : FlatGradedFrame P' j')
    {a : Matrix ι κ ℤ} :
    a.map ((↑) : ℤ → ℝ) * j = j' * a.map ((↑) : ℤ → ℝ) ↔
      ∃ T : Matrix (Fin n') (Fin n) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  have cast : a.map ((↑) : ℤ → ℂ) = (a.map ((↑) : ℤ → ℝ)).map Complex.ofReal := by
    ext
    simp
  rw [cast]
  generalize a.map ((↑) : ℤ → ℝ) = c
  refine ⟨fun h => ?_, fun ⟨T, h⟩ => Matrix.ext_iff_mulVec.2 fun x => p'.2.1 ?_⟩
  · have split : ∀ {m : ℕ} (Q : Matrix (Fin m) κ ℂ), Q * j.map Complex.ofReal = Complex.I • Q → ∀ x : κ → ℂ,
        Q *ᵥ x = Q *ᵥ fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) := fun Q q x => by
      have : (fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) : κ → ℂ) =
          (fun i => ((x i).re : ℂ)) + j.map Complex.ofReal *ᵥ fun i => ((x i).im : ℂ) := by
        rw [automorphy_of_analytic_transform]
        funext i
        simp
      rw [this, mulVec_add, mulVec_mulVec, q, smul_mulVec, ← mulVec_smul, ← mulVec_add]
      congr 1
      funext i
      simp [mul_comm Complex.I]
    have e1 : c.map Complex.ofReal * j.map Complex.ofReal = j'.map Complex.ofReal * c.map Complex.ofReal :=
      (map_of_real_mul c j).symm.trans ((congrArg (Matrix.map · Complex.ofReal) h).trans (map_of_real_mul j' c))
    have key : ∀ x : κ → ℂ, P *ᵥ x = 0 → (P' * c.map Complex.ofReal) *ᵥ x = 0 := fun x hx => by
      rw [split (P' * c.map Complex.ofReal)
          (by rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul]) x,
        p.2.1 (a₂ := 0) (((split P p.1 x).symm.trans hx).trans (mulVec_zero P).symm)]
      exact mulVec_zero _
    choose R hR using fun k : Fin n => p.2.2 (Pi.single k 1)
    have right : P * (of fun i k => (R k i : ℂ)) = 1 := by
      ext i k
      exact (congrFun (hR k) i).trans (by simp [Pi.single_apply, one_apply])
    refine ⟨P' * c.map Complex.ofReal * of fun i k => (R k i : ℂ),
      Matrix.ext_iff_mulVec.2 fun x => sub_eq_zero.1 ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec _ (P' * _), ← mulVec_sub]
    exact key _ (by rw [mulVec_sub, mulVec_mulVec, right, one_mulVec, sub_self])
  · have L2 : P' *ᵥ ((c * j).map Complex.ofReal *ᵥ fun i => (x i : ℂ)) =
        Complex.I • ((T * P) *ᵥ fun i => (x i : ℂ)) := by
      rw [map_of_real_mul, mulVec_mulVec, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc, p.1, Matrix.mul_smul, smul_mulVec]
    have has_prescribed_valuation_weights_1 : P' *ᵥ ((j' * c).map Complex.ofReal *ᵥ fun i => (x i : ℂ)) =
        Complex.I • ((T * P) *ᵥ fun i => (x i : ℂ)) := by
      rw [map_of_real_mul, mulVec_mulVec, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul, ← h, smul_mulVec]
    exact ((congrArg (P' *ᵥ ·) (automorphy_of_analytic_transform (c * j) x)).symm.trans L2).trans
      ((congrArg (P' *ᵥ ·) (automorphy_of_analytic_transform (j' * c) x)).symm.trans has_prescribed_valuation_weights_1).symm

variable {K : Equ_100} {A B : Eff_100.Abe_100 K} {e : Alg_100 →+* ℂ} {g g' : ℕ}

theorem witt_lift_exp_compatibility (F : NumberFieldEmbeddings_1.Com_100 A e g) (F' : NumberFieldEmbeddings_1.Com_100 B e g') {φ : Eff_100.TranslatedThresholdFamily A →+ Eff_100.TranslatedThresholdFamily B}
    (h : NumberFieldEmbeddings_1.preserves_translated_thresholds_1 φ) : ∃ T : Matrix (Fin g') (Fin g) ℂ, ∀ P z, Eff_100.WittCoordinateLift.map A e rfl P = F.exp z →
      Eff_100.WittCoordinateLift.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  obtain ⟨T, k⟩ := NumberFieldEmbeddings_1.lefschetz_map_apply (A := commuting_span_involution_bound A) (B := commuting_span_involution_bound B) (e := e) (t := F.parameter) (t' := F'.parameter)
    (u := F.exp) (u' := F'.exp) h ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩
    ⟨F'.exp_parameter_spec.1, F'.exp_parameter_spec.2, F'.exp_parameter_spec.3, F'.exp_parameter_spec.4⟩
  exact ⟨T, fun P z p => (PairedCoreHypotheses.maximal_valuation_difference.ext_map_witt_lift h rfl rfl P).symm.trans ((congrArg _ p).trans (k z))⟩

theorem exists_hom_of_period_map [NumberField K] (F : NumberFieldEmbeddings_1.Com_100 A e g) (F' : NumberFieldEmbeddings_1.Com_100 B e g')
    {T : Matrix (Fin g') (Fin g) ℂ} (k : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
    ∃ φ : Eff_100.TranslatedThresholdFamily A →+ Eff_100.TranslatedThresholdFamily B, NumberFieldEmbeddings_1.preserves_translated_thresholds_1 φ ∧
      ∀ P z, Eff_100.WittCoordinateLift.map A e rfl P = F.exp z → Eff_100.WittCoordinateLift.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  exact NumberFieldEmbeddings_1.abelian_uniformization_criterion (A := commuting_span_involution_bound A) (B := commuting_span_involution_bound B) (u := F.exp) (u' := F'.exp)
    ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩ ⟨F'.exp_parameter_spec.1, F'.exp_parameter_spec.2, F'.exp_parameter_spec.3, F'.exp_parameter_spec.4⟩ k

theorem period_matrix_intertwining_2 {F : NumberFieldEmbeddings_1.Com_100 A e g} {F' : NumberFieldEmbeddings_1.Com_100 B e g'} {φ : Eff_100.TranslatedThresholdFamily A →+ Eff_100.TranslatedThresholdFamily B}
    {T : Matrix (Fin g') (Fin g) ℂ} {a : Matrix (NumberFieldEmbeddings_1.polynomial_map_family_condition g') (NumberFieldEmbeddings_1.polynomial_map_family_condition g) ℤ}
    (hT : T * F.period = F'.period * a.map ((↑) : ℤ → ℂ))
    (k : ∀ P z, Eff_100.WittCoordinateLift.map A e rfl P = F.exp z → Eff_100.WittCoordinateLift.map B e rfl (φ P) = F'.exp (T *ᵥ z)) (P : Eff_100.TranslatedThresholdFamily A)
    (x : NumberFieldEmbeddings_1.polynomial_map_family_condition g → ℝ) (hx : Eff_100.WittCoordinateLift.map A e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ))) :
    Eff_100.WittCoordinateLift.map B e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((a.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ)) := by
  rw [k P _ hx, mulVec_mulVec, hT, ← mulVec_mulVec]
  refine congrArg (fun v => F'.exp (F'.period *ᵥ v)) ?_
  funext i
  simp [mulVec, dotProduct, Complex.ofReal_sum]

theorem exists_morphism_of_complex_intertwiner [NumberField K] (F : NumberFieldEmbeddings_1.Com_100 A e g) (F' : NumberFieldEmbeddings_1.Com_100 B e g')
    {a : Matrix (NumberFieldEmbeddings_1.polynomial_map_family_condition g') (NumberFieldEmbeddings_1.polynomial_map_family_condition g) ℤ} (h : a.map ((↑) : ℤ → ℝ) * F.complex = F'.complex * a.map ((↑) : ℤ → ℝ)) :
    ∃ φ : Eff_100.TranslatedThresholdFamily A →+ Eff_100.TranslatedThresholdFamily B, NumberFieldEmbeddings_1.preserves_translated_thresholds_1 φ ∧
      ∀ P (x : NumberFieldEmbeddings_1.polynomial_map_family_condition g → ℝ), Eff_100.WittCoordinateLift.map A e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ)) →
        Eff_100.WittCoordinateLift.map B e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((a.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ)) := by
  obtain ⟨T, hT⟩ := (graded_frame_matrix_comparison F.flat_graded_frame F'.flat_graded_frame).1 h
  obtain ⟨φ, p, k⟩ := exists_hom_of_period_map F F' (T := T) fun z hz => by
    obtain ⟨m, rfl⟩ := (F.kernel z).1 hz
    refine (F'.kernel _).2 ⟨a *ᵥ m, ?_⟩
    rw [mulVec_mulVec, hT, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  exact ⟨φ, p, period_matrix_intertwining_2 hT k⟩

theorem exists_integral_complex_intertwiner (F : NumberFieldEmbeddings_1.Com_100 A e g) (F' : NumberFieldEmbeddings_1.Com_100 B e g') {φ : Eff_100.TranslatedThresholdFamily A →+ Eff_100.TranslatedThresholdFamily B}
    (h : NumberFieldEmbeddings_1.preserves_translated_thresholds_1 φ) :
    ∃ a : Matrix (NumberFieldEmbeddings_1.polynomial_map_family_condition g') (NumberFieldEmbeddings_1.polynomial_map_family_condition g) ℤ, a.map ((↑) : ℤ → ℝ) * F.complex = F'.complex * a.map ((↑) : ℤ → ℝ) ∧
      ∀ P (x : NumberFieldEmbeddings_1.polynomial_map_family_condition g → ℝ), Eff_100.WittCoordinateLift.map A e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ)) →
        Eff_100.WittCoordinateLift.map B e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((a.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ)) := by
  obtain ⟨T, k⟩ := witt_lift_exp_compatibility F F' h
  choose c hc using fun l : NumberFieldEmbeddings_1.polynomial_map_family_condition g => (F'.kernel _).1 ((k 0 _ ((map_zero _).trans
    ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩).symm)).symm.trans (by rw [map_zero, map_zero]))
  have hT : T * F.period = F'.period * (of fun i l => c l i).map ((↑) : ℤ → ℂ) := by
    ext i l
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i
  exact ⟨_, (graded_frame_matrix_comparison F.flat_graded_frame F'.flat_graded_frame).2 ⟨T, hT⟩, period_matrix_intertwining_2 hT k⟩

end TorsionPoints_1.P.ParameterIdentities

theorem TorsionPoints_1.P.polynomial_expression_bound_map_of_monomials : TorsionPoints_1.intermediate_field_elimination_condition_1 := by
  unfold TorsionPoints_1.intermediate_field_elimination_condition_1 TorsionPoints_1.RelationTerm
  intro K _ A B e g g' F F'
  exact ⟨fun a h => ParameterIdentities.exists_morphism_of_complex_intertwiner F F' h, fun φ h => ParameterIdentities.exists_integral_complex_intertwiner F F' h⟩
