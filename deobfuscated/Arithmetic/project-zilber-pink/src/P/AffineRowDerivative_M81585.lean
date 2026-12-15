import P.IsAlgebraicOfMemAdjoin_M66812

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PolynomialMethods.C.PolynomialAbsoluteValue_3
open Matrix MvPolynomial finite_scale_index finite_scale_index.valuation_matrix_subring finite_scale_index.valuation_matrix_subring.P PolynomialMethods.K PolynomialMethods.AckermannBounds_1
open valuation_polynomial_data_1 (CompatibleLevelOperators Alg_100 ProjectiveRealization)
open M (smul_mixed_monomial_inl integer_exponent_data entrywise_finite_place_sum GermExpressionBound parametrization_local_valuation_hypothesis)
theorem arithmetic_projector_transport {s : Sc} {j k : ℕ} {α β γ : Type} [WeightedAutomorphyFactor ℂ α] [WeightedAutomorphyFactor ℂ β] [WeightedAutomorphyFactor ℂ γ] {a : α} {u : β} (r1 : parametrization_local_valuation_hypothesis s.F) (f : β → γ)
    [h : MapComplexityBound ℂ s (fun p : (α × β) × ℂ => f p.1.2) j] (hu : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining k) a u) (l : j + 2 ≤ k := by omega) : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining (k + 1)) a (f u) := fun x =>
  is_algebraic_of_mem_adjoin_1 r1 (fun u t => t - WeightedAutomorphyFactor.e (K := ℂ) (f u) x) (h := PadicComplexValuation.fg_adjoin_and_is_transcendence_basis (i := j) (j := j) (h := PadicComplexValuation.snd (h := PadicComplexValuation.id' (h := ⟨h.p.c⟩))) (h' := ⟨h.p.c, K.P.co h.p.h x⟩))
    hu (sub_self _) ⟨WeightedAutomorphyFactor.e (K := ℂ) (f u) x + 1, by simp⟩ (by omega) ()
theorem affine_row_derivative {A : Type} [CommRing A] {N n : ℕ} {P : BoundedMatrixComparison A N n} (ok : P.AffineRelationSystem) (i : Fin n) (r : complex_coordinate_condition N A) :
    (of fun j => (P.d i ∘ r + r ᵥ* P.Γ i) ᵥ* P.c j) = (of fun j => r ᵥ* P.c j).map (P.d i) + (of fun j => r ᵥ* P.c j) * P.Γ i +
      (P.Γ i)ᵀ * of fun j => r ᵥ* P.c j := Matrix.ext fun j => congrFun <| by
  have a : P.d i ∘ (r ᵥ* P.c j) = (P.d i ∘ r) ᵥ* P.c j + r ᵥ* (P.c j).map (P.d i) := funext fun k => by
    simp [vecMul, dotProduct, Finset.sum_add_distrib, mul_comm, add_comm]
  have b : (P.Γ i)ᵀ j ᵥ* (of fun j => r ᵥ* P.c j) = r ᵥ* matrix_relation_combine P.c ((P.Γ i)ᵀ j) := funext fun k => by
    simp only [vecMul, dotProduct, matrix_relation_combine, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, of_apply, Finset.mul_sum, mul_left_comm (r _)]
    exact Finset.sum_comm
  change (_ + _) ᵥ* P.c j = P.d i ∘ (r ᵥ* P.c j) + (r ᵥ* P.c j) ᵥ* P.Γ i + (P.Γ i)ᵀ j ᵥ* of fun j => r ᵥ* P.c j
  rw [a, b, add_vecMul, vecMul_vecMul, vecMul_vecMul, eq_add_of_sub_eq (ok.aev_100 i j), vecMul_add, vecMul_add]
  abel
theorem exists_encoding_of_short_word {n : ℕ} : ∀ w : List (Fin n), w.length ≤ 3 → ∃ u, ∀ b, det_scaled_evaluations_eq_smul (u, b) = w := fun
  | [], _ => ⟨![none, none, none], fun _ => rfl⟩
  | [i], _ => ⟨![some i, none, none], fun _ => rfl⟩
  | [i, j], _ => ⟨![some i, some j, none], fun _ => rfl⟩
  | [i, j, k], _ => ⟨![some i, some j, some k], fun _ => rfl⟩
variable {F : ℕ → ℕ} {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {R n N : ℕ} {ξ : T.X} {ε : T.F →+* ℂ}
theorem arithmetic_projector_of_evaluation (m0 : integer_exponent_data m R) {f} (h : GermExpressionBound m R f) (x) : ArithmeticProjectorData ℂ (A 1 R) (smul_mixed_monomial_inl m x) (T.ev x f) := by
  classical
  obtain ⟨P, p, rfl⟩ := h
  exact projector_data_of_eval_ratio m0.1 m0.2.1 (P := map (algebraMap Alg_100 ℂ) P) (Q := C ((1 : ℤ) : ℂ)) ⟨(Finset.sup_mono (support_map_subset _ _)).trans p.1, fun α => by
    rw [coeff_map]; exact K.P.dependent_map _ (p.2 α)⟩ (zero_free_polydisc_const (exists_int_eq_coordinate (Int.ofNat_le.2 (K.P.exists_rescaled_parameter_bounds m0.1 (k := 1))) (K.P.exists_rescaled_parameter_bounds m0.1))) (by simp)
      (by rw [eval_C, Int.cast_one, mul_one, eval_map, comp_aeval_apply]; rfl)

theorem chart_comparison_of_graded_generators (g : GradedFractionGenerators F) (r1 : parametrization_local_valuation_hypothesis F) (en : M.local_field_valuation_condition_2 F) (pow_100 : bounded_degree_rational_representation F) (valuation_specialization_of_integral_generator : witt_weighted_submodule_membership_condition F) (kl : trace_determinant_and_coordinate_identities) {D : IsHypersurfacePresentation} {o : ProjectiveRealization T D} {K : analytic_matrix_data.ScaledLaurentMonomialData D} {μ : HolomorphicCoordinatePair K} {ψ}
    {a₀ a : ConvexCoordinateChart m n} {c₀ c : valuation_matrix_subring.WeightedAutomorphyFactor μ n} {L : Subring T.F} {P : BoundedMatrixComparison L N n} {𝓔 e e' f} {v v' : List (Fin n)}
    {w : Fin N → List (Fin n)} {b : Fin N → Fin n} (ms : entrywise_finite_place_sum m R) (transcendence_basis_specialization_step : ValuationPreservingRealization μ o m ψ) (gp : BoundedCentralizerWitness ξ ε)
    (h₀ : ∀ b, ψ (a₀.t b) = c₀.t b ∧ ∀ f, ψ (a₀.d b f) = c₀.δ b (ψ f)) (h : ∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f))
    (i₀ : a₀.GeneratedFunctionAlgebra ξ) (ia : a.GeneratedFunctionAlgebra ξ) (hN : N ≤ R) (ok : P.AffineRelationSystem) (hs : a₀.BaseChangeCompatibility P) (re : Real c₀ P (ψ.comp L.subtype) 𝓔)
    (hw : ∀ i, List.length (w i) ≤ 2 ∧ P.exists_glued_residue_data (w i) (b i) = Pi.single i 1) (rj : ArithmeticProjectorData ℂ R (smul_mixed_monomial_inl m ξ) (of fun (u : BoundedLatticePairs n) k => ε (P.exists_glued_residue_data (det_scaled_evaluations_eq_smul u) u.2 k)))
    (l : v.length ≤ 3) (l' : v'.length ≤ 3) (hf : ψ f = sum_100 c v e v' e') (exists_invariant_of_bounded_degree : LocalAutomorphismCompatibility R m a (fun _ => True) f) :
    LocalAutomorphismCompatibility (F^[50] R) m a (GermExpressionBound m (F^[50] R)) f := by
  obtain ⟨s, rfl, projective_family_weight_2, a2, a1, h_loc_2295⟩ : ∃ s : Sc, s.F = F ∧ (∀ k, R ≤ s.arithmetic_function_family_of_intertwining k) ∧ (∀ x, A 2 x ≤ s.F x) ∧ A 1 R ≤ s.arithmetic_function_family_of_intertwining 1 ∧ s.arithmetic_function_family_of_intertwining 50 = F^[50] R :=
    ⟨product_coordinate_model_of_automorphic_norm g ms.1.1, rfl, fun _ => (product_coordinate_model_of_automorphic_norm g ms.1.1).up (i := 0), generated_subring_le g (n := 1) (by omega), generated_subring_le g (n := 1) (by omega) R, rfl⟩
  obtain ⟨d, d1, Φ, d2, -, d3, analytic_complexity_bound⟩ := exists_invariant_of_bounded_degree
  obtain ⟨p, hp⟩ := exists_encoding_of_short_word v l
  obtain ⟨p', hp'⟩ := exists_encoding_of_short_word v' l'
  obtain ⟨η, he, hε⟩ := exists_common_evaluation_extension gp
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := kl D K μ n c₀ N L P _ 𝓔 re
  have := ScaleDominates.mk (ms.1.2.1.trans (projective_family_weight_2 0))
  have := ScaleDominates.mk (a.hn.trans_le (ms.1.2.2.2.1.trans (projective_family_weight_2 0)))
  have := ScaleDominates.mk (hN.trans (projective_family_weight_2 0))
  have := ScaleDominates.mk (d1.trans (projective_family_weight_2 0))
  have en := fun k => en T m _ (integer_exponent_data_mono ms.1 (projective_family_weight_2 k))
  let φ := ε.comp L.subtype
  have symplectic_pairing_from_rows : ∀ w b, w.length ≤ 3 → ∀ k, ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining k) (smul_mixed_monomial_inl m ξ) fun i => φ (P.exists_glued_residue_data w b i) := fun w b q k => by
    obtain ⟨u, q⟩ := exists_encoding_of_short_word w q
    rw [← q b]; exact arithmetic_projector_data_mono (fun j => rj ((u, b), j)) (projective_family_weight_2 k)
  have h_loc_14744 : ∀ i k, ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining k) (smul_mixed_monomial_inl m ξ) ((P.Γ i).map φ) := fun i k => arithmetic_projector_data_pi fun r => by
    have := symplectic_pairing_from_rows (i :: w r) (b r) (Nat.succ_le_succ (hw r).1) k
    rwa [show P.exists_glued_residue_data (i :: w r) (b r) = P.Γ i r from Eq.trans (congrArg (fun x => P.d i ∘ x + x ᵥ* P.Γ i) (hw r).2) (funext fun j => by
      simp [Pi.single_apply, apply_ite (P.d i)])] at this
  have total_degree_aeval_le_sq : ∀ k i (x : L), ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining k) (smul_mixed_monomial_inl m ξ) (ε x) → ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining (k + 1)) (smul_mixed_monomial_inl m ξ) (ε (P.d i x)) := fun k i x q => by
    rw [(hs i).2, s.resolution_step_of_smooth]; exact pow_100 T m _ (integer_exponent_data_mono ms.1 (projective_family_weight_2 k)) ξ ε gp n a₀ i x i₀ q
  have tt : ∀ w b, ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining (2 * List.length w + 26)) (smul_mixed_monomial_inl m ξ) ((of fun j => P.exists_glued_residue_data w b ᵥ* P.c j).map φ) := fun w b => by
    induction w with
    | nil =>
      convert arithmetic_projector_transport r1 (fun (q : (Fin n → Fin N → ℂ) × (Fin n → Fin N → ℂ)) => of fun j k => ∑ i, (q.1 i k * q.2 i j - q.1 i j * q.2 i k))
        (arithmetic_projector_prod (arithmetic_projector_data_pi fun i => symplectic_pairing_from_rows [] i (by simp) 25) (arithmetic_projector_data_pi fun i => symplectic_pairing_from_rows [i] b (by simp) 25)) using 1
      exact Matrix.ext fun j k => (congrArg φ ((ψ.injective.comp Subtype.val_injective) (mul_106 b j k))).trans (by
        simp only [map_sum, map_sub, map_mul]; rfl)
    | cons i w ih =>
      rw [show P.exists_glued_residue_data (i :: w) b = P.d i ∘ P.exists_glued_residue_data w b + P.exists_glued_residue_data w b ᵥ* P.Γ i from rfl, affine_row_derivative ok]
      generalize (of fun j => P.exists_glued_residue_data w b ᵥ* P.c j) = t at ih ⊢
      have u : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining (2 * w.length + 26 + 1)) (smul_mixed_monomial_inl m ξ) ((t.map (P.d i)).map φ) := fun p => total_degree_aeval_le_sq _ i (t p.1 p.2.1) (fun _ => ih p) ()
      rw [Matrix.map_add _ (map_add φ), Matrix.map_add _ (map_add φ), Matrix.map_mul, Matrix.map_mul, transpose_map]
      have := arithmetic_projector_transport r1 (fun q : transform_compatible N ℂ × transform_compatible N ℂ × transform_compatible N ℂ => q.1 + q.2.1 * q.2.2 + q.2.2ᵀ * q.2.1) (arithmetic_projector_prod u (arithmetic_projector_prod (arithmetic_projector_data_mono ih s.up) (h_loc_14744 i _)))
      dsimp only at this
      exact arithmetic_projector_data_mono this (s.up (by rw [List.length_cons]; omega))
  have scaled_matrix_product_expansion : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining 30) (smul_mixed_monomial_inl m ξ) fun j => (P.c j).map φ := arithmetic_projector_data_pi fun j => arithmetic_projector_data_pi fun i => by
    have := arithmetic_projector_data_mono (tt (w i) (b i)) (s.up (j := 30) (by have := (hw i).1; omega))
    simp only [(hw i).2, single_one_vecMul] at this
    exact fun k => this (j, k)
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2⟩ : ∃ Y : transform_compatible N T.F, (of fun i j => ((P.c i * P.c j).trace : T.F)) * Y = 1 ∧ 𝓔 * (scaled_mul_mem_filtration D.L μ.M)⁻¹ * 𝓔ᵀ = Y.map ψ := by
    have u := mul_nonsing_inv (of fun i j => ((P.c i * P.c j).trace : T.F)) (Ne.isUnit fun z => (isUnit_det_of_left_inverse shifted_commutator_sandwich_eq_zero).ne_zero
      (((congrArg ψ z).symm.trans (ψ.map_det _)).symm.trans (map_zero ψ)))
    exact ⟨_, u, left_inv_eq_right_inv shifted_commutator_sandwich_eq_zero ((map_mul ψ.mapMatrix _ _).symm.trans ((congrArg _ u).trans (map_one _)))⟩
  have rin_100 : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining 33) (smul_mixed_monomial_inl m ξ) (Y.map ε) := arithmetic_projector_data_pi fun i => arithmetic_projector_data_pi fun j => inverse_entry_projector_estimate r1 a2 (k := 31) (fun i j => by
    convert arithmetic_projector_transport r1 (fun q : Fin N → transform_compatible N ℂ => (q i * q j).trace) scaled_matrix_product_expansion using 1
    exact (AddMonoidHom.map_trace φ _).trans (congrArg _ Matrix.map_mul)) ((map_mul ε.mapMatrix _ _).symm.trans ((congrArg _ mixed_anticommutator_eq_scaled_delta).trans (map_one _))) i j
  have bracket_quadratic_form_le : integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (o.mat 1) = 1 := (congrArg _ (map_one _)).trans (map_one (Rat.castHom ℂ).mapMatrix)
  obtain ⟨κ, t1, -, t2⟩ := valuation_specialization_of_integral_generator T m _ (integer_exponent_data_mono ms.1 (projective_family_weight_2 10)) ξ ε gp D o K μ ψ n a₀ a c₀ c 1 .refl transcendence_basis_specialization_step
    (fun b => ⟨(h₀ b).1, (h b).1, fun f => ⟨(h₀ b).2 f, (h b).2 f⟩⟩) (fun x => ⟨fun y => by rw [bracket_quadratic_form_le, one_mulVec]; rfl, fun y _ => by
      rw [map_one, finite_scale_index.L.trace_ratio_one, one_mulVec]; exact ⟨Iff.rfl, fun _ => rfl⟩⟩)
    (fun j => by rw [inv_one, map_one]; exact s.resolution_step_of_smooth 9 ▸ (en 9 _).1 ξ gp.1 (projector_data_apply j)) i₀ ia
  obtain ⟨X, hX⟩ : ∃ X, X = of κ * of fun (u : BoundedLatticePairs n) k => (P.exists_glued_residue_data (det_scaled_evaluations_eq_smul u) u.2 k : T.F) := ⟨_, rfl⟩
  have matrix_submodule_bound_combined : ∀ u, c.row (det_scaled_evaluations_eq_smul u) u.2 = (X.map ψ * 𝓔) u := fun u => by
    have := t2 u
    rw [bracket_quadratic_form_le, Matrix.map_one _ (map_zero _) (map_one _), vecMul_one] at this
    rw [hX, Matrix.map_mul, Matrix.mul_assoc]
    exact this.trans (funext fun k => (Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun u _ => congrArg _ (congrFun (residue_vector_mul_eq_row re _ _) k).symm))
  have integral_base_of_positive_level : f = (X * Y * Xᵀ) (p, e) (p', e') := ψ.injective (by
    rw [hf, sum_100, ← hp e, ← hp' e', matrix_submodule_bound_combined (p, e), matrix_submodule_bound_combined (p', e'), dotProduct_mulVec]
    refine congrFun₂ (show X.map ψ * 𝓔 * (scaled_mul_mem_filtration D.L μ.M)⁻¹ * (X.map ψ * 𝓔)ᵀ = (X * Y * Xᵀ).map ψ from ?_) (p, e) (p', e')
    simp only [Matrix.map_mul, transpose_map, ← y2, transpose_mul, Matrix.mul_assoc])
  have valuation_of_lie_reduction_1 : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining 34) (smul_mixed_monomial_inl m ξ) (ε f) := by
    convert arithmetic_projector_transport r1 (fun q : Matrix (BoundedLatticePairs n) (BoundedLatticePairs n) ℂ × Matrix (BoundedLatticePairs n) (Fin N) ℂ × transform_compatible N ℂ => (q.1 * q.2.1 * q.2.2 * (q.1 * q.2.1)ᵀ) (p, e) (p', e'))
      (arithmetic_projector_prod (u := (of κ).map ε) (arithmetic_projector_data_mono t1 ((s.resolution_step_of_smooth 10).ge.trans s.up)) (arithmetic_projector_prod (arithmetic_projector_data_mono rj (projective_family_weight_2 33)) rin_100)) using 1
    refine (congrArg ε integral_base_of_positive_level).trans (congrFun₂ (show (X * Y * Xᵀ).map ε = _ from ?_) _ _)
    simp only [hX, Matrix.map_mul, transpose_map]; rfl
  have polynomial_criterion_of_valuation_reduction : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining 35) (smul_mixed_monomial_inl m ξ) (T.ev ξ Φ) := by
    rw [← he, ← analytic_complexity_bound, map_mul η, map_pow η, he, hε, map_mul (T.ev ξ)]
    have := arithmetic_projector_transport r1 (fun q : ℂ × ℂ × ℂ => q.1 * (q.2.1 * q.2.2) ^ d) (arithmetic_projector_prod valuation_of_lie_reduction_1 (arithmetic_projector_prod (projector_data_apply (z := smul_mixed_monomial_inl m ξ) (a.I 0))
      (arithmetic_projector_data_mono (arithmetic_projector_of_evaluation ms.1 (ms.2 a.I) ξ) (a1.trans s.up))))
    exact this
  have := ScaleDominates.mk (ms.1.2.2.2.1.trans (projective_family_weight_2 0))
  have := ScaleDominates.mk (ms.1.2.2.2.2.1.trans (projective_family_weight_2 0))
  exact ⟨d, d1.trans ((projective_family_weight_2 50).trans_eq h_loc_2295), Φ, d2, (((en 36 Φ).2 (s.resolution_step_of_smooth 35 ▸ (en 35 Φ).1 ξ gp.1 polynomial_criterion_of_valuation_reduction)).2.2.1 _ (o097893 s _ _) d3 d2).imp fun _ q =>
    ⟨closed_projective_embedding_mono q.1 ((s.resolution_step_of_smooth 36).ge.trans (s.up.trans_eq h_loc_2295)), q.2⟩, d3, analytic_complexity_bound⟩

end PolynomialMethods.C.PolynomialAbsoluteValue_3
