import P.WeightedIrreducibilityBounds_M56581
import P.LocalCongruenceOfIntertwining_M77392
import P.VanishingOfBaseFieldVanishing_M69940
import P.LocalComponentLifting_M45324
import P.ArithmeticAction_M89826

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PolynomialMethods.C.PolynomialAbsoluteValue_3
open Matrix MvPolynomial finite_scale_index finite_scale_index.valuation_matrix_subring finite_scale_index.valuation_matrix_subring.P PolynomialMethods.K PolynomialMethods.AckermannBounds_1
open valuation_polynomial_data_1 (CompatibleLevelOperators Alg_100)
open M (smul_mixed_monomial_inl integer_exponent_data parametrization_local_valuation_hypothesis)
section
variable {s : Sc} {j k n R R' : ℕ} {α β σ : Type} [WeightedAutomorphyFactor ℂ α] [WeightedAutomorphyFactor ℂ β] [Fintype σ] {a : α} {u : β} {c c' : ℂ} {z : σ → ℂ}
theorem arithmetic_projector_data_mono (h : ArithmeticProjectorData ℂ R a u) (l : R ≤ R') : ArithmeticProjectorData ℂ R' a u := fun j => (h j).imp fun _ p => ⟨closed_projective_embedding_mono p.1 l, p.2⟩
theorem arithmetic_projector_zero (l : 1 ≤ R) : ArithmeticProjectorData ℂ R a (0 : ℂ) := projector_data_of_specialized_root (φ := Prod.snd) (fun _ => K.P.generated_degree_bound_id (K := ℂ) (α := α × ℂ) l (Sum.inr ())) rfl ⟨1, one_ne_zero⟩
theorem arithmetic_projector_data_pi {f : σ → β} (h : ∀ i, ArithmeticProjectorData ℂ R a (f i)) : ArithmeticProjectorData ℂ R a f := fun j => h j.1 j.2
theorem arithmetic_projector_prod {γ : Type} [WeightedAutomorphyFactor ℂ γ] {v : γ} (h : ArithmeticProjectorData ℂ R a u) (h' : ArithmeticProjectorData ℂ R a v) : ArithmeticProjectorData ℂ R a (u, v) := fun j => by cases j; exacts [h _, h' _]
theorem projector_data_apply [ScaleDominates s (Fintype.card σ) 0] (i : σ) (l : 9 ≤ k := by omega) : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining k) z (z i) :=
  projector_data_of_specialized_root (φ := fun p : (σ → ℂ) × ℂ => p.2 - p.1 i) (exi_101 s k) (sub_self _) ⟨z i + 1, by simp⟩
variable (r1 : parametrization_local_valuation_hypothesis s.F)
include r1
theorem is_algebraic_of_mem_adjoin_1 (φ : β → ℂ → ℂ) [h : PadicComplexValuation ℂ s (fun p : (α × β) × ℂ => φ p.1.2 p.2) j] (hu : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining k) a u) (e : φ u c = 0) (n : ∃ t, φ u t ≠ 0)
    (l : j ≤ k := by omega) : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining (k + 1)) a c :=
  have b : smooth_transition_chain_rule ℂ α + smooth_transition_chain_rule ℂ β ≤ s.arithmetic_function_family_of_intertwining k := Fintype.card_sum.ge.trans (le_of_add_le_left (Fintype.card_sum.ge.trans (h.up l).c))
  s.resolution_step_of_smooth k ▸ r1 α β _ (s.definable_vector_combination k) (le_of_add_le_left b) (le_of_add_le_right b) a u c hu (projector_data_of_specialized_root (h.up l).h e n)
variable [ScaleDominates s (Fintype.card σ) 0] (h : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining k) z c) (h' : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining k) z c')
theorem projector_data_of_coordinate_families [ScaleDominates s n 0] {f g : Fin n → ℂ} (h : ∀ i, ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining k) z (f i)) (h' : ∀ i, ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining k) z (g i)) (l : 9 ≤ k := by omega) :
    ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining (k + 1)) z (∑ i, f i * g i) :=
  is_algebraic_of_mem_adjoin_1 r1 (fun u t => t - ∑ i, u.1 i * u.2 i) (arithmetic_projector_prod (arithmetic_projector_data_pi h) (arithmetic_projector_data_pi h')) (sub_self _) ⟨∑ i, f i * g i + 1, by simp⟩
theorem inverse_entry_projector_estimate [ScaleDominates s n 0] (a2 : ∀ x, A 2 x ≤ s.F x) {J Y : transform_compatible n ℂ} (h : ∀ i j, ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining k) z (J i j)) (e : J * Y = 1) (i j)
    (l : 9 ≤ k := by omega) : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining (k + 2)) z (Y i j) :=
  s.resolution_step_of_smooth (k + 1) ▸ r1 _ (transform_compatible n ℂ) _ (s.definable_vector_combination _) (o097893 s _ _) (o097893 s _ _) z J _ (arithmetic_projector_data_mono (fun p => h p.1 p.2.1 p.2.2) s.up) (arithmetic_projector_data_mono (fun _ => ((box_parametrization_principle.polynomial_methods_valuation_extension_principle
    ((σ → ℂ) × transform_compatible n ℂ) (transform_compatible n ℂ) _ (s.definable_vector_combination k) (o097893 s _ _) (o097893 s _ _) (fun _ p => p.1.2 * p.2 = 1) (quotient_mem_of_not_exceptional s k) () (z, J) Y e).2 (Set.Subsingleton.countable
      fun _ p _ q => (inv_eq_right_inv p).symm.trans (inv_eq_right_inv q))).1 (i, j, ())) ((a2 _).trans_eq (s.resolution_step_of_smooth k).symm))
theorem projector_data_of_pow [ScaleDominates s n 0] (n0 : 0 < n) (h : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining k) z (c ^ n)) (l : 9 ≤ k := by omega) : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining (k + 1)) z c :=
  is_algebraic_of_mem_adjoin_1 r1 (fun u t => t ^ n - u) h (sub_self _) ((eq_or_ne c 0).elim (fun e => ⟨1, by simp [e, n0.ne']⟩) fun e => ⟨0, by simp [e, n0.ne']⟩)
include h h'
theorem arithmetic_projector_mul (l : 9 ≤ k := by omega) : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining (k + 1)) z (c * c') :=
  is_algebraic_of_mem_adjoin_1 r1 (fun (u : ℂ × ℂ) t => t - u.1 * u.2) (arithmetic_projector_prod h h') (sub_self _) ⟨c * c' + 1, by simp⟩
theorem integral_polynomial_of_degree_bound (l : 9 ≤ k := by omega) : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining (k + 1)) z (c / c') := by
  rcases eq_or_ne c' 0 with rfl | e
  · rw [div_zero]; exact arithmetic_projector_zero (K.P.exists_rescaled_parameter_bounds (s.definable_vector_combination _))
  exact is_algebraic_of_mem_adjoin_1 r1 (fun (u : ℂ × ℂ) t => t * u.2 - u.1) (arithmetic_projector_prod h h') (by simp [e]) ⟨(c + 1) / c', by simp [e]⟩
end
theorem derivation_compatibility_transform {D : IsHypersurfacePresentation} {K : analytic_matrix_data.ScaledLaurentMonomialData D} {μ : HolomorphicCoordinatePair K} {n : ℕ} (c c' : valuation_matrix_subring.WeightedAutomorphyFactor μ n) {B : Type} [CommRing B] (ψ : B →+* μ.M) (d : Fin n → B → B)
    (hd : ∀ i f, ψ (d i f) = c.δ i (ψ f)) {J Y : transform_compatible n B} (blo_104 : ∀ b i, ψ (J b i) = c.δ i (c'.t b)) (hY : ∀ i j, ψ (Y i j) = c'.δ j (c.t i))
    (Q : ℕ → B → Prop) (q0 : ∀ k, Q k 0) (bracket_quadratic_form_le : ∀ b i, Q 0 (J b i))
    (definable_formula_exists_arrays : ∀ k f, Q k f → Q (k + 1) f ∧ ∀ j, Q (k + 1) (∑ i, Y i j * d i f) ∧ ∀ i, Q (k + 1) (Y i j * f)) (l : ℕ) (u : Fin l → Option (Fin n)) (b) :
    ∃ κ : (Fin l → Option (Fin n)) × Fin n → B, (∀ v, Q l (κ v)) ∧
      c'.row (List.ofFn u).reduceOption b = ∑ v, ψ (κ v) • c.row (List.ofFn v.1).reduceOption v.2 := by
  induction l with
  | zero => exact ⟨fun v => J b v.2, fun _ => bracket_quadratic_form_le _ _, by
      rw [Fintype.sum_prod_type, Fintype.sum_unique]; simp only [List.ofFn_zero, blo_104]; exact differentiable_germ_estimate b⟩
  | succ l ih =>
    obtain ⟨κ, a, e⟩ := ih fun i => u i.succ
    have S : ∀ G : (Fin (l + 1) → Option (Fin n)) × Fin n → complex_coordinate_condition D.n μ.M, ∑ v, G v =
        ∑ v : (Fin l → Option (Fin n)) × Fin n, (G (Fin.cons none v.1, v.2) + ∑ i, G (Fin.cons (some i) v.1, v.2)) := fun G => by
      rw [Fintype.sum_prod_type, ← (Fin.consEquiv fun _ => Option (Fin n)).sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => Fintype.sum_option _)
    rw [List.ofFn_succ]
    cases u 0 with
    | none => exact ⟨fun v => (v.1 0).elim (κ (Fin.tail v.1, v.2)) fun _ => 0, fun v => by
        beta_reduce; cases v.1 0; exacts [(definable_formula_exists_arrays _ _ (a _)).1, q0 _], by rw [S]; simpa [List.ofFn_succ] using e⟩
    | some j =>
      refine ⟨fun v => (v.1 0).elim (∑ i, Y i j * d i (κ (Fin.tail v.1, v.2))) fun i => Y i j * κ (Fin.tail v.1, v.2), fun v => by
        beta_reduce; cases v.1 0; exacts [((definable_formula_exists_arrays _ _ (a _)).2 j).1, ((definable_formula_exists_arrays _ _ (a _)).2 j).2 _], funext fun p => ?_⟩
      rw [S, List.reduceOption_cons_of_some, show c'.row (j :: _) b p = c'.δ j (c'.row _ b p) from rfl, coordinate_change_expansion c c', e]
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Derivation.leibniz, Finset.mul_sum,
        Finset.sum_mul, Fin.cons_zero, Fin.tail_cons, Option.elim, List.ofFn_succ, Fin.cons_succ, List.reduceOption_cons_of_none,
        List.reduceOption_cons_of_some, hd, hY, ← Finset.sum_add_distrib]
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_)
      change _ = _ + _ * c.δ i (c.row _ _ p)
      ring
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {R R' : ℕ} {ξ x : T.X} {ε : T.F →+* ℂ}
theorem integer_exponent_data_mono (h : integer_exponent_data m R) (l : R ≤ R') : integer_exponent_data m R' :=
  ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, K.P.expression_bound_condition_mono h.2.2.2.2.2 l⟩
theorem lowering_condition_mono {f} (h : M.lowering_eq_inv_smul_raising m R f) (l : R ≤ R') : M.lowering_eq_inv_smul_raising m R' f :=
  h.imp fun _ k => ⟨k.1, k.2.1.trans l, fun i => (k.2.2.1 i).imp fun _ p => ⟨closed_projective_embedding_mono p.1 l, p.2⟩, k.2.2.2⟩
theorem exists_common_evaluation_extension (h : BoundedCentralizerWitness ξ ε) : ∃ e : T.Ω →+* ℂ, (∀ f, e (T.ι f) = T.ev ξ f) ∧ ∀ f, e (T.φ f) = ε f :=
  have k := IsFractionRing.lift_algebraMap (K := T.Ω) (g := (T.ev ξ).toRingHom) h.1
  ⟨_, k, fun f => let ⟨_, A, _, B, _, _, _, n, e1, e2⟩ := h.2 f
    mul_right_cancel₀ n (((congrArg _ (k B).symm).trans ((map_mul _ _ _).symm.trans ((congrArg _ e1).trans (k A)))).trans e2.symm)⟩
theorem lead {e : T.Ω →+* ℂ} (he : ∀ f, e (T.ι f) = T.ev ξ f) {ω : T.Ω} (h : ArithmeticProjectorData ℂ R (smul_mixed_monomial_inl m ξ) (e ω)) :
    ∃ P : MvPolynomial m.κ Alg_100, ZeroFreePolydisc R P ∧ aeval m.z P ≠ 0 ∧ ∃ u, ω * T.ι (aeval m.z P) = T.ι u := by
  obtain ⟨P, hP, e0, t, n⟩ := h ()
  obtain ⟨P, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap Alg_100 ℂ) (x := P)).2 fun c h => (mem_coeffs_iff.1 h).elim fun α k =>
    ⟨⟨_, mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ((hP.2 α).imp fun _ p => ⟨p.1, p.2.2.2⟩))⟩, k.2.symm⟩
  obtain ⟨p, -, p2, projection_eq_of_bracket_eq_zero⟩ := K.R.opt P
  have height_aeval_le : ∀ t, (p.map (aeval m.z).toRingHom).eval₂ (e.comp T.ι) t = ev (smul_mixed_monomial_inl m ξ, t) (map (algebraMap Alg_100 ℂ) P) := fun t => by
    rw [Polynomial.eval₂_map, show (e.comp T.ι).comp (aeval m.z).toRingHom = (aeval (smul_mixed_monomial_inl m ξ) : MvPolynomial m.κ Alg_100 →ₐ[Alg_100] ℂ).toRingHom from
      RingHom.ext fun G => (he _).trans (comp_aeval_apply _ _ G)]
    exact (projection_eq_of_bracket_eq_zero ℂ _ t).trans <| Eq.trans (congrArg (aeval · P) (funext fun j => by cases j <;> rfl)) (eval_map _ _ _).symm
  generalize hq : p.map (aeval m.z).toRingHom = q at height_aeval_le
  have k : aeval m.z (p.coeff q.natDegree) = q.leadingCoeff :=
    (Polynomial.coeff_map (aeval m.z).toRingHom _).symm.trans (congrArg (Polynomial.coeff · q.natDegree) hq)
  obtain ⟨u, hu⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul q ω ((map_eq_zero e).1
    ((Polynomial.hom_eval₂ _ _ _ _).trans ((height_aeval_le _).trans e0))))
  exact ⟨_, ⟨(p2 _).1.trans ((Finset.sup_mono (support_map_of_injective P (algebraMap Alg_100 ℂ).injective).ge).trans hP.1), fun α =>
    ((p2 _).2 α).elim fun α' e => e ▸ K.P.dependent_of_injective_map (algebraMap Alg_100 ℂ) (coeff_map (algebraMap Alg_100 ℂ) P α' ▸ hP.2 α')⟩, k.trans_ne
      (Polynomial.leadingCoeff_ne_zero.2 fun z => n (by rw [← height_aeval_le, z, Polynomial.eval₂_zero])), u, by rw [k, hu, Algebra.smul_def, mul_comm]⟩

end PolynomialMethods.C.PolynomialAbsoluteValue_3
