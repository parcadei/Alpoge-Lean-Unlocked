import P.Count_M64299
import P.EvalComplexityBound_M13713
import P.PadicComplexValuation_M12641
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.padic_differential_family
open MvPolynomial Filter ValuedFieldExtensions_6 E291425 AlgebraicCoordinates_1.admissible_local_sections
noncomputable section

theorem eventually_simultaneous_germ_evaluation {K F : Type} [Field K] [Field F] (f : K →+* F) (G : Finset (Germ root_coroot_span K)) :
    ∀ᶠ n in root_coroot_span, ∃ z : w_arith.V.FieldValuedPoint (Germ root_coroot_span K) F, ∀ g ∈ G, g ∈ z.A ∧ z.val g = f (exists_finite_level_representatives g n) := by
  let ψ : MvPolynomial G ℤ →+* ℕ → K := eval₂Hom (Int.castRingHom _) fun g => exists_finite_level_representatives g.1
  have x : ∀ g : G, ψ (X g) = exists_finite_level_representatives g.1 := fun g => eval₂Hom_X' _ _ g
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian _ : (RingHom.ker ((exists_congruent_lift_of_small_coordinates K).comp ψ)).FG)
  filter_upwards [(eventually_all_finset s).2 fun P hP => Germ.coe_eq.1 (show (ψ P : Germ root_coroot_span K) = ((0 : ℕ → K) : Germ root_coroot_span K)
    from RingHom.mem_ker.1 (hs ▸ Submodule.subset_span hP : P ∈ RingHom.ker ((exists_congruent_lift_of_small_coordinates K).comp ψ)))] with n h
  have le : RingHom.ker ((exists_congruent_lift_of_small_coordinates K).comp ψ) ≤ RingHom.ker (f.comp ((Pi.evalRingHom _ n).comp ψ)) :=
    hs ▸ Submodule.span_le.2 fun P hP => (congrArg f (h P hP)).trans f.map_zero
  obtain ⟨z, hz⟩ := SmoothCenterResolutionWithNormalizedGap.cone_condition_of_prime_windows _ _ fun P h => le h
  refine ⟨z, fun g hg => ?_⟩
  obtain ⟨h1, h2⟩ := hz g (X ⟨g, hg⟩) 1 (by rw [map_one]; exact one_ne_zero) (by
    rw [map_one, mul_one]; exact ((congrArg (exists_congruent_lift_of_small_coordinates K) (x ⟨g, hg⟩)).trans (representative_germ_eq g)).symm)
  exact ⟨h1, h2.trans (by rw [map_one, div_one]; exact congrArg (fun p : ℕ → K => f (p n)) (x ⟨g, hg⟩))⟩

theorem exists_germ_hom_of_field_hom {K L : Type} [Field K] [Field L] (f : K →+* L) :
    ∃ φ : Germ root_coroot_span K →+* Germ root_coroot_span L, ∀ a, ∀ᶠ n in root_coroot_span, exists_finite_level_representatives (φ a) n = f (exists_finite_level_representatives a n) :=
  ⟨{ toFun := Germ.map f
     map_one' := congrArg (exists_congruent_lift_of_small_coordinates L) (_root_.funext fun _ => f.map_one)
     map_zero' := congrArg (exists_congruent_lift_of_small_coordinates L) (_root_.funext fun _ => f.map_zero)
     map_mul' := fun a b => Germ.inductionOn₂ a b fun _ _ => congrArg (exists_congruent_lift_of_small_coordinates L) (_root_.funext fun _ => f.map_mul _ _)
     map_add' := fun a b => Germ.inductionOn₂ a b fun _ _ => congrArg (exists_congruent_lift_of_small_coordinates L) (_root_.funext fun _ => f.map_add _ _) },
    fun a => eventually_representative_eq (f := fun n => f (exists_finite_level_representatives a n)) (congrArg (Germ.map f) (representative_germ_eq a).symm)⟩

def is_homogeneous_det_1 : GeneratedDegreeBound base_field 1 →ₐ[base_field] Polynomial base_field := aeval ![1, Polynomial.X]

theorem eval_dehomogenization_1 (G : GeneratedDegreeBound base_field 1) (P : base_field) : (is_homogeneous_det_1 G).eval P = eval ![1, P] G :=
  (eval_aeval_eq_aeval_eval_1 _ P G).trans (congrArg (aeval · G) (_root_.funext fun i => by fin_cases i <;> simp))

theorem derivative_eq_specialized_pderiv (G : GeneratedDegreeBound base_field 1) : (is_homogeneous_det_1 G).derivative = is_homogeneous_det_1 (pderiv 1 G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [is_homogeneous_det_1]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    fin_cases i <;> simp [is_homogeneous_det_1] <;> ring

theorem exists_chart_for_parameter_fiber {t : Fin 2 → base_field} (h : t 0 ≠ 0) : t = t 0 • ![1, t 1 / t 0] := by
  funext i
  fin_cases i
  · simp
  · simp [mul_div_cancel₀ _ h]

theorem eval_homogeneous_eq_dehomogenized {G : GeneratedDegreeBound base_field 1} {e : ℕ} (h : G.IsHomogeneous e) {t : Fin 2 → base_field} (h0 : t 0 ≠ 0) :
    eval t G = t 0 ^ e * (is_homogeneous_det_1 G).eval (t 1 / t 0) := by rw [eval_dehomogenization_1, ← eval_smul_of_homogeneous h, ← exists_chart_for_parameter_fiber h0]

theorem dehomogenization_ne_zero_of_homogeneous {G : GeneratedDegreeBound base_field 1} {e : ℕ} (h : G.IsHomogeneous e) (h0 : G ≠ 0) : is_homogeneous_det_1 G ≠ 0 := fun c =>
  mul_ne_zero (X_ne_zero 0) h0 (MvPolynomial.funext fun t => by
    rw [map_mul, eval_X, map_zero]
    by_cases z : t 0 = 0
    · rw [z, zero_mul]
    · rw [eval_homogeneous_eq_dehomogenized h z, c, Polynomial.eval_zero, mul_zero, mul_zero])

theorem homogeneous_jacobian {k : Type} [Field k] {f : Fin 2 → GeneratedDegreeBound k 2} (h : ∀ i, CommonFormallyEtaleHypersurfaceChart (f i)) :
    (eval_complexity_bound f).IsHomogeneous ((f 0).totalDegree - 1 + ((f 1).totalDegree - 1)) :=
  ((h 0).2.pderiv.mul (h 1).2.pderiv).sub (add_comm ((f 1).totalDegree - 1) _ ▸ (h 1).2.pderiv.mul (h 0).2.pderiv)

def Core (m : ℕ → ℕ) (ι : ℕ → Fin 3 → GeneratedDegreeBound base_field 1) : Prop :=
  ∀ (B : Type) [Fintype B] (f : B → Fin 2 → GeneratedDegreeBound Q 2), (∀ β i, CommonFormallyEtaleHypersurfaceChart (f β i)) →
    ∀ᶠ n in root_coroot_span, ∃ S : Finset base_field, S.card ≤ 7 * m n ∧ ∀ P, ((is_homogeneous_det_1 (ι n 0)).eval P ≠ 0 → ∃ β,
      eval (fun i => (is_homogeneous_det_1 (ι n i)).eval P) (power_series_map_of_derivations n (eval_complexity_bound (f β))) ≠ 0 ∧
        (Polynomial.X - Polynomial.C P) ^ 2 ∣ aeval (fun i => is_homogeneous_det_1 (ι n i)) (power_series_map_of_derivations n (f β 0 * f β 1))) → P ∈ S

variable (homogeneous_descent_of_ratio_generation : ratio_multiplier_intermediate_valuation_condition) {m : ℕ → ℕ} {ι : ℕ → Fin 3 → GeneratedDegreeBound base_field 1} {q : ℕ → GeneratedDegreeBound base_field 2}
  (hp : ∀ n, IntegralFieldRealization (m n) (ι n) (q n)) (hm : Tendsto m root_coroot_span atTop)
include homogeneous_descent_of_ratio_generation hp hm

theorem nz {F : GeneratedDegreeBound Q 2} (h : CommonFormallyEtaleHypersurfaceChart F) : ∀ᶠ n in root_coroot_span, aeval (fun i => is_homogeneous_det_1 (ι n i)) (power_series_map_of_derivations n F) ≠ 0 := by
  filter_upwards [eventually_singular_etale_chart h, eventually_total_degree_eq F, hm.eventually_gt_atTop F.totalDegree] with n h1 h2 h3
  rw [← comp_aeval]
  refine dehomogenization_ne_zero_of_homogeneous (h1.2.aeval _ (hp n).hom.1) fun e => h3.not_ge ?_
  rw [← h2, ← (hp n).hom.2.totalDegree (hp n).prime.ne_zero]
  exact totalDegree_le_of_dvd_of_isDomain (((homogeneous_descent_of_ratio_generation base_field _ _ _ (hp n)).1 _ h1).1 e) h1.1

end
end AlgebraicCoordinates_1.padic_differential_family
