import P.WeightedIrreducibilityBounds_M56581
import P.ScaledBallMeanLeIntegral_M84164
import P.LocalCongruenceOfIntertwining_M77392
import P.ExistsBoundedAnnihilatorOfAeval_M52583
import P.AnalyticGrowthOfLocalBounds_M27638

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.C.PolynomialLocalization
open Matrix MvPolynomial finite_scale_index finite_scale_index.valuation_matrix_subring finite_scale_index.valuation_matrix_subring.P PolynomialMethods.K PolynomialMethods.AckermannBounds_1 PolynomialMethods.K.P
open valuation_polynomial_data_1 (CompatibleLevelOperators ProjectiveRealization Alg_100)
open integral_matrix_polynomial_bound (ValuativeRankOneBounds intermediate_field_of_polynomial_hypotheses)
open M (smul_mixed_monomial_inl integer_exponent_data parametrization_local_valuation_hypothesis GermExpressionBound GeneralPosition_1 subst_hom_valuation_extension local_field_valuation_condition_2)
variable {s : Sc} {i j k R R' N n : ℕ} {α β γ σ : Type} [WeightedAutomorphyFactor ℂ α] [WeightedAutomorphyFactor ℂ β] [WeightedAutomorphyFactor ℂ γ] [Fintype σ] {a : α} {u : β} {c : ℂ}
theorem arithmetic_projector_data_mono (h : ArithmeticProjectorData ℂ R a u) (l : R ≤ R') : ArithmeticProjectorData ℂ R' a u := fun x => (h x).imp fun _ p => ⟨closed_projective_embedding_mono p.1 l, p.2⟩
theorem arithmetic_projector_mono (h : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining i) a u) (l : i ≤ j := by omega) : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining j) a u := arithmetic_projector_data_mono h (s.up l)
theorem arithmetic_projector_data_pi {f : σ → β} (h : ∀ i, ArithmeticProjectorData ℂ R a (f i)) : ArithmeticProjectorData ℂ R a f := fun x => h x.1 x.2
theorem arithmetic_projector_prod {v : γ} (h : ArithmeticProjectorData ℂ R a u) (h' : ArithmeticProjectorData ℂ R a v) : ArithmeticProjectorData ℂ R a (u, v) := Sum.rec h h'
theorem matrix_projector_of_entries {G : transform_compatible N ℂ} (h : ∀ i j, ArithmeticProjectorData ℂ R a (G i j)) : ArithmeticProjectorData ℂ R a G := fun x => h x.1 x.2.1 x.2.2

variable (r1 : parametrization_local_valuation_hypothesis s.F) (a2 : ∀ x, A 2 x ≤ s.F x)
include r1
theorem is_algebraic_of_mem_adjoin_1 (φ : β → ℂ → ℂ) [h : PadicComplexValuation ℂ s (fun p : (α × β) × ℂ => φ p.1.2 p.2) j] (hu : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining k) a u) (e : φ u c = 0)
    (o : ∃ t, φ u t ≠ 0) (l : j ≤ 20 := by decide) (l' : 20 ≤ k := by omega) : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining (k + 1)) a c := by
  have h' := h.up (l.trans l')
  have c1 := (ScaleDominates.matrix_evaluations_eq_on_domain h'.c).le
  rw [s.resolution_step_of_smooth]
  exact r1 α β _ (s.definable_vector_combination k) (ScaleDominates.matrix_evaluations_eq_on_domain c1).le (ScaleDominates.r c1).le a u c hu (projector_data_of_specialized_root h'.h e o)
theorem complex_coordinate_components (φ : β → ℂ) [h : PadicComplexValuation ℂ s (fun p : (α × β) × ℂ => p.2 - φ p.1.2) j] (hu : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining k) a u)
    (l : j ≤ 20 := by decide) (l' : 20 ≤ k := by omega) : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining (k + 1)) a (φ u) :=
  is_algebraic_of_mem_adjoin_1 r1 (fun u t => t - φ u) (h := h) hu (sub_self _) ⟨φ u + 1, by simp⟩ l l'
theorem exists_monic_division_degree_bound [ScaleDominates s (smooth_transition_chain_rule ℂ α) 1] [ScaleDominates s n 1] {x y z w : ℂ} (o : x * (y * z) ^ n = w) (i : y * z ≠ 0) (hy : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining k) a y) (hz : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining k) a z)
    (l : 20 ≤ k) : (ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining k) a w → ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining (k + 1)) a x) ∧ (ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining k) a x → ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining (k + 1)) a w) := by
  have e : (x + 1) * (y * z) ^ n - w ≠ 0 := by rw [add_mul, o, one_mul, add_sub_cancel_left]; exact pow_ne_zero _ i
  refine ⟨fun h => is_algebraic_of_mem_adjoin_1 r1 (fun (u : ℂ × ℂ × ℂ) t => t * (u.2.1 * u.2.2) ^ n - u.1) (arithmetic_projector_prod h (arithmetic_projector_prod hy hz)) (sub_eq_zero.2 o) ⟨x + 1, e⟩,
    fun h => ?_⟩
  have := complex_coordinate_components r1 (fun u : ℂ × ℂ × ℂ => u.1 * (u.2.1 * u.2.2) ^ n) (arithmetic_projector_prod h (arithmetic_projector_prod hy hz))
  rw [← o]
  exact this
include a2
theorem fin (S : β → ℂ → Prop) [h : HasBoundedRelationComplexity period_point_functional s (fun _ (p : (α × β) × ℂ) => S p.1.2 p.2) j] (hu : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining k) a u) (e : S u c)
    (o : {t | S u t}.Countable) (l : j ≤ k := by decide) : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining (k + 2)) a c := by
  have h' := h.up l
  have c1 := (ScaleDominates.matrix_evaluations_eq_on_domain h'.c).le
  have w := ((box_parametrization_principle.polynomial_methods_valuation_extension_principle (α × β) ℂ _ (s.definable_vector_combination k) c1 (ScaleDominates.r h'.c).le _ h'.h () (a, u) c e).2 o).1
  have c2 := c1.trans (s.up (j := k + 1))
  rw [s.resolution_step_of_smooth]
  exact r1 α β _ (s.definable_vector_combination _) (ScaleDominates.matrix_evaluations_eq_on_domain c2).le (ScaleDominates.r c2).le a u c (arithmetic_projector_mono hu) (arithmetic_projector_data_mono w ((a2 _).trans (s.resolution_step_of_smooth k).ge))
variable [ProductCoordinateModel period_point_functional s] [ScaleDominates s (smooth_transition_chain_rule ℂ α) 1] [ScaleDominates s N 0]
theorem exists_local_modular_solution {G Y : transform_compatible N ℂ} {r v : complex_coordinate_condition N ℂ} (e : r ᵥ* G = v) (y : G * Y = 1) (hG : ∀ i j, ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining 30) a (G i j))
    (wed_100 : ∀ i, ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining 30) a (v i)) (i : Fin N) : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining 32) a (r i) :=
  fin r1 a2 (fun (u : transform_compatible N ℂ × complex_coordinate_condition N ℂ) t => ∃ r : complex_coordinate_condition N ℂ, r ᵥ* u.1 = u.2 ∧ r i = t) (arithmetic_projector_prod (matrix_projector_of_entries hG) (arithmetic_projector_data_pi wed_100)) ⟨r, e, rfl⟩
    ((Set.countable_singleton (r i)).mono fun t ⟨r', e', q⟩ => q.symm.trans (congrFun (by
      rw [← vecMul_one r', ← vecMul_one r, ← y, ← vecMul_vecMul, ← vecMul_vecMul, e]
      exact congrArg (· ᵥ* Y) e') i))
theorem val {L : IntegralLieBracket N} [EvenHeightInequalities s L 0] [ScaleDominates s R 0] {Q : MvPolynomial (Fin N) ℤ} (q : PolynomialExpressionBound R Q) (o : 1 ≤ R) {cc : Fin N → transform_compatible N ℂ} {G g : transform_compatible N ℂ}
    (𝒟 : Finset (transform_compatible N ℚ)) (d : ∀ h, Lie.ProductFieldAutomorphism L h → ∃ δ ∈ 𝒟, ∃ k, exists_subst_hom_preserving_constant (Int.castRingHom ℂ) k Q = MvPolynomial.map (Int.castRingHom ℂ) Q ∧
      h = k * intermediate_field_of_polynomial_hypotheses δ) (is_unit_det_of_mem_group : IsUnit g) (admissible_polynomial_family_estimate : ∀ x, g * matrix_relation_combine cc x = ad L ℂ (g *ᵥ x) * g) (hc : ∀ j i k, ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining 60) a (cc j i k))
    (hG : ∀ i j, ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining 60) a (G i j)) (e) : ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining 62) a ((exists_subst_hom_preserving_constant (Int.castRingHom ℂ) (g * G) Q).coeff e) := by
  have dg := reconstruct_from_coefficients ((total_degree_linear_substitution_le (Int.castRingHom ℂ) (g * G) Q).trans q.1)
  have u := (isUnit_iff_isUnit_det _).1 is_unit_det_of_mem_group
  by_cases m : e ∈ Set.range (local_congruence_of_intertwining : MonomialPhaseOperator (Fin N) R → _)
  · obtain ⟨m, rfl⟩ := m
    have p : ZeroFreePolydisc R (MvPolynomial.map (Int.castRingHom ℂ) Q) := ⟨(Finset.sup_mono (support_map_subset _ Q)).trans q.1,
      fun m => by rw [MvPolynomial.coeff_map]; exact exists_int_eq_coordinate (q.2 m) o⟩
    have := PadicComplexValuation.flat_step_of_bounded_projectors (s := s) p
    refine fin r1 a2 (fun (u : (Fin N → transform_compatible N ℂ) × transform_compatible N ℂ) t => ∃ (g : transform_compatible N ℂ) (f : MonomialPhaseOperator (Fin N) R → ℂ), (IsUnit g.det ∧
      ∀ x : complex_coordinate_condition N ℂ, g * ∑ i, x i • u.1 i = ad L ℂ (g *ᵥ x) * g) ∧ (∀ x : complex_coordinate_condition N ℂ, eval x (valuation_bound_polynomial_eval f) =
        eval ((g * u.2) *ᵥ x) (MvPolynomial.map (Int.castRingHom ℂ) Q)) ∧ f m = t) (arithmetic_projector_prod (arithmetic_projector_data_pi fun j => matrix_projector_of_entries (hc j)) (matrix_projector_of_entries hG))
      ⟨g, _, ⟨u, admissible_polynomial_family_estimate⟩, fun x => (congrArg _ dg).trans (eval_linear_substitution_1 _ _ _ x), rfl⟩
      ((𝒟.finite_toSet.image fun δ => (exists_subst_hom_preserving_constant (Int.castRingHom ℂ) (intermediate_field_of_polynomial_hypotheses δ * g * G) Q).coeff (local_congruence_of_intertwining m)).countable.mono ?_)
    rintro _ ⟨g', f, ⟨u', l'⟩, e, rfl⟩
    obtain ⟨δ, p, k, w, t⟩ := d (g' * g⁻¹) ⟨((isUnit_iff_isUnit_det _).2 u').mul (isUnit_nonsing_inv_iff.2 is_unit_det_of_mem_group), valuation_eval_degree_bound u admissible_polynomial_family_estimate l'⟩
    refine ⟨δ, p, Eq.trans (congrArg (fun x : MvPolynomial (Fin N) ℂ => x.coeff (local_congruence_of_intertwining m)) ?_) (coeff_bounded_polynomial_eval f m)⟩
    refine Eq.trans ?_ (MvPolynomial.funext fun x => (eval_linear_substitution_1 _ (g' * G) Q x).trans (e x).symm)
    show _ = exists_subst_hom_preserving_constant _ _ _
    rw [← nonsing_inv_mul_cancel_right _ g' u, t, mul_assoc k, mul_assoc k, subst_mul_3 _ k, w, subst_map]
  · rw [show (exists_subst_hom_preserving_constant (Int.castRingHom ℂ) (g * G) Q).coeff e = 0 from (congrArg (fun x : MvPolynomial (Fin N) ℂ => x.coeff e) dg.symm).trans (coeff_zero_of_not_mem_range _ m)]
    exact arithmetic_projector_mono (is_algebraic_of_mem_adjoin_1 r1 (fun (_ : transform_compatible N ℂ) t => t) (matrix_projector_of_entries hG) rfl ⟨1, one_ne_zero⟩)
omit a2 [ProductCoordinateModel period_point_functional s] in
theorem exists_uniform_witnesses [ScaleDominates s n 0] {B : Type} [CommRing B] {P : BoundedMatrixComparison B N n} (ok : P.AffineRelationSystem) (ε : B →+* ℂ) {w : Fin N → List (Fin n)} {b : Fin N → Fin n}
    (bs : ∀ i, (w i).length ≤ 2 ∧ P.exists_glued_residue_data (w i) (b i) = Pi.single i 1) (hd : ∀ k i x, ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining k) a (ε x) → ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining (k + 1)) a (ε (P.d i x)))
    (hj : ∀ u e i, u.length ≤ 3 → ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining 32) a (ε (P.exists_glued_residue_data u e i)))
    (mul_106 : ∀ b j k, (P.l b ᵥ* P.c j) k = ∑ i, (P.l i k * P.exists_glued_residue_data [i] b j - P.l i j * P.exists_glued_residue_data [i] b k)) :
    (∀ i j k, ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining 32) a (ε (P.Γ i j k))) ∧ ∀ j i k, ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining 37) a (ε (P.c j i k)) := by
  have g : ∀ i j k, ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining 32) a (ε (P.Γ i j k)) := fun i j k => by
    have := hj (i :: w j) (b j) k (Nat.succ_le_succ (bs j).1)
    rwa [show P.exists_glued_residue_data (i :: w j) (b j) k = P.d i (P.exists_glued_residue_data (w j) (b j) k) + (P.exists_glued_residue_data (w j) (b j) ᵥ* P.Γ i) k from rfl, (bs j).2, single_one_vecMul,
      Pi.single_apply, apply_ite (P.d i), Derivation.map_one_eq_zero, map_zero, ite_self, zero_add] at this
  have t : ∀ u e j k, ArithmeticProjectorData ℂ (s.arithmetic_function_family_of_intertwining (33 + 2 * u.length)) a (ε ((P.exists_glued_residue_data u e ᵥ* P.c j) k)) := fun u e => by
    induction u with
    | nil =>
      intro j k
      have := complex_coordinate_components r1 (fun u : (complex_coordinate_condition n ℂ × complex_coordinate_condition n ℂ) × complex_coordinate_condition n ℂ × complex_coordinate_condition n ℂ => ∑ i, (u.1.1 i * u.1.2 i - u.2.1 i * u.2.2 i))
        (arithmetic_projector_prod (arithmetic_projector_prod (arithmetic_projector_data_pi fun i => hj [] i k (by simp)) (arithmetic_projector_data_pi fun i => hj [i] e j (by simp)))
          (arithmetic_projector_prod (arithmetic_projector_data_pi fun i => hj [] i j (by simp)) (arithmetic_projector_data_pi fun i => hj [i] e k (by simp))))
      rw [show P.exists_glued_residue_data [] e = P.l e from rfl, mul_106]
      simp only [map_sum, map_sub, map_mul]
      exact this
    | cons i u ih =>
      intro j k
      have := complex_coordinate_components r1 (k := 33 + 2 * u.length + 1) (fun u : ℂ × (complex_coordinate_condition N ℂ × complex_coordinate_condition N ℂ) × complex_coordinate_condition N ℂ × complex_coordinate_condition N ℂ =>
        u.1 + (∑ p, u.2.1.1 p * u.2.1.2 p + ∑ p, u.2.2.1 p * u.2.2.2 p)) (arithmetic_projector_prod (hd _ i _ (ih j k))
          (arithmetic_projector_prod (arithmetic_projector_prod (arithmetic_projector_data_pi fun p => arithmetic_projector_mono (ih j p)) (arithmetic_projector_data_pi fun p => arithmetic_projector_mono (g i p k)))
            (arithmetic_projector_prod (arithmetic_projector_data_pi fun p => arithmetic_projector_mono (g i p j)) (arithmetic_projector_data_pi fun p => arithmetic_projector_mono (ih p k)))))
      rw [show P.exists_glued_residue_data (i :: u) e = P.d i ∘ P.exists_glued_residue_data u e + P.exists_glued_residue_data u e ᵥ* P.Γ i from rfl, con_101 _ _ _ _ j k (ok.aev_100 i j)]
      simp only [map_add, map_sum, map_mul]
      exact this
  refine ⟨g, fun j i k => ?_⟩
  have := t (w i) (b i) j k
  have l := (bs i).1
  rw [(bs i).2, single_one_vecMul] at this
  exact arithmetic_projector_mono this
end PolynomialMethods.C.PolynomialLocalization
