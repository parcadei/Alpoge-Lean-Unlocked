import P.PolynomialRelationCondition_M53518
import P.ExistsHomogeneousDenominator_M70798

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1 w_arith.dyadic_derivation_condition w_arith.dyadic_derivation_condition.AlgebraicSubstructure

namespace w_arith.Hyperbolic_1.Log_1

variable {k K : Type} [Field k] [Field K] [Algebra k K] {s d : ℕ}

def graded_family_of_homogeneous (Y : ProjectiveImageCriterion k K) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k) (hg : ∀ l, (g l).IsHomogeneous d)
    (h : ∃ l, aeval Y.x (g l) ≠ 0) : GradedEquationFamily Y :=
  ⟨1, s, fun _ => g, fun _ => d, 1, fun _ => 0, one_pos, fun _ => hg, fun _ => h⟩

theorem log_form_valuation_bound (Y : ProjectiveImageCriterion k K) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k)
    (hg : ∀ l, (g l).IsHomogeneous d) (h : ∃ l, aeval Y.x (g l) ≠ 0) (O : ValuationSubring K) {p m : ℕ}
    {ω : PluriForm_1 k K p m} (hω : IsLogOn_1 g d Y.x O ω) : (graded_family_of_homogeneous Y g hg h).plane_parametrization_condition O ω := by
  obtain ⟨t, c, z, hc, hz, hsum⟩ := hω
  by_cases hoff : OffBoundary_1 g d Y.x O
  · refine ⟨t, c, z, fun _ _ _ => none, fun a e i => (hz a e i).2 hoff, fun a => ?_, hsum⟩
    simpa [graded_family_of_homogeneous] using hc a
  · simp only [OffBoundary_1, not_forall, not_exists, not_le] at hoff
    obtain ⟨b, -, hb, hlt⟩ := hoff
    obtain ⟨l₀, -⟩ := id h
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (aeval Y.x (g l)))
      ⟨l₀, Finset.mem_univ _⟩
    refine ⟨t, c, z, fun _ _ _ => some (0 : Fin 1), fun a e i => Or.inr ⟨rfl, aeval Y.x (g l) / Y.x b ^ d,
      ⟨b, l, hb, rfl, fun l' => hl l' (Finset.mem_univ _)⟩, hlt l⟩, fun a => ?_, hsum⟩
    simpa [graded_family_of_homogeneous] using hc a

theorem bombieri_lang_height_of_number_field_valuation (hFI : point_transfer_valuation_condition) : polynomial_relation_bombieri_lang_condition := by
  intro k K _ _ _ _ Y n s d g hn hk hg h ⟨trace_bound_of_entry_bounds, m, ω, hind, hreg⟩
  obtain ⟨G, e, hG, h_ne_zero_1114, hfin⟩ := regular_pluriform_independent_ratios hFI hk Y (graded_family_of_homogeneous Y g hg h) hn trace_bound_of_entry_bounds ω hind
    fun i O hO => log_form_valuation_bound Y g hg h O (hreg i O hO)
  refine ⟨G * X 0, e + 1, hG.mul (isHomogeneous_X _ _), by simpa [Y.x_zero] using h_ne_zero_1114, fun F _ _ T hF => ?_⟩
  let φ : Projectivization F (Fin (Y.M + 1) → F) → Fin (Y.M + 1) → F := fun x j => (x.rep 0)⁻¹ * x.rep j
  have eva_108 : ∀ x : Projectivization F (Fin (Y.M + 1) → F), aeval x.rep (G * X 0) ≠ 0 →
      x.rep 0 ≠ 0 ∧ aeval x.rep G ≠ 0 := by
    intro x hx
    rw [map_mul, aeval_X] at hx
    exact ⟨right_ne_zero_of_mul hx, left_ne_zero_of_mul hx⟩
  refine Set.Finite.of_finite_image (f := φ) ((hfin F T hF).subset ?_) ?_
  · rintro _ ⟨x, ⟨hx, h_loc_22605, h_loc_6446⟩, rfl⟩
    obtain ⟨h0, hne_106⟩ := eva_108 x h_loc_22605
    refine ⟨inv_mul_cancel₀ h0, point_character_smul Y hx (inv_ne_zero h0), ?_, fun O hO j b hb hy => Or.inl ?_⟩
    · change aeval (fun i => (x.rep 0)⁻¹ * x.rep i) G ≠ 0
      rw [Ramification_1.aeval_scaled_algebra_map_of_homogeneous hG]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) hne_106
    · obtain ⟨l, hl⟩ := h_loc_6446 O hO b (right_ne_zero_of_mul hb) fun i => by
        have := hy i
        simp only [φ] at this
        rwa [mul_div_mul_left _ _ (inv_ne_zero h0)] at this
      refine ⟨l, ?_⟩
      change 1 ≤ O.valuation (aeval (fun i => (x.rep 0)⁻¹ * x.rep i) (g l) / ((x.rep 0)⁻¹ * x.rep b) ^ d)
      rwa [Ramification_1.aeval_scaled_algebra_map_of_homogeneous (hg l), mul_pow,
        mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero h0))]
  · rintro x ⟨-, h_loc_22605, -⟩ x' ⟨-, h_arg_8537, -⟩ hxx'
    have h0 := (eva_108 x h_loc_22605).1
    rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep x', Projectivization.mk_eq_mk_iff']
    refine ⟨x.rep 0 * (x'.rep 0)⁻¹, funext fun i => ?_⟩
    have hi := congrFun hxx' i
    simp only [φ] at hi
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← hi, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

end w_arith.Hyperbolic_1.Log_1
