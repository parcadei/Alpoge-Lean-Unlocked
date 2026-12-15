import P.ValuationReductionOfLocalConditions_M44265
import P.ExistsNormalizedGenericPoint_M85384
set_option autoImplicit false

noncomputable section
open MvPolynomial w_arith w_arith.V.SchemeSetting_1 w_arith.Hyperbolic_1
namespace ProjectiveVarieties_1

theorem hypersurface_of_dominating_basis : dominating_transcendence_basis → bombieri_lang_condition_7 → SmoothHypersurfaces_1.explicit_finite_place_condition → analytic_valuation_condition → SmoothHypersurfaces_1.rooted_direction_relation → SmoothHypersurfaces_1.number_field_polynomial_criterion →
    translated_threshold_valuation_condition := by
  intro exists_injective_aeval_in_adjoin norm_sq_mul_pow_le_sum_of_squares flat_step_of_bounded_projectors h_arg_5032 h_arg_336 sys k E J _ _ _ _ _ p A _ τ δ W κ _ a b p0 fg tb du ex pos hb
  have := (algebraMap k ℂ).charZero
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨1, 1, one_pos, one_ne_zero, fun _ _ _ j => isEmptyElim j⟩
  have := (Subalgebra.fg_iff_finiteType A).1 fg
  obtain ⟨q, z, Y, T, z0, gen, hx, up, back⟩ := sys k E J p A τ κ a b fg fun j => ⟨(hb j).1, by_contra fun n => by
    obtain ⟨φ, h⟩ := SmoothHypersurfaces_1.dedekind_integrality_condition_5.exi_109 (k := k) (hb j).1
    obtain ⟨B, l⟩ := (hb j).2
    have e : ∀ β, a j β = 0 := fun β => not_not.1 fun r => n ⟨β, r⟩
    exact ((l φ).trans_eq (by simp [e])).not_gt (mul_pos (pos.1 φ) (pow_pos (norm_pos_iff.2 h) 2))⟩
  have map_zeta_ratio_inv_action : (z 0 : E) ≠ 0 := fun e => z0 (Subtype.ext e)
  have adjoint_relation_of_local_coordinates : (T 0 : E) ≠ 0 := fun e => Y.x_ne 0 (by rw [hx, e, div_zero])
  obtain ⟨ζ, sp, h_loc_1633, h_arg_5209, dom⟩ := exists_injective_aeval_in_adjoin k E _ p (fun i => (z i : E)) 0 ⟨_, tb⟩ map_zeta_ratio_inv_action gen
  obtain ⟨ξ, h_mem_445, cs⟩ : ∃ ξ : Fin p → E, IsTranscendenceBasis k ξ ∧ ∀ j, (Fin.cons 1 ξ : Fin (p + 1) → E) j = ζ j / ζ 0 := ⟨_, h_arg_5209, SmoothHypersurfaces_1.dedekind_integrality_condition_5.bound_of_adjoint_spectral_condition h_loc_1633⟩
  obtain ⟨B, hB⟩ := up W (fun φ => (pos.1 φ).le) fun j => (hb j).2
  obtain ⟨t, Δ, Z, R, h, ev, local_orbit_comparison, hu, exi_115, sh⟩ := flat_step_of_bounded_projectors k E _ p A τ δ ξ
    (Sum.elim Y.x (Sum.elim (fun i => (z i : E) / ζ 0) ![(ζ 0)⁻¹, ζ 0 / T 0])) ⟨Y⟩ fg tb du ex h_mem_445
  choose mem S hS using hu
  have lifting_relation_term : ∀ P : MvPolynomial (Fin p) k, eval_section_at_point ξ t (Polynomial.C P) = aeval ξ P := fun P => Polynomial.eval₂_C _ _
  have assemble_modular_levels : ∀ (P : MvPolynomial (Fin p) k) y, eval_nested_mv_polynomial (complexify_polynomial (Polynomial.C P)) y = eval y.1 (map (algebraMap k ℂ) P) := fun P y => by
    rw [complexify_polynomial, Polynomial.map_C, eval_nested_mv_polynomial, Polynomial.eval₂_C]
  have key : ∀ (F : Polynomial (MvPolynomial (Fin p) k)) (r : R), eval_section_at_point ξ t F = aeval ξ Δ * (r : E) →
      ∀ y ∈ Z.homogeneous_system_of_integral_extension, eval_nested_mv_polynomial (complexify_polynomial F) y = eval y.1 Z.scaled_ball_mean_le_integral * ev y r := fun F r e y m => by
    obtain ⟨_, e1⟩ := exi_115 F
    obtain ⟨_, e2⟩ := exi_115 (Polynomial.C Δ)
    rw [← e1 y m, local_orbit_comparison.1, ← assemble_modular_levels, ← e2 y m, ← map_mul]
    exact congrArg (ev y) (Subtype.ext (e.trans (congrArg (· * (r : E)) (lifting_relation_term Δ).symm)))
  obtain ⟨Q, entry_condition, hQ⟩ : ∃ Q : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin p) k), Q 0 = Polynomial.C Δ ∧ ∀ b, eval_section_at_point ξ t (Q b) = aeval ξ Δ * Y.x b :=
    ⟨Fin.cons (Polynomial.C Δ) fun i => S (.inl i.succ), rfl, Fin.cases (by rw [Y.x_zero, mul_one]; exact lifting_relation_term Δ) fun i => hS (.inl i.succ)⟩
  obtain ⟨G, g1, g2⟩ : ∃ G : Fin (p + 1) → MvPolynomial (Fin p) k, (∀ j, aeval ξ (G j) = ζ j / ζ 0) ∧
      ∀ (y : Fin p → ℂ) j, eval y (map (algebraMap k ℂ) (G j)) = (Fin.cons 1 y : Fin (p + 1) → ℂ) j :=
    ⟨Fin.cons 1 X, fun j => by rw [← cs]; refine Fin.cases ?_ (fun i => ?_) j <;> simp, fun y j => by refine Fin.cases ?_ (fun i => ?_) j <;> simp⟩
  obtain ⟨c, hc⟩ : ∃ c : R, (c : E) = (ζ 0)⁻¹ := ⟨⟨_, mem (.inr (.inr 0))⟩, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : R, (c' : E) = ζ 0 / T 0 := ⟨⟨_, mem (.inr (.inr 1))⟩, rfl⟩
  obtain ⟨x, commute_ad⟩ : ∃ x : Fin (Y.M + 1) → R, ∀ b, (x b : E) = Y.x b := ⟨fun b => ⟨_, mem (.inl b)⟩, fun _ => rfl⟩
  let ι := Subalgebra.inclusion h
  have symmetric_shear_conjugation : ∀ y, ev y (ι (T 0) * c) ≠ 0 := fun y => left_ne_zero_of_mul_eq_one (b := ev y c') (by
    rw [← map_mul, show ι (T 0) * c * c' = 1 from Subtype.ext (by
      show (T 0 : E) * c * c' = 1
      rw [hc, hc']
      field_simp), map_one])
  choose D hD using fun i => norm_sq_mul_pow_le_sum_of_squares k E _ p ξ t Δ Z (S (.inr (.inl i))) (fun j => Polynomial.C (Δ * G j)) local_orbit_comparison fun O o => (dom i O o).imp fun j l => by
    have e : eval_section_at_point ξ t (Polynomial.C (Δ * G j)) = aeval ξ Δ * (ζ j / ζ 0) := by rw [lifting_relation_term, map_mul, g1]
    show O.valuation (eval_section_at_point ξ t (S _)) ≤ O.valuation (eval_section_at_point ξ t (Polynomial.C (Δ * G j)))
    rw [hS, e, map_mul, map_mul]
    refine mul_le_mul' le_rfl ?_
    show O.valuation ((z i : E) / ζ 0) ≤ _
    rw [div_eq_mul_inv, div_eq_mul_inv, map_mul, map_mul]
    exact mul_le_mul' l le_rfl
  obtain ⟨m, s, s0, sec⟩ := h_arg_336 k E p Y ξ t Δ Z Q (fun y => Real.log (W ((ev y).comp ι) * ‖ev y (ι (T 0) * c)‖ ^ 2)) (|B| * ∑ i, D i) p0 h_mem_445 local_orbit_comparison entry_condition hQ
    (fun U σ u => by
      obtain ⟨ana_103, V, -, hV⟩ := sh U σ u
      exact h_arg_5032 k A p δ W U (fun y => (ev (y, σ y)).comp ι) (fun y => ev (y, σ y) (ι (T 0) * c)) V p0 pos u.1 (fun a => ana_103 (ι a)) (ana_103 _)
        fun y m => ⟨symmetric_shear_conjugation _, hV y m⟩) fun y m => by
      have r : Z.tangent_minor_cross_identity (fun b => complexify_polynomial (Q b)) 1 y = fun b => ev y (x b) := funext fun b => by
        show eval_nested_mv_polynomial (complexify_polynomial (Q b)) y / eval y.1 Z.scaled_ball_mean_le_integral ^ 1 = _
        rw [key _ (x b) ((hQ b).trans (by rw [commute_ad])) y m, pow_one, mul_div_cancel_left₀ _ m.2]
      rw [r]
      refine SmoothHypersurfaces_1.dedekind_integrality_condition_5.bound (o := 0) (c := ev y c) (x := fun b => ev y (x b)) (X := fun b => ev y (ι (T b))) (z := fun i => ev y (ι (z i))) (pos.1 _) (symmetric_shear_conjugation y)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ (fun b => ?_) (hB ((ev y).comp ι)) fun i => SmoothHypersurfaces_1.dedekind_integrality_condition_5.presentation_support_restriction (ξ := y.1) m.2 ?_
      · show ev y (x 0) ≠ 0
        rw [show x 0 = 1 from Subtype.ext ((commute_ad 0).trans Y.x_zero), map_one]
        exact one_ne_zero
      · show _ * ev y (x b) = ev y (ι (T b)) * _
        rw [← map_mul, ← map_mul]
        refine congrArg (ev y) (Subtype.ext ?_)
        show (T 0 : E) * c * x b = T b * c
        rw [commute_ad, hx]
        field_simp
      · have := hD i y m
        rw [key _ (ι (z i) * c) ((hS _).trans (by
          show _ * ((z i : E) / ζ 0) = _ * ((z i : E) * c)
          rw [hc, div_eq_mul_inv])) y m] at this
        simp only [exists_bounded_radical_certificate, assemble_modular_levels] at this
        simp only [map_mul, g2, ← local_orbit_comparison.1] at this
        exact this
  refine ⟨m + 1, s * ζ 0 ^ m / (T 0 : E) ^ (m + 1) * z 0, m.succ_pos,
    mul_ne_zero (div_ne_zero (mul_ne_zero s0 (pow_ne_zero _ h_loc_1633)) (pow_ne_zero _ adjoint_relation_of_local_coordinates)) map_zeta_ratio_inv_action, fun O o => back O m _ fun i => ?_⟩
  obtain ⟨i', l⟩ := SmoothHypersurfaces_1.dedekind_integrality_condition_5.is_unit_of_specialized_block_matrix O o fun i => (z i : E)
  obtain ⟨j, n⟩ := sec i O o
  have n' : O.valuation (s * Y.x i ^ (m + 1)) ≤ O.valuation ((ζ j / ζ 0) ^ m) := by rw [← cs]; exact n
  refine ⟨i', le_trans ?_ (pow_le_pow_left' (l _ (sp j)) m)⟩
  rw [← map_pow, show s * ζ 0 ^ m / (T 0 : E) ^ (m + 1) * (T i : E) ^ (m + 1) = ζ 0 ^ m * (s * Y.x i ^ (m + 1)) by rw [hx, div_pow]; ring,
    show ζ j ^ m = ζ 0 ^ m * (ζ j / ζ 0) ^ m by rw [div_pow]; field_simp, map_mul, map_mul _ (ζ 0 ^ m)]
  exact mul_le_mul' le_rfl n'

end ProjectiveVarieties_1
