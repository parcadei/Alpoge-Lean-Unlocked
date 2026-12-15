import P.AffineRatioCoverBounds_M31453

noncomputable section
namespace w_arith.UniformTestBounds.ValuationRestriction_5
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [Field L] [Algebra K L] {R : Subring K} {f z : L} {p q G : K[X][Y]}

def analytic_family_algebra (R : Subring K) : Subring K[X][Y] := (mapRingHom (mapRingHom R.subtype)).range

theorem mem_family_algebra_iff_coeff : p ∈ analytic_family_algebra R ↔ ∀ i j, (p.coeff i).coeff j ∈ R := by
  refine (lifts_iff_coeff_lifts (f := mapRingHom R.subtype) p).trans (forall_congr' fun i => ?_)
  refine (lifts_iff_coeff_lifts (f := R.subtype) (p.coeff i)).trans (forall_congr' fun j => ?_)
  simp

theorem coeff_derivative_inner (n : ℕ) : (deriv_coordinate_ratio p).coeff n = derivative (p.coeff n) := by
  rw [deriv_coordinate_ratio, coeff_sum, Polynomial.sum, Finset.sum_eq_single n]
  · simp
  · intro m _ h; simp [coeff_monomial, h]
  · intro h; simp [notMem_support_iff.1 h]

theorem deriv_coordinate_ratio_add : deriv_coordinate_ratio (p + q) = deriv_coordinate_ratio p + deriv_coordinate_ratio q := by ext1; simp [coeff_derivative_inner]

theorem deriv_coordinate_ratio_sub : deriv_coordinate_ratio (p - q) = deriv_coordinate_ratio p - deriv_coordinate_ratio q := by ext1; simp [coeff_derivative_inner]

theorem deriv_coordinate_ratio_mul : deriv_coordinate_ratio (p * q) = deriv_coordinate_ratio p * q + p * deriv_coordinate_ratio q := by
  ext1; simp [coeff_derivative_inner, coeff_mul, Finset.sum_add_distrib]

theorem deriv_coordinate_constant (a : K[X]) : deriv_coordinate_ratio (C a) = C (derivative a) := by
  ext1 n; rw [coeff_derivative_inner, coeff_C, coeff_C]; split_ifs <;> simp

theorem coordinate_derivation_y : deriv_coordinate_ratio (Y : K[X][Y]) = 0 := by
  ext1 n; rw [coeff_derivative_inner, coeff_X]; split_ifs <;> simp

theorem derivative_coordinate_ratio : derivative (deriv_coordinate_ratio p) = deriv_coordinate_ratio (derivative p) := by
  ext1 n; simp [coeff_derivative_inner, coeff_derivative]

theorem derivative_ratio_coeff_mem (h : p ∈ analytic_family_algebra R) : deriv_coordinate_ratio p ∈ analytic_family_algebra R := mem_family_algebra_iff_coeff.2 fun i j => by
  rw [coeff_derivative_inner, coeff_derivative]
  exact mul_mem (mem_family_algebra_iff_coeff.1 h _ _) (add_mem (natCast_mem _ _) (one_mem _))

theorem derivative_coeff_coeff_mem_subring (h : p ∈ analytic_family_algebra R) : derivative p ∈ analytic_family_algebra R := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨derivative q, by simp⟩

theorem affine_ratio_bound (h : p ∈ analytic_family_algebra R) : fde_100 p ∈ analytic_family_algebra R :=
  sub_mem (mul_mem (derivative_ratio_coeff_mem (derivative_ratio_coeff_mem h)) (derivative_coeff_coeff_mem_subring (derivative_coeff_coeff_mem_subring h))) (pow_mem (derivative_ratio_coeff_mem (derivative_coeff_coeff_mem_subring h)) _)

theorem constant_mem_analytic_family {a : K} (h : a ∈ R) : (C (C a) : K[X][Y]) ∈ analytic_family_algebra R := ⟨C (C ⟨a, h⟩), by simp⟩

theorem variable_mem_neg_weight : (C X : K[X][Y]) ∈ analytic_family_algebra R := ⟨C X, by simp⟩

theorem variable_mem_analytic_family : (Y : K[X][Y]) ∈ analytic_family_algebra R := ⟨Y, by simp⟩

theorem mem_analytic_algebra_of_monic_mul (hG : G ∈ analytic_family_algebra R) (m : G.Monic) (h : G * q ∈ analytic_family_algebra R) : q ∈ analytic_family_algebra R := by
  obtain ⟨G', rfl⟩ := hG
  obtain ⟨p', e⟩ := h
  have m' : G'.Monic := (map_injective _ R.subtype_injective).monic_map_iff.2 m
  refine ⟨p' /ₘ G', ?_⟩
  simp only [coe_mapRingHom] at e m ⊢
  rw [map_divByMonic _ m', e, mul_divByMonic_cancel_left _ m]

theorem aeval_aeval_mem_subring (h : p ∈ analytic_family_algebra R) : aevalAeval f z p ∈ gen R {f, z} := by
  obtain ⟨q, rfl⟩ := h
  induction q using Polynomial.induction_on with
  | C a =>
    induction a using Polynomial.induction_on with
    | C a => simpa using algebra_map_mem_gen_1 a.2
    | add a b ha hb => simpa using add_mem ha hb
    | monomial n a ih => simpa using mul_mem (algebra_map_mem_gen_1 a.2) (pow_mem (coordinate_mem_generated_field (by simp)) _)
  | add a b ha hb => simpa using add_mem ha hb
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul]
    exact mul_mem ih (coordinate_mem_generated_field (by simp))

theorem exists_eval_encoding {y : L} (h : y ∈ gen R {f, z}) : ∃ p ∈ analytic_family_algebra R, aevalAeval f z p = y := by
  refine (gen_mono_of_span_le (C := (analytic_family_algebra R).map (aevalAeval f z : K[X][Y] →ₐ[K] L).toRingHom)).2 ⟨fun a ha => ?_, ?_⟩ h
  · exact ⟨_, constant_mem_analytic_family ha, by simp⟩
  · rintro _ (rfl | rfl)
    · exact ⟨_, variable_mem_neg_weight, by simp⟩
    · exact ⟨_, variable_mem_analytic_family, by simp⟩

theorem value_direct_sum_ge_log_card (d : Derivation K L L) (p : K[X][Y]) :
    d (aevalAeval f z p) = aevalAeval f z (deriv_coordinate_ratio p) * d f + aevalAeval f z (derivative p) * d z := by
  induction p using Polynomial.induction_on with
  | C a => simp [deriv_coordinate_constant]
  | add a b ha hb => simp only [map_add, deriv_coordinate_ratio_add, ha, hb]; ring
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, d.leibniz, ih, deriv_coordinate_ratio_mul (q := Y), derivative_mul (g := Y), coordinate_derivation_y]
    simp only [map_add, map_mul, aevalAeval_Y, smul_eq_mul, derivative_X, map_one, map_zero]
    ring

end w_arith.UniformTestBounds.ValuationRestriction_5
