module
public import P.CurveLseriesCondition_M07184
public import P.SpecializedWeierstrassInequality_M69547

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open scoped Classical in
def weierstrass_independence_criterion : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) → ∀ m : ℕ, 5 ≤ m →
    ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ)
      (r k : ℕ) (B : ℝ), cusp_form_matches_curve W L f → l_series_condition_1 (W.baseChange ℚ).LFunction G →
      cusp_form_approximation f G r B → ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2 ≤
          3 * (elliptic_height_bound (K 49) : ℝ) ^ 2 * (4 / 3) ^ (k * k) *
            (2 / weierstrass_scale (K 49)) ^ k * B *
            sizeRoot_1 (1 / ((m : ℝ) + 1)) (K m) (weierstrass_conductor_1 W) *
            real_curve_invariant (W.map (Int.castRingHom ℝ)) * point_family_regulator (W.baseChange ℚ) P ∧
        ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
          Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧ ∀ i,
            point_height_1 (W.baseChange ℚ) (Q i) ≤
              (4 / 3) ^ (k * k) * (2 / weierstrass_scale (K 49)) ^ (k - 1) * point_family_regulator (W.baseChange ℚ) P

def weierstrass_independence : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) →
    l_series_parameter_bound (weierstrass_scale (K 49) / 2) (elliptic_height_bound (K 49))

theorem independence_criterion_of_szpiro (h_arg_12815 : point_height_bound_in_terms_of_regulator) (h_arg_9440 : finite_weierstrass_condition_1)
    (h_loc_21809 : weierstrass_effectivity) (hInt : szpiro_pairing_condition) (h_loc_3168 : uniform_error_of_szpiro_bound) :
    weierstrass_independence_criterion := by
  intro K hK m hm W L M f G r k B hD hG hB P hP
  have hS := specialized_weierstrass_inequality hInt h_loc_3168 hK
  obtain ⟨hc, hL⟩ := h_arg_9440 _ hS
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have congruent_one_pow : 1 / ((m : ℝ) + 1) < 1 / 5 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  exact h_arg_12815 _ _ _ _ (by positivity) congruent_one_pow (one_le_of_natural_inequality (hK m)) (hK m) hc hL (h_loc_21809 _ hS)
    W L M f G r k B hD hG hB P hP

theorem weierstrass_independence_of_finite_condition (h_loc_11712 : curve_lseries_condition_1) (h_arg_9440 : finite_weierstrass_condition_1)
    (h_loc_21809 : weierstrass_effectivity) (hInt : szpiro_pairing_condition) (h_loc_3168 : uniform_error_of_szpiro_bound) :
    weierstrass_independence := by
  intro K hK
  have hS := specialized_weierstrass_inequality hInt h_loc_3168 hK
  obtain ⟨hc, hL⟩ := h_arg_9440 _ hS
  exact h_loc_11712 _ _ hc hL (h_loc_21809 _ hS)

end Corollaries_1
