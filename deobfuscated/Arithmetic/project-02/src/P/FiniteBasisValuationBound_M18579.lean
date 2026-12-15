import P.PolynomialParameterBoundOfPowLe_M65275
import P.CommuteOrBoundedCommonMultiple_M03498

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem finite_basis_valuation_bound {L Ω K F W σ : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
    [Algebra F K] [IsAlgClosed K] [AddCommGroup W] [Module K W] [Fintype σ] {o : valuation_index_type σ} {G : Finset W} {e : Basis σ K W}
    {M : σ → is_metric_interpolant K} {E : is_metric_interpolant K} {H : σ → Finset (σ →₀ F)} (h : CompatibleResidueCoordinates L Ω o G e M E H) (S₀ : Finset F) {m : ℕ}
    {α : σ →₀ ℕ} (hα : ∑ i, α i = m) :
    SamePowerClasses L Ω (mono M α + (is_algebraic_of_mem_adjoin_1 K S₀ + (m : ℚ) • E)) (norm_kronecker_eq_mul K S₀ (fun i => (H i).image (· i)) α) := fun V hV => by
  rw [add_left_comm, ← hα, ← mono_add_const, norm_kronecker_eq_mul, vanishing_bound_add, vanishing_bound_add, homogeneous_bound_prod_pow, homogeneous_bound_prod_pow]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [(h i).2.2 V hV]

theorem residue_coordinates_3 : analytic_differential_condition_38 := by
  intro _ hG h_loc_8905 h_loc_15176 h_loc_22617 h_le_2504 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy W σ _ _ _ o G e M hc hσ E H hH S₀ hW
  have := hx.closed
  obtain ⟨C, hC⟩ := h_le_2504 L Ω K t x ht hx B hB F y hy σ S₀ _ hW
  refine ⟨C, fun m I hI => ?_⟩
  obtain ⟨-, h⟩ := h_loc_8905 L Ω K t x ht hx F W σ o G e M hc m I
  obtain ⟨nonvanishing_on_closed_ball_of_frequently, hgr⟩ := h (is_algebraic_of_mem_adjoin_1 K S₀ + (m : ℚ) • E)
  choose! φ p1 p2 projection_eq_of_bracket_eq_zero using h_loc_15176 L Ω K t x ht hx F W σ o G e M hc E H hH S₀ (hW hσ.some).1 m I hI
  obtain ⟨g1, g2⟩ := exists_polynomial_trace_realization_1 hG ht nonvanishing_on_closed_ball_of_frequently (I.biUnion fun α => (prods_1 S₀ (fun i => (H i).image (· i)) α).image (φ α))
    fun V hV s hs => by
      obtain ⟨α, hα, hs⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
      exact p1 α hα r hr V hV
  let _ := weighted_order_ideal_1 o I
  obtain ⟨ν', U', e1, e2, k, -⟩ := h_loc_22617 L Ω K t x ht hx B hB F y hy _ I _ _ _ _ _ hgr g1
  have key := fun α : I => hC α.1 (ν' α) (U' α) ((k α).1.sta_101 (finite_basis_valuation_bound hH S₀ (hI α α.2).1)) fun s hs => by
    obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := g2 (φ α s) (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨α, α.2, Finset.mem_image_of_mem _ hs⟩))
    obtain ⟨eva_104, definable_exists_finite_coefficient_data⟩ := (k α).2 _ bracket_quadratic_form_le fun β hβ => p2 α α.2 s hs β hβ
    have : (lcoeff F α.1).restrictScalars Ω (φ α s) = s := projection_eq_of_bracket_eq_zero α α.2 s hs
    rw [this] at eva_104 definable_exists_finite_coefficient_data
    exact ⟨eva_104, fun b => (definable_exists_finite_coefficient_data b).trans (definable_formula_exists_arrays b)⟩
  refine ⟨_, _, g1, ?_, ?_⟩
  · rw [e1]
    push_cast
    exact Finset.sum_congr rfl fun α _ => by rw [(key α).1, (finite_basis_valuation_bound hH S₀ (hI α α.2).1).polynomial_expression_bound_map_of_monomials.commute_or_bounded_common_multiple hB]
  · have : C * (m + 1) * I.card = ∑ _α : I, C * (m + 1) := by simp [mul_comm]
    rw [e2, this, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    have s := (finite_basis_valuation_bound hH S₀ (hI α α.2).1).polynomial_expression_bound_map_of_monomials
    have := (key α).2
    rw [s.dot_singleton_coordinate hB s, ← (hI α α.2).1]
    push_cast
    exact this

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
