import Statements.ZilberPinkConjecture
import P.NormKroneckerEqMul_M76228
import P.CutOutInWeight_M26472

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace ZilberPink_1

variable {n : ℕ}

def toL (L : ZilberPinkConjecture.PureShimura.LieLattice n) : finite_scale_index.IntegralLieBracket n := ⟨L.c, L.alt, L.jac⟩
def integral_bracket_lattice (L : finite_scale_index.IntegralLieBracket n) : ZilberPinkConjecture.PureShimura.LieLattice n := ⟨L.c, L.alt, L.jac⟩
theorem to_l_integral_bracket_lattice (L : finite_scale_index.IntegralLieBracket n) : toL (integral_bracket_lattice L) = L := rfl
theorem of_lattice_to_lattice (L : ZilberPinkConjecture.PureShimura.LieLattice n) : integral_bracket_lattice (toL L) = L := rfl

def toD (D : ZilberPinkConjecture.MixedShimura.Datum n) : ArithmeticMatrix.ApproximateRootTranslations n := ⟨toL D.L, D.w, D.u, D.deg, D.cen, D.low⟩
def mixed_shimura_datum (D : ArithmeticMatrix.ApproximateRootTranslations n) : ZilberPinkConjecture.MixedShimura.Datum n := ⟨integral_bracket_lattice D.L, D.w, D.u, D.deg, D.exists_common_valuation_denominator, D.low⟩
theorem to_datum_of_datum (D : ArithmeticMatrix.ApproximateRootTranslations n) : toD (mixed_shimura_datum D) = D := rfl
theorem of_datum_to_datum (D : ZilberPinkConjecture.MixedShimura.Datum n) : mixed_shimura_datum (toD D) = D := rfl

section pure
variable (L : ZilberPinkConjecture.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem homogeneous_system_of_integral_extension : ZilberPinkConjecture.PureShimura.periodPoints L = finite_scale_index.homogeneous_system_of_integral_extension (toL L) := rfl
theorem dom : ZilberPinkConjecture.PureShimura.hermitianDomain L J₀ = finite_scale_index.prime_quotient_substitution_relations (toL L) J₀ := rfl
theorem mollify_support_and_fderiv : ZilberPinkConjecture.PureShimura.complexDimension L J₀ = finite_scale_index.mollify_support_and_fderiv (toL L) J₀ := rfl
theorem arithmetic_eq_is_arithmetic_subgroup : ZilberPinkConjecture.PureShimura.Arithmetic L J₀ Γ = finite_scale_index.is_arithmetic_subgroup (toL L) J₀ Γ := rfl
theorem exi_118 : ZilberPinkConjecture.PureShimura.Special L J₀ Γ = finite_scale_index.dyadic_derivation_condition (toL L) J₀ Γ := rfl
theorem pure_is_form_eq : ZilberPinkConjecture.PureShimura.IsForm L J₀ Γ = finite_scale_index.IsForm_1 (toL L) J₀ Γ :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩⟩

theorem closed : ZilberPinkConjecture.PureShimura.Closed L J₀ Γ = finite_scale_index.Closed_1 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.Closed finite_scale_index.Closed_1
  rewrite [pure_is_form_eq L J₀ Γ]
  exact rfl

theorem pure_subvariety_eq_matrix_domain : ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ = finite_scale_index.matrix_domain_condition (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.Subvariety finite_scale_index.matrix_domain_condition
  rewrite [closed L J₀ Γ]
  exact rfl

theorem chains : ZilberPinkConjecture.PureShimura.chains L J₀ Γ = finite_scale_index.exists_convex_interpolation_data (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.chains finite_scale_index.exists_convex_interpolation_data
  rewrite [pure_subvariety_eq_matrix_domain L J₀ Γ]
  exact rfl

theorem dim : ZilberPinkConjecture.PureShimura.krullDimension L J₀ Γ = finite_scale_index.dim (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.krullDimension finite_scale_index.dim
  rewrite [chains L J₀ Γ]
  exact rfl

theorem defect : ZilberPinkConjecture.PureShimura.defect L J₀ Γ = finite_scale_index.local_derivation_defect (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.defect finite_scale_index.local_derivation_defect
  rewrite [exi_118 L J₀ Γ, dim L J₀ Γ]
  exact rfl

theorem pure_optimal_eq_domain_pair : ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ = finite_scale_index.domain_pair_condition (toL L) J₀ Γ := by
  funext V W
  unfold ZilberPinkConjecture.PureShimura.Optimal finite_scale_index.domain_pair_condition
  rewrite [pure_subvariety_eq_matrix_domain L J₀ Γ, defect L J₀ Γ]
  exact rfl

theorem pure_atypical_eq : ZilberPinkConjecture.PureShimura.Atypical L J₀ Γ = finite_scale_index.coordinate_triple_condition (toL L) J₀ Γ := by
  funext S V W
  unfold ZilberPinkConjecture.PureShimura.Atypical finite_scale_index.coordinate_triple_condition
  rewrite [exi_118 L J₀ Γ, pure_subvariety_eq_matrix_domain L J₀ Γ, dim L J₀ Γ]
  exact rfl

theorem pure_atypical_finite_eq : ZilberPinkConjecture.PureShimura.AtypFinite L J₀ Γ = finite_scale_index.matrix_differential_condition_5 (toL L) J₀ Γ := by
  unfold ZilberPinkConjecture.PureShimura.AtypFinite finite_scale_index.matrix_differential_condition_5
  rewrite [exi_118 L J₀ Γ, pure_subvariety_eq_matrix_domain L J₀ Γ, pure_atypical_eq L J₀ Γ]
  exact rfl

theorem sound : ZilberPinkConjecture.PureShimura.WellDefined L J₀ Γ = finite_scale_index.search_procedure_spec (toL L) J₀ Γ := by
  unfold ZilberPinkConjecture.PureShimura.WellDefined finite_scale_index.search_procedure_spec
  rewrite [exi_118 L J₀ Γ, pure_subvariety_eq_matrix_domain L J₀ Γ, chains L J₀ Γ]
  exact rfl

theorem comp : ZilberPinkConjecture.PureShimuraBounds.Comp L J₀ Γ = PolynomialMethods.ValuationExtensionWithFrame (toL L) J₀ Γ := by
  funext W Z
  unfold ZilberPinkConjecture.PureShimuraBounds.Comp PolynomialMethods.ValuationExtensionWithFrame
  rewrite [pure_subvariety_eq_matrix_domain L J₀ Γ]
  exact rfl

theorem cut : ZilberPinkConjecture.PureShimuraBounds.CutOutInWeight L J₀ Γ = PolynomialMethods.CutOutInWeight_1 (toL L) J₀ Γ := by
  funext δ V
  unfold ZilberPinkConjecture.PureShimuraBounds.CutOutInWeight PolynomialMethods.CutOutInWeight_1
  rewrite [pure_is_form_eq L J₀ Γ]
  exact rfl

theorem pure_optimal_bound_eq_genus_bound : ZilberPinkConjecture.PureShimuraBounds.OptimalBound L J₀ Γ = PolynomialMethods.uniform_genus_bound (toL L) J₀ Γ := by
  funext C
  unfold ZilberPinkConjecture.PureShimuraBounds.OptimalBound PolynomialMethods.uniform_genus_bound
  rewrite [closed L J₀ Γ, cut L J₀ Γ, pure_optimal_eq_domain_pair L J₀ Γ, comp L J₀ Γ]
  exact rfl

theorem pure_shimura_optimal_finite :
    (ZilberPinkConjecture.PureShimura.WellDefined L J₀ Γ ∧
      (∀ V, ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ V → {W | ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ V W}.Finite) ∧
        ZilberPinkConjecture.PureShimura.AtypFinite L J₀ Γ) =
    (finite_scale_index.search_procedure_spec (toL L) J₀ Γ ∧
      (∀ V, finite_scale_index.matrix_domain_condition (toL L) J₀ Γ V → {W | finite_scale_index.domain_pair_condition (toL L) J₀ Γ V W}.Finite) ∧
        finite_scale_index.matrix_differential_condition_5 (toL L) J₀ Γ) := by
  rewrite [sound L J₀ Γ, pure_subvariety_eq_matrix_domain L J₀ Γ, pure_optimal_eq_domain_pair L J₀ Γ, pure_atypical_finite_eq L J₀ Γ]
  exact rfl

end pure

theorem closed_eq_internal : @ZilberPinkConjecture.OptimalSubvarieties.Closed = @is_admissible_matrix.Closed_1 := rfl
theorem subvariety_eq_matrix_domain_condition : @ZilberPinkConjecture.OptimalSubvarieties.Subvariety = @is_admissible_matrix.matrix_domain_condition := rfl
theorem optimal_eq_domain_pair_condition : @ZilberPinkConjecture.OptimalSubvarieties.Optimal = @is_admissible_matrix.domain_pair_condition := rfl
theorem zilber_pink_holds_eq : @ZilberPinkConjecture.OptimalSubvarieties.ZilberPinkHolds = @is_admissible_matrix.SmallParameterValuation := rfl

section theta_coordinate_value_pow_four_transform
variable (D : ZilberPinkConjecture.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem mixed_period_points_eq : ZilberPinkConjecture.MixedShimura.periodPoints D = ArithmeticMatrix.homogeneous_system_of_integral_extension (toD D) := rfl
theorem hermitian_domain_eq_prime_quotient_relations : ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀ = ArithmeticMatrix.prime_quotient_substitution_relations (toD D) μ₀ := rfl
theorem complex_dimension_eq_mollify_support_and_fderiv : ZilberPinkConjecture.MixedShimura.complexDimension D μ₀ = ArithmeticMatrix.mollify_support_and_fderiv (toD D) μ₀ := rfl
theorem mixed_arithmetic_eq : ZilberPinkConjecture.MixedShimura.Arithmetic D μ₀ Γ = ArithmeticMatrix.is_arithmetic_subgroup (toD D) μ₀ Γ := rfl
theorem mixed_special_eq_dyadic_derivation_condition : ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ = ArithmeticMatrix.dyadic_derivation_condition (toD D) μ₀ Γ := rfl
theorem mixed_is_form_eq : ZilberPinkConjecture.MixedShimura.IsForm D μ₀ Γ = ArithmeticMatrix.IsForm_1 (toD D) μ₀ Γ :=
  funext fun _ => funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩⟩

theorem mixed_shimura_forms_eq : ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ = ArithmeticMatrix.filtered_piece_le_homogeneous_image (toD D) μ₀ Γ := by
  unfold ZilberPinkConjecture.MixedShimura.forms ArithmeticMatrix.filtered_piece_le_homogeneous_image
  rewrite [mixed_is_form_eq D μ₀ Γ]
  exact rfl

theorem mixed_forms_le_eq : ZilberPinkConjecture.MixedShimuraBounds.formsLe D μ₀ Γ = ArithmeticAlgebra.bounded_degree_functions_1 (toD D) μ₀ Γ := by
  funext δ
  unfold ZilberPinkConjecture.MixedShimuraBounds.formsLe ArithmeticAlgebra.bounded_degree_functions_1
  rewrite [mixed_is_form_eq D μ₀ Γ]
  exact rfl

theorem mixed_cut_out_in_weight_eq : ZilberPinkConjecture.MixedShimuraBounds.CutOutInWeight D μ₀ Γ = ArithmeticAlgebra.CutOutInWeight_1 (toD D) μ₀ Γ := by
  funext δ V
  unfold ZilberPinkConjecture.MixedShimuraBounds.CutOutInWeight ArithmeticAlgebra.CutOutInWeight_1
  rewrite [mixed_forms_le_eq D μ₀ Γ]
  exact rfl

theorem optimal_within_eq_ideal_rank : ZilberPinkConjecture.MixedShimuraBounds.OptimalWithin D μ₀ Γ = ArithmeticAlgebra.ideal_rank_relation (toD D) μ₀ Γ := by
  funext V W
  unfold ZilberPinkConjecture.MixedShimuraBounds.OptimalWithin ArithmeticAlgebra.ideal_rank_relation
  rewrite [mixed_shimura_forms_eq D μ₀ Γ]
  exact rfl

theorem mixed_complexity_eq : ZilberPinkConjecture.MixedShimuraBounds.Comp D μ₀ Γ = ArithmeticAlgebra.ValuationExtensionWithFrame (toD D) μ₀ Γ := by
  funext W Z
  unfold ZilberPinkConjecture.MixedShimuraBounds.Comp ArithmeticAlgebra.ValuationExtensionWithFrame
  rewrite [mixed_shimura_forms_eq D μ₀ Γ]
  exact rfl

theorem mixed_optimal_bound_eq_genus_bound : ZilberPinkConjecture.MixedShimuraBounds.OptimalBound D μ₀ Γ = ArithmeticAlgebra.uniform_genus_bound (toD D) μ₀ Γ := by
  funext C
  unfold ZilberPinkConjecture.MixedShimuraBounds.OptimalBound ArithmeticAlgebra.uniform_genus_bound
  rewrite [mixed_shimura_forms_eq D μ₀ Γ, mixed_cut_out_in_weight_eq D μ₀ Γ, optimal_within_eq_ideal_rank D μ₀ Γ, mixed_complexity_eq D μ₀ Γ]
  exact rfl

theorem mixed_shimura_zilber_pink_holds :
    ZilberPinkConjecture.OptimalSubvarieties.ZilberPinkHolds (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀) (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ) (ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ) (ZilberPinkConjecture.MixedShimura.OrbitEquivalent D Γ)
      (ZilberPinkConjecture.MixedShimura.complexDimension D μ₀ - Module.finrank ℚ D.u) =
    is_admissible_matrix.SmallParameterValuation (ArithmeticMatrix.prime_quotient_substitution_relations (toD D) μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image (toD D) μ₀ Γ) (ArithmeticMatrix.dyadic_derivation_condition (toD D) μ₀ Γ) (ArithmeticMatrix.Eqv (toD D) Γ)
      (ArithmeticMatrix.mollify_support_and_fderiv (toD D) μ₀ - Module.finrank ℚ (toD D).u) := by
  rewrite [mixed_shimura_forms_eq D μ₀ Γ, mixed_special_eq_dyadic_derivation_condition D μ₀ Γ, hermitian_domain_eq_prime_quotient_relations D μ₀, complex_dimension_eq_mollify_support_and_fderiv D μ₀, zilber_pink_holds_eq]
  exact rfl

end theta_coordinate_value_pow_four_transform

theorem pure_zilber_pink_iff : ZilberPinkConjecture.PureShimura.ZilberPink ↔ finite_scale_index.matrix_differential_hypothesis_1 :=
  ⟨fun h n L J₀ Γ a b => (pure_shimura_optimal_finite (integral_bracket_lattice L) J₀ Γ).mp (h n (integral_bracket_lattice L) J₀ Γ a b),
   fun h n L J₀ Γ a b => (pure_shimura_optimal_finite L J₀ Γ).mpr (h n (toL L) J₀ Γ a b)⟩

theorem mixed_zilber_pink_iff : ZilberPinkConjecture.MixedShimura.ZilberPink ↔ ArithmeticMatrix.matrix_differential_hypothesis_1 :=
  ⟨fun h n D μ₀ Γ a b => (mixed_shimura_zilber_pink_holds (mixed_shimura_datum D) μ₀ Γ).mp (h n (mixed_shimura_datum D) μ₀ Γ a b),
   fun h n D μ₀ Γ a b => (mixed_shimura_zilber_pink_holds D μ₀ Γ).mpr (h n (toD D) μ₀ Γ a b)⟩

theorem pure_effective_bound_iff : ZilberPinkConjecture.PureShimuraBounds.EffectiveBound ↔ PolynomialMethods.genus_bound_core_condition :=
  ⟨fun h n L J₀ Γ s a b c => (congrFun (pure_optimal_bound_eq_genus_bound (integral_bracket_lattice L) J₀ Γ) _).mp (h n (integral_bracket_lattice L) J₀ Γ s a b c),
   fun h n L J₀ Γ s a b c => (congrFun (pure_optimal_bound_eq_genus_bound L J₀ Γ) _).mpr (h n (toL L) J₀ Γ s a b c)⟩

theorem mixed_effective_bound_iff : ZilberPinkConjecture.MixedShimuraBounds.EffectiveBound ↔ ArithmeticAlgebra.genus_bound_core_condition :=
  ⟨fun h n D μ₀ Γ s a b c => (congrFun (mixed_optimal_bound_eq_genus_bound (mixed_shimura_datum D) μ₀ Γ) _).mp (h n (mixed_shimura_datum D) μ₀ Γ s a b c),
   fun h n D μ₀ Γ s a b c => (congrFun (mixed_optimal_bound_eq_genus_bound D μ₀ Γ) _).mpr (h n (toD D) μ₀ Γ s a b c)⟩

theorem iff : ZilberPinkConjecture.Statement ↔ finite_scale_index.matrix_differential_hypothesis_1 ∧ ArithmeticMatrix.matrix_differential_hypothesis_1 ∧ PolynomialMethods.genus_bound_core_condition ∧ ArithmeticAlgebra.genus_bound_core_condition :=
  and_congr pure_zilber_pink_iff (and_congr mixed_zilber_pink_iff (and_congr pure_effective_bound_iff mixed_effective_bound_iff))

end ZilberPink_1
