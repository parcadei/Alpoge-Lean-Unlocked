import Statements.VojtaConjecture
import P.PolynomialBoundedMono_M11458

noncomputable section

set_option smartUnfolding false in
theorem VojtaConjectureDefinitions_2.abc_tower_eq : @VojtaConjecture.AbcStatement.tower = @AbcStatement_1.tower_1 := rfl

theorem VojtaConjectureDefinitions_2.five_exponentials_eq_arithmetic_form : @VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.fiveExponentials = @w_arith.V.number_field_polynomial_2.vojta_parameter_bound := by
  funext b
  unfold VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.fiveExponentials w_arith.V.number_field_polynomial_2.vojta_parameter_bound
  rw [VojtaConjectureDefinitions_2.abc_tower_eq]

theorem VojtaConjectureDefinitions_2.unique_index_of_valuation_lt_one : @VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.threeFold = @w_arith.V.number_field_polynomial_2.vojta_index_bound := by
  funext b j
  unfold VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.threeFold w_arith.V.number_field_polynomial_2.vojta_index_bound
  rw [VojtaConjectureDefinitions_2.abc_tower_eq]

set_option smartUnfolding false in
theorem VojtaConjectureDefinitions_2.definitions_eq_2 :
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.w_arith.V.EffectiveForm_1.Bounded_1 ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.w_arith.V.EffectiveForm_1.Exceptional_1 ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.w_arith.V.EffectiveForm_1.Alg_102 ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.generatedField = @_root_.w_arith.V.EffectiveForm_1.gen ∧
    @_root_.VojtaConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsRegularAt.{0} = @_root_.w_arith.V.SchemeSetting_1.formal_series_relation.{0} ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place = @_root_.w_arith.MonotoneChainCompleteness.Place_1 ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.norm = @_root_.w_arith.MonotoneChainCompleteness.Place_1.norm ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.logNorm = @_root_.w_arith.MonotoneChainCompleteness.Place_1.log_residue_norm ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.bound = @_root_.w_arith.MonotoneChainCompleteness.Place_1.bound ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Place.LiesOver = @_root_.w_arith.MonotoneChainCompleteness.Place_1.height_one_prime_extension_condition ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.IsPartOfParameters = @_root_.w_arith.MonotoneChainCompleteness.local_ring_coordinate_condition ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.HasNormalCrossings = @_root_.w_arith.MonotoneChainCompleteness.local_equation_condition ∧
    @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.factorial = @_root_.w_arith.MonotoneChainCompleteness.counting_profile_condition_factorial ∧
    @_root_.VojtaConjecture.Arithmetic.TowerBounds.weilTerm = @_root_.w_arith.HeightOneArithmetic.vojta_place_constant ∧
    @_root_.VojtaConjecture.Arithmetic.TowerBounds.logRoot = @_root_.w_arith.HeightOneArithmetic.vojta_field_constant :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace VojtaConjectureDefinitions_2.VojtaConjectureDefinitions_1

variable {k : Type} [Field k]

@[reducible] def var (V : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k) : _root_.w_arith.MonotoneChainCompleteness.ProperIntegralVariety k :=
  @_root_.w_arith.MonotoneChainCompleteness.ProperIntegralVariety.mk k _ V.X V.toBase V.isIntegral V.isProper V.dim V.smooth V.algebra V.algebraMap_eq

variable {V : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k}

def pt {F : Type} [Field F] [Algebra k F] (P : V.Point F) : (var V).FieldValuedPoint F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def sum_vanishes_iff_on_uniqueness_sets {F : Type} [Field F] [Algebra k F] (P : (var V).FieldValuedPoint F) : V.Point F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def exists_monic_division_degree_bound (D : V.Divisor) : (var V).CartierDivisor := ⟨D.eqn, D.locally⟩

def lie_hom_of_commutator (l : V.LocalHeight) : (var V).local_model := fun F _ _ _ P w => l F (sum_vanishes_iff_on_uniqueness_sets P) w

def analytic_estimate_of_homogeneous_cone [NumberField k] {q s : ℕ} (𝒜 : V.Atlas q s) : (var V).PolynomialReconstructionConditions q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.coordinates, 𝒜.ne_zero, 𝒜.generates, 𝒜.independent⟩

def lta [NumberField k] {q s : ℕ} (𝒜 : (var V).PolynomialReconstructionConditions q s) : V.Atlas q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.exists_derivation_test_family, 𝒜.ne_zero, 𝒜.local_ratio_and_ne_zero, 𝒜.independent⟩

def exists_limit_polynomial_system [NumberField k] {K D A : V.Divisor} {g : ℕ} (Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g) :
    _root_.w_arith.HeightOneArithmetic.Data_1 (exists_monic_division_degree_bound K) (exists_monic_division_degree_bound D) (exists_monic_division_degree_bound A) g :=
  ⟨Δ.q, Δ.s, analytic_estimate_of_homogeneous_cone Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

def vojta_tower_bounds [NumberField k] {K D A : V.Divisor} {g : ℕ} (Δ : _root_.w_arith.HeightOneArithmetic.Data_1 (exists_monic_division_degree_bound K) (exists_monic_division_degree_bound D) (exists_monic_division_degree_bound A) g) :
    _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g :=
  ⟨Δ.q, Δ.s, lta Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

theorem weierstrass_prime_specialization {D : V.Divisor} {l : V.LocalHeight} (h : D.IsWeilFunction l) : (exists_monic_division_degree_bound D).divisor_place_condition (lie_hom_of_commutator l) := by
  intro x
  obtain ⟨U, f, s, t, h1, h2, h3, h4⟩ := h x
  refine ⟨U, f, s, t, h1, h2, h3, fun N => ?_⟩
  obtain ⟨N', h5⟩ := h4 N
  exact ⟨N', fun F _ _ _ P w => h5 F (sum_vanishes_iff_on_uniqueness_sets P) w⟩

theorem limit_system_vojta_estimate [NumberField k] {K D A : V.Divisor} {g : ℕ} {Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.LocalHeight} {N : ℕ+}
    (h : Δ.IsModulus e ε lK lD lA N) : (exists_limit_polynomial_system Δ).vojta_estimate_condition e ε (lie_hom_of_commutator lK) (lie_hom_of_commutator lD) (lie_hom_of_commutator lA) N :=
  ⟨fun F _ _ _ P w i => h.1 F (sum_vanishes_iff_on_uniqueness_sets P) w i, fun F _ _ _ P w i => h.2.1 F (sum_vanishes_iff_on_uniqueness_sets P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (sum_vanishes_iff_on_uniqueness_sets P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (sum_vanishes_iff_on_uniqueness_sets P) hP⟩

theorem modOf [NumberField k] {K D A : V.Divisor} {g : ℕ} {Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.LocalHeight} {N : ℕ+}
    (h : (exists_limit_polynomial_system Δ).vojta_estimate_condition e ε (lie_hom_of_commutator lK) (lie_hom_of_commutator lD) (lie_hom_of_commutator lA) N) : Δ.IsModulus e ε lK lD lA N :=
  ⟨fun F _ _ _ P w i => h.1 F (pt P) w i, fun F _ _ _ P w i => h.2.1 F (pt P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (pt P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (pt P) hP⟩

theorem sharp_mordell_all_nested_bound_iff_growth {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (H : _root_.w_arith.HeightOneArithmetic.vojta_bound_condition_1 G T) :
    _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaExplicitWith G T := by
  intro k _ _ V K D A hK hD hA
  obtain ⟨⟨g₀, ⟨h_loc_24364⟩⟩, h⟩ := H k (var V) (exists_monic_division_degree_bound K) (exists_monic_division_degree_bound D) (exists_monic_division_degree_bound A) hK hD hA
  refine ⟨⟨g₀, ⟨vojta_tower_bounds h_loc_24364⟩⟩, fun g Δ => ⟨(h g (exists_limit_polynomial_system Δ)).1, fun ε hε lK lD lA => ?_⟩⟩
  obtain ⟨h1, h2⟩ := (h g (exists_limit_polynomial_system Δ)).2 ε hε (lie_hom_of_commutator lK) (lie_hom_of_commutator lD) (lie_hom_of_commutator lA)
  refine ⟨fun a b c => ?_, fun N hN S F _ _ _ P B hP => h2 N (limit_system_vojta_estimate hN) S F (pt P) B hP⟩
  obtain ⟨N, hN⟩ := h1 (weierstrass_prime_specialization a) (weierstrass_prime_specialization b) (weierstrass_prime_specialization c)
  exact ⟨N, modOf hN⟩

theorem both (H : _root_.w_arith.HeightOneArithmetic.vojta_conjecture_1) : _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaBothDegrees := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨h1, Z, B, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, h2⟩ := H k (var V) (exists_monic_division_degree_bound K) (exists_monic_division_degree_bound D) (exists_monic_division_degree_bound A) hK hD hA ε hε
  refine ⟨fun r => ?_, Z, B, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, fun S lK lD lA a b c => ?_⟩
  · obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, h3⟩ := h1 r
    refine ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, fun S lK lD lA a b c => ?_⟩
    obtain ⟨C, h4⟩ := h3 S (lie_hom_of_commutator lK) (lie_hom_of_commutator lD) (lie_hom_of_commutator lA) (weierstrass_prime_specialization a) (weierstrass_prime_specialization b) (weierstrass_prime_specialization c)
    exact ⟨C, fun F _ _ _ hr P hP => h4 F hr (pt P) hP⟩
  · obtain ⟨C, h4⟩ := h2 S (lie_hom_of_commutator lK) (lie_hom_of_commutator lD) (lie_hom_of_commutator lA) (weierstrass_prime_specialization a) (weierstrass_prime_specialization b) (weierstrass_prime_specialization c)
    exact ⟨C, fun F _ _ _ P hP => h4 F (pt P) hP⟩

end VojtaConjectureDefinitions_2.VojtaConjectureDefinitions_1

namespace VojtaConjectureDefinitions_2.VojtaHeights

variable {k : Type} [Field k]

@[reducible] def var (V : _root_.w_arith.MonotoneChainCompleteness.ProperIntegralVariety k) : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k :=
  @_root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety.mk k _ V.X V.toBase V.isIntegral V.isProper V.dim V.smooth V.algebra V.algebraMap_eq

variable {V : _root_.w_arith.MonotoneChainCompleteness.ProperIntegralVariety k}

def pt {F : Type} [Field F] [Algebra k F] (P : V.FieldValuedPoint F) : (var V).Point F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def sum_vanishes_iff_on_uniqueness_sets {F : Type} [Field F] [Algebra k F] (P : (var V).Point F) : V.FieldValuedPoint F := ⟨P.pt, P.eval, P.isLocalHom, P.eval_const⟩

def exists_monic_division_degree_bound (D : V.CartierDivisor) : (var V).Divisor := ⟨D.eqn, D.locally⟩

def lie_hom_of_commutator (l : V.local_model) : (var V).LocalHeight := fun F _ _ _ P w => l F (sum_vanishes_iff_on_uniqueness_sets P) w

def analytic_estimate_of_homogeneous_cone [NumberField k] {q s : ℕ} (𝒜 : V.PolynomialReconstructionConditions q s) : (var V).Atlas q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.exists_derivation_test_family, 𝒜.ne_zero, 𝒜.local_ratio_and_ne_zero, 𝒜.independent⟩

def lta [NumberField k] {q s : ℕ} (𝒜 : (var V).Atlas q s) : V.PolynomialReconstructionConditions q s :=
  ⟨𝒜.U, 𝒜.t, 𝒜.base, 𝒜.covers, 𝒜.coordinates, 𝒜.ne_zero, 𝒜.generates, 𝒜.independent⟩

def exists_limit_polynomial_system [NumberField k] {K D A : V.CartierDivisor} {g : ℕ} (Δ : _root_.w_arith.HeightOneArithmetic.Data_1 K D A g) :
    _root_.VojtaConjecture.Arithmetic.TowerBounds.Data (exists_monic_division_degree_bound K) (exists_monic_division_degree_bound D) (exists_monic_division_degree_bound A) g :=
  ⟨Δ.q, Δ.s, analytic_estimate_of_homogeneous_cone Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

def vojta_tower_bounds [NumberField k] {K D A : V.CartierDivisor} {g : ℕ} (Δ : _root_.VojtaConjecture.Arithmetic.TowerBounds.Data (exists_monic_division_degree_bound K) (exists_monic_division_degree_bound D) (exists_monic_division_degree_bound A) g) :
    _root_.w_arith.HeightOneArithmetic.Data_1 K D A g :=
  ⟨Δ.q, Δ.s, lta Δ.atlas, Δ.φ, Δ.κ, Δ.h, Δ.a, Δ.m, Δ.σ, Δ.nonempty, Δ.size, Δ.form, Δ.equations, Δ.sections⟩

theorem weierstrass_prime_specialization {D : V.CartierDivisor} {l : V.local_model} (h : D.divisor_place_condition l) : (exists_monic_division_degree_bound D).IsWeilFunction (lie_hom_of_commutator l) := by
  intro x
  obtain ⟨U, f, s, t, h1, h2, h3, h4⟩ := h x
  refine ⟨U, f, s, t, h1, h2, h3, fun N => ?_⟩
  obtain ⟨N', h5⟩ := h4 N
  exact ⟨N', fun F _ _ _ P w => h5 F (sum_vanishes_iff_on_uniqueness_sets P) w⟩

theorem limit_system_vojta_estimate [NumberField k] {K D A : V.CartierDivisor} {g : ℕ} {Δ : _root_.w_arith.HeightOneArithmetic.Data_1 K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.local_model} {N : ℕ+}
    (h : Δ.vojta_estimate_condition e ε lK lD lA N) : (exists_limit_polynomial_system Δ).IsModulus e ε (lie_hom_of_commutator lK) (lie_hom_of_commutator lD) (lie_hom_of_commutator lA) N :=
  ⟨fun F _ _ _ P w i => h.1 F (sum_vanishes_iff_on_uniqueness_sets P) w i, fun F _ _ _ P w i => h.2.1 F (sum_vanishes_iff_on_uniqueness_sets P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (sum_vanishes_iff_on_uniqueness_sets P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (sum_vanishes_iff_on_uniqueness_sets P) hP⟩

theorem modOf [NumberField k] {K D A : V.CartierDivisor} {g : ℕ} {Δ : _root_.w_arith.HeightOneArithmetic.Data_1 K D A g} {e : ℕ} {ε : ℝ}
    {lK lD lA : V.local_model} {N : ℕ+}
    (h : (exists_limit_polynomial_system Δ).IsModulus e ε (lie_hom_of_commutator lK) (lie_hom_of_commutator lD) (lie_hom_of_commutator lA) N) : Δ.vojta_estimate_condition e ε lK lD lA N :=
  ⟨fun F _ _ _ P w i => h.1 F (pt P) w i, fun F _ _ _ P w i => h.2.1 F (pt P) w i,
    fun F _ _ _ P w i => h.2.2.1 F (pt P) w i, fun he F _ _ _ P hP => h.2.2.2 he F (pt P) hP⟩

theorem sharp_mordell_all_nested_bound_iff_growth {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (H : _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaExplicitWith G T) :
    _root_.w_arith.HeightOneArithmetic.vojta_bound_condition_1 G T := by
  intro k _ _ V K D A hK hD hA
  obtain ⟨⟨g₀, ⟨h_loc_24364⟩⟩, h⟩ := H k (var V) (exists_monic_division_degree_bound K) (exists_monic_division_degree_bound D) (exists_monic_division_degree_bound A) hK hD hA
  refine ⟨⟨g₀, ⟨vojta_tower_bounds h_loc_24364⟩⟩, fun g Δ => ⟨(h g (exists_limit_polynomial_system Δ)).1, fun ε hε lK lD lA => ?_⟩⟩
  obtain ⟨h1, h2⟩ := (h g (exists_limit_polynomial_system Δ)).2 ε hε (lie_hom_of_commutator lK) (lie_hom_of_commutator lD) (lie_hom_of_commutator lA)
  refine ⟨fun a b c => ?_, fun N hN S F _ _ _ P B hP => h2 N (limit_system_vojta_estimate hN) S F (pt P) B hP⟩
  obtain ⟨N, hN⟩ := h1 (weierstrass_prime_specialization a) (weierstrass_prime_specialization b) (weierstrass_prime_specialization c)
  exact ⟨N, modOf hN⟩

theorem both (H : _root_.VojtaConjecture.Arithmetic.TowerBounds.VojtaBothDegrees) : _root_.w_arith.HeightOneArithmetic.vojta_conjecture_1 := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨h1, Z, B, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, h2⟩ := H k (var V) (exists_monic_division_degree_bound K) (exists_monic_division_degree_bound D) (exists_monic_division_degree_bound A) hK hD hA ε hε
  refine ⟨fun r => ?_, Z, B, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, fun S lK lD lA a b c => ?_⟩
  · obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, h3⟩ := h1 r
    refine ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, fun S lK lD lA a b c => ?_⟩
    obtain ⟨C, h4⟩ := h3 S (lie_hom_of_commutator lK) (lie_hom_of_commutator lD) (lie_hom_of_commutator lA) (weierstrass_prime_specialization a) (weierstrass_prime_specialization b) (weierstrass_prime_specialization c)
    exact ⟨C, fun F _ _ _ hr P hP => h4 F hr (pt P) hP⟩
  · obtain ⟨C, h4⟩ := h2 S (lie_hom_of_commutator lK) (lie_hom_of_commutator lD) (lie_hom_of_commutator lA) (weierstrass_prime_specialization a) (weierstrass_prime_specialization b) (weierstrass_prime_specialization c)
    exact ⟨C, fun F _ _ _ P hP => h4 F (pt P) hP⟩

end VojtaConjectureDefinitions_2.VojtaHeights

theorem VojtaConjectureDefinitions_2.inverse {k : Type} [Field k] :
    (∀ V : _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety k, VojtaConjectureDefinitions_2.VojtaHeights.var (VojtaConjectureDefinitions_2.VojtaConjectureDefinitions_1.var V) = V) ∧
    (∀ V : _root_.w_arith.MonotoneChainCompleteness.ProperIntegralVariety k, VojtaConjectureDefinitions_2.VojtaConjectureDefinitions_1.var (VojtaConjectureDefinitions_2.VojtaHeights.var V) = V) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem VojtaConjectureDefinitions_2.iff : VojtaConjecture.Statement ↔
    (type_of% @w_arith.HeightOneArithmetic.vojta_index_estimate) ∧ (type_of% @w_arith.HeightOneArithmetic.vojta_conjecture_holds_1) := by
  unfold VojtaConjecture.Statement VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit VojtaConjecture.Arithmetic.TowerBounds.vojtaBothDegrees
  rw [VojtaConjectureDefinitions_2.five_exponentials_eq_arithmetic_form, VojtaConjectureDefinitions_2.unique_index_of_valuation_lt_one]
  exact ⟨fun h => ⟨VojtaConjectureDefinitions_2.VojtaHeights.sharp_mordell_all_nested_bound_iff_growth h.1, VojtaConjectureDefinitions_2.VojtaHeights.both h.2⟩,
    fun h => ⟨VojtaConjectureDefinitions_2.VojtaConjectureDefinitions_1.sharp_mordell_all_nested_bound_iff_growth h.1, VojtaConjectureDefinitions_2.VojtaConjectureDefinitions_1.both h.2⟩⟩

end
