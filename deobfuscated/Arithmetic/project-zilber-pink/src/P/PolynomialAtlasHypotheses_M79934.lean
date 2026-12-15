import Mathlib
import P.EquivariantDomainMap_M94474
import P.MatrixBoundsOfEntrywiseApprox_M26085

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.unusedVariables false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring
open Matrix Filter Topology Complex
open analytic_matrix_data (ScaledLaurentMonomialData analytic_at_point)
open analytic_on_complex_ball.P (intertwining_condition mem_of_eq_on_domain pull_differentiable_germ_iff continuous_on_directional_derivative arithmetic_pullback_mem matrix_action_mem_of_maps_le exists_bounded_polynomial_coefficients)

namespace auxiliary_polynomial_data_condition

structure IrreducibleChartCriterion : Prop where
  it : analytic_matrix_data.analytic_differentiability_condition_5
  complex_differentiable_iff_antilinear_zero : analytic_matrix_data.arithmetic_dedekind_domain_condition
  complex_of_rooted_direction_system : analytic_matrix_data.theta_relations_field_condition
  cn : analytic_on_complex_ball.smooth_continuity_condition_2
  zero_free_polydisc_iff_ring_bifiltration : analytic_on_complex_ball.ClosedProjectiveEmbedding

variable (D : IsHypersurfacePresentation)
def derivation_residue_set : (complex_coordinate_condition D.n ℝ → ℂ) →ₐ[ℂ] (D.X → ℂ) where
  toFun f y := f y.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
@[irreducible] def R : Subalgebra ℂ (D.X → ℂ) := (intertwining_condition D).map (derivation_residue_set D)
theorem mem_place_ring_iff {F : D.X → ℂ} : F ∈ R D ↔ ∃ f ∈ intertwining_condition D, derivation_residue_set D f = F := by unfold R; exact Subalgebra.mem_map
def map_eval_rename_1 (p : D.X) : R D →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) p).comp (R D).val
variable {D}
theorem map_eval_rename_apply (p : D.X) (F : R D) : map_eval_rename_1 D p F = F.1 p := rfl
def lift (F : R D) : complex_coordinate_condition D.n ℝ → ℂ := ((mem_place_ring_iff D).1 F.2).choose
theorem lift_differential_mem_of_stable (F : R D) : lift F ∈ D.affine_pullback_mem := ((mem_place_ring_iff D).1 F.2).choose_spec.1
theorem pow_mul_mod_by_monic (F : R D) (p : D.X) : lift F p.1 = F.1 p := congrFun ((mem_place_ring_iff D).1 F.2).choose_spec.2 p
def mk (f : complex_coordinate_condition D.n ℝ → ℂ) (m : f ∈ D.affine_pullback_mem) : R D := ⟨derivation_residue_set D f, (mem_place_ring_iff D).2 ⟨f, m, rfl⟩⟩
theorem affine_pullback_mk_apply (f : complex_coordinate_condition D.n ℝ → ℂ) (m : f ∈ D.affine_pullback_mem) (p : D.X) : (mk f m).1 p = f p.1 := rfl
theorem function_ext {F G : R D} (h : ∀ p : D.X, F.1 p = G.1 p) : F = G := Subtype.ext (funext h)

theorem integral_of_derivation_valuation_bounds (h : IrreducibleChartCriterion) {F : complex_coordinate_condition D.n ℝ → ℂ} (m : F ∈ D.affine_pullback_mem) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) : analytic_at_point D F y :=
  (h.it D F).1.1 m.1 y hy
theorem eq_on_of_eventually_eq (h : IrreducibleChartCriterion) {F G : complex_coordinate_condition D.n ℝ → ℂ} (m : F ∈ D.affine_pullback_mem) (m' : G ∈ D.affine_pullback_mem) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X)
    (e : F =ᶠ[𝓝[D.X] y] G) : ∀ x ∈ D.X, F x = G x :=
  (h.it D F).2.2 G _ (fun _ h' => ⟨h', self_mem_nhdsWithin⟩) isPreconnected_connectedComponentIn
    (fun _ h' => ⟨integral_of_derivation_valuation_bounds h m h', integral_of_derivation_valuation_bounds h m' h'⟩) y hy e
theorem zero_bounded_and_mem_polar : (0 : complex_coordinate_condition D.n ℝ → ℂ) ∈ D.affine_pullback_mem := (intertwining_condition D).zero_mem

theorem add_fractions_clear_denominators {K : Type} [CommRing K] (a b g g' f f' : K) (e : a * g = f) (e' : b * g' = f') :
    (a + b) * (g * g') = f * g' + f' * g := by rw [← e, ← e']; ring
theorem mul_fractions_clear_denominators {K : Type} [CommRing K] (a b g g' f f' : K) (e : a * g = f) (e' : b * g' = f') :
    a * b * (g * g') = f * f' := by rw [← e, ← e']; ring
theorem quotient_derivative_congr {K : Type} [Field K] {f g f' g' transfer_definable_iff_from_distinguished_model dg df' graded_family_intertwining : K} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (c : f' * g = f * g') (bounded_polynomial_projection : f' * dg + g * df' = f * graded_family_intertwining + g' * transfer_definable_iff_from_distinguished_model) :
    (df' * g' - f' * graded_family_intertwining) / g' ^ 2 = (transfer_definable_iff_from_distinguished_model * g - f * dg) / g ^ 2 := by
  rw [div_eq_div_iff (pow_ne_zero 2 hg') (pow_ne_zero 2 hg)]
  linear_combination (g * g') * bounded_polynomial_projection - (dg * g' + graded_family_intertwining * g) * c
theorem quotient_derivative_add {K : Type} [Field K] {f g f' g' transfer_definable_iff_from_distinguished_model dg df' graded_family_intertwining : K} (hg : g ≠ 0) (hg' : g' ≠ 0) :
    ((f * graded_family_intertwining + g' * transfer_definable_iff_from_distinguished_model + (f' * dg + g * df')) * (g * g') - (f * g' + f' * g) * (g * graded_family_intertwining + g' * dg)) / (g * g') ^ 2 =
      (transfer_definable_iff_from_distinguished_model * g - f * dg) / g ^ 2 + (df' * g' - f' * graded_family_intertwining) / g' ^ 2 := by
  field_simp; ring
theorem quotient_derivative_mul_1 {K : Type} [Field K] {f g f' g' transfer_definable_iff_from_distinguished_model dg df' graded_family_intertwining : K} (hg : g ≠ 0) (hg' : g' ≠ 0) :
    ((f * df' + f' * transfer_definable_iff_from_distinguished_model) * (g * g') - (f * f') * (g * graded_family_intertwining + g' * dg)) / (g * g') ^ 2 =
      f / g * ((df' * g' - f' * graded_family_intertwining) / g' ^ 2) + f' / g' * ((transfer_definable_iff_from_distinguished_model * g - f * dg) / g ^ 2) := by
  field_simp; ring
theorem factor_quotient_derivative {L : Type} [Field L] (k f g transfer_definable_iff_from_distinguished_model dg : L) :
    (k * transfer_definable_iff_from_distinguished_model * g - k * f * dg) / g ^ 2 = k * ((transfer_definable_iff_from_distinguished_model * g - f * dg) / g ^ 2) := by ring
theorem derivation_pairing_congr {K : Type} [Field K] {a g x1 deformed_anticommutator h_arg_10343 matrix_eq_zero_of_commute bounded_chain_coordinate exists_nonvanishing_eval : K} (hg : g ≠ 0)
    (e1 : a * h_arg_10343 + g * x1 = bounded_chain_coordinate) (e2 : a * matrix_eq_zero_of_commute + g * deformed_anticommutator = exists_nonvanishing_eval) (h1 : h_arg_10343 = matrix_eq_zero_of_commute) (h2 : bounded_chain_coordinate = exists_nonvanishing_eval) : x1 = deformed_anticommutator := by
  subst h1 h2; exact mul_left_cancel₀ hg (by linear_combination e1 - e2)

theorem prime_quotient_substitution_relations (h : IrreducibleChartCriterion) : IsDomain (R D) := by
  have : Nonempty D.X := ⟨⟨_, exists_bounded_polynomial_coefficients⟩⟩
  have : NoZeroDivisors (R D) := ⟨fun {F G} e => by
    have e' : ∀ x ∈ D.X, lift F x * lift G x = 0 := fun x hx => by
      rw [pow_mul_mod_by_monic F ⟨x, hx⟩, pow_mul_mod_by_monic G ⟨x, hx⟩]; exact congrFun (congrArg Subtype.val e) ⟨x, hx⟩
    have ev : (fun x => lift F x * lift G x) =ᶠ[𝓝[D.X] D.y₀] 0 := eventually_nhdsWithin_of_forall e'
    rcases (h.it D (lift F)).2.1 _ exists_bounded_polynomial_coefficients (integral_of_derivation_valuation_bounds h (lift_differential_mem_of_stable F) exists_bounded_polynomial_coefficients) |>.2.2 _ (integral_of_derivation_valuation_bounds h (lift_differential_mem_of_stable G) exists_bounded_polynomial_coefficients) ev with a | a
    · left; exact function_ext fun p => (pow_mul_mod_by_monic F p).symm.trans (eq_on_of_eventually_eq h (lift_differential_mem_of_stable F) zero_bounded_and_mem_polar exists_bounded_polynomial_coefficients a _ p.2)
    · right; exact function_ext fun p => (pow_mul_mod_by_monic G p).symm.trans (eq_on_of_eventually_eq h (lift_differential_mem_of_stable G) zero_bounded_and_mem_polar exists_bounded_polynomial_coefficients a _ p.2)⟩
  exact NoZeroDivisors.to_isDomain _

section
variable [IsDomain (R D)]
variable (D) in
def M : Type := FractionRing (R D)
set_option maxHeartbeats 1000000 in
instance : Field (M D) := inferInstanceAs (Field (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : Algebra (R D) (M D) := inferInstanceAs (Algebra (R D) (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : Algebra ℂ (M D) := inferInstanceAs (Algebra ℂ (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : IsScalarTower ℂ (R D) (M D) := inferInstanceAs (IsScalarTower ℂ (R D) (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : IsFractionRing (R D) (M D) := inferInstanceAs (IsFractionRing (R D) (FractionRing (R D)))
abbrev ι : R D →+* M D := algebraMap (R D) (M D)
theorem local_inclusion_injective : Function.Injective (ι (D := D)) := IsFractionRing.injective (R D) (M D)
theorem inclusion_ne_zero {G : R D} (g : G ≠ 0) : ι G ≠ 0 := fun e => g (local_inclusion_injective (e.trans (map_zero _).symm))
theorem inclusion_preserves_constants (c : ℂ) : ι (algebraMap ℂ (R D) c) = algebraMap ℂ (M D) c := (IsScalarTower.algebraMap_apply ℂ (R D) (M D) c).symm

def SubmoduleLimitModel (y : complex_coordinate_condition D.n ℝ) (a : M D) (F G : R D) : Prop := ∃ hy : y ∈ D.X, map_eval_rename_1 D ⟨y, hy⟩ G ≠ 0 ∧ a * ι G = ι F
open Classical in
def val (y : complex_coordinate_condition D.n ℝ) (a : M D) : ℂ :=
  if h : ∃ z : ℂ, ∃ F G, ∃ hy : y ∈ D.X, map_eval_rename_1 D ⟨y, hy⟩ G ≠ 0 ∧ a * ι G = ι F ∧ z * map_eval_rename_1 D ⟨y, hy⟩ G = map_eval_rename_1 D ⟨y, hy⟩ F
  then h.choose else 0

theorem product_expansion_of_local_factors {a : M D} {F G F' G' : R D} (e : a * ι G = ι F) (e' : a * ι G' = ι F') : F * G' = F' * G :=
  local_inclusion_injective (by rw [map_mul, map_mul, ← e, ← e']; exact mul_right_comm _ _ _)

theorem residue_congr_mul {y : complex_coordinate_condition D.n ℝ} {a : M D} {F G : R D} (r : SubmoduleLimitModel y a F G) :
    val y a * map_eval_rename_1 D ⟨y, r.1⟩ G = map_eval_rename_1 D ⟨y, r.1⟩ F := by
  obtain ⟨hy, g, e⟩ := r
  have ex : ∃ z : ℂ, ∃ F G, ∃ hy : y ∈ D.X, map_eval_rename_1 D ⟨y, hy⟩ G ≠ 0 ∧ a * ι G = ι F ∧
      z * map_eval_rename_1 D ⟨y, hy⟩ G = map_eval_rename_1 D ⟨y, hy⟩ F :=
    ⟨map_eval_rename_1 D ⟨y, hy⟩ F / map_eval_rename_1 D ⟨y, hy⟩ G, F, G, hy, g, e, div_mul_cancel₀ _ g⟩
  have wed_100 : val y a = ex.choose := by unfold val; exact dif_pos ex
  obtain ⟨F', G', hy', g', e', z⟩ := ex.choose_spec
  rw [wed_100]
  have c := congrArg (map_eval_rename_1 D ⟨y, hy⟩) (product_expansion_of_local_factors e e')
  simp only [map_mul] at c
  apply mul_right_cancel₀ g'
  rw [mul_right_comm, z, c]

theorem transfer_of_surjective_reindexing {y : complex_coordinate_condition D.n ℝ} {a : M D} {F G : R D} (r : SubmoduleLimitModel y a F G) :
    val y a = map_eval_rename_1 D ⟨y, r.1⟩ F / map_eval_rename_1 D ⟨y, r.1⟩ G := eq_div_of_mul_eq r.2.1 (residue_congr_mul r)

theorem exists_clear_denominator (a : M D) : ∃ F G : R D, G ≠ 0 ∧ a * ι G = ι F := by
  obtain ⟨⟨F, G⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (R D)) a
  exact ⟨F, G, nonZeroDivisors.ne_zero G.2, e⟩

theorem exists_submodule_limit_model_1 {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) : SubmoduleLimitModel y (1 : M D) 1 1 := ⟨hy, by simp, by simp⟩
theorem submodule_limit_model_mul {y : complex_coordinate_condition D.n ℝ} {a b : M D} {F G F' G' : R D} (r : SubmoduleLimitModel y a F G) (r' : SubmoduleLimitModel y b F' G') :
    SubmoduleLimitModel y (a * b) (F * F') (G * G') :=
  ⟨r.1, by rw [map_mul]; exact mul_ne_zero r.2.1 r'.2.1, by
    rw [map_mul, map_mul]; exact mul_fractions_clear_denominators _ _ _ _ _ _ r.2.2 r'.2.2⟩
theorem submodule_limit_model_add {y : complex_coordinate_condition D.n ℝ} {a b : M D} {F G F' G' : R D} (r : SubmoduleLimitModel y a F G) (r' : SubmoduleLimitModel y b F' G') :
    SubmoduleLimitModel y (a + b) (F * G' + F' * G) (G * G') :=
  ⟨r.1, by rw [map_mul]; exact mul_ne_zero r.2.1 r'.2.1, by
    rw [map_mul, map_add, map_mul, map_mul]; exact add_fractions_clear_denominators _ _ _ _ _ _ r.2.2 r'.2.2⟩
theorem constant_has_limit {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (c : ℂ) : SubmoduleLimitModel y (algebraMap ℂ (M D) c) (algebraMap ℂ (R D) c) 1 :=
  ⟨hy, by simp, by rw [map_one, mul_one, inclusion_preserves_constants]⟩
theorem submodule_limit_at_one {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (F : R D) : SubmoduleLimitModel y (ι F) F 1 := ⟨hy, by simp, by simp⟩

variable (D) in
def Pol_101 (y : complex_coordinate_condition D.n ℝ) : Subalgebra ℂ (M D) where
  carrier := {a | y ∈ D.X → ∃ F G, SubmoduleLimitModel y a F G}
  mul_mem' := fun {a b} ha hb hy => by
    obtain ⟨F, G, r⟩ := ha hy; obtain ⟨F', G', r'⟩ := hb hy; exact ⟨_, _, submodule_limit_model_mul r r'⟩
  add_mem' := fun {a b} ha hb hy => by
    obtain ⟨F, G, r⟩ := ha hy; obtain ⟨F', G', r'⟩ := hb hy; exact ⟨_, _, submodule_limit_model_add r r'⟩
  algebraMap_mem' := fun c hy => ⟨_, _, constant_has_limit hy c⟩

theorem local_section_valuation_estimate {y : complex_coordinate_condition D.n ℝ} {a : M D} {F G : R D} (r : SubmoduleLimitModel y a F G) : a ∈ Pol_101 D y := fun _ => ⟨F, G, r⟩

def ε {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) : Pol_101 D y →ₐ[ℂ] ℂ where
  toFun a := val y a
  map_one' := by
    have := residue_congr_mul (exists_submodule_limit_model_1 (D := D) hy); simpa using this
  map_mul' a b := by
    obtain ⟨F, G, r⟩ := a.2 hy; obtain ⟨F', G', r'⟩ := b.2 hy
    have e := residue_congr_mul (submodule_limit_model_mul r r'); have e1 := residue_congr_mul r; have e2 := residue_congr_mul r'
    simp only [map_mul] at e
    apply mul_right_cancel₀ (mul_ne_zero r.2.1 r'.2.1)
    change val y (a.1 * b.1) * _ = _
    rw [e, ← e1, ← e2]; ring
  map_zero' := by
    have := residue_congr_mul (y := y) (a := (0 : M D)) (F := 0) (G := 1) ⟨hy, by simp, by simp⟩; simpa using this
  map_add' a b := by
    obtain ⟨F, G, r⟩ := a.2 hy; obtain ⟨F', G', r'⟩ := b.2 hy
    have e := residue_congr_mul (submodule_limit_model_add r r'); have e1 := residue_congr_mul r; have e2 := residue_congr_mul r'
    simp only [map_mul, map_add] at e
    apply mul_right_cancel₀ (mul_ne_zero r.2.1 r'.2.1)
    change val y (a.1 + b.1) * _ = _
    rw [e, ← e1, ← e2]; ring
  commutes' c := by
    have := residue_congr_mul (constant_has_limit (D := D) hy c); simpa using this
end

section
variable [IsDomain (R D)]
theorem section_map_smul (c : ℂ) (F : R D) : ι (c • F) = algebraMap ℂ (M D) c * ι F := by
  rw [Algebra.smul_def, map_mul, inclusion_preserves_constants]

def derivation_pairing_1 (d : Derivation ℂ (R D) (R D)) (F G : R D) : M D := (ι (d F) * ι G - ι F * ι (d G)) / ι G ^ 2

theorem derivation_pairing_eq_of_map_eq (d : Derivation ℂ (R D) (R D)) {a : M D} {F G F' G' : R D} (g : G ≠ 0) (g' : G' ≠ 0)
    (e : a * ι G = ι F) (e' : a * ι G' = ι F') : derivation_pairing_1 d F' G' = derivation_pairing_1 d F G := by
  have c0 := product_expansion_of_local_factors e' e
  have c : ι F' * ι G = ι F * ι G' := by rw [← map_mul, ← map_mul, c0]
  have l : F' * d G + G * d F' = F * d G' + G' * d F :=
    (d.leibniz F' G).symm.trans ((congrArg d c0).trans (d.leibniz F G'))
  have bounded_polynomial_projection : ι F' * ι (d G) + ι G * ι (d F') = ι F * ι (d G') + ι G' * ι (d F) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, l]
  exact quotient_derivative_congr (inclusion_ne_zero g) (inclusion_ne_zero g') c bounded_polynomial_projection

def ext (d : Derivation ℂ (R D) (R D)) (a : M D) : M D :=
  derivation_pairing_1 d (exists_clear_denominator a).choose (exists_clear_denominator a).choose_spec.choose

theorem ext_derivation_quotient (d : Derivation ℂ (R D) (R D)) {a : M D} {F G : R D} (g : G ≠ 0) (e : a * ι G = ι F) :
    ext d a = (ι (d F) * ι G - ι F * ι (d G)) / ι G ^ 2 :=
  derivation_pairing_eq_of_map_eq d g (exists_clear_denominator a).choose_spec.choose_spec.1 e (exists_clear_denominator a).choose_spec.choose_spec.2

theorem ext_apply_inclusion (d : Derivation ℂ (R D) (R D)) (F : R D) : ext d (ι F) = ι (d F) := by
  rw [ext_derivation_quotient d (a := ι F) (F := F) (G := 1) one_ne_zero (by rw [map_one, mul_one]), Derivation.map_one_eq_zero]
  simp only [map_one, map_zero, mul_one, mul_zero, sub_zero, one_pow, div_one]

def matrix_directional_derivative (d : Derivation ℂ (R D) (R D)) : Derivation ℂ (M D) (M D) :=
  Derivation.mk'
    { toFun := ext d
      map_add' := fun a b => by
        obtain ⟨F, G, g, e⟩ := exists_clear_denominator a; obtain ⟨F', G', g', e'⟩ := exists_clear_denominator b
        have r : (a + b) * ι (G * G') = ι (F * G' + F' * G) := by
          rw [map_mul, map_add, map_mul, map_mul, ← e, ← e']; ring
        rw [ext_derivation_quotient d (mul_ne_zero g g') r, ext_derivation_quotient d g e, ext_derivation_quotient d g' e']
        simp only [map_add, Derivation.leibniz, smul_eq_mul, map_mul]
        exact quotient_derivative_add (inclusion_ne_zero g) (inclusion_ne_zero g')
      map_smul' := fun c a => by
        obtain ⟨F, G, g, e⟩ := exists_clear_denominator a
        have r : (c • a) * ι G = ι (c • F) := by rw [section_map_smul, smul_mul_assoc, e, Algebra.smul_def]
        rw [ext_derivation_quotient d g r, ext_derivation_quotient d g e, d.map_smul, section_map_smul, section_map_smul, RingHom.id_apply, Algebra.smul_def]
        exact factor_quotient_derivative _ _ _ _ _ }
    fun a b => by
      obtain ⟨F, G, g, e⟩ := exists_clear_denominator a; obtain ⟨F', G', g', e'⟩ := exists_clear_denominator b
      have r : a * b * ι (G * G') = ι (F * F') := by
        rw [map_mul, map_mul, ← e, ← e']; ring
      change ext d (a * b) = a * ext d b + b * ext d a
      rw [ext_derivation_quotient d (mul_ne_zero g g') r, ext_derivation_quotient d g e, ext_derivation_quotient d g' e']
      have complex_linear_part_basis : a = ι F / ι G := eq_div_of_mul_eq (inclusion_ne_zero g) e
      have antilinear_part_eq : b = ι F' / ι G' := eq_div_of_mul_eq (inclusion_ne_zero g') e'
      rw [complex_linear_part_basis, antilinear_part_eq]
      simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]
      exact quotient_derivative_mul_1 (inclusion_ne_zero g) (inclusion_ne_zero g')

theorem directional_derivative_map_1 (d : Derivation ℂ (R D) (R D)) (F : R D) : matrix_directional_derivative d (ι F) = ι (d F) := ext_apply_inclusion d F

theorem derivation_ext_on_generators {d1 d2 : Derivation ℂ (M D) (M D)} (h : ∀ F : R D, d1 (ι F) = d2 (ι F)) : d1 = d2 := by
  ext a
  obtain ⟨F, G, g, e⟩ := exists_clear_denominator a
  have e1 := congrArg d1 e; have e2 := congrArg d2 e
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e1 e2
  exact derivation_pairing_congr (inclusion_ne_zero g) e1 e2 (h G) (h F)
end

section
variable (K : ScaledLaurentMonomialData D)
def W (x : complex_coordinate_condition D.n ℂ) (y : complex_coordinate_condition D.n ℝ) : Fin K.N → ℂ := K.A *ᵥ (D.e2 (-(K.B *ᵥ K.cd y)) *ᵥ x)
def tendsto_coeff_sum_smul (f : complex_coordinate_condition D.n ℝ → ℂ) : (Fin K.N → ℂ) → ℂ := fun u => f (K.pt u)
variable {K}
theorem chart_coordinates_mem_domain {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) : K.cd y ∈ K.Ω := (K.bij.2 y hy).1
theorem reconstruct_at_coordinate {f : complex_coordinate_condition D.n ℝ → ℂ} {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) : tendsto_coeff_sum_smul K f (K.cd y) = f y :=
  congrArg f (K.bij.2 y hy).2.1
theorem differentiable_at_chart_extension {f : complex_coordinate_condition D.n ℝ → ℂ} (m : f ∈ D.affine_pullback_mem) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) :
    DifferentiableAt ℂ (tendsto_coeff_sum_smul K f) (K.cd y) :=
  ((pull_differentiable_germ_iff K.toHomogeneousConePresentation).1 m.1 _ (chart_coordinates_mem_domain hy)).differentiableAt (K.op.1.mem_nhds (chart_coordinates_mem_domain hy))
theorem germ_congruence {f g : complex_coordinate_condition D.n ℝ → ℂ} (e : ∀ x ∈ D.X, f x = g x) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) :
    tendsto_coeff_sum_smul K f =ᶠ[𝓝 (K.cd y)] tendsto_coeff_sum_smul K g :=
  Filter.mem_of_superset (K.op.1.mem_nhds (chart_coordinates_mem_domain hy)) fun u hu => e _ (K.bij.1 u hu).1
theorem chart_derivative_formula_1 {f : complex_coordinate_condition D.n ℝ → ℂ} (m : f ∈ D.affine_pullback_mem) (x : complex_coordinate_condition D.n ℂ) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) :
    K.scaled_product_le 0 x f y = fderiv ℂ (tendsto_coeff_sum_smul K f) (K.cd y) (W K x y) := by
  have hd := (differentiable_at_chart_extension (K := K) m hy).hasFDerivAt
  have e : (fun p : ℂ × (Fin K.N → ℂ) => p.1 ^ 0 * f (K.pt p.2)) = tendsto_coeff_sum_smul K f ∘ Prod.snd := by
    funext p; simp [tendsto_coeff_sum_smul]
  show fderiv ℂ (fun p : ℂ × (Fin K.N → ℂ) => p.1 ^ 0 * f (K.pt p.2)) (1, K.cd y) (K.V (0, x) (1, K.cd y)) = _
  rw [e, (HasFDerivAt.comp (1, K.cd y) hd hasFDerivAt_snd).fderiv]
  rfl

variable (K) in
def hypersurface_presentation_inr (h : IrreducibleChartCriterion) (x : complex_coordinate_condition D.n ℂ) (F : R D) : R D :=
  mk (K.scaled_product_le 0 x (lift F)) ((h.complex_differentiable_iff_antilinear_zero D K).2.2.2.1 0 x _ (lift_differential_mem_of_stable F))

theorem chart_derivative_eq_fderiv (h : IrreducibleChartCriterion) (x : complex_coordinate_condition D.n ℂ) (F : R D) {f : complex_coordinate_condition D.n ℝ → ℂ} (m : f ∈ D.affine_pullback_mem)
    (e : ∀ p : D.X, f p.1 = F.1 p) (p : D.X) :
    (hypersurface_presentation_inr K h x F).1 p = fderiv ℂ (tendsto_coeff_sum_smul K f) (K.cd p.1) (W K x p.1) := by
  show K.scaled_product_le 0 x (lift F) p.1 = _
  rw [chart_derivative_formula_1 (lift_differential_mem_of_stable F) x p.2, (germ_congruence (K := K) (fun y hy => (pow_mul_mod_by_monic F ⟨y, hy⟩).trans (e ⟨y, hy⟩).symm) p.2).fderiv_eq]

variable (K) in
def cartan_type_d_apply (h : IrreducibleChartCriterion) (x : complex_coordinate_condition D.n ℂ) : Derivation ℂ (R D) (R D) :=
  Derivation.mk'
    { toFun := hypersurface_presentation_inr K h x
      map_add' := fun F G => function_ext fun p => by
        have m : lift F + lift G ∈ D.affine_pullback_mem := (intertwining_condition D).add_mem (lift_differential_mem_of_stable F) (lift_differential_mem_of_stable G)
        rw [chart_derivative_eq_fderiv h x (F + G) m (fun q => show lift F q.1 + lift G q.1 = F.1 q + G.1 q by rw [pow_mul_mod_by_monic, pow_mul_mod_by_monic]) p]
        change _ = (hypersurface_presentation_inr K h x F).1 p + (hypersurface_presentation_inr K h x G).1 p
        rw [chart_derivative_eq_fderiv h x F (lift_differential_mem_of_stable F) (pow_mul_mod_by_monic F) p, chart_derivative_eq_fderiv h x G (lift_differential_mem_of_stable G) (pow_mul_mod_by_monic G) p]
        show fderiv ℂ (tendsto_coeff_sum_smul K (lift F) + tendsto_coeff_sum_smul K (lift G)) _ _ = _
        rw [((differentiable_at_chart_extension (lift_differential_mem_of_stable F) p.2).hasFDerivAt.add (differentiable_at_chart_extension (lift_differential_mem_of_stable G) p.2).hasFDerivAt).fderiv]; rfl
      map_smul' := fun c F => function_ext fun p => by
        have m : c • lift F ∈ D.affine_pullback_mem := (intertwining_condition D).smul_mem (lift_differential_mem_of_stable F) c
        rw [chart_derivative_eq_fderiv h x (c • F) m (fun q => show c • lift F q.1 = c • F.1 q by rw [pow_mul_mod_by_monic]) p]
        change _ = c * (hypersurface_presentation_inr K h x F).1 p
        rw [chart_derivative_eq_fderiv h x F (lift_differential_mem_of_stable F) (pow_mul_mod_by_monic F) p]
        show fderiv ℂ (c • tendsto_coeff_sum_smul K (lift F)) _ _ = _
        rw [((differentiable_at_chart_extension (lift_differential_mem_of_stable F) p.2).hasFDerivAt.const_smul c).fderiv]; rfl }
    fun F G => function_ext fun p => by
      have m : lift F * lift G ∈ D.affine_pullback_mem := (intertwining_condition D).mul_mem (lift_differential_mem_of_stable F) (lift_differential_mem_of_stable G)
      change (hypersurface_presentation_inr K h x (F * G)).1 p = F.1 p * (hypersurface_presentation_inr K h x G).1 p + G.1 p * (hypersurface_presentation_inr K h x F).1 p
      rw [chart_derivative_eq_fderiv h x (F * G) m (fun q => show lift F q.1 * lift G q.1 = F.1 q * G.1 q by rw [pow_mul_mod_by_monic, pow_mul_mod_by_monic]) p,
        chart_derivative_eq_fderiv h x F (lift_differential_mem_of_stable F) (pow_mul_mod_by_monic F) p, chart_derivative_eq_fderiv h x G (lift_differential_mem_of_stable G) (pow_mul_mod_by_monic G) p]
      show fderiv ℂ (tendsto_coeff_sum_smul K (lift F) * tendsto_coeff_sum_smul K (lift G)) _ _ = _
      rw [((differentiable_at_chart_extension (lift_differential_mem_of_stable F) p.2).hasFDerivAt.mul (differentiable_at_chart_extension (lift_differential_mem_of_stable G) p.2).hasFDerivAt).fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, reconstruct_at_coordinate p.2, pow_mul_mod_by_monic]
end

section
variable [IsDomain (R D)] (K : ScaledLaurentMonomialData D) (h : IrreducibleChartCriterion)
theorem cartan_derivative_apply (x : complex_coordinate_condition D.n ℂ) (F : R D) (p : D.X) :
    (cartan_type_d_apply K h x F).1 p = fderiv ℂ (tendsto_coeff_sum_smul K (lift F)) (K.cd p.1) (W K x p.1) := chart_derivative_eq_fderiv h x F (lift_differential_mem_of_stable F) (pow_mul_mod_by_monic F) p
theorem pairing_add_left_2 (x z : complex_coordinate_condition D.n ℂ) (y : complex_coordinate_condition D.n ℝ) : W K (x + z) y = W K x y + W K z y := by simp only [W, mulVec_add]
theorem pairing_smul_left_4 (c : ℂ) (x : complex_coordinate_condition D.n ℂ) (y : complex_coordinate_condition D.n ℝ) : W K (c • x) y = c • W K x y := by simp only [W, mulVec_smul]

def coordinate_derivation : complex_coordinate_condition D.n ℂ →ₗ[ℂ] Derivation ℂ (M D) (M D) where
  toFun x := matrix_directional_derivative (cartan_type_d_apply K h x)
  map_add' x z := derivation_ext_on_generators fun F => by
    rw [Derivation.add_apply, directional_derivative_map_1, directional_derivative_map_1, directional_derivative_map_1, ← map_add]
    congr 1
    exact function_ext fun p => by
      change (cartan_type_d_apply K h (x + z) F).1 p = (cartan_type_d_apply K h x F).1 p + (cartan_type_d_apply K h z F).1 p
      rw [cartan_derivative_apply, cartan_derivative_apply, cartan_derivative_apply, pairing_add_left_2, map_add]
  map_smul' c x := derivation_ext_on_generators fun F => by
    rw [Derivation.smul_apply, directional_derivative_map_1, directional_derivative_map_1, RingHom.id_apply, Algebra.smul_def (A := M D), ← section_map_smul]
    congr 1
    exact function_ext fun p => by
      change (cartan_type_d_apply K h (c • x) F).1 p = c * (cartan_type_d_apply K h x F).1 p
      rw [cartan_derivative_apply, cartan_derivative_apply, pairing_smul_left_4, map_smul, smul_eq_mul]
theorem coordinate_derivation_comp_embedding (x : complex_coordinate_condition D.n ℂ) (F : R D) : coordinate_derivation K h x (ι F) = ι (cartan_type_d_apply K h x F) := directional_derivative_map_1 _ F

theorem coordinate_mem_affine (q : Fin K.N) : (fun y => K.cd y q) ∈ D.affine_pullback_mem := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 K.op.2.2.1
  refine ⟨⟨fun z => (K.A *ᵥ z) q, ?_, fun y hy => ?_⟩, C, 0, fun y hy => ?_⟩
  · show DifferentiableOn ℂ (fun z : Fin D.n → ℂ => ∑ j, K.A q j * z j) _
    fun_prop
  · show K.cd y q = (K.A *ᵥ D.co D.y₀ y) q
    rw [← (K.bij.2 y hy).2.2, mulVec_mulVec, K.norm_bound_operator_action.1, one_mulVec]
  · simpa using (norm_le_pi_norm (K.cd y) q).trans (hC _ (chart_coordinates_mem_domain hy))
def coordinate_function_1 (q : Fin K.N) : R D := mk _ (coordinate_mem_affine K q)
end

section
variable [IsDomain (R D)] {K : ScaledLaurentMonomialData D} (h : IrreducibleChartCriterion)
theorem div_square_mul_self {L : Type} [Field L] {u g : L} (hg : g ≠ 0) : u / g ^ 2 * (g * g) = u := by
  rw [← sq]; exact div_mul_cancel₀ u (pow_ne_zero 2 hg)
theorem ne_zero_of_eval_ne_zero_2 {y : complex_coordinate_condition D.n ℝ} {hy : y ∈ D.X} {G : R D} (g : map_eval_rename_1 D ⟨y, hy⟩ G ≠ 0) : G ≠ 0 := by
  rintro rfl; exact g (map_zero _)

theorem coordinate_mem_and_val {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (q : Fin K.N) : ι (coordinate_function_1 K q) ∈ Pol_101 D y ∧ val y (ι (coordinate_function_1 K q)) = K.cd y q := by
  refine ⟨local_section_valuation_estimate (submodule_limit_at_one hy _), ?_⟩
  rw [transfer_of_surjective_reindexing (submodule_limit_at_one hy _), map_one, div_one]; rfl

theorem exists_local_denominator_1 {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (a : M D) : ∃ b ∈ Pol_101 D y, b ≠ 0 ∧ b * a ∈ Pol_101 D y := by
  obtain ⟨F, G, g, e⟩ := exists_clear_denominator a
  exact ⟨ι G, local_section_valuation_estimate (submodule_limit_at_one hy G), inclusion_ne_zero g, by rw [mul_comm, e]; exact local_section_valuation_estimate (submodule_limit_at_one hy F)⟩

theorem inv_mem_atlas_of_nonzero_value {y : complex_coordinate_condition D.n ℝ} {a : M D} {F G : R D} (r : SubmoduleLimitModel y a F G) (n : val y a ≠ 0) : a⁻¹ ∈ Pol_101 D y := by
  rw [transfer_of_surjective_reindexing r] at n
  have pair_eq_code_of_equality : map_eval_rename_1 D ⟨y, r.1⟩ F ≠ 0 := left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at n)
  have a0 : a ≠ 0 := by
    rintro rfl
    have := r.2.2
    rw [zero_mul] at this
    exact ne_zero_of_eval_ne_zero_2 pair_eq_code_of_equality (local_inclusion_injective (this.symm.trans (map_zero _).symm))
  exact local_section_valuation_estimate ⟨r.1, pair_eq_code_of_equality, (congrArg (a⁻¹ * ·) r.2.2).symm.trans (inv_mul_cancel_left₀ a0 _)⟩

theorem coordinate_derivation_div (x : complex_coordinate_condition D.n ℂ) {y : complex_coordinate_condition D.n ℝ} {a : M D} {F G : R D} (r : SubmoduleLimitModel y a F G) :
    SubmoduleLimitModel y (coordinate_derivation K h x a) (cartan_type_d_apply K h x F * G - F * cartan_type_d_apply K h x G) (G * G) := by
  refine ⟨r.1, by rw [map_mul]; exact mul_ne_zero r.2.1 r.2.1, ?_⟩
  change ext (cartan_type_d_apply K h x) a * ι (G * G) = _
  rw [ext_derivation_quotient _ (ne_zero_of_eval_ne_zero_2 r.2.1) r.2.2, map_mul, map_sub, map_mul, map_mul]
  exact div_square_mul_self (inclusion_ne_zero (ne_zero_of_eval_ne_zero_2 r.2.1))

theorem homogeneous_eval_embedding_comparison (K : ScaledLaurentMonomialData D) {y : complex_coordinate_condition D.n ℝ} {a : M D} {F G : R D} (r : SubmoduleLimitModel y a F G) :
    ∀ᶠ x in 𝓝[D.X] y, ∃ hx : x ∈ D.X, SubmoduleLimitModel x a F G ∧ val x a = lift F x / lift G x := by
  have c := (continuous_on_directional_derivative K.toHomogeneousConePresentation (lift_differential_mem_of_stable G).1 y r.1).eventually_ne (by rw [pow_mul_mod_by_monic G ⟨y, r.1⟩]; exact r.2.1)
  filter_upwards [c, self_mem_nhdsWithin] with x hx m
  have reindex_sum_matrix : SubmoduleLimitModel x a F G := ⟨m, by rw [map_eval_rename_apply, ← pow_mul_mod_by_monic G ⟨x, m⟩]; exact hx, r.2.2⟩
  exact ⟨m, reindex_sum_matrix, by rw [transfer_of_surjective_reindexing reindex_sum_matrix, map_eval_rename_apply, map_eval_rename_apply, ← pow_mul_mod_by_monic F ⟨x, m⟩, ← pow_mul_mod_by_monic G ⟨x, m⟩]⟩

theorem analytic_val_of_representation (h : IrreducibleChartCriterion) (K : ScaledLaurentMonomialData D) {y : complex_coordinate_condition D.n ℝ} {a : M D} {F G : R D} (r : SubmoduleLimitModel y a F G) : analytic_at_point D (val · a) y := by
  obtain ⟨φ, ana_103, ev⟩ := integral_of_derivation_valuation_bounds h (lift_differential_mem_of_stable F) r.1
  obtain ⟨ψ, h_loc_20004, eval_sum_eq_zero_map⟩ := integral_of_derivation_valuation_bounds h (lift_differential_mem_of_stable G) r.1
  have symmetric_shear_conjugation : ψ (D.co D.y₀ y) ≠ 0 := by
    rw [← eval_sum_eq_zero_map.self_of_nhdsWithin r.1, pow_mul_mod_by_monic G ⟨y, r.1⟩]; exact r.2.1
  refine ⟨fun z => φ z / ψ z, ana_103.div h_loc_20004 symmetric_shear_conjugation, ?_⟩
  filter_upwards [homogeneous_eval_embedding_comparison K r, ev, eval_sum_eq_zero_map] with x ⟨_, _, e⟩ e1 e2
  rw [e, e1, e2]

theorem eq_zero_of_eventually_val_zero (h : IrreducibleChartCriterion) (K : ScaledLaurentMonomialData D) {y : complex_coordinate_condition D.n ℝ} {a : M D} {F G : R D} (r : SubmoduleLimitModel y a F G)
    (z : (val · a) =ᶠ[𝓝[D.X] y] 0) : a = 0 := by
  have e : lift F =ᶠ[𝓝[D.X] y] 0 := by
    filter_upwards [homogeneous_eval_embedding_comparison K r, z] with x ⟨m, reindex_sum_matrix, e⟩ e'
    have g := reindex_sum_matrix.2.1
    rw [map_eval_rename_apply, ← pow_mul_mod_by_monic G ⟨x, m⟩] at g
    rw [e'] at e
    exact (div_eq_zero_iff.1 e.symm).resolve_right g
  have fixed_subfield : F = 0 := function_ext fun p => (pow_mul_mod_by_monic F p).symm.trans (eq_on_of_eventually_eq h (lift_differential_mem_of_stable F) zero_bounded_and_mem_polar r.1 e _ p.2)
  have := r.2.2
  rw [fixed_subfield, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_right (inclusion_ne_zero (ne_zero_of_eval_ne_zero_2 r.2.1))
end

section
variable [IsDomain (R D)]
theorem exists_local_quotient_2 (f g : complex_coordinate_condition D.n ℝ → ℂ) (matrix_coordinate_polynomial_of_nondegenerate : f ∈ D.affine_pullback_mem) (scaled_observable_preserves_invariant_tensors : g ∈ D.affine_pullback_mem) :
    ∃ a : M D, ∀ y ∈ D.X, g y ≠ 0 → a ∈ Pol_101 D y ∧ val y a * g y = f y := by
  by_cases symmetric_shear_conjugation : mk g scaled_observable_preserves_invariant_tensors = 0
  · refine ⟨0, fun y hy n => absurd ?_ n⟩
    have := congrArg (fun F : R D => F.1 ⟨y, hy⟩) symmetric_shear_conjugation
    exact this
  · refine ⟨ι (mk f matrix_coordinate_polynomial_of_nondegenerate) / ι (mk g scaled_observable_preserves_invariant_tensors), fun y hy n => ?_⟩
    have r : SubmoduleLimitModel y (ι (mk f matrix_coordinate_polynomial_of_nondegenerate) / ι (mk g scaled_observable_preserves_invariant_tensors)) (mk f matrix_coordinate_polynomial_of_nondegenerate) (mk g scaled_observable_preserves_invariant_tensors) := ⟨hy, n, div_mul_cancel₀ _ (inclusion_ne_zero symmetric_shear_conjugation)⟩
    exact ⟨local_section_valuation_estimate r, residue_congr_mul r⟩
end

section
variable {K : ScaledLaurentMonomialData D}
theorem zeroth_coefficient_congruence {f g : complex_coordinate_condition D.n ℝ → ℂ} (matrix_coordinate_polynomial_of_nondegenerate : f ∈ D.affine_pullback_mem) (scaled_observable_preserves_invariant_tensors : g ∈ D.affine_pullback_mem) (e : ∀ x ∈ D.X, f x = g x)
    (x : complex_coordinate_condition D.n ℂ) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) : K.scaled_product_le 0 x f y = K.scaled_product_le 0 x g y := by
  rw [chart_derivative_formula_1 matrix_coordinate_polynomial_of_nondegenerate x hy, chart_derivative_formula_1 scaled_observable_preserves_invariant_tensors x hy, (germ_congruence e hy).fderiv_eq]

theorem scaled_pairing_ad_skew (h : IrreducibleChartCriterion) {f : complex_coordinate_condition D.n ℝ → ℂ} (m : f ∈ D.affine_pullback_mem) (x z : complex_coordinate_condition D.n ℂ) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) :
    K.scaled_product_le 0 x (K.scaled_product_le 0 z f) y - K.scaled_product_le 0 z (K.scaled_product_le 0 x f) y = -K.scaled_product_le 0 (ad D.L ℂ x *ᵥ z) f y := by
  obtain ⟨-, hs⟩ := (h.complex_differentiable_iff_antilinear_zero D K).2.2.2.2 y hy
  obtain ⟨ana_103, ev⟩ := (hs 1).2 0 f
  have H := integral_of_derivation_valuation_bounds h m hy
  have a := (ana_103 one_ne_zero).1 H
  have e1 := ev H (0, z); have e2 := ev H (0, x)
  have exists_integral_commutator_expansion := (h.complex_differentiable_iff_antilinear_zero D K).2.2.1 (0, x) (0, z) (1, K.cd y) (K.hat 0 f) a
  dsimp only at e1 e2 exists_integral_commutator_expansion
  simp only [Nat.cast_zero, zero_mul, zero_smul, zero_add] at e1 e2
  have shifted_commutator_sandwich_eq_zero : analytic_matrix_data.exists_monic_division_degree_bound K.V (0, x) (analytic_matrix_data.exists_monic_division_degree_bound K.V (0, z) (K.hat 0 f)) (1, K.cd y) =
      analytic_matrix_data.exists_monic_division_degree_bound K.V (0, x) (K.hat 0 (K.scaled_product_le 0 z f)) (1, K.cd y) := by
    show fderiv ℂ (analytic_matrix_data.exists_monic_division_degree_bound K.V (0, z) (K.hat 0 f)) _ _ = fderiv ℂ (K.hat 0 (K.scaled_product_le 0 z f)) _ _
    rw [e1.fderiv_eq]
  have mul_106 : analytic_matrix_data.exists_monic_division_degree_bound K.V (0, z) (analytic_matrix_data.exists_monic_division_degree_bound K.V (0, x) (K.hat 0 f)) (1, K.cd y) =
      analytic_matrix_data.exists_monic_division_degree_bound K.V (0, z) (K.hat 0 (K.scaled_product_le 0 x f)) (1, K.cd y) := by
    show fderiv ℂ (analytic_matrix_data.exists_monic_division_degree_bound K.V (0, x) (K.hat 0 f)) _ _ = fderiv ℂ (K.hat 0 (K.scaled_product_le 0 x f)) _ _
    rw [e2.fderiv_eq]
  rw [shifted_commutator_sandwich_eq_zero, mul_106] at exists_integral_commutator_expansion
  exact exists_integral_commutator_expansion

variable [IsDomain (R D)]
theorem cartan_pairing_ad_skew (h : IrreducibleChartCriterion) (x z : complex_coordinate_condition D.n ℂ) (F : R D) :
    cartan_type_d_apply K h x (cartan_type_d_apply K h z F) - cartan_type_d_apply K h z (cartan_type_d_apply K h x F) = -cartan_type_d_apply K h (ad D.L ℂ x *ᵥ z) F := function_ext fun p => by
  have prime_ideal_matrix_lift : K.scaled_product_le 0 z (lift F) ∈ D.affine_pullback_mem := (h.complex_differentiable_iff_antilinear_zero D K).2.2.2.1 0 z _ (lift_differential_mem_of_stable F)
  have homogeneous_relation_matrix : K.scaled_product_le 0 x (lift F) ∈ D.affine_pullback_mem := (h.complex_differentiable_iff_antilinear_zero D K).2.2.2.1 0 x _ (lift_differential_mem_of_stable F)
  change K.scaled_product_le 0 x (lift (cartan_type_d_apply K h z F)) p.1 - K.scaled_product_le 0 z (lift (cartan_type_d_apply K h x F)) p.1 = -K.scaled_product_le 0 (ad D.L ℂ x *ᵥ z) (lift F) p.1
  rw [zeroth_coefficient_congruence (lift_differential_mem_of_stable _) prime_ideal_matrix_lift (fun q hq => pow_mul_mod_by_monic (cartan_type_d_apply K h z F) ⟨q, hq⟩) x p.2,
    zeroth_coefficient_congruence (lift_differential_mem_of_stable _) homogeneous_relation_matrix (fun q hq => pow_mul_mod_by_monic (cartan_type_d_apply K h x F) ⟨q, hq⟩) z p.2]
  exact scaled_pairing_ad_skew h (lift_differential_mem_of_stable F) x z p.2

theorem coordinate_commutator (h : IrreducibleChartCriterion) (x z : complex_coordinate_condition D.n ℂ) (a : M D) :
    coordinate_derivation K h x (coordinate_derivation K h z a) - coordinate_derivation K h z (coordinate_derivation K h x a) = -coordinate_derivation K h (ad D.L ℂ x *ᵥ z) a := by
  have : ⁅coordinate_derivation K h x, coordinate_derivation K h z⁆ = -coordinate_derivation K h (ad D.L ℂ x *ᵥ z) := derivation_ext_on_generators fun F => by
    rw [Derivation.commutator_apply, coordinate_derivation_comp_embedding, coordinate_derivation_comp_embedding, coordinate_derivation_comp_embedding, coordinate_derivation_comp_embedding, Derivation.neg_apply, coordinate_derivation_comp_embedding, ← map_sub, ← map_neg, cartan_pairing_ad_skew]
  have := congrArg (· a) this
  simpa only [Derivation.commutator_apply, Derivation.neg_apply] using this
end
end auxiliary_polynomial_data_condition
end finite_scale_index.valuation_matrix_subring
