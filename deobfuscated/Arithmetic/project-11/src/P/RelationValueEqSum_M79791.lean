import P.MeasureBoundOfPrimeDecomposition_M57609

open scoped BigOperators NNReal
noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102 Ari_102.int_102 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (preserves_product_and_polynomial TranslatedThresholdFamily HomogeneousEliminationData transform_germ_unique exists_field_extension_of_integral)
open Ari_102.Pri_101.PolynomialElimination_2 (Mat_100 RelationTerm Pol_101 uniform_projective_property height_parameter_space exists_bounded_integral_polynomial weighted_span_value weighted_filtration weight_filtration_submodule_1 PolynomialQuotientPresentation weight_filtration weight_filtration_submodule coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero integer_witt_lift)

section Degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ}

private theorem relation_value_eq_sum [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : Mat_100 dep) :
    weighted_span_value p ω a = ∑ l, ω l * weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) a := by
  simp only [weighted_span_value, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_eq_single β.1.1 (fun l _ hl => by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, Ne.symm hl]) (by simp)]
  simp only [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, Finset.mem_singleton, ↓reduceIte, nsmul_eq_mul]
  ring

private theorem weighted_span_nonneg (a : Mat_100 dep) : 0 ≤ weighted_span_value p 1 a := by
  simp only [weighted_span_value, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_nonneg fun β _ => by positivity

private theorem weighted_span_pos [Fact p.Prime] {a : Mat_100 dep} (ha : a ≠ 0) : 0 < weighted_span_value p 1 a := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [weighted_span_value, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul]
  obtain ⟨β, hβ⟩ := Finsupp.support_nonempty_iff.2 ha
  refine Finset.sum_pos (fun β hβ => ?_) ⟨β, hβ⟩
  have : 0 < a β := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hβ)
  positivity

private theorem mul_mem_weight_filtration_5 {K : Type} [CommRing K] {N : ℝ} (φ : Pol_101 K dep) {g : Pol_101 K dep}
    (hg : g ∈ weight_filtration_submodule_1 p dep K 1 N) : φ * g ∈ weight_filtration_submodule_1 p dep K 1 N := by
  have hs : IsUpperSet {a : Mat_100 dep | N ≤ weighted_span_value p 1 a} := fun a b hab ha => by
    obtain ⟨c, rfl⟩ := exists_add_of_le hab
    change N ≤ weighted_span_value p 1 (a + c)
    simp only [weighted_span_value, map_add]
    exact (show N ≤ weighted_span_value p 1 a from ha).trans (le_add_of_nonneg_right (weighted_span_nonneg c))
  exact (restrictSupportIdeal K _ hs).mul_mem_left φ hg

private theorem mem_weight_filtration_of_mul [Fact p.Prime] {K : Type} [CommRing K] {N : ℝ} {u g : Pol_101 K dep}
    (hu : constantCoeff u = 1) (h : u * g ∈ weight_filtration_submodule_1 p dep K 1 N) : g ∈ weight_filtration_submodule_1 p dep K 1 N := by
  classical
  rw [weight_filtration_submodule_1, mem_restrictSupport_iff] at h ⊢
  by_contra eva_108
  obtain ⟨a, ha, haN⟩ := Set.not_subset.1 eva_108
  obtain ⟨c, hc, stable_subspace_of_commuting_span⟩ := (g.support.filter fun a => weighted_span_value p 1 a < N).exists_min_image (weighted_span_value p 1)
    ⟨a, Finset.mem_filter.2 ⟨ha, lt_of_not_ge haN⟩⟩
  obtain ⟨hcg, hle_103⟩ := Finset.mem_filter.1 hc
  have h0 : (u * g).coeff c = 0 := by
    by_contra h1
    exact absurd (h (mem_support_iff.2 h1)) (not_le.2 hle_103)
  rw [coeff_mul, Finset.sum_eq_single (0, c)] at h0
  · rw [← constantCoeff_eq, hu, one_mul] at h0
    exact mem_support_iff.1 hcg h0
  · rintro ⟨x, y⟩ hxy hne'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    have hx : x ≠ 0 := by
      rintro rfl
      exact hne' (by simp_all)
    by_cases hy : g.coeff y = 0
    · rw [hy, mul_zero]
    · have log_height_add_le_of_finrank_le : weighted_span_value p 1 (x + y) = weighted_span_value p 1 x + weighted_span_value p 1 y := map_add (Finsupp.weight _) x y
      have hlt : weighted_span_value p 1 y < weighted_span_value p 1 c := by
        rw [← hxy]
        change weighted_span_value p 1 y < weighted_span_value p 1 (x + y)
        linarith [weighted_span_pos (p := p) hx]
      exact absurd (stable_subspace_of_commuting_span y (Finset.mem_filter.2 ⟨mem_support_iff.2 hy, hlt.trans hle_103⟩))
        (not_le.2 hlt)
  · intro h'
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add c)) h'

variable [Fintype ι] [DecidableEq ι]

private theorem relation_weight_eq_sum_1 (ω : ι → ℝ) (t : RelationTerm dep → ℕ) :
    relation_term_multiplicity_weight p ω t = ∑ l, ω l * ∑ β ∈ exists_field_extension_of_integral dep {l}, relation_multiplicity_div_pow p t β := by
  simp only [relation_term_multiplicity_weight, exists_field_extension_of_integral, Finset.mul_sum, Finset.mem_singleton]
  rw [← Finset.sum_fiberwise Finset.univ (fun β : RelationTerm dep => β.1.1)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β hβ => ?_
  rw [(Finset.mem_filter.1 hβ).2]

private theorem weighted_span_eq_relation_weight {a : Mat_100 dep} {t : RelationTerm dep → ℕ}
    (h : ∀ l, weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {l}) a = ∑ β ∈ exists_field_extension_of_integral dep {l}, relation_multiplicity_div_pow p t β) (ω : ι → ℝ) :
    weighted_span_value p ω a = relation_term_multiplicity_weight p ω t := by
  rw [relation_value_eq_sum, relation_weight_eq_sum_1]
  exact Finset.sum_congr rfl fun l _ => by rw [h l]

private theorem degree_weight_eq_sum_relations (T : Finset ι) (t : RelationTerm dep → ℕ) :
    relation_term_multiplicity_weight p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) t = ∑ β ∈ exists_field_extension_of_integral dep T, relation_multiplicity_div_pow p t β := by
  simp [relation_term_multiplicity_weight, exists_field_extension_of_integral, coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, Finset.sum_filter]
end Degrees

section GradedCoefficientSystem
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {Z : PolynomialMonodromyData p dep} {h : ℕ}

private def graded_matrix_coefficient (ρ : Z.GradedCoefficientSystem h) (f : Module.Dual (preserves_product_and_polynomial p) Z.N.toint_102.W) (v : Z.N.toint_102.W) :
    Pol_101 (preserves_product_and_polynomial p) dep :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (fun g : Z.N.toint_102.admissible_endomorphisms => f (g.1 v)) (by simp) ρ.π)

private theorem graded_matrix_coeff (ρ : Z.GradedCoefficientSystem h) (f : Module.Dual (preserves_product_and_polynomial p) Z.N.toint_102.W)
    (v : Z.N.toint_102.W) (a : Mat_100 dep) : (graded_matrix_coefficient ρ f v).coeff a = f ((ρ.π a).1 v) := rfl

private theorem graded_matrix_coefficient_apply (ρ : Z.GradedCoefficientSystem h) (f : Module.Dual (preserves_product_and_polynomial p) Z.N.toint_102.W)
    (v w : Z.N.toint_102.W) :
    graded_matrix_coefficient ρ f (v + w) = graded_matrix_coefficient ρ f v + graded_matrix_coefficient ρ f w := by
  ext a
  simp [graded_matrix_coeff]

private theorem graded_coefficient_smul (ρ : Z.GradedCoefficientSystem h) (f : Module.Dual (preserves_product_and_polynomial p) Z.N.toint_102.W) (c : preserves_product_and_polynomial p)
    (v : Z.N.toint_102.W) : graded_matrix_coefficient ρ f (c • v) = C c * graded_matrix_coefficient ρ f v := by
  ext a
  simp [graded_matrix_coeff, coeff_C_mul]

private theorem graded_coefficient_mem_filtration (ρ : Z.GradedCoefficientSystem h) (f : Module.Dual (preserves_product_and_polynomial p) Z.N.toint_102.W)
    (v : Z.N.toint_102.W) {N : ℝ} (hN : N ≤ h) (β : RelationTerm dep) :
    graded_matrix_coefficient ρ f ((Z.ϱ (X β)).1 v) - X β * graded_matrix_coefficient ρ f v ∈ weight_filtration_submodule_1 p dep (preserves_product_and_polynomial p) 1 N := by
  classical
  rw [weight_filtration_submodule_1, mem_restrictSupport_iff]
  intro a ha
  by_contra hlt
  refine mem_support_iff.1 ha ?_
  have hl := congrArg (fun g : Z.N.toint_102.admissible_endomorphisms => f (g.1 v))
    (ρ.linear β a ((le_of_lt (not_le.1 hlt)).trans hN))
  simp only [Subalgebra.coe_mul, Module.End.mul_apply] at hl
  rw [coeff_sub, graded_matrix_coeff, hl, coeff_X_mul']
  by_cases hβ : a β = 0
  · simp [hβ]
  · simp [hβ, graded_matrix_coeff]

private theorem graded_coefficient_weight_le (ρ : Z.GradedCoefficientSystem h) (f : Module.Dual (preserves_product_and_polynomial p) Z.N.toint_102.W) {N : ℝ}
    (hN : N ≤ h) (φ : Pol_101 (preserves_product_and_polynomial p) dep) :
    ∀ v, graded_matrix_coefficient ρ f ((Z.ϱ φ).1 v) - φ * graded_matrix_coefficient ρ f v ∈ weight_filtration_submodule_1 p dep (preserves_product_and_polynomial p) 1 N := by
  induction φ using MvPolynomial.induction_on with
  | C c =>
    intro v
    have hc : Z.ϱ (C c) = algebraMap (preserves_product_and_polynomial p) Z.N.toint_102.admissible_endomorphisms c := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Z.ϱ.commutes c
    rw [hc, show (algebraMap (preserves_product_and_polynomial p) Z.N.toint_102.admissible_endomorphisms c).1 v = c • v from rfl, graded_coefficient_smul,
      sub_self]
    exact zero_mem _
  | add φ ψ hφ hψ =>
    intro v
    rw [map_add, Subalgebra.coe_add, LinearMap.add_apply, graded_matrix_coefficient_apply]
    convert add_mem (hφ v) (hψ v) using 1
    ring
  | mul_X φ β hφ =>
    intro v
    rw [map_mul, Subalgebra.coe_mul, Module.End.mul_apply]
    convert add_mem (hφ ((Z.ϱ (X β)).1 v)) (mul_mem_weight_filtration_5 φ (graded_coefficient_mem_filtration ρ f v hN β))
      using 1
    ring

private theorem graded_dual_polynomial_relation {π : ∀ N : ℝ, Pol_101 (preserves_product_and_polynomial p) dep →ₗ[preserves_product_and_polynomial p] height_parameter_space p dep (preserves_product_and_polynomial p) N}
    {E : (ι → ℤ) → Pol_101 (preserves_product_and_polynomial p) dep} (hd : PolynomialQuotientPresentation p dep (preserves_product_and_polynomial p) π E) (ρ : Z.GradedCoefficientSystem h)
    (f : Module.Dual (preserves_product_and_polynomial p) Z.N.toint_102.W) {N : ℝ} (hN : N ≤ h) (h_lt_359 : N ≤ p) (φ : Pol_101 (preserves_product_and_polynomial p) dep)
    (v : Z.N.toint_102.W) : π N (graded_matrix_coefficient ρ f ((Z.ϱ φ).1 v)) = π N (φ * graded_matrix_coefficient ρ f v) := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hd.ker N h_lt_359]
  exact graded_coefficient_weight_le ρ f hN φ v

private theorem graded_dual_weight_bound (ρ : Z.GradedCoefficientSystem h) (f : Module.Dual (preserves_product_and_polynomial p) Z.N.toint_102.W)
    {s : Set (RelationTerm dep → ℕ)} {x : Unit → Z.N.toint_102.W} (hx : x ∈ (Z.G.fg_adjoin_and_is_transcendence_basis s).1) {Q : Set (Mat_100 dep)}
    (hQ : ∀ a, ∀ t ∈ s, (∀ ω : ι → ℝ, weighted_span_value p ω a = relation_term_multiplicity_weight p ω t) → a ∈ Q) :
    graded_matrix_coefficient ρ f (x ()) ∈ restrictSupport (preserves_product_and_polynomial p) Q := by
  classical
  rw [mem_restrictSupport_iff]
  intro a ha
  by_contra h_loc_11852
  refine mem_support_iff.1 ha ?_
  have h0 : ρ.π a * Z.G.thi_100 s = 0 := by
    simp only [Ari_102.Pri_101.prime_power_bound_condition.MonodromySubspaceConditions.thi_100, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with ht
    · by_contra eva_108
      exact h_loc_11852 (hQ a t ht (weighted_span_eq_relation_weight (ρ.degree a t eva_108)))
    · rw [mul_zero]
  obtain ⟨y, -, rfl⟩ := Submodule.mem_map.1 hx
  rw [graded_matrix_coeff]
  change f ((ρ.π a).1 ((Z.G.thi_100 s).1 (y ()))) = 0
  rw [← Module.End.mul_apply, ← Subalgebra.coe_mul, h0]
  simp

private theorem coefficient_system_bound {π : ∀ N : ℝ, Pol_101 (preserves_product_and_polynomial p) dep →ₗ[preserves_product_and_polynomial p] height_parameter_space p dep (preserves_product_and_polynomial p) N}
    {E : (ι → ℤ) → Pol_101 (preserves_product_and_polynomial p) dep} (hd : PolynomialQuotientPresentation p dep (preserves_product_and_polynomial p) π E) (ρ : Z.GradedCoefficientSystem h)
    (f : Module.Dual (preserves_product_and_polynomial p) Z.N.toint_102.W) {N : ℝ} (h_lt_359 : N ≤ p) {x : Unit → Z.N.toint_102.W}
    (hx : x ∈ (Z.G.fg_adjoin_and_is_transcendence_basis {t | N ≤ relation_term_multiplicity_weight p 1 t}).1) : π N (graded_matrix_coefficient ρ f (x ())) = 0 := by
  rw [← LinearMap.mem_ker, hd.ker N h_lt_359]
  exact graded_dual_weight_bound ρ f hx fun a t ht hat => by
    change N ≤ weighted_span_value p 1 a
    rw [hat 1]
    exact ht
end GradedCoefficientSystem

section CMFieldProperties_1
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {π : ∀ N : ℝ, Pol_101 (preserves_product_and_polynomial p) dep →ₗ[preserves_product_and_polynomial p] height_parameter_space p dep (preserves_product_and_polynomial p) N} {E : (ι → ℤ) → Pol_101 (preserves_product_and_polynomial p) dep}

private theorem quotient_presentation_specialization (hd : PolynomialQuotientPresentation p dep (preserves_product_and_polynomial p) π E) {N : ℝ} (h_lt_359 : N ≤ p)
    (z : ι → ℤ) (T : Finset ι) (θ : ℝ) {g : Pol_101 (preserves_product_and_polynomial p) dep} (hg : g ∈ weighted_filtration p dep (preserves_product_and_polynomial p) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ)
    {F : Pol_101 (preserves_product_and_polynomial p) dep}
    (hF : F ∈ uniform_projective_property p dep (preserves_product_and_polynomial p) N) (h_loc_4150 : F ∈ weight_filtration_submodule dep (preserves_product_and_polynomial p) (integer_witt_lift p (preserves_product_and_polynomial p) z) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ) :
    π N (E z * g) ⟨F, hF⟩ = 0 := by
  have hmem : π N (E z * g) ∈
      exists_bounded_integral_polynomial p dep (preserves_product_and_polynomial p) N (weight_filtration_submodule dep (preserves_product_and_polynomial p) (integer_witt_lift p (preserves_product_and_polynomial p) z) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ) := by
    rw [← hd.finite_set_estimate_10 N h_lt_359 z T θ]
    exact Submodule.mem_map_of_mem
      (Submodule.mem_map_of_mem (f := LinearMap.mulLeft (preserves_product_and_polynomial p) (E z)) hg)
  exact (Submodule.mem_dualAnnihilator _).1 hmem ⟨F, hF⟩ h_loc_4150

private theorem quotient_filtration_bound (hd : PolynomialQuotientPresentation p dep (preserves_product_and_polynomial p) π E) {N : ℝ} (h_lt_359 : N ≤ p)
    (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l) (γ : ℝ) {g : Pol_101 (preserves_product_and_polynomial p) dep} (hg : g ∈ weight_filtration_submodule_1 p dep (preserves_product_and_polynomial p) τ γ)
    {F : Pol_101 (preserves_product_and_polynomial p) dep}
    (hF : F ∈ uniform_projective_property p dep (preserves_product_and_polynomial p) N) (h_loc_1880 : F ∈ weight_filtration p dep (preserves_product_and_polynomial p) τ γ) : π N g ⟨F, hF⟩ = 0 := by
  have hmem : π N g ∈ exists_bounded_integral_polynomial p dep (preserves_product_and_polynomial p) N (weight_filtration p dep (preserves_product_and_polynomial p) τ γ) := by
    rw [← hd.nonproportional_of_distinct_unit_residues N h_lt_359 τ hτ γ]
    exact Submodule.mem_map_of_mem hg
  exact (Submodule.mem_dualAnnihilator _).1 hmem ⟨F, hF⟩ h_loc_1880

omit [Fintype ι] in
private theorem observable_inf_bound (N N' : ℝ) (K : BoundedLatticePairs (SevenIndexConstraint ι (ι → ℤ))) :
    weighted_lattice_constraint p dep N N' K ≤ weight_filtration p dep (preserves_product_and_polynomial p) 1 N' := by
  induction K with
  | atom l => cases l <;> exact inf_le_right
  | sup x y ihx _ => exact inf_le_left.trans ihx
  | inf x y ihx ihy => exact sup_le ihx ihy

variable {Ω : Fin_101.{0} (preserves_product_and_polynomial p)} {κ : ℝ} {X : TranslatedThresholdFamily p Ω (transform_germ_unique dep) κ} {P : HomogeneousEliminationData} {η : ℝ}
  {hypersurface_coefficient_family : ThresholdEliminationBounds X P η E} {h : ℕ}

private theorem hypersurface_lift_bound (hd : PolynomialQuotientPresentation p dep (preserves_product_and_polynomial p) π E) (ρ : hypersurface_coefficient_family.GradedCoefficientSystem h)
    (f : Module.Dual (preserves_product_and_polynomial p) hypersurface_coefficient_family.N.toint_102.W) {e : ℝ} (hlo_162 : (1 - e) * P.N ≤ h) (h_lt_359 : (1 - e) * P.N ≤ p)
    (hO : hypersurface_coefficient_family.L.lift (X.Pol_101 P) ≤ hypersurface_coefficient_family.G.fg_adjoin_and_is_transcendence_basis {t | (1 - e) * P.N ≤ relation_term_multiplicity_weight p 1 t})
    (hc : ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → hypersurface_coefficient_family.L.lift (thr_101 X P (.c ω γ)) ≤
      hypersurface_coefficient_family.G.fg_adjoin_and_is_transcendence_basis {t | (γ - e) * P.N ≤ relation_term_multiplicity_weight p (fun l => ω l) t ∨
        (1 - e) * P.N ≤ relation_term_multiplicity_weight p 1 t})
    (hT : ∀ T : Finset ι, ((exists_field_extension_of_integral dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N)
    (K : BoundedLatticePairs (SevenIndexConstraint ι (ι → ℤ))) :
    K.box_parametrization_principle BoundedAdjointLattice → ∀ x ∈ (K.eval hypersurface_coefficient_family.lifted_constraint_subspace).1, ∀ F (hF : F ∈ uniform_projective_property p dep (preserves_product_and_polynomial p) ((1 - e) * P.N)),
      F ∈ weighted_lattice_constraint p dep P.N ((1 - e) * P.N) (K.map (indexed_presentation_estimate e)) →
        π _ (graded_matrix_coefficient ρ f (x ())) ⟨F, hF⟩ = 0 := by
  induction K with
  | atom l =>
    intro hK x hx F hF h_monic_23
    cases l with
    | t z T θ =>
      have hx' : x ∈ ((hypersurface_coefficient_family.G.fg_adjoin_and_is_transcendence_basis {t | ∑ β ∈ exists_field_extension_of_integral dep T, (relation_multiplicity_div_pow p t β - P.Δ + 6) ≤
        θ * P.N}).transform_submodule (hypersurface_coefficient_family.ϱ (E z))).1 ⊔ (hypersurface_coefficient_family.L.lift (X.Pol_101 P)).1 := hx
      obtain ⟨y, hy, o, ho, rfl⟩ := Submodule.mem_sup.1 hx'
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hy
      have h_mem_618 : F ∈ weight_filtration_submodule dep (preserves_product_and_polynomial p) (integer_witt_lift p (preserves_product_and_polynomial p) z) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) ((θ + e) * P.N) ⊓
        weight_filtration p dep (preserves_product_and_polynomial p) 1 ((1 - e) * P.N) := h_monic_23
      have h_loc_4150 := (Submodule.mem_inf.1 h_mem_618).1
      change π _ (graded_matrix_coefficient ρ f ((hypersurface_coefficient_family.ϱ (E z)).1 (w ()) + o ())) ⟨F, hF⟩ = 0
      rw [graded_matrix_coefficient_apply, map_add, LinearMap.add_apply, coefficient_system_bound hd ρ f h_lt_359 (hO ho),
        LinearMap.zero_apply, add_zero, graded_dual_polynomial_relation hd ρ f hlo_162 h_lt_359]
      refine quotient_presentation_specialization hd h_lt_359 z T _ ?_ hF h_loc_4150
      refine graded_dual_weight_bound ρ f hw fun a t ht hat => ?_
      change weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) a ≤ (θ + e) * P.N
      have ht' : ∑ β ∈ exists_field_extension_of_integral dep T, (relation_multiplicity_div_pow p t β - P.Δ + 6) ≤ θ * P.N := ht
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul] at ht'
      rw [hat, degree_weight_eq_sum_relations]
      have h_loc_17865 := hT T
      rw [mul_sub] at h_loc_17865
      rw [add_mul]
      linarith
    | c ω γ =>
      have h_mem_618 : F ∈ weight_filtration p dep (preserves_product_and_polynomial p) (fun l => (ω l : ℝ)) ((γ - e) * P.N) ⊓
        weight_filtration p dep (preserves_product_and_polynomial p) 1 ((1 - e) * P.N) := h_monic_23
      have h_loc_14660 := (Submodule.mem_inf.1 h_mem_618).1
      have hg := graded_dual_weight_bound ρ f (hc ω γ hK hx) (Q := {a | (γ - e) * P.N ≤
        weighted_span_value p (fun l => (ω l : ℝ)) a} ∪ {a | (1 - e) * P.N ≤ weighted_span_value p 1 a}) fun a t ht hat => by
          rcases ht with ht | ht
          · exact Or.inl (show (γ - e) * P.N ≤ weighted_span_value p (fun l => (ω l : ℝ)) a by rw [hat]; exact ht)
          · exact Or.inr (show (1 - e) * P.N ≤ weighted_span_value p 1 a by rw [hat]; exact ht)
      rw [restrictSupport_eq_span, Set.image_union, Submodule.span_union, ← restrictSupport_eq_span,
        ← restrictSupport_eq_span] at hg
      obtain ⟨g, hg, g', hg', hgg⟩ := Submodule.mem_sup.1 hg
      have h_loc_14425 : π ((1 - e) * P.N) g' = 0 := by
        rw [← LinearMap.mem_ker, hd.ker _ h_lt_359]
        exact hg'
      rw [← hgg, map_add, h_loc_14425, add_zero]
      exact quotient_filtration_bound hd h_lt_359 _ (fun l => (ω l).2) _ hg hF h_loc_14660
  | sup x y ihx ihy =>
    intro hK v wed_100 F hF h_monic_23
    have hv' : v ∈ (x.eval hypersurface_coefficient_family.lifted_constraint_subspace).1 ⊔ (y.eval hypersurface_coefficient_family.lifted_constraint_subspace).1 := wed_100
    have h_mem_618 : F ∈ weighted_lattice_constraint p dep P.N ((1 - e) * P.N) (x.map (indexed_presentation_estimate e)) ⊓
      weighted_lattice_constraint p dep P.N ((1 - e) * P.N) (y.map (indexed_presentation_estimate e)) := h_monic_23
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.1 hv'
    change π _ (graded_matrix_coefficient ρ f (v₁ () + v₂ ())) ⟨F, hF⟩ = 0
    rw [graded_matrix_coefficient_apply, map_add, LinearMap.add_apply,
      ihx hK.1 v₁ hv₁ F hF (Submodule.mem_inf.1 h_mem_618).1,
      ihy hK.2 v₂ hv₂ F hF (Submodule.mem_inf.1 h_mem_618).2, add_zero]
  | inf x y ihx ihy =>
    intro hK v wed_100 F hF h_monic_23
    have hv' : v ∈ (x.eval hypersurface_coefficient_family.lifted_constraint_subspace).1 ⊓ (y.eval hypersurface_coefficient_family.lifted_constraint_subspace).1 := wed_100
    have h_mem_618 : F ∈ weighted_lattice_constraint p dep P.N ((1 - e) * P.N) (x.map (indexed_presentation_estimate e)) ⊔
      weighted_lattice_constraint p dep P.N ((1 - e) * P.N) (y.map (indexed_presentation_estimate e)) := h_monic_23
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 h_mem_618
    have h₁ := observable_inf_bound _ _ _ hF₁
    have h₂ := observable_inf_bound _ _ _ hF₂
    rw [show (⟨F₁ + F₂, hF⟩ : uniform_projective_property p dep (preserves_product_and_polynomial p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, h₂⟩ from rfl,
      map_add, ihx hK.1 v (Submodule.mem_inf.1 hv').1 F₁ h₁ hF₁,
      ihy hK.2 v (Submodule.mem_inf.1 hv').2 F₂ h₂ hF₂, add_zero]
end CMFieldProperties_1

theorem polynomial_measure_reduction : polynomial_measure_regularity := by
  intro scale nonproportional_of_distinct_unit_residues p _ ι _ _ dep n a e σ S ρ z K U hK h_loc_15940 hU hUK c hc
  obtain ⟨h80, h_loc_9582, h2, h_loc_19667, -, -, h_loc_21473, -⟩ := scale _ n a e σ _ S.sizes rfl
  obtain ⟨-, -, -, hO, h_loc_11894⟩ := nonproportional_of_distinct_unit_residues p ι dep n a e σ S
  obtain ⟨π, hd⟩ := S.dist
  set P := idempotent_glue_mul (Fintype.card (RelationTerm dep)) n a e σ
  have hb : (1 : ℝ) ≤ Fintype.card (RelationTerm dep) := by exact_mod_cast S.sizes.blocks
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have he := S.sizes.field_tower_derivation_property_of_uniformity
  have admissible_forms_criterion : (1 : ℝ) ≤ Fintype.card (RelationTerm dep) * n := one_le_mul_of_one_le_of_one_le hb hn
  have hσ : 1 ≤ σ := by linarith
  have lie_103 : 0 ≤ P.N := by linarith
  have heN : 0 ≤ e * P.N := mul_nonneg he.1.le lie_103
  have hN1 : (1 - e) * P.N ≤ P.N := by linarith [sub_mul 1 e P.N]
  have h_lt_359 : (1 - e) * P.N ≤ p := by linarith [S.prime, le_self_pow₀ hσ (by norm_num : (3 : ℕ) ≠ 0)]
  have hlo_162 : (1 - e) * P.N ≤ (⌈P.N⌉₊ : ℕ) := hN1.trans (Nat.le_ceil _)
  have hT : ∀ T : Finset ι, ((exists_field_extension_of_integral dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N := fun T => by
    have hcard : ((exists_field_extension_of_integral dep T).card : ℝ) ≤ Fintype.card (RelationTerm dep) := by
      exact_mod_cast Finset.card_le_univ _
    have h_ne_zero_829 : 0 ≤ P.Δ := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hcard h_ne_zero_829, (exists_field_extension_of_integral dep T).card.cast_nonneg (α := ℝ)]
  rw [eq_bot_iff, Sub.subobject_le_iff]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  rw [Sub.mem_bot_of_empty_variables]
  funext u
  change (ρ.π c).1 (x ()) = 0
  rw [← Module.forall_dual_apply_eq_zero_iff (preserves_product_and_polynomial p)]
  intro f
  have key : graded_matrix_coefficient ρ f (x ()) ∈ weight_filtration_submodule_1 p dep (preserves_product_and_polynomial p) 1 ((1 - e) * P.N) := by
    refine mem_weight_filtration_of_mul (hd.aeval_sum_eq_zero_iff_coeff z) ?_
    rw [← hd.ker _ h_lt_359, LinearMap.mem_ker]
    ext ⟨F, hF⟩
    have hF' : F ∈ weighted_lattice_constraint p dep P.N ((1 - e) * P.N) (K.map (indexed_presentation_estimate e)) ⊔
      (weight_filtration_submodule dep (preserves_product_and_polynomial p) (integer_witt_lift p (preserves_product_and_polynomial p) z) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero Finset.univ) (2 * e * P.N) ⊓
        weight_filtration p dep (preserves_product_and_polynomial p) 1 ((1 - e) * P.N)) := h_loc_15940 hF
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 hF'
    have h₁ := observable_inf_bound _ _ _ hF₁
    rw [show (⟨F₁ + F₂, hF⟩ : uniform_projective_property p dep (preserves_product_and_polynomial p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, hF₂.2⟩ from rfl,
      map_add, LinearMap.zero_apply]
    have hg : graded_matrix_coefficient ρ f (x ()) ∈ weighted_filtration p dep (preserves_product_and_polynomial p) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero Finset.univ) (2 * e * P.N) :=
      graded_dual_weight_bound ρ f (hU hx) fun a t ht hat => by
        change weighted_span_value p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero Finset.univ) a ≤ 2 * e * P.N
        have h1 : coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (Finset.univ : Finset ι) = 1 := funext fun l => by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]
        rw [hat, h1]
        exact ht
    rw [quotient_presentation_specialization hd h_lt_359 z Finset.univ _ hg hF₂.2 hF₂.1, add_zero,
      ← graded_dual_polynomial_relation hd ρ f hlo_162 h_lt_359]
    exact hypersurface_lift_bound hd ρ f hlo_162 h_lt_359 hO h_loc_11894 hT K hK _
      (hUK (Submodule.mem_map_of_mem hx)) F₁ h₁ hF₁
  by_contra eva_108
  exact not_le.2 hc (((mem_restrictSupport_iff (preserves_product_and_polynomial p)).1 key)
    (mem_support_iff.2 (by rwa [graded_matrix_coeff])))

end w_arith.PrimeSumEstimates
