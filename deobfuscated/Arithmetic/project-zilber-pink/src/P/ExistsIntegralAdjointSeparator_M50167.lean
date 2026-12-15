import P.EventuallyBoundedFamilyRelationOfMemAd_M40728
import P.AffineRelationSystem_M95547
import P.EventuallyAndOfFieldExtensions_M32523
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
open Matrix Complex SiegelGeometry Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ} {X : Type}

abbrev is_admissible_sequence (g M : ℕ) := MvPolynomial (Option (Fin 4 × FiniteRelationWitnesses g M)) ℚ
def GradedVanishingFiltration (τ : WittCoordinateLift g) (c₀ : FiniteRelationWitnesses g M) (𝒟 : FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → is_admissible_sequence g M) (W : FiniteRelationWitnesses g M → is_admissible_sequence g M) : Prop :=
  ∀ c₁ z v, tendsto_padic_of_pow_dvd_sub M τ c₁ z ≠ 0 → (∀ c, deriv_div_sub_of_eigenvectors M τ c₁ z v c =
    ∑ b, aeval (augmented_inverse_family (dou_100 M) (tangent_minor_cross_identity M c₀ τ) 0 fun e => tendsto_padic_of_pow_dvd_sub M τ e z / tendsto_padic_of_pow_dvd_sub M τ c₁ z) (𝒟 c₁ c b) * deriv_div_sub_of_eigenvectors M τ c₀ 0 v b) ∧
    valuation_bound_mapped_linear_sum M τ c₁ z v - valuation_bound_mapped_linear_sum M τ c₀ 0 v = aeval (augmented_inverse_family (dou_100 M) (tangent_minor_cross_identity M c₀ τ) (deriv_div_sub_of_eigenvectors M τ c₀ 0 v) fun e => tendsto_padic_of_pow_dvd_sub M τ e z / tendsto_padic_of_pow_dvd_sub M τ c₁ z) (W c₁)
theorem prod_div_zpow_of_sum_zero {ι : Type} [Fintype ι] (a : ι → ℂ) (e : ι → ℤ) (h : ∑ o, e o = 0) {n : ℂ} (hn : n ≠ 0) :
    ∏ o, (a o / n) ^ e o = ∏ o, a o ^ e o := by
  classical
  have : ∀ t : Finset ι, ∏ o ∈ t, n ^ e o = n ^ ∑ o ∈ t, e o := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hn, ih]
  simp only [div_zpow, Finset.prod_div_distrib, this, h, zpow_zero, div_one]
theorem weighted_sum_sub_of_sum_zero {ι A : Type} [Fintype ι] [CommRing A] (e : ι → ℤ) (h : ∑ o, e o = 0) (a : ι → A) (b : A) :
    ∑ o, (e o : A) * (a o - b) = ∑ o, (e o : A) * a o := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Int.cast_sum, h, Int.cast_zero, zero_mul, sub_zero]
theorem span_evaluation_inv {𝒰 : Ultrafilter ℕ} (a : ℕ → ℂ) : bilinear_mem_span_of_mem_span 𝒰 a⁻¹ = (bilinear_mem_span_of_mem_span 𝒰 a)⁻¹ := rfl
theorem map_power_of_ultraproduct {𝒰 : Ultrafilter ℕ} (x : ℕ → ℂ) (n : ℤ) : bilinear_mem_span_of_mem_span 𝒰 (x ^ n) = bilinear_mem_span_of_mem_span 𝒰 x ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, span_evaluation_inv, map_pow]
theorem ultralimit_class_ne_zero {𝒰 : Ultrafilter ℕ} {a : ℕ → ℂ} (h : ∀ m, a m ≠ 0) : bilinear_mem_span_of_mem_span 𝒰 a ≠ 0 := fun e =>
  let ⟨m, hm⟩ := (Germ.coe_eq.1 e).exists
  h m hm
theorem span_evaluation_sum_mul {𝒰 : Ultrafilter ℕ} {ι : Type} [Fintype ι] (a b : ι → ℕ → ℂ) :
    bilinear_mem_span_of_mem_span 𝒰 (fun m => ∑ i, a i m * b i m) = ∑ i, bilinear_mem_span_of_mem_span 𝒰 (a i) * bilinear_mem_span_of_mem_span 𝒰 (b i) := by
  simp only [← map_mul, ← map_sum]
  exact congrArg _ (funext fun m => (Finset.sum_apply m _ fun i => a i * b i).symm)
theorem span_evaluation_linear_combination {𝒰 : Ultrafilter ℕ} {ι : Type} [Fintype ι] (e : ι → ℤ) (b : ι → ℕ → ℂ) :
    bilinear_mem_span_of_mem_span 𝒰 (fun m => ∑ i, e i * b i m) = ∑ i, e i * bilinear_mem_span_of_mem_span 𝒰 (b i) :=
  (span_evaluation_sum_mul (fun i => (e i : ℕ → ℂ)) b).trans (by simp only [map_intCast])
theorem ultraproduct_family_compatibility {𝒰 : Ultrafilter ℕ} {C : Type} (ζ : ℕ → ℂ) (u p q : ℕ → C → ℂ) (P : MvPolynomial (Option (Fin 4 × C)) ℚ) :
    bilinear_mem_span_of_mem_span 𝒰 (fun m => aeval (augmented_inverse_family (ζ m) (u m) (p m) (q m)) P) =
      aeval (augmented_inverse_family (bilinear_mem_span_of_mem_span 𝒰 ζ) (fun c => bilinear_mem_span_of_mem_span 𝒰 (u · c)) (fun c => bilinear_mem_span_of_mem_span 𝒰 (p · c)) fun c => bilinear_mem_span_of_mem_span 𝒰 (q · c)) P := by
  rw [← map_augmented_inverse_family (bilinear_mem_span_of_mem_span 𝒰) span_evaluation_inv, ← uniformization_commutes_aeval]
  exact congrArg _ (funext fun m => congrArg (aeval · P) (map_augmented_inverse_family (fun a : ℕ → ℂ => a m) (fun _ => rfl) ζ
    (fun c m => u m c) (fun c m => p m c) fun c m => q m c).symm)
theorem derivation_of_constant_family {𝒰 : Ultrafilter ℕ} {F : Subfield (Germ (𝒰 : Filter ℕ) ℂ)}
    {δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)} {C : Type} {ζ : ℂ} {u p : ℕ → C → ℂ}
    {q : ℂ → ℕ → C → ℂ} (a : δ (bilinear_mem_span_of_mem_span 𝒰 fun _ => ζ) = 0) (b : ∀ c, δ (bilinear_mem_span_of_mem_span 𝒰 (u · c)) = 0 ∧ δ (bilinear_mem_span_of_mem_span 𝒰 (u · c))⁻¹ = 0)
    (c : ∀ c, δ (bilinear_mem_span_of_mem_span 𝒰 (p · c)) = 0) (d : ∀ c, (fun s m => q s m c) ∈ PeriodUniformization δ) (i) :
    (fun s m => augmented_inverse_family ζ (u m) (p m) (q s m) i) ∈ PeriodUniformization δ := by
  rcases i with _ | ⟨i, e⟩
  · exact (analytic_coordinate_field_relation_1 a :)
  · fin_cases i
    exacts [(analytic_coordinate_field_relation_1 (b e).1 :), (analytic_coordinate_field_relation_1 (a := (u · e)⁻¹) (b e).2 :), (analytic_coordinate_field_relation_1 (c e) :), d e]

variable {S : NumberFieldUltrafilterData} [Fintype X]
structure ProjectiveBoxChart (D : ModularDivisibilityData S (analytic_index_space r) (FiniteRelationWitnesses g M) X) (T : ℕ → WittCoordinateLift (g + r)) (𝒟 : FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → is_admissible_sequence g M) : Prop where
  mem : ∀ m, T m ∈ theta_coordinate_value_pow_four_transform g r
  ne : ∀ m o, is_admissible_matrix.co M (T m) (o, D.c₀ o) ≠ 0
  x : ∀ o c m, (D.x o c m : ℂ) = adjoin_image_eq_top_of_base_change D.c₀ D.e (T m) (.inl (o, c))
  l : ∀ χ m, (D.l χ m : ℂ) = adjoin_image_eq_top_of_base_change D.c₀ D.e (T m) (.inr χ)
  sum : ∀ χ, ∑ o, D.e χ o = 0
  ζ : ∀ m, (D.ζ m : ℂ) = dou_100 M
  u : ∀ c m, (D.u c m : ℂ) = tangent_minor_cross_identity M (D.c₀ none) (local_component_lifting (T m)) c
  A : ∀ m o w b, deriv_div_sub_of_eigenvectors M (local_component_lifting (T m)) (D.c₀ none) 0 w b = ∑ c, D.A o b c m * deriv_div_sub_of_eigenvectors M (local_component_lifting (T m)) (D.c₀ o) (nonpos_of_binary_coordinates (T m) o) w c
  tendsto_diagonal_of_uniform : ∀ m, GradedVanishingFiltration (local_component_lifting (T m)) (D.c₀ none) 𝒟 D.W
  algebraic_relation_of_cofinite_specializations : prime_weight_term S D.ζ ∈ D.k₀ ∧ ∀ c, prime_weight_term S (D.u c) ∈ D.k₀
def FiniteComparisonData {D : ModularDivisibilityData S (analytic_index_space r) (FiniteRelationWitnesses g M) X} (T : ℕ → WittCoordinateLift (g + r)) (δ : D.residue_derivation_compatible) (Δ : ℕ → WittCoordinateLift (g + r)) : Prop :=
  (∀ m, (Δ m).IsSymm ∧ local_component_lifting (Δ m) = 0) ∧ ∀ j j' : is_admissible_complex_matrix g r M, (∀ m, is_admissible_matrix.co M (T m) j' ≠ 0) →
    (fun s m => is_admissible_matrix.co M (analytic_at_orbit_coordinates (T m) (Δ m) 0 s) j / is_admissible_matrix.co M (analytic_at_orbit_coordinates (T m) (Δ m) 0 s) j') ∈ PeriodUniformization δ
def coordinate_derivative_realization (g M : ℕ) : Prop := ∀ r (𝒰 : Ultrafilter ℕ) (T : ℕ → WittCoordinateLift (g + r)) (h_loc_4391 : ℕ → is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M → ℂ)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)), (∀ m, T m ∈ theta_coordinate_value_pow_four_transform g r) →
  (∀ j, δ (fun m => definable_coordinate_bounds (is_admissible_matrix.co M (T m)) j : ℕ → ℂ) = (fun m => h_loc_4391 m j : ℕ → ℂ)) →
  (∀ c c' m, h_loc_4391 m ((none, c), (none, c')) = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∃ Δ : WittCoordinateLift (g + r), Δ.IsSymm ∧ local_component_lifting Δ = 0 ∧
    ∀ j, is_admissible_matrix.co M (T m) j.2 ≠ 0 → HasDerivAt (fun s : ℂ => definable_coordinate_bounds (is_admissible_matrix.co M (T m + s • Δ)) j) (h_loc_4391 m j) 0
theorem prod_scaled_conjugates_eq_minpoly {z : arithmetic_compatibility_of_three_comparisons S} {f : ℕ → ℂ} (h : ∀ m, (z m : ℂ) = f m) : prime_weight_term S z = bilinear_mem_span_of_mem_span S.𝒰 f := congrArg (bilinear_mem_span_of_mem_span S.𝒰) (funext h)
def galois_double_theta_translate (M : ℕ) (T Δ : WittCoordinateLift (g + r)) (c : FiniteRelationWitnesses g M) (o : analytic_index_space r) (a s : ℂ) : ℂ :=
  analytic_line_restriction M (local_component_lifting T) c (nonpos_of_binary_coordinates T o) (nonpos_of_binary_coordinates Δ o) s + 2 * Real.pi * I * (coordinate_weight_eq_one Δ o + 2 * s * a)
theorem nonvanishing_symmetric_perturbation {T Δ : WittCoordinateLift (g + r)} {S : WittCoordinateLift r} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (hΔ : Δ.IsSymm ∧ local_component_lifting Δ = 0) (hS : S.IsSymm) {s : ℂ}
    {o : analytic_index_space r} {c : FiniteRelationWitnesses g M} (h : tendsto_padic_of_pow_dvd_sub M (local_component_lifting T) c (nonpos_of_binary_coordinates T o + s • nonpos_of_binary_coordinates Δ o) ≠ 0) :
    HasDerivAt (fun s => is_admissible_matrix.co M (analytic_at_orbit_coordinates T Δ S s) (o, c)) (is_admissible_matrix.co M (analytic_at_orbit_coordinates T Δ S s) (o, c) * galois_double_theta_translate M T Δ c o (eventually_bounded_family_relation_of_mem_adjoin S o) s) s := by
  simp only [fun s => (orbit_mem_and_coordinates (M := M) hT hΔ.1 hΔ.2 hS s).2]
  exact line_restriction_exponential_identity hT.2 _ _ h _ _ _
theorem orbit_coordinate_quotient {T Δ : WittCoordinateLift (g + r)} {S : WittCoordinateLift r} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (hΔ : Δ.IsSymm ∧ local_component_lifting Δ = 0) (hS : S.IsSymm) (s : ℂ)
    (o : analytic_index_space r) (c c' : FiniteRelationWitnesses g M) : is_admissible_matrix.co M (analytic_at_orbit_coordinates T Δ S s) (o, c) / is_admissible_matrix.co M (analytic_at_orbit_coordinates T Δ S s) (o, c') =
      tendsto_padic_of_pow_dvd_sub M (local_component_lifting T) c (nonpos_of_binary_coordinates T o + s • nonpos_of_binary_coordinates Δ o) / tendsto_padic_of_pow_dvd_sub M (local_component_lifting T) c' (nonpos_of_binary_coordinates T o + s • nonpos_of_binary_coordinates Δ o) := by
  rw [(orbit_mem_and_coordinates hT hΔ.1 hΔ.2 hS s).2, (orbit_mem_and_coordinates hT hΔ.1 hΔ.2 hS s).2, mul_div_mul_right _ _ (number_field_prime_condition_16.ex_pow_succ_ne_zero _)]

namespace ProjectiveBoxChart
variable {D : ModularDivisibilityData S (analytic_index_space r) (FiniteRelationWitnesses g M) X} {T : ℕ → WittCoordinateLift (g + r)} {𝒟 : FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → FiniteRelationWitnesses g M → is_admissible_sequence g M} (L : ProjectiveBoxChart D T 𝒟)
include L
theorem affine_evaluation_ne_zero {m o} {c : FiniteRelationWitnesses g M} : tendsto_padic_of_pow_dvd_sub M (local_component_lifting (T m)) c (nonpos_of_binary_coordinates (T m) o) ≠ 0 ↔ is_admissible_matrix.co M (T m) (o, c) ≠ 0 := by
  rw [coefficient_eq_mul_exp (L.mem m).1, mul_ne_zero_iff_right (number_field_prime_condition_16.ex_pow_succ_ne_zero _)]
theorem conjugate_coordinate_ne_zero {m o} {c : FiniteRelationWitnesses g M} : D.x o c m ≠ 0 ↔ is_admissible_matrix.co M (T m) (o, c) ≠ 0 := by
  rw [← div_ne_zero_iff.trans (and_iff_left (L.ne m o)), ← show _ = _ / _ from L.x o c m]
  exact ZeroMemClass.coe_eq_zero.not.symm
theorem coe_div_eq_coeff_div (o c c' m) : ((D.x o c' m / D.x o c m : S.k m) : ℂ) = is_admissible_matrix.co M (T m) (o, c') / is_admissible_matrix.co M (T m) (o, c) :=
  (map_div₀ (algebraMap (S.k m) ℂ) _ _).trans
    ((congrArg₂ (· / ·) (L.x o c' m) (L.x o c m)).trans (div_div_div_cancel_right₀ (L.ne m o) _ _))
theorem coordinate_ratio_cast (o c c' m) : ((D.x o c' m / D.x o c m : S.k m) : ℂ) =
    tendsto_padic_of_pow_dvd_sub M (local_component_lifting (T m)) c' (nonpos_of_binary_coordinates (T m) o) / tendsto_padic_of_pow_dvd_sub M (local_component_lifting (T m)) c (nonpos_of_binary_coordinates (T m) o) := by
  rw [L.coe_div_eq_coeff_div, coefficient_eq_mul_exp (L.mem m).1, coefficient_eq_mul_exp (L.mem m).1, mul_div_mul_right _ _ (number_field_prime_condition_16.ex_pow_succ_ne_zero _)]
theorem tendsto_of_flat_valuation_transfer (o) : D.x o (D.c₀ o) = 1 := funext fun m => Subtype.ext ((L.x o _ m).trans (div_self (L.ne m o)))
theorem mixed_generators_anticommute (o c) : D.x o c / D.x o (D.c₀ o) = D.x o c := by rw [L.tendsto_of_flat_valuation_transfer, div_one]
theorem exists_product_coeff_of_bounded_degree (tan : coordinate_derivative_realization g M) (δ : D.residue_derivation_compatible) : ∃ Δ, FiniteComparisonData T δ Δ := by
  have h1 : ∀ j : is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M, ∃ d : ℕ → ℂ, δ (bilinear_mem_span_of_mem_span S.𝒰 fun m => definable_coordinate_bounds (is_admissible_matrix.co M (T m)) j) = bilinear_mem_span_of_mem_span S.𝒰 d ∧
      (j.1.1 = none → j.2.1 = none → d = 0) := fun j => by
    by_cases h : j.1.1 = none ∧ j.2.1 = none
    · obtain ⟨⟨o, c⟩, o', c'⟩ := j
      obtain ⟨rfl, rfl⟩ : o = none ∧ o' = none := h
      refine ⟨0, (ModularDivisibilityData.dot_product_ad_eq δ ?_).trans (map_zero _).symm, fun _ _ => rfl⟩
      rw [← prod_scaled_conjugates_eq_minpoly (z := D.u c / D.u c') fun m => ?_, prime_weight_div]
      · exact div_mem (L.algebraic_relation_of_cofinite_specializations.2 c) (L.algebraic_relation_of_cofinite_specializations.2 c')
      · have := L.ne m none
        rw [definable_coordinate_bounds, coeff_none_eq_eval (L.mem m).1, coeff_none_eq_eval (L.mem m).1]
        rw [coeff_none_eq_eval (L.mem m).1] at this
        exact (map_div₀ (algebraMap (S.k m) ℂ) _ _).trans
          ((congrArg₂ (· / ·) (L.u c m) (L.u c' m)).trans (div_div_div_cancel_right₀ this _ _))
    · obtain ⟨d, hd⟩ := Quot.exists_rep (δ (bilinear_mem_span_of_mem_span S.𝒰 fun m => definable_coordinate_bounds (is_admissible_matrix.co M (T m)) j))
      exact ⟨d, hd.symm, fun a b => absurd ⟨a, b⟩ h⟩
  choose d h1 h2 using h1
  obtain ⟨Δ, a, b⟩ := exists_eventually_choice (P := fun Δ : WittCoordinateLift (g + r) => Δ.IsSymm ∧ local_component_lifting Δ = 0)
    ((tan r S.𝒰 T (fun m j => d j m) (δ.restrictScalars ℤ) L.mem h1 fun c c' m => congrFun (h2 _ rfl rfl) m).mono
      fun m ⟨Δ, p, q, t⟩ => ⟨Δ, ⟨p, q⟩, t⟩)
  refine ⟨Δ, a, fun j j' hj => ⟨d (j, j'), ?_, b.mono fun m hm => ?_⟩⟩
  · simp only [orbit_coordinates_zero]
    exact h1 (j, j')
  · simp only [orbit_coordinates_zero_1]
    exact hm (j, j') (hj m)
variable {δ : D.residue_derivation_compatible} {Δ : ℕ → WittCoordinateLift (g + r)} (G : FiniteComparisonData T δ Δ)
include G
theorem affine_coordinate_relation (o) {c₁ : FiniteRelationWitnesses g M} (h : ∀ m, is_admissible_matrix.co M (T m) (o, c₁) ≠ 0) (c) : (fun s m =>
    tendsto_padic_of_pow_dvd_sub M (local_component_lifting (T m)) c (nonpos_of_binary_coordinates (T m) o + s • nonpos_of_binary_coordinates (Δ m) o) / tendsto_padic_of_pow_dvd_sub M (local_component_lifting (T m)) c₁ (nonpos_of_binary_coordinates (T m) o + s • nonpos_of_binary_coordinates (Δ m) o)) ∈ PeriodUniformization δ := by
  simpa only [fun m => orbit_coordinate_quotient (M := M) (L.mem m) (G.1 m) isSymm_zero] using G.2 (o, c) (o, c₁) h
theorem deriv_coordinate_ratio (o) {c₁ : FiniteRelationWitnesses g M} (h : ∀ m, is_admissible_matrix.co M (T m) (o, c₁) ≠ 0) (c) : δ (prime_weight_term S (D.x o c / D.x o c₁)) =
    bilinear_mem_span_of_mem_span S.𝒰 fun m => deriv_div_sub_of_eigenvectors M (local_component_lifting (T m)) c₁ (nonpos_of_binary_coordinates (T m) o) (nonpos_of_binary_coordinates (Δ m) o) c := by
  have := derivation_of_coordinate_derivatives (L.affine_coordinate_relation G o h c) (.of_forall fun m => has_deriv_at_theta_ratio (L.mem m).2 _ _ (s := 0)
    (by rw [zero_smul, add_zero]; exact L.affine_evaluation_ne_zero.2 (h m)) c)
  simp only [zero_smul, add_zero] at this
  exact (congrArg δ (prod_scaled_conjugates_eq_minpoly (L.coordinate_ratio_cast o c₁ c))).trans this
theorem binary_coordinate_pair_formula (o c) : δ (prime_weight_term S (D.x o c)) = bilinear_mem_span_of_mem_span S.𝒰 fun m => deriv_div_sub_of_eigenvectors M (local_component_lifting (T m)) (D.c₀ o) (nonpos_of_binary_coordinates (T m) o) (nonpos_of_binary_coordinates (Δ m) o) c := by
  rw [← L.deriv_coordinate_ratio G o (L.ne · o), L.mixed_generators_anticommute]
theorem exists_integral_adjoint_separator (o b) : D.characteristic_locus δ o b = bilinear_mem_span_of_mem_span S.𝒰 fun m => deriv_div_sub_of_eigenvectors M (local_component_lifting (T m)) (D.c₀ none) 0 (nonpos_of_binary_coordinates (Δ m) o) b := by
  simp only [ModularDivisibilityData.characteristic_locus, L.binary_coordinate_pair_formula G, fun m => L.A m o]
  exact (span_evaluation_sum_mul (fun c m => (D.A o b c m : ℂ)) _).symm
theorem coefficient_ratio_formula (o) {c : FiniteRelationWitnesses g M} (h : ∀ m, is_admissible_matrix.co M (T m) (o, c) ≠ 0) : D.block_submodule δ o c = bilinear_mem_span_of_mem_span S.𝒰 fun m =>
    valuation_bound_mapped_linear_sum M (local_component_lifting (T m)) c (nonpos_of_binary_coordinates (T m) o) (nonpos_of_binary_coordinates (Δ m) o) - valuation_bound_mapped_linear_sum M (local_component_lifting (T m)) (D.c₀ none) 0 (nonpos_of_binary_coordinates (Δ m) o) := by
  rw [funext fun m => (L.tendsto_diagonal_of_uniform m c _ (nonpos_of_binary_coordinates (Δ m) o) (L.affine_evaluation_ne_zero.2 (h m))).2, ultraproduct_family_compatibility, ModularDivisibilityData.block_submodule, prod_scaled_conjugates_eq_minpoly L.ζ, funext (L.exists_integral_adjoint_separator G o),
    funext fun e => prod_scaled_conjugates_eq_minpoly (L.u e), funext fun e => prod_scaled_conjugates_eq_minpoly (z := D.x o e / D.x o c) (L.coordinate_ratio_cast o c e)]
theorem derivation_coordinate_eq_sum (o c) : δ (prime_weight_term S (D.x o c)) = ∑ b, aeval (augmented_inverse_family (prime_weight_term S D.ζ) (fun e => prime_weight_term S (D.u e)) (fun _ => 0)
    fun e => prime_weight_term S (D.x o e)) (𝒟 (D.c₀ o) c b) * D.characteristic_locus δ o b := by
  rw [L.binary_coordinate_pair_formula G, funext fun m => (L.tendsto_diagonal_of_uniform m _ _ (nonpos_of_binary_coordinates (Δ m) o) (L.affine_evaluation_ne_zero.2 (L.ne m o))).1 c, span_evaluation_sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ultraproduct_family_compatibility, L.exists_integral_adjoint_separator G, prod_scaled_conjugates_eq_minpoly L.ζ, funext fun e => prod_scaled_conjugates_eq_minpoly (L.u e),
    funext fun e => (congrArg (prime_weight_term S) (L.mixed_generators_anticommute o e)).symm.trans (prod_scaled_conjugates_eq_minpoly (L.coordinate_ratio_cast o _ e))]
  rfl
theorem derivation_of_perturbed_coefficients (o) (p : ℕ → FiniteRelationWitnesses g M → ℂ) (hp : ∀ c, δ (bilinear_mem_span_of_mem_span S.𝒰 (p · c)) = 0) (i) : (fun s m =>
    augmented_inverse_family (dou_100 M) (tangent_minor_cross_identity M (D.c₀ none) (local_component_lifting (T m))) (p m) (fun e => tendsto_padic_of_pow_dvd_sub M (local_component_lifting (T m)) e (nonpos_of_binary_coordinates (T m) o + s • nonpos_of_binary_coordinates (Δ m) o) /
      tendsto_padic_of_pow_dvd_sub M (local_component_lifting (T m)) (D.c₀ o) (nonpos_of_binary_coordinates (T m) o + s • nonpos_of_binary_coordinates (Δ m) o)) i) ∈ PeriodUniformization δ := by
  have a : bilinear_mem_span_of_mem_span S.𝒰 (fun _ => dou_100 M) ∈ D.k₀ := by rw [← prod_scaled_conjugates_eq_minpoly L.ζ]; exact L.algebraic_relation_of_cofinite_specializations.1
  have b : ∀ e, bilinear_mem_span_of_mem_span S.𝒰 (fun m => tangent_minor_cross_identity M (D.c₀ none) (local_component_lifting (T m)) e) ∈ D.k₀ := fun e => by
    rw [← prod_scaled_conjugates_eq_minpoly (L.u e)]; exact L.algebraic_relation_of_cofinite_specializations.2 e
  exact derivation_of_constant_family (ModularDivisibilityData.dot_product_ad_eq δ a) (fun e => ⟨ModularDivisibilityData.dot_product_ad_eq δ (b e), ModularDivisibilityData.dot_product_ad_eq δ (inv_mem (b e))⟩) hp (L.affine_coordinate_relation G o (L.ne · o)) i
theorem deriv_eq_sub_base_value (h0 : ∀ o b, δ (D.characteristic_locus δ o b) = 0) (o) {c : FiniteRelationWitnesses g M} (h : ∀ m, is_admissible_matrix.co M (T m) (o, c) ≠ 0) :
    δ (D.det_linear_evaluations_eq_det_mul_det δ (D.x o c)) = D.block_submodule δ o c - D.block_submodule δ o (D.c₀ o) := by
  have t := mul_mem (L.affine_coordinate_relation G o h (D.c₀ o)) (sum_mem (t := Finset.univ) fun b _ => mul_mem
    (period_uniformization_aeval (L.derivation_of_perturbed_coefficients G o 0 fun _ => map_zero δ) (𝒟 (D.c₀ o) c b)) (analytic_coordinate_field_relation_1 (L.exists_integral_adjoint_separator G o b ▸ h0 o b)))
  have z : ∀ m {c : FiniteRelationWitnesses g M}, is_admissible_matrix.co M (T m) (o, c) ≠ 0 → tendsto_padic_of_pow_dvd_sub M (local_component_lifting (T m)) c (nonpos_of_binary_coordinates (T m) o + (0 : ℂ) • nonpos_of_binary_coordinates (Δ m) o) ≠ 0 :=
    fun m c h => by rw [zero_smul, add_zero]; exact L.affine_evaluation_ne_zero.2 h
  have := derivation_of_coordinate_derivatives t (.of_forall fun m => ((has_deriv_at_line_restriction (L.mem m).2 _ _ (z m (h m))).sub
    (has_deriv_at_line_restriction (L.mem m).2 _ _ (z m (L.ne m o)))).congr_of_eventuallyEq (by
      filter_upwards [eventually_ne_of_injective_fderiv (L.mem m).2 _ (nonpos_of_binary_coordinates (Δ m) o) (L.affine_evaluation_ne_zero.2 (h m)),
        eventually_ne_of_injective_fderiv (L.mem m).2 _ (nonpos_of_binary_coordinates (Δ m) o) (L.affine_evaluation_ne_zero.2 (L.ne m o))] with s a b
      refine Eq.trans ?_ (line_difference_eq_scaled_derivative (L.mem m).2 _ _ b a)
      simp only [Pi.mul_apply, Finset.sum_apply, inv_div]
      exact congrArg (_ * ·) ((L.tendsto_diagonal_of_uniform m _ _ _ b).1 c).symm))
  rw [L.coefficient_ratio_formula G o h, L.coefficient_ratio_formula G o (L.ne · o), ← map_sub, ModularDivisibilityData.det_linear_evaluations_eq_det_mul_det, L.binary_coordinate_pair_formula G, ← L.mixed_generators_anticommute o c,
    prod_scaled_conjugates_eq_minpoly (z := D.x o c / D.x o (D.c₀ o)) (L.coordinate_ratio_cast o _ c), ← span_evaluation_inv, ← map_mul]
  refine (congrArg δ (congrArg _ (funext fun m => ?_))).trans (this.trans (congrArg _ (funext fun m => ?_)))
  · simp only [Pi.mul_apply, Finset.sum_apply, Pi.inv_apply, inv_div, zero_smul, add_zero]
    exact congrArg (_ * ·) ((L.tendsto_diagonal_of_uniform m _ _ _ (L.affine_evaluation_ne_zero.2 (L.ne m o))).1 c)
  · simp only [Pi.sub_apply, zero_smul, add_zero]
    exact (sub_sub_sub_cancel_right _ _ _).symm
theorem det_linear_evaluations_eq_det_mul_det (χ) : D.det_linear_evaluations_eq_det_mul_det δ (D.l χ) = ∑ o, D.e χ o * bilinear_mem_span_of_mem_span S.𝒰 fun m =>
    galois_double_theta_translate M (T m) (Δ m) (D.c₀ o) o 0 0 - galois_double_theta_translate M (T m) (Δ m) (D.c₀ none) none 0 0 := by
  have e : prime_weight_term S (D.l χ) = 1 * ∏ o, bilinear_mem_span_of_mem_span S.𝒰
      (fun m => is_admissible_matrix.co M (T m) (o, D.c₀ o) / is_admissible_matrix.co M (T m) (none, D.c₀ none)) ^ D.e χ o := by
    simp only [one_mul, ← map_power_of_ultraproduct, ← map_prod]
    exact prod_scaled_conjugates_eq_minpoly fun m => (L.l χ m).trans ((prod_div_zpow_of_sum_zero _ _ (L.sum χ) (L.ne m none)).symm.trans (by rw [Finset.prod_apply]; rfl))
  have n : ∀ o, bilinear_mem_span_of_mem_span S.𝒰 (fun m => is_admissible_matrix.co M (T m) (o, D.c₀ o) / is_admissible_matrix.co M (T m) (none, D.c₀ none)) ≠ 0 := fun o =>
    ultralimit_class_ne_zero fun m => div_ne_zero (L.ne m o) (L.ne m none)
  rw [ModularDivisibilityData.det_linear_evaluations_eq_det_mul_det, e, derivation_eval_quotient δ _ _ _ n one_ne_zero, δ.map_one_eq_zero, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun o _ => congrArg (_ * ·) ?_
  have a : ∀ m o, HasDerivAt (fun s => is_admissible_matrix.co M (analytic_at_orbit_coordinates (T m) (Δ m) 0 s) (o, D.c₀ o)) _ 0 := fun m o =>
    nonvanishing_symmetric_perturbation (L.mem m) (G.1 m) isSymm_zero (by rw [zero_smul, add_zero]; exact L.affine_evaluation_ne_zero.2 (L.ne m o))
  have := derivation_of_coordinate_derivatives (G.2 (o, D.c₀ o) (none, D.c₀ none) (L.ne · none))
    (.of_forall fun m => (a m o).div (a m none) (by rw [orbit_coordinates_zero]; exact L.ne m none))
  simp only [orbit_coordinates_zero] at this
  rw [this, inv_mul_eq_iff_eq_mul₀ (n o), ← map_mul]
  refine congrArg _ (funext fun m => ?_)
  have := L.ne m none
  simp only [Pi.mul_apply, galois_double_theta_translate, mul_zero, zero_mul]
  field_simp
end ProjectiveBoxChart

end is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
