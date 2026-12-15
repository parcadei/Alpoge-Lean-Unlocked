import Mathlib

set_option autoImplicit false
noncomputable section
namespace Ana_100.K
open MeasureTheory Filter Topology Metric Set
open scoped ComplexOrder ContDiff NNReal ENNReal
open Function (Injective Bijective update)

section differential_membership_iff
variable {κ : Type} [Fintype κ] [DecidableEq κ]
def exists_real_invertible_intertwiner (u : (κ → ℂ) → ℂ) (a : κ) (z : κ → ℂ) : ℂ :=
  (fderiv ℝ u z (Pi.single a 1) - Complex.I * fderiv ℝ u z (Pi.single a Complex.I)) / 2
def norm_kronecker_eq_mul (u : (κ → ℂ) → ℝ) (z : κ → ℂ) : Matrix κ κ ℂ := fun a b => exists_real_invertible_intertwiner (fun y => star (exists_real_invertible_intertwiner (fun x => (u x : ℂ)) b y)) a z
def exists_iterate_close_to_constant (H : κ → Matrix κ κ ℂ) : ℝ := (2 / Real.pi) ^ Fintype.card κ *
  (∑ σ : Equiv.Perm κ, ∑ τ : Equiv.Perm κ, ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤˣ) : ℤ) * ∏ i, H i (σ i) (τ i)).re
def vanishing_of_torsion_vanishing (u : κ → (κ → ℂ) → ℝ) (z : κ → ℂ) : ℝ := exists_iterate_close_to_constant fun i => norm_kronecker_eq_mul (u i) z
def coordinate_neighborhood (U : Set (κ → ℂ)) (u : (κ → ℂ) → ℝ) : Prop := ContDiffOn ℝ ∞ u U ∧ ∀ z ∈ U, (norm_kronecker_eq_mul u z).PosSemidef
def EventuallyRingHom (U : Set (κ → ℂ)) (u : (κ → ℂ) → ℝ) (w : ℕ → (κ → ℂ) → ℝ) : Prop := (∀ l, coordinate_neighborhood U (w l)) ∧ TendstoLocallyUniformlyOn w u atTop U
def iterated_polynomial_size_condition (U : Set (κ → ℂ)) (u : (κ → ℂ) → ℝ) : Prop := ∃ w, EventuallyRingHom U u w
def eval_germ_hom (U : Set (κ → ℂ)) (h : (κ → ℂ) → ℝ) : Prop := coordinate_neighborhood U h ∧ coordinate_neighborhood U (-h)
def supported_on {X : Type} [TopologicalSpace X] (U : Set X) (χ : X → ℝ) : Prop := Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U
def measure_regular_on {X : Type} [TopologicalSpace X] [MeasurableSpace X] (U : Set X) (m : Measure X) : Prop :=
  m Uᶜ = 0 ∧ ∀ K ⊆ U, IsCompact K → m K < ⊤
def measure_convergence_on {X I : Type} [TopologicalSpace X] [MeasurableSpace X] (U : Set X) (F : Filter I) (m : I → Measure X) (m' : Measure X) : Prop :=
  ∀ χ, supported_on U χ → Tendsto (fun i => ∫ z, χ z ∂m i) F (𝓝 (∫ z, χ z ∂m'))
def regular_measure_with_test_integral_limit (U : Set (κ → ℂ)) (u : κ → (κ → ℂ) → ℝ) (m : Measure (κ → ℂ)) : Prop := measure_regular_on U m ∧
  ∀ w : κ → ℕ → (κ → ℂ) → ℝ, (∀ i, EventuallyRingHom U (u i) (w i)) → ∀ χ, supported_on U χ →
    Tendsto (fun l => ∫ z, χ z * vanishing_of_torsion_vanishing (w · l) z) atTop (𝓝 (∫ z, χ z ∂m))
def map_tensor_action_1 (U : Set (κ → ℂ)) (u : κ → (κ → ℂ) → ℝ) : Measure (κ → ℂ) := Classical.epsilon (regular_measure_with_test_integral_limit U u)
def AffineRelationSystem (U : Set (κ → ℂ)) (u : κ → (κ → ℂ) → ℝ) : Prop := IsOpen U ∧ ∀ i, iterated_polynomial_size_condition U (u i)
def sq_le_sum_norm_pow_sq {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ := ∑ i, ‖z i‖ ^ 2
def homogeneous_gluing_base_change {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ := Real.log (sq_le_sum_norm_pow_sq z) / 2
def exists_local_analytic_test {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ := Real.log (1 + sq_le_sum_norm_pow_sq z) / 2
def analytic_image_condition {ι : Type} [Fintype ι] (D : Set (κ → ℂ)) (γ : (κ → ℂ) → ι → ℂ) (M : Set (ι → ℂ)) : Prop :=
  IsOpen D ∧ AnalyticOnNhd ℂ γ D ∧ MapsTo γ D M
def exi_111 {ι : Type} [Fintype ι] (γ : (κ → ℂ) → ι → ℂ) (z : κ → ℂ) : ℕ := Module.finrank ℂ (LinearMap.range (fderiv ℂ γ z).toLinearMap)
end differential_membership_iff
def box_parametrization_principle (P : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Prop) : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ], P κ

def hypersurface_valuation_condition : Prop := box_parametrization_principle fun κ _ _ => ∀ H : κ → Matrix κ κ ℂ, (∀ σ : Equiv.Perm κ, exists_iterate_close_to_constant (H ∘ σ) = exists_iterate_close_to_constant H) ∧ ((∀ i, (H i).PosSemidef) → 0 ≤ exists_iterate_close_to_constant H) ∧
  (∀ A : Matrix κ κ ℂ, exists_iterate_close_to_constant (fun i => A * H i * A.conjTranspose) = ‖A.det‖ ^ 2 * exists_iterate_close_to_constant H) ∧
  (∀ i A (c : ℝ), exists_iterate_close_to_constant (update H i (H i + (c : ℂ) • A)) = exists_iterate_close_to_constant H + c * exists_iterate_close_to_constant (update H i A)) ∧
  ∀ (s : Finset κ) (W : Submodule ℂ (κ → ℂ)), (∀ i, (H i).PosSemidef) → (∀ i ∈ s, ∀ v ∈ W, Matrix.vecMul v (H i) = 0) →
    (Fintype.card κ < Module.finrank ℂ W + s.card → exists_iterate_close_to_constant H = 0) ∧ ((∀ i ∉ s, (H i).PosDef) → (∀ i ∈ s, ∀ v, Matrix.vecMul v (H i) = 0 → v ∈ W) →
      Module.finrank ℂ W + s.card ≤ Fintype.card κ → 0 < exists_iterate_close_to_constant H)
def coordinate_and_size_conditions_comp : Prop := box_parametrization_principle fun κ _ _ => box_parametrization_principle fun ι _ _ => ∀ (D : Set (κ → ℂ)) (U : Set (ι → ℂ)) γ u, IsOpen U → analytic_image_condition D γ U →
  (ContDiffOn ℝ ∞ u U → ContDiffOn ℝ ∞ (u ∘ γ) D ∧ ∀ z ∈ D, ∀ A : Matrix κ ι ℂ, (∀ a i, A a i = fderiv ℂ γ z (Pi.single a 1) i) →
    norm_kronecker_eq_mul (u ∘ γ) z = A * norm_kronecker_eq_mul u (γ z) * A.conjTranspose) ∧ (coordinate_neighborhood U u → coordinate_neighborhood D (u ∘ γ)) ∧ (iterated_polynomial_size_condition U u → iterated_polynomial_size_condition D (u ∘ γ))
def coordinate_neighborhood_closure : Prop := box_parametrization_principle fun κ _ _ => (∀ z : κ → ℂ, norm_kronecker_eq_mul sq_le_sum_norm_pow_sq z = 1 ∧ (norm_kronecker_eq_mul exists_local_analytic_test z).PosDef) ∧ coordinate_neighborhood {z : κ → ℂ | z ≠ 0} homogeneous_gluing_base_change ∧ coordinate_neighborhood (univ : Set (κ → ℂ)) (sq_le_sum_norm_pow_sq - exists_local_analytic_test) ∧
  (∀ z : κ → ℂ, z ≠ 0 → ∀ v, Matrix.vecMul v (norm_kronecker_eq_mul homogeneous_gluing_base_change z) = 0 ↔ v ∈ ℂ ∙ z) ∧ ∀ U : Set (κ → ℂ), IsOpen U →
  (∀ p : (κ → ℂ) → ℂ, AnalyticOnNhd ℂ p U → eval_germ_hom U (fun z => (p z).re) ∧ ((∀ z ∈ U, p z ≠ 0) → eval_germ_hom U fun z => Real.log ‖p z‖)) ∧
  ∀ u v, coordinate_neighborhood U u → coordinate_neighborhood U v → (∀ c ≥ (0 : ℝ), coordinate_neighborhood U (u + c • v)) ∧ ∀ ε > (0 : ℝ), coordinate_neighborhood U fun z => ε * Real.log (Real.exp (u z / ε) + Real.exp (v z / ε))
def tripotent_valuation_extension_condition : Prop := box_parametrization_principle fun κ _ _ => ∀ (A : Type) [CommRing A] [Algebra ℂ A] (D : κ ⊕ κ → Derivation ℂ A A) (J : Ideal A) (φ : A →+ ℂ),
  (∀ c c' x, D c (D c' x) = D c' (D c x)) → (∀ c, ∀ x ∈ J, D c x ∈ J ∧ φ (D c x) = 0) →
    let homogeneous_relation_matrix := fun u : κ → A => ∑ σ : Equiv.Perm κ, ∑ τ : Equiv.Perm κ, ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤˣ) : ℤ) * ∏ j, D (.inl (σ j)) (D (.inr (τ j)) (u j))
    ∀ a ∈ J, ∀ u i, φ (a * homogeneous_relation_matrix u) = φ (u i * homogeneous_relation_matrix (update u i a))
def analytic_continuity_condition : Prop := box_parametrization_principle fun κ _ _ => ∀ (U : Set (κ → ℂ)) a (u : κ → (κ → ℂ) → ℝ) i, IsOpen U → supported_on U a → ContDiff ℝ ∞ a →
  (∀ j, ContDiffOn ℝ ∞ (u j) U) → ∫ z, a z * vanishing_of_torsion_vanishing u z = ∫ z, u i z * vanishing_of_torsion_vanishing (update u i a) z
def local_analytic_condition : Prop := box_parametrization_principle fun κ _ _ => ∀ U K : Set (κ → ℂ), IsOpen U → IsCompact K → K ⊆ U → ∃ (K' : Set (κ → ℂ)) (C : ℝ), IsCompact K' ∧ K' ⊆ U ∧ K ⊆ interior K' ∧
  ∀ (u : κ → (κ → ℂ) → ℝ) (M : κ → ℝ), (∀ i, coordinate_neighborhood (interior K') (u i) ∧ ∀ z ∈ interior K', |u i z| ≤ M i) → ∫ z in K, vanishing_of_torsion_vanishing u z ≤ C * ∏ i, M i
def is_admissible_theta_system : Prop := box_parametrization_principle fun κ _ _ => ∀ (U : Set (κ → ℂ)) χ, IsOpen U → supported_on U χ → ContDiff ℝ ∞ χ → ∃ (K' : Set (κ → ℂ)) (C : ℝ), IsCompact K' ∧ K' ⊆ U ∧
  tsupport χ ⊆ interior K' ∧ ∀ (u u' : κ → (κ → ℂ) → ℝ) (M δ : ℝ), 0 ≤ M → 0 ≤ δ → (∀ i, coordinate_neighborhood (interior K') (u i) ∧ coordinate_neighborhood (interior K') (u' i) ∧
    ∀ z ∈ interior K', |u i z| ≤ M ∧ |u' i z| ≤ M ∧ (¬ (χ =ᶠ[𝓝 z] fun _ => χ z) → |u i z - u' i z| ≤ δ)) →
      |(∫ z, χ z * vanishing_of_torsion_vanishing u z) - ∫ z, χ z * vanishing_of_torsion_vanishing u' z| ≤ C * δ * (1 + M) ^ Fintype.card κ
def is_regular_within_at : Prop := box_parametrization_principle fun κ _ _ => ∀ U : Set (κ → ℂ), IsOpen U → (∀ m m', measure_regular_on U m → measure_regular_on U m' →
    (∀ χ, supported_on U χ → ContDiff ℝ ∞ χ → 0 ≤ χ → ∫ z, χ z ∂m ≤ ∫ z, χ z ∂m') → m ≤ m') ∧
  ∀ m : ℕ → Measure (κ → ℂ), (∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, ∀ᶠ l in atTop, m l K ≤ C) →
    ((∀ χ, supported_on U χ → ContDiff ℝ ∞ χ → CauchySeq fun l => ∫ z, χ z ∂m l) → ∃ m', measure_regular_on U m' ∧ measure_convergence_on U atTop m m') ∧
    ∀ m', measure_regular_on U m' → measure_convergence_on U atTop m m' → (∀ O ⊆ U, IsOpen O → m' O ≤ liminf (m · O) atTop) ∧ ∀ K ⊆ U, IsCompact K → limsup (m · K) atTop ≤ m' K
def tensor_action_measure_and_linearity : Prop := box_parametrization_principle fun κ _ _ => ∀ (U : Set (κ → ℂ)) u, AffineRelationSystem U u → regular_measure_with_test_integral_limit U u (map_tensor_action_1 U u) ∧ (∀ m, regular_measure_with_test_integral_limit U u m → m = map_tensor_action_1 U u) ∧
  (∀ V u', IsOpen V → V ⊆ U → (∀ i, eval_germ_hom V (u' i - u i)) → AffineRelationSystem V u' ∧ map_tensor_action_1 V u' = (map_tensor_action_1 U u).restrict V) ∧
  (∀ σ : Equiv.Perm κ, map_tensor_action_1 U (u ∘ σ) = map_tensor_action_1 U u) ∧ ((∀ i, coordinate_neighborhood U (u i)) → map_tensor_action_1 U u = (volume.restrict U).withDensity fun z => .ofReal (vanishing_of_torsion_vanishing u z)) ∧
  ∀ i v (c c' : ℝ≥0), iterated_polynomial_size_condition U v → map_tensor_action_1 U (update u i ((c : ℝ) • u i + (c' : ℝ) • v)) = c • map_tensor_action_1 U u + c' • map_tensor_action_1 U (update u i v)
def analytic_domain_condition : Prop := box_parametrization_principle fun κ _ _ => (∀ (U : ℕ → Set (κ → ℂ)) (u : ℕ → κ → (κ → ℂ) → ℝ) U' u', (∀ l, AffineRelationSystem (U l) (u l)) → AffineRelationSystem U' u' → (∀ K ⊆ U', IsCompact K → (∀ᶠ l in atTop, K ⊆ U l) ∧
    ∀ i, TendstoUniformlyOn (u · i) (u' i) atTop K) → measure_convergence_on U' atTop (fun l => map_tensor_action_1 (U l) (u l)) (map_tensor_action_1 U' u')) ∧
  ∀ U K : Set (κ → ℂ), IsOpen U → IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ u (M : κ → ℝ), AffineRelationSystem U u → (∀ i, ∀ z ∈ U, |u i z| ≤ M i) → (map_tensor_action_1 U u).real K ≤ C * ∏ i, M i
def annihilator_analytic_continuation : Prop := box_parametrization_principle fun κ _ _ => box_parametrization_principle fun ι _ _ => ∀ (D : Set (κ → ℂ)) (U : Set (ι → ℂ)) γ, IsOpen U → analytic_image_condition D γ U →
  (∀ (e : κ ≃ ι) u, AffineRelationSystem U u → InjOn γ D → (∀ z ∈ D, Injective (fderiv ℂ γ z)) → ∀ A ⊆ D, MeasurableSet A → map_tensor_action_1 D (fun i => u (e i) ∘ γ) A = map_tensor_action_1 U u (γ '' A)) ∧
  ∀ (s : Finset κ) u, AffineRelationSystem D u → (∀ z ∈ D, exi_111 γ z < s.card) → (∀ i ∈ s, ∃ v, iterated_polynomial_size_condition U v ∧ u i = v ∘ γ) → map_tensor_action_1 D u = 0
def effective_homogeneous_ideal_membership : Prop := box_parametrization_principle fun κ _ _ => ∀ (U : Set (κ → ℂ)) u (p : (κ → ℂ) → ℂ), AffineRelationSystem U u → AnalyticOnNhd ℂ p U → (∀ z ∈ U, ∃ᶠ y in 𝓝 z, p y ≠ 0) →
  map_tensor_action_1 U u {z | p z = 0} = 0
def analytic_map_condition_10 : Prop := box_parametrization_principle fun κ _ _ => box_parametrization_principle fun ι _ _ => ∀ (H : κ → Matrix κ κ ℂ) (G : ι → Matrix (κ ⊕ ι) (κ ⊕ ι) ℂ), (∀ a, (H a).IsHermitian) →
  exists_iterate_close_to_constant (Sum.elim (fun a => Matrix.fromBlocks (H a) 0 0 0) G) = exists_iterate_close_to_constant H * exists_iterate_close_to_constant fun i => (G i).toBlocks₂₂
def filtration_analytic_differential_condition : Prop := box_parametrization_principle fun κ _ _ => box_parametrization_principle fun ι _ _ => ∀ (U : Set (κ → ℂ)) (D : Set (κ ⊕ ι → ℂ)) v (u : ι → (κ ⊕ ι → ℂ) → ℝ), AffineRelationSystem U v → IsOpen D →
  MapsTo (· ∘ Sum.inl) D U → (∀ i, iterated_polynomial_size_condition D (u i)) → ∀ g : (κ ⊕ ι → ℂ) → ℝ≥0∞, Measurable g →
    ∫⁻ z, g z ∂map_tensor_action_1 D (Sum.elim (fun a z => v a (z ∘ Sum.inl)) u) =
      ∫⁻ y, ∫⁻ x, g (Sum.elim y x) ∂map_tensor_action_1 {x | Sum.elim y x ∈ D} (fun i x => u i (Sum.elim y x)) ∂map_tensor_action_1 U v
def number_field_mv_polynomial_condition : Prop := box_parametrization_principle fun κ _ _ => (∃ c > (0 : ℝ), ∀ z : κ → ℂ, vanishing_of_torsion_vanishing (fun _ => exists_local_analytic_test) z = c / (1 + sq_le_sum_norm_pow_sq z) ^ (Fintype.card κ + 1) ∧
    vanishing_of_torsion_vanishing (fun i z => ‖z i‖ ^ 2) z = (2 / Real.pi) ^ Fintype.card κ) ∧
  IsProbabilityMeasure (map_tensor_action_1 (univ : Set (κ → ℂ)) fun _ => exists_local_analytic_test) ∧ ∫⁻ z, .ofReal (∑ i, |Real.log ‖z i‖|) ∂map_tensor_action_1 (univ : Set (κ → ℂ)) (fun _ => exists_local_analytic_test) ≠ ⊤
def analytic_continuity_condition_66 : Prop := box_parametrization_principle fun κ _ _ => box_parametrization_principle fun ι _ _ => ∀ c : (ι → ℕ) → ℝ≥0, ∀ φ : κ → ι, ∃ c' : ℝ≥0, ∀ (U : Set (κ → ℂ)) (v : ι → (κ → ℂ) → ℝ) (m : Measure (κ → ℂ)),
  IsOpen U → (∀ j, iterated_polynomial_size_condition U (v j)) → (∀ s : ι → ℕ, map_tensor_action_1 U (fun _ => ∑ j, ((s j + 1 : ℕ) : ℝ) • v j) = c s • m) → map_tensor_action_1 U (v ∘ φ) = c' • m

end Ana_100.K
