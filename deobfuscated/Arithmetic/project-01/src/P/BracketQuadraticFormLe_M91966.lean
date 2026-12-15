import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M96957
import P.ContDiffAtSmulFderivApply_M16805
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSpecialization_22
open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart
variable {Γ Δ : BoundedCoefficientFamily} {σ : Δ.α → Γ.α} {ι : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] {n b : Γ.α → ℕ} {F G : Γ.α → ℂ} {x y : ∀ a, ι a → ℂ}
def coefficient_family_condition_1 (Γ : BoundedCoefficientFamily) {ι : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] (c : ∀ a, ι a → ℤ) : Prop := complex_coordinate_condition Γ fun a i => (c a i : ℂ)
def compatible_residue_maps (Γ : BoundedCoefficientFamily) {ι : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] (P : ∀ a, MvPolynomial (ι a) ℤ) : Prop := complex_coordinate_families_condition Γ fun a => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (P a)
theorem is_term_congr (h : IsTerm Γ F) (e : ∀ a, F a = G a) : IsTerm Γ G := (_root_.funext e : F = G) ▸ h
theorem coordinate_field_condition_congr_1 {A B : ∀ a, MvPolynomial (ι a) ℂ} (h : complex_coordinate_families_condition Γ A) (e : ∀ a, A a = B a) : complex_coordinate_families_condition Γ B := (_root_.funext e : A = B) ▸ h
variable (K : estimate_le_of_index_le.ConvexCoordinateChart.NormalLevelSubgroup)
include K
theorem is_term_add (h : IsTerm Γ F) (h' : IsTerm Γ G) : IsTerm Γ fun a => F a + G a := (K.homogeneous_term_weight.1 Γ F G h h').2.1
theorem is_term_complex_one : IsTerm Γ fun _ => (1 : ℂ) := is_term_congr (K.homogeneous_term_weight.2.1 Γ (fun _ => 1) (bounded_polynomial_projection (1 : ℤ))) fun _ => Int.cast_one
theorem definable_hypersurface_equality {i j : ∀ a, ι a} (h : IsHypersurfacePresentation Γ i) (h' : IsHypersurfacePresentation Γ j) : DefinableFormula Γ fun a => i a = j a :=
  K.derivation_pairing_1.2.1 Γ _ (((K.prime_power_move_estimate Γ ι ι fun _ => 0).2.2.2.2.2.2.1 i h).2.2.2.1 j h')
theorem hypersurface_presentation_none : IsHypersurfacePresentation Γ fun a => (none : Option (ι a)) := (K.prime_power_move_estimate Γ ι ι fun _ => 0).2.2.2.2.2.2.2
theorem hypersurface_presentation_some {i : ∀ a, ι a} (h : IsHypersurfacePresentation Γ i) : IsHypersurfacePresentation Γ fun a => some (i a) := ((K.prime_power_move_estimate Γ ι ι fun _ => 0).2.2.2.2.2.2.1 i h).1
theorem is_term_integer_coordinate {i : ∀ a, ι a} (h : IsHypersurfacePresentation Γ i) (h' : GeometricallyPrimeLinearPresentation Γ n) : IsTerm Γ fun a => ((derivation_eq_on_transcendence_basis (n a) (i a) : ℤ) : ℂ) :=
  K.homogeneous_term_weight.2.1 Γ _ (((K.prime_power_move_estimate Γ ι ι fun _ => 0).2.2.2.2.2.2.1 i h).2.2.2.2 n h')
theorem integer_coordinate_family (h' : GeometricallyPrimeLinearPresentation Γ n) : coefficient_family_condition_1 Γ fun a (i : ι a) => derivation_eq_on_transcendence_basis (n a) i :=
  coordinate_condition_of_terms K (x := fun a (i : ι a) => ((derivation_eq_on_transcendence_basis (n a) i : ℤ) : ℂ)) fun _ _ m _ hi => (is_term_integer_coordinate K hi (mul_le_small_rpow K m h') :)
theorem residue_maps_reindex (m : DifferentialLieComparison Γ Δ σ) {P : ∀ a, MvPolynomial (ι a) ℤ} (h : compatible_residue_maps Γ P) : compatible_residue_maps Δ fun c => P (σ c) := by
  unfold compatible_residue_maps at h ⊢
  exact (filtered_coefficient_height_estimate K m h :)
variable [∀ a, Fintype (ι a)] (t : SelfAdjointLieProjection Γ ι)
include t
theorem definable_bounded_integer_exists (hn : GeometricallyPrimeLinearPresentation Γ n) {Φ : ∀ a, (ι a → ℤ) → Prop} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ c : ∀ b, ι (σ b) → ℤ, coefficient_family_condition_1 Δ c → DefinableFormula Δ fun b => Φ (σ b) (c b)) :
    DefinableFormula Γ fun a => ∃ c : ι a → ℤ, (∀ i, (c i).natAbs ≤ n a) ∧ Φ a c := by
  have d := hypersurface_sigma_snd K (Γ := Γ) (ι := fun _ => ℕ)
  have z := integer_coordinate_family K (Γ := Γ.reindex_sigma_of_admissible fun _ => ℕ) (ι := fun z => ι z.1) d
  have f := h (Γ.reindex_sigma_of_admissible fun _ => ℕ) Sigma.fst (m768693 K) _ z
  exact (K.bdd Γ ι t n hn).2 Φ f
theorem coefficient_ratio_field_condition (hn : GeometricallyPrimeLinearPresentation Γ n) {c : ∀ a, (Fin (n a) → Option (ι a)) → ℂ} (h : complex_coordinate_condition Γ c) : complex_coordinate_families_condition Γ fun a => coefficient_ratio_formula (c a) := ((K.cont_diff_and_polynomial_of_linear_generators Γ ι t).1 n hn).2.1 c h
theorem compatible_residue_maps_of_coordinates (hn : GeometricallyPrimeLinearPresentation Γ n) {c : ∀ a, (Fin (n a) → Option (ι a)) → ℤ} (h : coefficient_family_condition_1 Γ c) : compatible_residue_maps Γ fun a => residue_factors_through_zmod (c a) :=
  coordinate_field_condition_congr_1 (coefficient_ratio_field_condition K t hn (c := fun a w => (c a w : ℂ)) h) fun a => residue_polynomial_map (c a)
theorem definable_exists_bounded_pairs (hb : GeometricallyPrimeLinearPresentation Γ b) {Φ : ∀ a, MvPolynomial (ι a) ℤ → Prop}
    (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ P : ∀ c, MvPolynomial (ι (σ c)) ℤ, compatible_residue_maps Δ P → DefinableFormula Δ fun c => Φ (σ c) (P c)) : DefinableFormula Γ fun a => ∃ P, BoundedLatticePairs (b a) P ∧ Φ a P := by
  have y := self_adjoint_projection_pi K (self_adjoint_projection_option K t) hb
  refine symplectic_similitude_restriction (definable_bounded_integer_exists K y hb (Φ := fun a c => Φ a (residue_factors_through_zmod c)) fun Δ σ m c hc => ?_) fun a => exists_bounded_coefficients_iff (Φ a)
  have t' := lie_projection_bound_mono K m t
  have b' := mul_le_small_rpow K m hb
  have p := compatible_residue_maps_of_coordinates K t' b' hc
  exact h Δ σ m _ p
theorem is_term_eval {A : ∀ a, MvPolynomial (ι a) ℂ} (h : complex_coordinate_families_condition Γ A) (hx : complex_coordinate_condition Γ x) : IsTerm Γ fun a => eval (x a) (A a) :=
  (K.homogeneous_term_weight.2.2.2 Γ ι t x hx).2.2.2.2.1 (fun a y => eval y (A a)) h.2
theorem coordinate_field_condition_pderiv {A : ∀ a, MvPolynomial (ι a) ℂ} (h : complex_coordinate_families_condition Γ A) {i : ∀ a, ι a} (hi : IsHypersurfacePresentation Γ i) : complex_coordinate_families_condition Γ fun a => pderiv (i a) (A a) := ((K.cont_diff_and_polynomial_of_linear_generators Γ ι t).2 A h).1 i hi
theorem is_term_aeval {P : ∀ a, MvPolynomial (ι a) ℤ} (h : compatible_residue_maps Γ P) (hx : complex_coordinate_condition Γ x) : IsTerm Γ fun a => aeval (x a) (P a) :=
  is_term_congr (is_term_eval K t (A := fun a => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (P a)) h hx) fun a => eval_integer_polynomial (x a) (P a)
theorem residue_maps_partial_derivative {P : ∀ a, MvPolynomial (ι a) ℤ} (h : compatible_residue_maps Γ P) {i : ∀ a, ι a} (hi : IsHypersurfacePresentation Γ i) : compatible_residue_maps Γ fun a => pderiv (i a) (P a) :=
  coordinate_field_condition_congr_1 (coordinate_field_condition_pderiv K t (A := fun a => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (P a)) h hi) fun a => pderiv_map_polynomial (i a) (P a)
theorem definable_exists_coeff {A : ∀ a, MvPolynomial (ι a) ℂ} (h : complex_coordinate_families_condition Γ A) (h' : IsTerm Γ F) : DefinableFormula Γ fun a => ∃ m, (A a).coeff m = F a := by
  have s := ((K.cont_diff_and_polynomial_of_linear_generators Γ ι t).2 A h).2.1
  have v : complex_coordinate_condition Γ fun a (_ : Unit) => F a := (coordinate_field_condition_matrix K (m768693 K (Γ := Γ) (ι := fun _ => Unit)) h' :)
  exact (mul_idempotent_both K (bounded_doubled_coordinates K) s v :)
theorem complex_coordinate_option (h : IsTerm Γ F) (hx : complex_coordinate_condition Γ x) : complex_coordinate_condition Γ fun a (o : Option (ι a)) => o.elim (F a) (x a) := by
  classical
  have v : complex_coordinate_condition Γ fun a (o : Option (ι a)) => o.elim 1 (x a) := (K.homogeneous_term_weight.2.2.2 Γ ι t x hx).2.2.1
  refine coordinate_condition_of_terms K (x := fun a (o : Option (ι a)) => o.elim (F a) (x a)) fun Δ σ m o ho => ?_
  have a1 := coordinate_field_condition_matrix K m h
  have a2 := is_term_of_hypersurface K m v ho
  have a3 := definable_hypersurface_equality K ho (hypersurface_presentation_none K (Γ := Δ) (ι := fun c => ι (σ c)))
  refine is_term_congr ((K.homogeneous_term_weight.1 Δ _ _ a1 a2).2.2.2.2.2 _ a3) fun c => ?_
  show (if o c = none then F (σ c) else (o c).elim 1 (x (σ c))) = (o c).elim (F (σ c)) (x (σ c))
  cases o c <;> simp

theorem valuation_formula_definable (hb : GeometricallyPrimeLinearPresentation Γ b) (hy : complex_coordinate_condition Γ y) (h : IsTerm Γ F) : DefinableFormula Γ fun a => Val (b a) (y a) (F a) :=
  definable_exists_bounded_pairs K t hb (Φ := fun a P => aeval (y a) P = F a) fun Δ σ m P hP => by
    have t' := lie_projection_bound_mono K m t
    have y' := valuation_nat_eq_one_of_comap_eq K m hy
    have a1 := is_term_aeval K t' hP y'
    have a2 := coordinate_field_condition_matrix K m h
    exact (definable_formula_eq K a1 a2 :)
theorem definable_bounded_relation (hb : GeometricallyPrimeLinearPresentation Γ b) (hy : complex_coordinate_condition Γ y) (h : IsTerm Γ F) : DefinableFormula Γ fun a => bounded_family_relation (b a) (y a) (F a) :=
  definable_exists_2 K (Φ := fun a s => s ≠ 0 ∧ Val (b a) (y a) s ∧ Val (b a) (y a) (s * F a)) fun Δ σ m s hs => by
    have t' := lie_projection_bound_mono K m t
    have b' := mul_le_small_rpow K m hb
    have y' := valuation_nat_eq_one_of_comap_eq K m hy
    have f := is_term_mul K hs (coordinate_field_condition_matrix K m h)
    have a := ana_103 K (o153732 K (tendsto_padic_of_pow_dvd_sub K hs)) (ana_103 K (valuation_formula_definable K t' b' y' hs) (valuation_formula_definable K t' b' y' f))
    exact a
theorem definable_parametric_polynomial (hb : GeometricallyPrimeLinearPresentation Γ b) (hy : complex_coordinate_condition Γ y) (h : IsTerm Γ F) : DefinableFormula Γ fun a => NaturalScalarFamilyCondition (b a) (y a) (F a) :=
  mem_of_determinant_product_equations K (self_adjoint_of_geometrically_prime K hb) (Φ := fun a c => c ≠ 0 ∧ (∀ k, Val (b a) (y a) (c k)) ∧ ∑ k, c k * F a ^ (k : ℕ) = 0) fun Δ σ m c hc => by
    have b' := mul_le_small_rpow K m hb
    have f := self_adjoint_of_geometrically_prime K b'
    have a1 := o153732 K (definable_coordinate_eq_zero K f hc)
    have a2 : DefinableFormula Δ fun z => ∀ k, Val (b (σ z)) (y (σ z)) (c z k) :=
      definable_forall_of_hypersurface_presentations K f (Φ := fun z k => Val (b (σ z)) (y (σ z)) (c z k)) fun Θ τ m' k hk => by
        have M := exists_computable_bound K m m'
        have t₂ := lie_projection_bound_mono K M t
        have b₂ := mul_le_small_rpow K M hb
        have y₂ := valuation_nat_eq_one_of_comap_eq K M hy
        have c₂ := is_term_of_hypersurface K m' hc hk
        exact (valuation_formula_definable K t₂ b₂ y₂ c₂ :)
    have a3 : IsTerm Δ fun z => ∑ k, c z k * F (σ z) ^ (k : ℕ) :=
      is_term_finite_sum K f (Φ := fun z k => c z k * F (σ z) ^ (k : ℕ)) fun Θ τ m' k hk => by
        have M := exists_computable_bound K m m'
        have c₂ := is_term_of_hypersurface K m' hc hk
        have k' : GeometricallyPrimeLinearPresentation Θ fun z => (k z).1 := (presentation_iff_geometry_fst K (n := fun z => b (σ (τ z)))).1 hk
        have f₂ := coordinate_field_condition_matrix K M h
        exact (is_term_mul K c₂ (is_term_pow K f₂ k') :)
    have a := ana_103 K a1 (ana_103 K a2 (tendsto_padic_of_pow_dvd_sub K a3))
    exact a
theorem definable_independent_triple (hb : GeometricallyPrimeLinearPresentation Γ b) (hy : complex_coordinate_condition Γ y) : DefinableFormula Γ fun a => IndependentTriple (b a) (y a) := by
  refine symplectic_similitude_restriction (o153732 K (definable_exists_bounded_pairs K t hb (Φ := fun a P => aeval (y a) P = 0 ∧ ¬ ∀ x : ι a → ℂ, aeval x P = 0) fun Δ σ m P hP => ?_)) fun a => residue_algebraic_independent_iff (b a) (y a)
  have t' := lie_projection_bound_mono K m t
  have y' := valuation_nat_eq_one_of_comap_eq K m hy
  have a1 := tendsto_padic_of_pow_dvd_sub K (is_term_aeval K t' hP y')
  have a2 : DefinableFormula Δ fun z => ∀ x : ι (σ z) → ℂ, aeval x (P z) = 0 :=
    definable_forall_complex_coordinates K t' (Φ := fun z x => aeval x (P z) = 0) fun Θ τ m' x hx => by
      have t₂ := lie_projection_bound_mono K m' t'
      have P₂ := residue_maps_reindex K m' hP
      exact (tendsto_padic_of_pow_dvd_sub K (is_term_aeval K t₂ P₂ hx) :)
  exact (ana_103 K a1 (o153732 K a2) :)
theorem definable_local_period_chart (hb : GeometricallyPrimeLinearPresentation Γ b) (hy : complex_coordinate_condition Γ y) (h : IsTerm Γ F) (hx : complex_coordinate_condition Γ x) : DefinableFormula Γ fun a => LocalPeriodChart (b a) (y a) (F a) (x a) := by
  have o := self_adjoint_projection_option K t
  have e := complex_coordinate_option K t h hy
  obtain ⟨z, hz, specialize_integer_variables⟩ : ∃ z : ∀ a, Option (ι a) → ℂ, complex_coordinate_condition Γ z ∧ ∀ a, z a = fun o : Option (ι a) => o.elim (F a) (y a) := ⟨_, e, fun _ => rfl⟩
  refine symplectic_similitude_restriction (definable_exists_bounded_pairs K o hb (Φ := fun a R => aeval (z a) R = 0 ∧ aeval (z a) (pderiv none R) ≠ 0 ∧
    ∀ i, aeval (z a) (pderiv (some i) R) + x a i * aeval (z a) (pderiv none R) = 0) fun Δ σ m R hR => ?_) fun a => by rw [specialize_integer_variables]; exact Iff.rfl
  have t' := lie_projection_bound_mono K m t
  have o' := self_adjoint_projection_option K t'
  have z' := valuation_nat_eq_one_of_comap_eq K m hz
  have a1 := tendsto_padic_of_pow_dvd_sub K (is_term_aeval K o' hR z')
  have d := is_term_aeval K o' (residue_maps_partial_derivative K o' hR (hypersurface_presentation_none K (Γ := Δ) (ι := fun c => ι (σ c)))) z'
  have a3 : DefinableFormula Δ fun c => ∀ i, aeval (z (σ c)) (pderiv (some i) (R c)) + x (σ c) i * aeval (z (σ c)) (pderiv none (R c)) = 0 :=
    definable_forall_of_hypersurface_presentations K t' (Φ := fun c i => aeval (z (σ c)) (pderiv (some i) (R c)) + x (σ c) i * aeval (z (σ c)) (pderiv none (R c)) = 0) fun Θ τ m' i hi => by
      have M := exists_computable_bound K m m'
      have o₂ := lie_projection_bound_mono K M o
      have z₂ := valuation_nat_eq_one_of_comap_eq K M hz
      have R₂ := residue_maps_reindex K m' hR
      have s := hypersurface_presentation_some K hi
      have evr_100 := is_term_aeval K o₂ (residue_maps_partial_derivative K o₂ R₂ s) z₂
      have blm_100 := is_term_of_hypersurface K M hx hi
      have def_100 := coordinate_field_condition_matrix K m' d
      exact (tendsto_padic_of_pow_dvd_sub K (is_term_add K evr_100 (is_term_mul K blm_100 def_100)) :)
  have a := ana_103 K a1 (ana_103 K (o153732 K (tendsto_padic_of_pow_dvd_sub K d)) a3)
  exact a
end SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSpecialization_22

namespace SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSpecialization_22
open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart
variable (K : estimate_le_of_index_le.ConvexCoordinateChart.NormalLevelSubgroup) {Γ : BoundedCoefficientFamily} {n : Γ.α → ℕ} (hn : GeometricallyPrimeLinearPresentation Γ n)
include K hn

theorem coordinate_field_weighted_eval {d N : Γ.α → ℕ} (hd : GeometricallyPrimeLinearPresentation Γ d) {y : ∀ a, FiniteRelationWitnesses (n a) (d a) (N a) → ℂ} (hy : complex_coordinate_condition Γ y) : complex_coordinate_families_condition Γ fun a => weighted_eval_linear (y a) := by
  refine ⟨⟨d, hd, fun a => weighted_eval_total_degree_le (y a)⟩, ?_⟩
  have m := aeval_preserves_congruence K (Γ := Γ) (ι := fun a => Fin (n a))
  have f := lie_projection_bound_mono K m (self_adjoint_of_geometrically_prime K hn)
  have d' := mul_le_small_rpow K m hd
  have c := valuation_nat_eq_one_of_comap_eq K m (eigenvalue_valuation_eq_of_integral_left_mul K hy)
  have x := elliptic_quotient_parameter K (Γ := Γ) (ι := fun a => Fin (n a))
  have a := is_term_sum_of_monomials K f d' x c
  exact is_term_congr a fun z => eval_weighted_linear_eq_sum (y z.1) z.2

theorem definable_operator_compatibility {d N : Γ.α → ℕ} (hd : GeometricallyPrimeLinearPresentation Γ d) (hN : GeometricallyPrimeLinearPresentation Γ N) {y : ∀ a, FiniteRelationWitnesses (n a) (d a) (N a) → ℂ} (hy : complex_coordinate_condition Γ y) : DefinableFormula Γ fun a => operator_compatibility (y a) := by
  have f := self_adjoint_of_geometrically_prime K hn
  have p := coordinate_field_weighted_eval K hn hd hy
  have r := exists_bounded_monomial_representation K hy
  refine symplectic_similitude_restriction (definable_forall_of_hypersurface_presentations K f (Φ := fun a i => ∀ x : Fin (n a) → ℂ, x i ^ N a = ∑ j, eval x (coefficient_ratio_formula fun w => y a (.inr ((i, j), w))) * eval x (pderiv j (weighted_eval_linear (y a))))
    fun Δ σ m i hi => ?_) fun a => operator_compatibility_iff (y a)
  have f₁ := lie_projection_bound_mono K m f
  refine definable_forall_complex_coordinates K f₁ (Φ := fun c x => x (i c) ^ N (σ c) = ∑ j, eval x (coefficient_ratio_formula fun w => y (σ c) (.inr ((i c, j), w))) * eval x (pderiv j (weighted_eval_linear (y (σ c)))))
    fun Θ τ m' x hx => ?_
  have M := exists_computable_bound K m m'
  have f₂ := lie_projection_bound_mono K M f
  have i₂ := hypersurface_presentation_reindex K m' hi
  have N₂ := mul_le_small_rpow K M hN
  have a1 := is_term_pow K (is_term_apply K hx i₂) N₂
  have a2 : IsTerm Θ fun c => ∑ j, eval (x c) (coefficient_ratio_formula fun w => y (σ (τ c)) (.inr ((i (τ c), j), w))) * eval (x c) (pderiv j (weighted_eval_linear (y (σ (τ c))))) :=
    is_term_finite_sum K f₂ (Φ := fun c j => eval (x c) (coefficient_ratio_formula fun w => y (σ (τ c)) (.inr ((i (τ c), j), w))) * eval (x c) (pderiv j (weighted_eval_linear (y (σ (τ c))))))
      fun Λ ρ m'' j hj => by
        have M' := exists_computable_bound K M m''
        have f₃ := lie_projection_bound_mono K M' f
        have N₃ := mul_le_small_rpow K M' hN
        have x₃ := valuation_nat_eq_one_of_comap_eq K m'' hx
        have i₃ := hypersurface_presentation_reindex K m'' i₂
        have r₃ := valuation_nat_eq_one_of_comap_eq K M' r
        have p₃ := filtered_coefficient_height_estimate K M' p
        have q := hypersurface_presentation_pair K i₃ hj
        have c := coordinate_condition_slice K r₃ q
        have evr_100 := is_term_eval K f₃ (coefficient_ratio_field_condition K f₃ N₃ c) x₃
        have blm_100 := is_term_eval K f₃ (coordinate_field_condition_pderiv K f₃ p₃ hj) x₃
        exact (is_term_mul K evr_100 blm_100 :)
  exact (definable_formula_eq K a1 a2 :)

theorem coordinate_condition_subst {g : ∀ a, Fin (n a) → Fin (n a) → ℂ} (hg : InvolutionPreservingRepresentation Γ g) {F : ∀ a, MvPolynomial (Fin (n a)) ℂ} (hF : complex_coordinate_families_condition Γ F) :
    complex_coordinate_families_condition Γ fun a => subst (Matrix.of (g a)) (F a) := by
  have f := self_adjoint_of_geometrically_prime K hn
  obtain ⟨N, hN, h⟩ := hF.1
  refine ⟨⟨N, hN, fun a => (total_degree_subst_le_1 _ _).trans (h a)⟩, ?_⟩
  have m := aeval_preserves_congruence K (Γ := Γ) (ι := fun a => Fin (n a))
  have f₁ := lie_projection_bound_mono K m f
  have g₁ := representation_reindex K m hg
  have F₁ := filtered_coefficient_height_estimate K m hF
  have x := elliptic_quotient_parameter K (Γ := Γ) (ι := fun a => Fin (n a))
  have v : complex_coordinate_condition (Γ.valuation_nat_eq_one_of_comap_eq fun a => Fin (n a)) fun z (i : Fin (n z.1)) => ∑ j, g z.1 i j * z.2 j :=
    coordinate_condition_of_terms K (Γ := Γ.valuation_nat_eq_one_of_comap_eq fun a => Fin (n a)) (x := fun z (i : Fin (n z.1)) => ∑ j, g z.1 i j * z.2 j) fun Δ σ m' i hi => by
      have f₂ := lie_projection_bound_mono K m' f₁
      have r := coordinate_condition_of_presentation K (representation_reindex K m' g₁) hi
      have x₂ := valuation_nat_eq_one_of_comap_eq K m' x
      refine is_term_finite_sum K f₂ (Φ := fun c j => g (σ c).1 (i c) j * (σ c).2 j) fun Θ τ m'' j hj => ?_
      have evr_100 := is_term_of_hypersurface K m'' r hj
      have blm_100 := is_term_of_hypersurface K m'' x₂ hj
      exact (is_term_mul K evr_100 blm_100 :)
  have a := is_term_eval K f₁ F₁ v
  exact is_term_congr a fun z => eval_subst_1 (g z.1) (F z.1) z.2

theorem definable_matrix_inverse_condition {g g' : ∀ a, Fin (n a) → Fin (n a) → ℂ} (hg : InvolutionPreservingRepresentation Γ g) (hg' : InvolutionPreservingRepresentation Γ g') :
    DefinableFormula Γ fun a => ∀ i k, (i = k → ∑ j, g a i j * g' a j k = 1) ∧ (¬ i = k → ∑ j, g a i j * g' a j k = 0) := by
  have f := self_adjoint_of_geometrically_prime K hn
  refine definable_forall_of_hypersurface_presentations K f (Φ := fun a i => ∀ k, (i = k → ∑ j, g a i j * g' a j k = 1) ∧ (¬ i = k → ∑ j, g a i j * g' a j k = 0)) fun Δ σ m i hi => ?_
  have f₁ := lie_projection_bound_mono K m f
  refine definable_forall_of_hypersurface_presentations K f₁ (Φ := fun c k => (i c = k → ∑ j, g (σ c) (i c) j * g' (σ c) j k = 1) ∧ (¬ i c = k → ∑ j, g (σ c) (i c) j * g' (σ c) j k = 0))
    fun Θ τ m' k hk => ?_
  have M := exists_computable_bound K m m'
  have f₂ := lie_projection_bound_mono K M f
  have i₂ := hypersurface_presentation_reindex K m' hi
  have e := definable_hypersurface_equality K i₂ hk
  have s : IsTerm Θ fun c => ∑ j, g (σ (τ c)) (i (τ c)) j * g' (σ (τ c)) j (k c) :=
    is_term_finite_sum K f₂ (Φ := fun c j => g (σ (τ c)) (i (τ c)) j * g' (σ (τ c)) j (k c)) fun Λ ρ m'' j hj => by
      have M' := exists_computable_bound K M m''
      have g₃ := representation_reindex K M' hg
      have g₄ := representation_reindex K M' hg'
      have i₃ := hypersurface_presentation_reindex K m'' i₂
      have k₃ := hypersurface_presentation_reindex K m'' hk
      have evr_100 := is_term_apply K (coordinate_condition_of_presentation K g₃ i₃) hj
      have blm_100 := is_term_apply K (coordinate_condition_of_presentation K g₄ hj) k₃
      exact (is_term_mul K evr_100 blm_100 :)
  have a := ana_103 K (res_100 K e (definable_formula_eq K s (is_term_complex_one K))) (res_100 K (o153732 K e) (tendsto_padic_of_pow_dvd_sub K s))
  exact a

theorem definable_coordinate_relation {ι : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] [∀ a, Fintype (ι a)] (t : SelfAdjointLieProjection Γ ι) {b p : Γ.α → ℕ} (hb : GeometricallyPrimeLinearPresentation Γ b) (hp : GeometricallyPrimeLinearPresentation Γ p) {y : ∀ a, ι a → ℂ} (hy : complex_coordinate_condition Γ y)
    {u : ∀ a, Fin (p a) → ℂ} (hu : complex_coordinate_condition Γ u) {F : ∀ a, MvPolynomial (Fin (n a)) ℂ} (hF : complex_coordinate_families_condition Γ F) :
    DefinableFormula Γ fun a => ∃ g g' : Matrix (Fin (n a)) (Fin (n a)) ℂ, g * g' = 1 ∧ (∀ i j, NaturalScalarFamilyCondition (b a) (y a) (g i j)) ∧ ∀ α, NaturalScalarFamilyCondition (b a) (u a) ((subst g (F a)).coeff α) := by
  have f := self_adjoint_of_geometrically_prime K hn
  refine symplectic_similitude_restriction (definable_exists_3 K f f (Φ := fun a g => ∃ g' : Fin (n a) → Fin (n a) → ℂ, (∀ i k, (i = k → ∑ j, g i j * g' j k = 1) ∧ (¬ i = k → ∑ j, g i j * g' j k = 0)) ∧
    (∀ i j, NaturalScalarFamilyCondition (b a) (y a) (g i j)) ∧ ∀ v, (∃ m, (subst (Matrix.of g) (F a)).coeff m = v) → NaturalScalarFamilyCondition (b a) (u a) v) fun Δ σ m g hg => ?_)
    fun a => exists_inverse_matrix (b a) (F a) (y a) (u a)
  have f₁ := lie_projection_bound_mono K m f
  have n₁ := mul_le_small_rpow K m hn
  have F₁ := filtered_coefficient_height_estimate K m hF
  have s := coordinate_condition_subst K n₁ hg F₁
  have a2 : DefinableFormula Δ fun c => ∀ i j, NaturalScalarFamilyCondition (b (σ c)) (y (σ c)) (g c i j) :=
    definable_forall_of_hypersurface_presentations K f₁ (Φ := fun c i => ∀ j, NaturalScalarFamilyCondition (b (σ c)) (y (σ c)) (g c i j)) fun Θ τ m' i hi => by
      have M := exists_computable_bound K m m'
      have f₂ := lie_projection_bound_mono K M f
      have r := coordinate_condition_of_presentation K (representation_reindex K m' hg) hi
      refine definable_forall_of_hypersurface_presentations K f₂ (Φ := fun c j => NaturalScalarFamilyCondition (b (σ (τ c))) (y (σ (τ c))) (g (τ c) (i c) j)) fun Λ ρ m'' j hj => ?_
      have M' := exists_computable_bound K M m''
      have t₃ := lie_projection_bound_mono K M' t
      have b₃ := mul_le_small_rpow K M' hb
      have y₃ := valuation_nat_eq_one_of_comap_eq K M' hy
      have v := is_term_of_hypersurface K m'' r hj
      exact (definable_parametric_polynomial K t₃ b₃ y₃ v :)
  have a3 : DefinableFormula Δ fun c => ∀ v, (∃ m, (subst (Matrix.of (g c)) (F (σ c))).coeff m = v) → NaturalScalarFamilyCondition (b (σ c)) (u (σ c)) v :=
    definable_forall K (Φ := fun c v => (∃ m, (subst (Matrix.of (g c)) (F (σ c))).coeff m = v) → NaturalScalarFamilyCondition (b (σ c)) (u (σ c)) v) fun Θ τ m' v wed_100 => by
      have M := exists_computable_bound K m m'
      have f₂ := lie_projection_bound_mono K M f
      have s₂ := filtered_coefficient_height_estimate K m' s
      have p₂ := lie_projection_bound_mono K M (self_adjoint_of_geometrically_prime K hp)
      have b₂ := mul_le_small_rpow K M hb
      have finite_index_system_data := valuation_nat_eq_one_of_comap_eq K M hu
      have evr_100 := definable_exists_coeff K f₂ s₂ wed_100
      have blm_100 := definable_parametric_polynomial K p₂ b₂ finite_index_system_data wed_100
      exact (res_100 K evr_100 blm_100 :)
  have le_one_sub_inv_mul := ana_103 K a2 a3
  refine definable_exists_3 K f₁ f₁ (Φ := fun c g' => (∀ i k, (i = k → ∑ j, g c i j * g' j k = 1) ∧ (¬ i = k → ∑ j, g c i j * g' j k = 0)) ∧
    (∀ i j, NaturalScalarFamilyCondition (b (σ c)) (y (σ c)) (g c i j)) ∧ ∀ v, (∃ m, (subst (Matrix.of (g c)) (F (σ c))).coeff m = v) → NaturalScalarFamilyCondition (b (σ c)) (u (σ c)) v) fun Θ τ m' g' hg' => ?_
  have n₂ := mul_le_small_rpow K m' n₁
  have g₂ := representation_reindex K m' hg
  have evr_100 := definable_matrix_inverse_condition K n₂ g₂ hg'
  have blm_100 := definable_of_prime_presentations K m' le_one_sub_inv_mul
  exact (ana_103 K evr_100 blm_100 :)
end SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSpecialization_22

namespace SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSpecialization_22
open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart
theorem bracket_quadratic_form_le (K : estimate_le_of_index_le.ConvexCoordinateChart.NormalLevelSubgroup) : parametric_polynomial_definability := fun _ _ _ _ t _ _ _ hb hy h => ⟨valuation_formula_definable K t hb hy h, definable_bounded_relation K t hb hy h, definable_parametric_polynomial K t hb hy h⟩
theorem definable_formula_exists_arrays (K : estimate_le_of_index_le.ConvexCoordinateChart.NormalLevelSubgroup) : local_period_chart_definability := fun _ _ _ _ t _ _ hb hy => ⟨definable_independent_triple K t hb hy, fun _ _ h hx => definable_local_period_chart K t hb hy h hx⟩
theorem normal_level_polynomial_bound (K : estimate_le_of_index_le.ConvexCoordinateChart.NormalLevelSubgroup) : weighted_eval_and_operator_definability := by
  intro Γ n d N y hn hd hN hy
  have f := self_adjoint_of_geometrically_prime K hn
  have a := cont_diff_at_smul_fderiv_apply K (self_adjoint_projection_pi K f hd) (self_adjoint_projection_prod K (self_adjoint_projection_prod K f f) (self_adjoint_projection_pi K (self_adjoint_projection_option K f) hN))
  exact ⟨a, coordinate_field_weighted_eval K hn hd hy, definable_operator_compatibility K hn hd hN hy⟩
theorem definable_determinant_product_equations (K : estimate_le_of_index_le.ConvexCoordinateChart.NormalLevelSubgroup) (fr : definable_bounded_parameter_condition) : definable_polynomial_specialization_bound := by
  intro Γ ι _ _ t E b n y F hE hb hn hy hF
  unfold bounded_parameters_after_invertible_substitution
  refine exists_scale_matrix_representation K hb fun Δ σ m p hp => ?_
  have f := self_adjoint_of_geometrically_prime K hp
  refine mem_of_determinant_product_equations K f fun Θ τ m' u hu => ?_
  have M := exists_computable_bound K m m'
  have t₂ := lie_projection_bound_mono K M t
  have E₂ := mul_le_small_rpow K M hE
  have b₂ := mul_le_small_rpow K M hb
  have n₂ := mul_le_small_rpow K M hn
  have p₂ := mul_le_small_rpow K m' hp
  have y₂ := valuation_nat_eq_one_of_comap_eq K M hy
  have F₂ := filtered_coefficient_height_estimate K M hF
  have a1 := fr Θ _ t₂ _ _ _ _ u E₂ b₂ p₂ y₂ hu
  have a2 := definable_coordinate_relation K n₂ t₂ b₂ p₂ y₂ hu F₂
  exact (ana_103 K a1 a2 :)
end SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSpecialization_22
