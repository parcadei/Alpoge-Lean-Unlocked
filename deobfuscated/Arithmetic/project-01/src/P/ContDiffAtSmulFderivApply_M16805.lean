import P.IsHypersurfacePresentation_M09621
set_option autoImplicit false
noncomputable section
namespace SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSpecialization_22
open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart
variable {Γ Δ Θ : BoundedCoefficientFamily} {σ : Δ.α → Γ.α} {τ : Θ.α → Δ.α} {P Q : Γ.α → Prop} {ι κ : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] [∀ a, period_endomorphism_algebra (κ a)] {N : Γ.α → ℕ}
theorem symplectic_similitude_restriction (h : DefinableFormula Γ P) (e : ∀ a, P a ↔ Q a) : DefinableFormula Γ Q := h.imp fun _ k => ⟨k.1, fun a => (e a).symm.trans (k.2 a)⟩
theorem algebraic_relation_of_cofinite_specializations (c : ℕ) : GeometricallyPrimeLinearPresentation Γ fun _ => c := ⟨fun _ => c, Primrec.const c, fun _ => rfl⟩
theorem succ_le_mul_of_two_le (h : GeometricallyPrimeLinearPresentation Γ N) : GeometricallyPrimeLinearPresentation Γ fun a => N a + 1 := h.elim fun g k => ⟨fun x => g x + 1, Primrec.succ.comp k.1, fun a => congrArg (· + 1) (k.2 a)⟩
variable (K : NormalLevelSubgroup)
include K
theorem o153732 (h : DefinableFormula Γ P) : DefinableFormula Γ fun a => ¬ P a := (K.derivation_pairing_1.1 Γ P P h).1
theorem ana_103 (h : DefinableFormula Γ P) (h' : DefinableFormula Γ Q) : DefinableFormula Γ fun a => P a ∧ Q a := (K.derivation_pairing_1.1 Γ P Q h).2 h'
theorem res_100 (h : DefinableFormula Γ P) (h' : DefinableFormula Γ Q) : DefinableFormula Γ fun a => P a → Q a := symplectic_similitude_restriction (o153732 K (ana_103 K h (o153732 K h'))) fun _ => by tauto
theorem le {M : Γ.α → ℕ} (h : GeometricallyPrimeLinearPresentation Γ N) (h' : GeometricallyPrimeLinearPresentation Γ M) : DefinableFormula Γ fun a => N a ≤ M a := K.derivation_pairing_1.2.1 _ _ ((K.num.1 Γ N M h h').2.2.2 _ Primrec.nat_le)
theorem bounded_doubled_coordinates : SelfAdjointLieProjection Γ fun _ => Unit := (K.prime_power_move_estimate Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem fif_100 (h : GeometricallyPrimeLinearPresentation Γ N) : SelfAdjointLieProjection Γ fun a => Fin (N a + 1) := (K.prime_power_move_estimate Γ (fun _ => Unit) (fun _ => Unit) _).2.1 (succ_le_mul_of_two_le h)
theorem cont_diff_at_smul_fderiv_apply (h : SelfAdjointLieProjection Γ ι) (h' : SelfAdjointLieProjection Γ κ) : SelfAdjointLieProjection Γ fun a => ι a ⊕ κ a := (((K.prime_power_move_estimate Γ ι κ fun _ => 0).2.2.1 h).2.2 h').2
theorem m768693 : DifferentialLieComparison Γ (Γ.reindex_sigma_of_admissible ι) Sigma.fst := (K.mor Γ ι).2.1
theorem aeval_preserves_congruence : DifferentialLieComparison Γ (Γ.valuation_nat_eq_one_of_comap_eq ι) Sigma.fst := (K.mor Γ ι).2.2.1
theorem elliptic_quotient_parameter : complex_coordinate_condition (Γ.valuation_nat_eq_one_of_comap_eq ι) fun z => z.2 := (K.mor Γ ι).2.2.2.2.1
theorem exists_computable_bound (m : DifferentialLieComparison Γ Δ σ) (m' : DifferentialLieComparison Δ Θ τ) : DifferentialLieComparison Γ Θ fun c => σ (τ c) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).1 Θ τ m'
theorem definable_of_prime_presentations (m : DifferentialLieComparison Γ Δ σ) (h : DefinableFormula Γ P) : DefinableFormula Δ fun b => P (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.1 P h
theorem coordinate_field_condition_matrix (m : DifferentialLieComparison Γ Δ σ) {F : Γ.α → ℂ} (h : IsTerm Γ F) : IsTerm Δ fun b => F (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.2.1 F h
theorem lie_projection_bound_mono (m : DifferentialLieComparison Γ Δ σ) (h : SelfAdjointLieProjection Γ ι) : SelfAdjointLieProjection Δ fun b => ι (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.1 h
theorem mul_le_small_rpow (m : DifferentialLieComparison Γ Δ σ) (h : GeometricallyPrimeLinearPresentation Γ N) : GeometricallyPrimeLinearPresentation Δ fun b => N (σ b) := ((K.mor Γ fun _ => ℕ).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 N h
theorem filtered_coefficient_height_estimate (m : DifferentialLieComparison Γ Δ σ) {A : ∀ a, MvPolynomial (ι a) ℂ} (h : complex_coordinate_families_condition Γ A) : complex_coordinate_families_condition Δ fun b => A (σ b) :=
  ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.2 A h
theorem reindex_sigma_of_admissible (m : DifferentialLieComparison Γ Δ σ) {v : ∀ b, ι (σ b)} (h : IsHypersurfacePresentation Δ v) : DifferentialLieComparison (Γ.reindex_sigma_of_admissible ι) Δ fun b => ⟨σ b, v b⟩ := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.1 v h
variable {S T : ∀ a, Set (ι a → ℂ)} {x y : ∀ a, ι a → ℂ}
theorem optional_place_transition (m : DifferentialLieComparison Γ Δ σ) (h : RationalBoxApproximation Γ S) : RationalBoxApproximation Δ fun b => S (σ b) := definable_of_prime_presentations K ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.1 h
theorem valuation_nat_eq_one_of_comap_eq (m : DifferentialLieComparison Γ Δ σ) (h : complex_coordinate_condition Γ x) : complex_coordinate_condition Δ fun b => x (σ b) :=
  coordinate_field_condition_matrix K (reindex_sigma_of_admissible K (exists_computable_bound K m (m768693 K (ι := fun b => ι (σ b)))) (K.mor Δ fun b => ι (σ b)).2.2.2.1) h
theorem eigenvalue_valuation_eq_of_integral_left_mul {p : ∀ a, ι a ⊕ κ a → ℂ} (h : complex_coordinate_condition Γ p) : complex_coordinate_condition Γ fun a => p a ∘ .inl :=
  coordinate_field_condition_matrix K (reindex_sigma_of_admissible K (ι := fun a => ι a ⊕ κ a) (m768693 K (ι := ι))
    ((K.prime_power_move_estimate (Γ.reindex_sigma_of_admissible ι) (fun z => ι z.1) (fun z => κ z.1) fun _ => 0).2.2.2.2.2.2.1 _ (K.mor Γ ι).2.2.2.1).2.1) h
theorem exists_bounded_monomial_representation {p : ∀ a, ι a ⊕ κ a → ℂ} (h : complex_coordinate_condition Γ p) : complex_coordinate_condition Γ fun a => p a ∘ .inr :=
  coordinate_field_condition_matrix K (reindex_sigma_of_admissible K (ι := fun a => ι a ⊕ κ a) (m768693 K (ι := κ))
    ((K.prime_power_move_estimate (Γ.reindex_sigma_of_admissible κ) (fun z => κ z.1) (fun z => ι z.1) fun _ => 0).2.2.2.2.2.2.1 _ (K.mor Γ κ).2.2.2.1).2.2.1) h
theorem tendsto_padic_of_pow_dvd_sub {F : Γ.α → ℂ} (h : IsTerm Γ F) : DefinableFormula Γ fun a => F a = 0 :=
  symplectic_similitude_restriction (K.homogeneous_term_weight.1 Γ _ _ h (K.homogeneous_term_weight.1 Γ F F h h).2.2.2.1).1 fun _ => by rw [sub_self]
variable [∀ a, Fintype (ι a)] (t : SelfAdjointLieProjection Γ ι)
include t
theorem exists_bounded_projective_scaling {R : ∀ a, (ι a → ℂ) → Prop} (h : DefinableFormula (Γ.valuation_nat_eq_one_of_comap_eq ι) fun z => R z.1 z.2) : DefinableFormula Γ fun a => ∀ x, R a x := ((K.derivation_pairing_1.2.2 Γ ι t).2 R h).1
theorem ex {R : ∀ a, (ι a → ℂ) → Prop} (h : DefinableFormula (Γ.valuation_nat_eq_one_of_comap_eq ι) fun z => R z.1 z.2) : DefinableFormula Γ fun a => ∃ x, R a x :=
  symplectic_similitude_restriction (o153732 K (exists_bounded_projective_scaling K t (R := fun a x => ¬ R a x) (o153732 K h))) fun _ => not_forall_not
theorem mul_idempotent_both (h : RationalBoxApproximation Γ S) (v : complex_coordinate_condition Γ x) : DefinableFormula Γ fun a => x a ∈ S a := ((K.derivation_pairing_1.2.2 Γ ι t).2 (fun a x => x ∈ S a) h).2 x v
theorem definable_eq (h : complex_coordinate_condition Γ x) (h' : complex_coordinate_condition Γ y) : DefinableFormula Γ fun a => x a = y a :=
  symplectic_similitude_restriction ((K.derivation_pairing_1.2.2 Γ ι t).1 (fun a i => x a i = y a i) (K.homogeneous_term_weight.1 _ _ _ h h').1) fun _ => funext_iff.symm
theorem nz : RationalBoxApproximation Γ fun a => {x : ι a → ℂ | x ≠ 0} :=
  o153732 K (symplectic_similitude_restriction ((K.derivation_pairing_1.2.2 (Γ.valuation_nat_eq_one_of_comap_eq ι) _ (lie_projection_bound_mono K (aeval_preserves_congruence K) t)).1 (fun z i => z.2 i = 0) (tendsto_padic_of_pow_dvd_sub K (elliptic_quotient_parameter K))) fun _ => funext_iff.symm)
theorem exists_subst_hom_preserving_constant (h : RationalBoxApproximation Γ S) (h' : RationalBoxApproximation Γ T) : DefinableFormula Γ fun a => S a ⊆ T a := exists_bounded_projective_scaling K t (R := fun a x => x ∈ S a → x ∈ T a) (res_100 K h h')
theorem matrix_transform_bound_mono_1 (h : RationalBoxApproximation Γ S) (h' : RationalBoxApproximation Γ T) : DefinableFormula Γ fun a => S a = T a := symplectic_similitude_restriction (ana_103 K (exists_subst_hom_preserving_constant K t h h') (exists_subst_hom_preserving_constant K t h' h)) fun _ => Set.Subset.antisymm_iff.symm
theorem bounded_aeval_of_common_denominator {z : ∀ a, κ a → ℂ} (h : complex_coordinate_condition Γ x) (h' : complex_coordinate_condition Γ z) : complex_coordinate_condition Γ fun a => Sum.elim (x a) (z a) := (K.homogeneous_term_weight.2.2.2 Γ ι t x h).2.2.2.1 κ z h'
theorem compatible_lift_of_unit_eval [∀ a, Fintype (κ a)] (t' : SelfAdjointLieProjection Γ κ) {φ : ∀ a, (ι a → ℂ) → κ a → ℂ} (h : RationalBoxApproximation Γ S) (v : complex_coordinate_condition (Γ.valuation_nat_eq_one_of_comap_eq ι) fun z => φ z.1 z.2) :
    RationalBoxApproximation Γ fun a => φ a '' S a :=
  ex K (Γ := Γ.valuation_nat_eq_one_of_comap_eq κ) (lie_projection_bound_mono K (aeval_preserves_congruence K) t) (R := fun z x => x ∈ S z.1 ∧ φ z.1 x = z.2) (ana_103 K (optional_place_transition K (aeval_preserves_congruence K) h)
    (definable_eq K (lie_projection_bound_mono K (exists_computable_bound K (aeval_preserves_congruence K) (aeval_preserves_congruence K)) t') (valuation_nat_eq_one_of_comap_eq K ((K.mor Γ ι).2.2.2.2.2 (Γ.valuation_nat_eq_one_of_comap_eq κ) _ (aeval_preserves_congruence K)).2.2.1 v) (valuation_nat_eq_one_of_comap_eq K (aeval_preserves_congruence K) (elliptic_quotient_parameter K))))
end SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSpecialization_22

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSpecialization_22
open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart
variable {Γ Δ : BoundedCoefficientFamily} {σ : Δ.α → Γ.α} {ι κ : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] [∀ a, period_endomorphism_algebra (κ a)] {n u : Γ.α → ℕ} {F G : Γ.α → ℂ} {x : ∀ a, ι a → ℂ} {P Q : Γ.α → Prop}
def InvolutionPreservingRepresentation (Γ : BoundedCoefficientFamily) {ι κ : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] [∀ a, period_endomorphism_algebra (κ a)] (x : ∀ a, κ a → ι a → ℂ) : Prop := complex_coordinate_condition Γ fun a (p : κ a × ι a) => x a p.1 p.2
theorem bounded_polynomial_projection {T : Type} [period_endomorphism_algebra T] (i : T) : IsHypersurfacePresentation Γ (ι := fun _ => T) fun _ => i := ⟨fun _ => period_endomorphism_algebra.cd i, Primrec.const _, fun _ => rfl⟩
variable (K : estimate_le_of_index_le.ConvexCoordinateChart.NormalLevelSubgroup)
include K
theorem differential_lie_comparison_id : DifferentialLieComparison Γ Γ fun a => a := (K.mor Γ fun _ => Unit).1
theorem hypersurface_sigma_snd : IsHypersurfacePresentation (Γ.reindex_sigma_of_admissible ι) fun z => z.2 := (K.mor Γ ι).2.2.2.1
theorem hypersurface_presentation_reindex (m : DifferentialLieComparison Γ Δ σ) {v : ∀ a, ι a} (h : IsHypersurfacePresentation Γ v) : IsHypersurfacePresentation Δ fun b => v (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 v h
theorem is_term_of_hypersurface (m : DifferentialLieComparison Γ Δ σ) (v : complex_coordinate_condition Γ x) {i : ∀ b, ι (σ b)} (h : IsHypersurfacePresentation Δ i) : IsTerm Δ fun b => x (σ b) (i b) := coordinate_field_condition_matrix K (reindex_sigma_of_admissible K m h) v
theorem is_term_apply (v : complex_coordinate_condition Γ x) {i : ∀ a, ι a} (h : IsHypersurfacePresentation Γ i) : IsTerm Γ fun a => x a (i a) := is_term_of_hypersurface K (differential_lie_comparison_id K) v h
theorem self_adjoint_of_geometrically_prime (h : GeometricallyPrimeLinearPresentation Γ n) : SelfAdjointLieProjection Γ fun a => Fin (n a) := (K.prime_power_move_estimate Γ (fun _ => Unit) (fun _ => Unit) _).2.1 h
theorem self_adjoint_projection_option (h : SelfAdjointLieProjection Γ ι) : SelfAdjointLieProjection Γ fun a => Option (ι a) := ((K.prime_power_move_estimate Γ ι ι fun _ => 0).2.2.1 h).1
theorem self_adjoint_projection_prod (h : SelfAdjointLieProjection Γ ι) (h' : SelfAdjointLieProjection Γ κ) : SelfAdjointLieProjection Γ fun a => ι a × κ a := (((K.prime_power_move_estimate Γ ι κ fun _ => 0).2.2.1 h).2.2 h').1
theorem self_adjoint_projection_pi (t : SelfAdjointLieProjection Γ ι) (h : GeometricallyPrimeLinearPresentation Γ n) : SelfAdjointLieProjection Γ fun a => Fin (n a) → ι a := ((K.prime_power_move_estimate Γ ι ι n).2.2.1 t).2.1 h
theorem presentation_iff_geometry_fst {v : ∀ a, Fin (n a)} : IsHypersurfacePresentation Γ v ↔ GeometricallyPrimeLinearPresentation Γ fun a => (v a).1 := (K.prime_power_move_estimate Γ (fun _ => Unit) (fun _ => Unit) n).2.2.2.1 v
theorem product_presentation_iff {v : ∀ a, ι a × κ a} : IsHypersurfacePresentation Γ v ↔ (IsHypersurfacePresentation Γ fun a => (v a).1) ∧ IsHypersurfacePresentation Γ fun a => (v a).2 := (K.prime_power_move_estimate Γ ι κ fun _ => 0).2.2.2.2.1 v
theorem hypersurface_presentation_pair {i : ∀ a, ι a} {j : ∀ a, κ a} (h : IsHypersurfacePresentation Γ i) (h' : IsHypersurfacePresentation Γ j) : IsHypersurfacePresentation Γ fun a => (i a, j a) := (product_presentation_iff K (v := fun a => (i a, j a))).2 ⟨h, h'⟩
theorem hypersurface_apply {w : ∀ a, Fin (n a) → ι a} {i : ∀ a, Fin (n a)} (h : IsHypersurfacePresentation Γ w) (h' : IsHypersurfacePresentation Γ i) : IsHypersurfacePresentation Γ fun a => w a (i a) :=
  (K.prime_power_move_estimate Γ ι ι n).2.2.2.2.2.1 w i h h'
theorem prime_presentation_add (h : GeometricallyPrimeLinearPresentation Γ n) (h' : GeometricallyPrimeLinearPresentation Γ u) : GeometricallyPrimeLinearPresentation Γ fun a => n a + u a := (K.num.1 Γ n u h h').1 _ Primrec.nat_add
theorem geometrically_prime_mul (h : GeometricallyPrimeLinearPresentation Γ n) (h' : GeometricallyPrimeLinearPresentation Γ u) : GeometricallyPrimeLinearPresentation Γ fun a => n a * u a := (K.num.1 Γ n u h h').1 _ Primrec.nat_mul
theorem pow_mem_of_dvd_pow (h : GeometricallyPrimeLinearPresentation Γ n) (h' : GeometricallyPrimeLinearPresentation Γ u) : GeometricallyPrimeLinearPresentation Γ fun a => n a ^ u a := (K.num.1 Γ n u h h').2.1
theorem definable_formula_eq (h : IsTerm Γ F) (h' : IsTerm Γ G) : DefinableFormula Γ fun a => F a = G a := (K.homogeneous_term_weight.1 Γ F G h h').1
theorem is_term_mul (h : IsTerm Γ F) (h' : IsTerm Γ G) : IsTerm Γ fun a => F a * G a := (K.homogeneous_term_weight.1 Γ F G h h').2.2.1
theorem is_term_pow (h : IsTerm Γ F) (h' : GeometricallyPrimeLinearPresentation Γ n) : IsTerm Γ fun a => F a ^ n a := (K.homogeneous_term_weight.1 Γ F F h h).2.2.2.2.1 n h'
theorem definable_formula_or (h : DefinableFormula Γ P) (h' : DefinableFormula Γ Q) : DefinableFormula Γ fun a => P a ∨ Q a := symplectic_similitude_restriction (res_100 K (o153732 K h) h') fun _ => or_iff_not_imp_left.symm
theorem definable_iff_1 (h : DefinableFormula Γ P) (h' : DefinableFormula Γ Q) : DefinableFormula Γ fun a => P a ↔ Q a := symplectic_similitude_restriction (ana_103 K (res_100 K h h') (res_100 K h' h)) fun _ => iff_def.symm
theorem coordinate_condition_of_terms (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ i : ∀ b, ι (σ b), IsHypersurfacePresentation Δ i → IsTerm Δ fun b => x (σ b) (i b)) : complex_coordinate_condition Γ x := h _ _ (m768693 K) _ (hypersurface_sigma_snd K)
theorem rational_box_approximation_of_definable {S : ∀ a, Set (ι a → ℂ)} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, complex_coordinate_condition Δ x → DefinableFormula Δ fun b => x b ∈ S (σ b)) : RationalBoxApproximation Γ S :=
  h _ _ (aeval_preserves_congruence K) _ (elliptic_quotient_parameter K)
theorem representation_reindex {x : ∀ a, κ a → ι a → ℂ} (m : DifferentialLieComparison Γ Δ σ) (h : InvolutionPreservingRepresentation Γ x) : InvolutionPreservingRepresentation Δ fun b => x (σ b) := by
  unfold InvolutionPreservingRepresentation at h ⊢
  exact (valuation_nat_eq_one_of_comap_eq K m h :)
theorem coordinate_condition_of_presentation {x : ∀ a, κ a → ι a → ℂ} (h : InvolutionPreservingRepresentation Γ x) {j : ∀ a, κ a} (hj : IsHypersurfacePresentation Γ j) : complex_coordinate_condition Γ fun a => x a (j a) := by
  unfold InvolutionPreservingRepresentation at h
  exact coordinate_condition_of_terms K (x := fun a => x a (j a)) fun _ _ m _ hi => (is_term_of_hypersurface K m h (hypersurface_presentation_pair K (hypersurface_presentation_reindex K m hj) hi) :)
theorem exists_scale_matrix_representation (hn : GeometricallyPrimeLinearPresentation Γ n) {Φ : Γ.α → ℕ → Prop} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ m, GeometricallyPrimeLinearPresentation Δ m → DefinableFormula Δ fun b => Φ (σ b) (m b)) : DefinableFormula Γ fun a => ∃ m ≤ n a, Φ a m :=
  (K.bdd Γ _ (bounded_doubled_coordinates K) n hn).1 Φ (h _ _ (m768693 K) _ (hypersurface_sigma_snd K))
theorem definable_exists_2 {Φ : Γ.α → ℂ → Prop} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ c, IsTerm Δ c → DefinableFormula Δ fun b => Φ (σ b) (c b)) : DefinableFormula Γ fun a => ∃ c, Φ a c :=
  symplectic_similitude_restriction (ex K (bounded_doubled_coordinates K) (R := fun a x => Φ a (x ())) (h _ _ (aeval_preserves_congruence K) _ (is_term_of_hypersurface K (differential_lie_comparison_id K) (elliptic_quotient_parameter K (Γ := Γ) (ι := fun _ => Unit)) (i := fun _ => ())
    ⟨fun _ => 0, Primrec.const 0, fun _ => rfl⟩ :)))
    fun _ => ⟨fun ⟨_, k⟩ => ⟨_, k⟩, fun ⟨c, k⟩ => ⟨fun _ => c, k⟩⟩
theorem definable_forall {Φ : Γ.α → ℂ → Prop} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ c, IsTerm Δ c → DefinableFormula Δ fun b => Φ (σ b) (c b)) : DefinableFormula Γ fun a => ∀ c, Φ a c :=
  symplectic_similitude_restriction (o153732 K (definable_exists_2 K (Φ := fun a c => ¬ Φ a c) fun Δ σ m c hc => o153732 K (h Δ σ m c hc))) fun _ => not_exists_not
section
variable [∀ a, Fintype (ι a)] (t : SelfAdjointLieProjection Γ ι)
include t
theorem definable_forall_of_hypersurface_presentations {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ i : ∀ b, ι (σ b), IsHypersurfacePresentation Δ i → DefinableFormula Δ fun b => Φ (σ b) (i b)) : DefinableFormula Γ fun a => ∀ i, Φ a i :=
  (K.derivation_pairing_1.2.2 Γ ι t).1 Φ (h _ _ (m768693 K) _ (hypersurface_sigma_snd K))
theorem definable_exists {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ i : ∀ b, ι (σ b), IsHypersurfacePresentation Δ i → DefinableFormula Δ fun b => Φ (σ b) (i b)) : DefinableFormula Γ fun a => ∃ i, Φ a i :=
  symplectic_similitude_restriction (o153732 K (definable_forall_of_hypersurface_presentations K t (Φ := fun a i => ¬ Φ a i) fun Δ σ m i hi => o153732 K (h Δ σ m i hi))) fun _ => not_forall_not
theorem mem_of_determinant_product_equations {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, complex_coordinate_condition Δ x → DefinableFormula Δ fun b => Φ (σ b) (x b)) : DefinableFormula Γ fun a => ∃ x, Φ a x :=
  ex K t (h _ _ (aeval_preserves_congruence K) _ (elliptic_quotient_parameter K))
theorem definable_forall_complex_coordinates {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, complex_coordinate_condition Δ x → DefinableFormula Δ fun b => Φ (σ b) (x b)) : DefinableFormula Γ fun a => ∀ x, Φ a x :=
  exists_bounded_projective_scaling K t (h _ _ (aeval_preserves_congruence K) _ (elliptic_quotient_parameter K))
theorem is_term_finite_sum {Φ : ∀ a, ι a → ℂ} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ i : ∀ b, ι (σ b), IsHypersurfacePresentation Δ i → IsTerm Δ fun b => Φ (σ b) (i b)) : IsTerm Γ fun a => ∑ i, Φ a i :=
  (K.homogeneous_term_weight.2.2.2 Γ ι t Φ (coordinate_condition_of_terms K h)).1
theorem is_term_prod_1 {Φ : ∀ a, ι a → ℂ} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ i : ∀ b, ι (σ b), IsHypersurfacePresentation Δ i → IsTerm Δ fun b => Φ (σ b) (i b)) : IsTerm Γ fun a => ∏ i, Φ a i :=
  (K.homogeneous_term_weight.2.2.2 Γ ι t Φ (coordinate_condition_of_terms K h)).2.1
theorem coordinate_condition_iterate {φ : ∀ a, (ι a → ℂ) → ι a → ℂ} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, complex_coordinate_condition Δ x → complex_coordinate_condition Δ fun b => φ (σ b) (x b)) (hn : GeometricallyPrimeLinearPresentation Γ n) (hx : complex_coordinate_condition Γ x) :
    complex_coordinate_condition Γ fun a => (φ a)^[n a] (x a) := (K.homogeneous_term_weight.2.2.2 Γ ι t x hx).2.2.2.2.2 φ n (h _ _ (aeval_preserves_congruence K) _ (elliptic_quotient_parameter K)) hn
theorem definable_coordinate_eq_zero (hx : complex_coordinate_condition Γ x) : DefinableFormula Γ fun a => x a = 0 :=
  symplectic_similitude_restriction (definable_forall_of_hypersurface_presentations K t (Φ := fun a i => x a i = 0) fun _ _ m _ hi => (tendsto_padic_of_pow_dvd_sub K (is_term_of_hypersurface K m hx hi) :)) fun _ => ⟨fun h => _root_.funext h, fun h i => congrFun h i⟩
theorem definable_exists_complex_smul {y : ∀ a, ι a → ℂ} (hx : complex_coordinate_condition Γ x) (hy : complex_coordinate_condition Γ y) : DefinableFormula Γ fun a => ∃ c : ℂ, y a = c • x a :=
  symplectic_similitude_restriction (definable_exists_2 K (Φ := fun a c => ∀ i, y a i = c * x a i) fun Δ σ m c hc =>
           definable_forall_of_hypersurface_presentations K (lie_projection_bound_mono K m t) (Φ := fun b i => y (σ b) i = c b * x (σ b) i) fun _ _ m' _ hi =>
             (definable_formula_eq K (is_term_of_hypersurface K m' (valuation_nat_eq_one_of_comap_eq K m hy) hi) (is_term_mul K (coordinate_field_condition_matrix K m' hc) (is_term_of_hypersurface K m' (valuation_nat_eq_one_of_comap_eq K m hx) hi)) :))
    fun _ => exists_congr fun _ => ⟨fun h => _root_.funext h, fun h i => congrFun h i⟩
variable [∀ a, Fintype (κ a)] (t' : SelfAdjointLieProjection Γ κ)
include t'
theorem definable_forall_5 {Φ : ∀ a, (κ a → ι a → ℂ) → Prop} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ x : ∀ b, κ (σ b) → ι (σ b) → ℂ,
    InvolutionPreservingRepresentation Δ x → DefinableFormula Δ fun b => Φ (σ b) (x b)) : DefinableFormula Γ fun a => ∀ x, Φ a x :=
  symplectic_similitude_restriction (definable_forall_complex_coordinates K (self_adjoint_projection_prod K t' t) (Φ := fun a y => Φ a fun j i => y (j, i)) fun Δ σ m y hy => h Δ σ m (fun b j i => y b (j, i)) hy)
    fun _ => ⟨fun H x => H fun p => x p.1 p.2, fun H _ => H _⟩
theorem definable_exists_3 {Φ : ∀ a, (κ a → ι a → ℂ) → Prop} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ x : ∀ b, κ (σ b) → ι (σ b) → ℂ,
    InvolutionPreservingRepresentation Δ x → DefinableFormula Δ fun b => Φ (σ b) (x b)) : DefinableFormula Γ fun a => ∃ x, Φ a x :=
  symplectic_similitude_restriction (o153732 K (definable_forall_5 K t t' (Φ := fun a x => ¬ Φ a x) fun Δ σ m x hx => o153732 K (h Δ σ m x hx))) fun _ => not_forall_not
end
theorem is_term_indexed_product (hn : GeometricallyPrimeLinearPresentation Γ n) (hx : complex_coordinate_condition Γ x) {w : ∀ a, Fin (n a) → ι a} (hw : IsHypersurfacePresentation Γ w) : IsTerm Γ fun a => ∏ i, x a (w a i) :=
  is_term_prod_1 K (self_adjoint_of_geometrically_prime K hn) (Φ := fun a i => x a (w a i)) fun _ _ m _ hi => (is_term_of_hypersurface K m hx (hypersurface_apply K (hypersurface_presentation_reindex K m hw) hi) :)
theorem is_term_sum_of_monomials [∀ a, Fintype (ι a)] (t : SelfAdjointLieProjection Γ ι) (hn : GeometricallyPrimeLinearPresentation Γ n) (hx : complex_coordinate_condition Γ x) {c : ∀ a, (Fin (n a) → ι a) → ℂ} (hc : complex_coordinate_condition Γ c) :
    IsTerm Γ fun a => ∑ w, c a w * ∏ i, x a (w i) :=
  is_term_finite_sum K (self_adjoint_projection_pi K t hn) (Φ := fun a w => c a w * ∏ i, x a (w i)) fun _ _ m _ hw => by
    have h1 := is_term_of_hypersurface K m hc hw
    have h2 := is_term_indexed_product K (mul_le_small_rpow K m hn) (valuation_nat_eq_one_of_comap_eq K m hx) hw
    exact (is_term_mul K h1 h2 :)
theorem coordinate_condition_slice {g : ∀ a, ι a × κ a → ℂ} (v : complex_coordinate_condition Γ g) {i : ∀ a, ι a} (h : IsHypersurfacePresentation Γ i) : complex_coordinate_condition Γ fun a p => g a (i a, p) :=
  coordinate_condition_of_presentation K (x := fun a i p => g a (i, p)) v h
end SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSpecialization_22
