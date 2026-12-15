import P.IsHypersurfacePresentation_M09621
set_option autoImplicit false
noncomputable section
namespace estimate_le_of_index_le.PolynomialMonomial_1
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
end estimate_le_of_index_le.PolynomialMonomial_1
