import P.IsHypersurfacePresentation_M09621
import P.ProjectionEqOfBracketEqZero_M23292

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace estimate_le_of_index_le.FiniteEnumeration_17
open estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.ConvexCoordinateChart.period_endomorphism_algebra

structure K : Prop where
  mor : nested_polynomial_condition
  derivation_pairing_1 : definable_formula_closure_condition
  prime_power_move_estimate : polynomial_support_condition_2
  num : finite_fiber_closure
abbrev U (Γ : BoundedCoefficientFamily) : BoundedCoefficientFamily := Γ.valuation_nat_eq_one_of_comap_eq fun _ => Unit
abbrev N (Γ : BoundedCoefficientFamily) : BoundedCoefficientFamily := Γ.reindex_sigma_of_admissible fun _ => ℕ
variable {Γ Δ Θ : BoundedCoefficientFamily} {σ : Δ.α → Γ.α} {ι κ : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] [∀ a, period_endomorphism_algebra (κ a)] {P Q : Γ.α → Prop} {F G H : Γ.α → ℂ}
theorem symplectic_similitude_restriction (h : DefinableFormula Γ P) (e : ∀ a, Q a ↔ P a) : DefinableFormula Γ Q := h.imp fun _ h => ⟨h.1, fun a => (e a).trans (h.2 a)⟩
theorem matrix_reduction_of_auxiliary_bounds (h : IsTerm Γ F) (e : ∀ a, G a = F a) : IsTerm Γ G := by rw [show G = F from funext e]; exact h
theorem special_linear_family_bound {v : ∀ a, ι a} (h : IsHypersurfacePresentation Γ v) (v' : ∀ a, κ a) {g : ℕ → ℕ} (hg : Primrec g) (e : ∀ a, cd (v' a) = g (cd (v a))) : IsHypersurfacePresentation Γ v' := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨fun n => g (f n), hg.comp h1, fun a => (e a).trans (congrArg g (h2 a))⟩
theorem adjoin_right_coordinate_eq_one (v : ∀ a, ι a) (e : ∀ a, cd (v a) = 0) : IsHypersurfacePresentation Γ v := ⟨fun _ => 0, .const 0, e⟩
theorem chain_of_injective_reindexing (hL : Δ.L = Γ.L) (h : DefinableFormula Γ P) {g : ℕ → ℕ} (hg : Primrec g) :
    ∃ R, DefinableFormula Δ R ∧ ∀ a b, g (Δ.enc b) = Γ.enc a → Δ.arr b = Γ.arr a → (P a ↔ R b) := by
  obtain ⟨P', h1, h2⟩ := h
  refine ⟨fun b => P' (g (Δ.enc b)) (Δ.arr b), ⟨fun k t => P' (g k) t, ?_, fun _ => Iff.rfl⟩, fun a b e1 e2 => by simp only [h2, e1, e2]⟩
  rw [hL]
  exact Γ.L.exists_polynomial_lift_with_support P' g (fun _ n => n) h1 hg Primrec₂.right
theorem interleave_even_1 (t u : ℕ → ℂ) (n : ℕ) : exists_iterate_close_to_constant t u (2 * n) = t n := by simp [exists_iterate_close_to_constant]
theorem interleave_odd (t u : ℕ → ℂ) (n : ℕ) : exists_iterate_close_to_constant t u (2 * n + 1) = u n := by
  have : (2 * n + 1) / 2 = n := by omega
  simp [exists_iterate_close_to_constant, this]
theorem exists_separating_vanishing_polynomial (z : Unit → ℂ) : Function.extend cd z 0 0 = z () := (inj (T := Unit)).extend_apply z 0 ()
theorem definable_exists_bounded_degree (z : Unit → ℂ) : Function.extend cd z 0 1 = 0 := Function.extend_apply' _ _ _ fun ⟨_, h⟩ => Nat.zero_ne_one h

namespace K
variable (k : K)
include k
theorem mid (Γ : BoundedCoefficientFamily) : DifferentialLieComparison Γ Γ id := (k.mor Γ fun _ => Unit).1
theorem homogeneous_relation_matrix (Γ : BoundedCoefficientFamily) (ι : Γ.α → Type) [∀ a, period_endomorphism_algebra (ι a)] : DifferentialLieComparison Γ (Γ.reindex_sigma_of_admissible ι) Sigma.fst := (k.mor Γ ι).2.1
theorem aeval_preserves_congruence (Γ : BoundedCoefficientFamily) (ι : Γ.α → Type) [∀ a, period_endomorphism_algebra (ι a)] : DifferentialLieComparison Γ (Γ.valuation_nat_eq_one_of_comap_eq ι) Sigma.fst := (k.mor Γ ι).2.2.1
theorem exists_bounded_conjugate_cocharacter (Γ : BoundedCoefficientFamily) : DifferentialLieComparison Γ (U Γ) Sigma.fst := k.aeval_preserves_congruence Γ _
theorem derivative_transformed_section (Γ : BoundedCoefficientFamily) (ι : Γ.α → Type) [∀ a, period_endomorphism_algebra (ι a)] : IsHypersurfacePresentation (Γ.reindex_sigma_of_admissible ι) fun z => z.2 := (k.mor Γ ι).2.2.2.1
theorem abs_sum_le_of_forall_le (Γ : BoundedCoefficientFamily) (ι : Γ.α → Type) [∀ a, period_endomorphism_algebra (ι a)] : complex_coordinate_condition (Γ.valuation_nat_eq_one_of_comap_eq ι) fun z => z.2 := (k.mor Γ ι).2.2.2.2.1
theorem com_124 (h : DifferentialLieComparison Γ Δ σ) {τ : Θ.α → Δ.α} (h' : DifferentialLieComparison Δ Θ τ) : DifferentialLieComparison Γ Θ fun c => σ (τ c) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).1 Θ τ h'
theorem exists_map_of_cone_preserving (ι : Γ.α → Type) [∀ a, period_endomorphism_algebra (ι a)] (h : DifferentialLieComparison Γ Δ σ) {v : ∀ b, ι (σ b)} (wed_100 : IsHypersurfacePresentation Δ v) : DifferentialLieComparison (Γ.reindex_sigma_of_admissible ι) Δ fun b => ⟨σ b, v b⟩ :=
  ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.1 v wed_100
theorem scaled_det_eq_of_mem_span (ι : Γ.α → Type) [∀ a, period_endomorphism_algebra (ι a)] (h : DifferentialLieComparison Γ Δ σ) : DifferentialLieComparison (Γ.valuation_nat_eq_one_of_comap_eq ι) (Δ.valuation_nat_eq_one_of_comap_eq fun b => ι (σ b)) fun z => ⟨σ z.1, z.2⟩ :=
  ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.1
theorem definable_of_prime_presentations (h : DifferentialLieComparison Γ Δ σ) (hP : DefinableFormula Γ P) : DefinableFormula Δ fun b => P (σ b) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).2.2.2.1 P hP
theorem coordinate_field_condition_matrix (h : DifferentialLieComparison Γ Δ σ) (hF : IsTerm Γ F) : IsTerm Δ fun b => F (σ b) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).2.2.2.2.1 F hF
theorem lie_projection_bound_mono (h : DifferentialLieComparison Γ Δ σ) (t : SelfAdjointLieProjection Γ ι) : SelfAdjointLieProjection Δ fun b => ι (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.1 t
theorem det_eq_vandermonde_sum (h : DifferentialLieComparison Γ Δ σ) {v : ∀ a, ι a} (wed_100 : IsHypersurfacePresentation Γ v) : IsHypersurfacePresentation Δ fun b => v (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.2.1 v wed_100
theorem differential_lie_comparison_sigma (h : DifferentialLieComparison Γ Δ σ) (μ : Δ.α → Type) [∀ a, period_endomorphism_algebra (μ a)] : DifferentialLieComparison Γ (Δ.reindex_sigma_of_admissible μ) fun z => σ z.1 := (k.com_124 h (k.homogeneous_relation_matrix Δ μ) :)
theorem stable_under_fiber_extension (h : DifferentialLieComparison Γ Δ σ) (μ : Δ.α → Type) [∀ a, period_endomorphism_algebra (μ a)] : DifferentialLieComparison Γ (Δ.valuation_nat_eq_one_of_comap_eq μ) fun z => σ z.1 := (k.com_124 h (k.aeval_preserves_congruence Δ μ) :)
theorem is_term_eval_section {X : (Γ.reindex_sigma_of_admissible ι).α → ℂ} (hx : IsTerm (Γ.reindex_sigma_of_admissible ι) X) (h : DifferentialLieComparison Γ Δ σ) {v : ∀ b, ι (σ b)} (wed_100 : IsHypersurfacePresentation Δ v) : IsTerm Δ fun b => X ⟨σ b, v b⟩ :=
  (k.coordinate_field_condition_matrix (k.exists_map_of_cone_preserving ι h wed_100) hx :)
theorem homogeneous_eval_ne_zero_and_place {X : (Γ.reindex_sigma_of_admissible ι).α → ℂ} (hx : IsTerm (Γ.reindex_sigma_of_admissible ι) X) (h : DifferentialLieComparison Γ Δ σ) : IsTerm (Δ.reindex_sigma_of_admissible fun b => ι (σ b)) fun z => X ⟨σ z.1, z.2⟩ :=
  (k.is_term_eval_section hx (k.differential_lie_comparison_sigma h fun b => ι (σ b)) (k.derivative_transformed_section Δ fun b => ι (σ b)) :)
theorem prime_power_window_not (h : DefinableFormula Γ P) : DefinableFormula Γ fun a => ¬ P a := (k.derivation_pairing_1.1 Γ P P h).1
theorem eve_100 (h : DefinableFormula Γ P) (h' : DefinableFormula Γ Q) : DefinableFormula Γ fun a => P a ∧ Q a := (k.derivation_pairing_1.1 Γ P Q h).2 h'
theorem projective_point_condition_mono (h : DefinableFormula Γ P) (h' : DefinableFormula Γ Q) : DefinableFormula Γ fun a => P a → Q a := symplectic_similitude_restriction (k.prime_power_window_not (k.eve_100 h (k.prime_power_window_not h'))) fun _ => by tauto
theorem adjoint_rationality_of_fixed_field {R : Γ.α → Prop} (h : DefinableFormula Γ P) (h' : DefinableFormula Γ Q) (h'' : DefinableFormula Γ R) : DefinableFormula Γ fun a => (P a → Q a) ∧ (¬ P a → R a) :=
  (k.eve_100 (k.projective_point_condition_mono h h') (k.projective_point_condition_mono (k.prime_power_window_not h) h'') :)
theorem thi_100 (h : IntegralFieldRealization Γ P) : DefinableFormula Γ P := k.derivation_pairing_1.2.1 Γ P h
theorem local_condition_of_not_dvd (Γ : BoundedCoefficientFamily) : SelfAdjointLieProjection Γ fun _ => Unit := (k.prime_power_move_estimate Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem aeval_mem_span_of_quotient_span {n : Γ.α → ℕ} (hn : GeometricallyPrimeLinearPresentation Γ n) : SelfAdjointLieProjection Γ fun a => Fin (n a) := (k.prime_power_move_estimate Γ (fun _ => Unit) (fun _ => Unit) n).2.1 hn
theorem sum_vanishes_iff_on_uniqueness_sets (t : SelfAdjointLieProjection Γ ι) (t' : SelfAdjointLieProjection Γ κ) : SelfAdjointLieProjection Γ fun a => ι a × κ a := (((k.prime_power_move_estimate Γ ι κ fun _ => 0).2.2.1 t).2.2 t').1
theorem exi_114 {v : ∀ a, ι a} {w : ∀ a, κ a} (wed_100 : IsHypersurfacePresentation Γ v) (hw : IsHypersurfacePresentation Γ w) : IsHypersurfacePresentation Γ fun a => (v a, w a) :=
  ((k.prime_power_move_estimate Γ ι κ fun _ => 0).2.2.2.2.1 fun a => (v a, w a)).2 ⟨wed_100, hw⟩
theorem valuation_unit_criterion {v : ∀ a, ι a × κ a} (wed_100 : IsHypersurfacePresentation Γ v) : (IsHypersurfacePresentation Γ fun a => (v a).1) ∧ IsHypersurfacePresentation Γ fun a => (v a).2 := ((k.prime_power_move_estimate Γ ι κ fun _ => 0).2.2.2.2.1 v).1 wed_100
theorem derivation_eighth_power_sum {v w : ∀ a, ι a} (wed_100 : IsHypersurfacePresentation Γ v) (hw : IsHypersurfacePresentation Γ w) : DefinableFormula Γ fun a => v a = w a :=
  k.thi_100 (((k.prime_power_move_estimate Γ ι ι fun _ => 0).2.2.2.2.2.2.1 v wed_100).2.2.2.1 w hw)
section
variable [∀ a, Fintype (ι a)] (t : SelfAdjointLieProjection Γ ι)
include t
theorem definable_forall_of_hypersurface_presentations {R : (Γ.reindex_sigma_of_admissible ι).α → Prop} (h : DefinableFormula (Γ.reindex_sigma_of_admissible ι) R) : DefinableFormula Γ fun a => ∀ i, R ⟨a, i⟩ := (k.derivation_pairing_1.2.2 Γ ι t).1 (fun a i => R ⟨a, i⟩) h
theorem definable_forall_complex_coordinates {R : (Γ.valuation_nat_eq_one_of_comap_eq ι).α → Prop} (h : DefinableFormula (Γ.valuation_nat_eq_one_of_comap_eq ι) R) : DefinableFormula Γ fun a => ∀ x, R ⟨a, x⟩ := ((k.derivation_pairing_1.2.2 Γ ι t).2 (fun a x => R ⟨a, x⟩) h).1
theorem fg_adjoin_and_is_transcendence_basis {R : (Γ.valuation_nat_eq_one_of_comap_eq ι).α → Prop} (h : DefinableFormula (Γ.valuation_nat_eq_one_of_comap_eq ι) R) {X : (Γ.reindex_sigma_of_admissible ι).α → ℂ} (hx : IsTerm (Γ.reindex_sigma_of_admissible ι) X) : DefinableFormula Γ fun a => R ⟨a, fun i => X ⟨a, i⟩⟩ :=
  ((k.derivation_pairing_1.2.2 Γ ι t).2 (fun a x => R ⟨a, x⟩) h).2 (fun a i => X ⟨a, i⟩) hx
end
theorem closed_of_homogeneous_reparametrization {R : (U Γ).α → Prop} (h : DefinableFormula (U Γ) R) (hF : IsTerm Γ F) : DefinableFormula Γ fun a => R ⟨a, fun _ => F a⟩ :=
  (k.fg_adjoin_and_is_transcendence_basis (k.local_condition_of_not_dvd Γ) h (k.coordinate_field_condition_matrix (k.homogeneous_relation_matrix Γ fun _ => Unit) hF) :)
theorem exists_complex_lattice_realization (Γ : BoundedCoefficientFamily) : IsTerm (U Γ) fun z => z.2 () :=
  (k.is_term_eval_section (k.abs_sum_le_of_forall_le Γ fun _ => Unit) (k.mid (U Γ)) (adjoin_right_coordinate_eq_one (Γ := U Γ) (ι := fun _ => Unit) (fun _ => ()) fun _ => rfl) :)
theorem exists_nonarchimedean_approximation (h : IsTerm Γ F) : IsTerm (U Γ) fun z => F z.1 := (k.coordinate_field_condition_matrix (k.exists_bounded_conjugate_cocharacter Γ) h :)
theorem eq (hF : IsTerm Γ F) (hG : IsTerm Γ G) : DefinableFormula Γ fun a => F a = G a := (k.closed_of_homogeneous_reparametrization (R := fun z => z.2 () = G z.1) hG hF :)
theorem term_sigma_substitution [∀ a, Fintype (ι a)] (t : SelfAdjointLieProjection Γ ι) {E : (Γ.valuation_nat_eq_one_of_comap_eq ι).α → ℂ} (hE : IsTerm (Γ.valuation_nat_eq_one_of_comap_eq ι) E) {X : (Γ.reindex_sigma_of_admissible ι).α → ℂ} (hx : IsTerm (Γ.reindex_sigma_of_admissible ι) X) :
    IsTerm Γ fun a => E ⟨a, fun i => X ⟨a, i⟩⟩ :=
  (k.fg_adjoin_and_is_transcendence_basis (k.lie_projection_bound_mono (k.exists_bounded_conjugate_cocharacter Γ) t) (k.eq (k.coordinate_field_condition_matrix (k.aeval_preserves_congruence (U Γ) fun z => ι z.1) (k.exists_complex_lattice_realization Γ)) (k.coordinate_field_condition_matrix (k.scaled_det_eq_of_mem_span ι (k.exists_bounded_conjugate_cocharacter Γ)) hE)) (k.homogeneous_eval_ne_zero_and_place hx (k.exists_bounded_conjugate_cocharacter Γ)) :)
theorem reindexed_term_comparison (κ : Γ.α → Type) [∀ a, period_endomorphism_algebra (κ a)] [∀ a, Fintype (ι a)] (t : SelfAdjointLieProjection Γ ι) {φ : ((Γ.valuation_nat_eq_one_of_comap_eq ι).reindex_sigma_of_admissible fun z => κ z.1).α → ℂ}
    (hφ : IsTerm ((Γ.valuation_nat_eq_one_of_comap_eq ι).reindex_sigma_of_admissible fun z => κ z.1) φ) (h : DifferentialLieComparison Γ Δ σ) {Y : (Δ.reindex_sigma_of_admissible fun b => ι (σ b)).α → ℂ} (hY : IsTerm (Δ.reindex_sigma_of_admissible fun b => ι (σ b)) Y)
    {i : ∀ b, κ (σ b)} (hi : IsHypersurfacePresentation Δ i) : IsTerm Δ fun b => φ ⟨⟨σ b, fun l => Y ⟨b, l⟩⟩, i b⟩ :=
  (k.term_sigma_substitution (k.lie_projection_bound_mono h t) (k.is_term_eval_section hφ (k.scaled_det_eq_of_mem_span ι h) (k.det_eq_vandermonde_sum (k.aeval_preserves_congruence Δ fun b => ι (σ b)) hi)) hY :)
end K
end estimate_le_of_index_le.FiniteEnumeration_17
