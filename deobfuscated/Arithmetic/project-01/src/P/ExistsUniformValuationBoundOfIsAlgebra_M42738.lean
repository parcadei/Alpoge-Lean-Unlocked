import P.AffineRelationSystem_M41489
import P.HomogeneousEliminationData_M87227
import P.ExistsBoundedAnnihilatorOfAeval_M30739
import P.TransferDefinableIffFromDistinguishedM_M01897
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.PolynomialSpan_3
end ValuedPolynomialAlgebra.PolynomialSpan_3
namespace AlgebraicCoordinates.PolynomialSpan_3
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.PolynomialSpan_3
variable [lie_coordinate_transform]
open MvPolynomial AlgebraicCoordinates.M ArithmeticPolynomials_5
open ArithmeticPolynomials_5.C (exists_homogeneous_of_bounded_polynomial expression_bound_condition field_predicate PadicComplexValuation)
open ArithmeticPolynomials_5.C.PolynomialCoefficients_5 (exi_101 transfer_definable_iff_from_distinguished_model)
open Fintype (card)
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images
variable {α γ τ τ' : Type} {B a j k κ : ℕ} {p q : C.OrthogonalTripotentDecomposition α τ}

theorem bind_constants_eq_eval {Ω : Type} [Field Ω] (x : τ → Ω) (P : MvPolynomial τ Ω) : bind₁ (fun t => (C (x t) : MvPolynomial Empty Ω)) P = C (eval x P) := by
  induction P using MvPolynomial.induction_on <;> simp [*]
theorem derivation_eq_on_transcendence_basis (h : PadicComplexValuation a p) (w : τ → α) : expression_bound_condition (a * (1 + 2)) fun Ω _ c => eval (c ∘ w) (p Ω c) = 0 :=
  transfer_definable_iff_from_distinguished_model.iff (fun Ω _ c => by rw [bind_constants_eq_eval, C_eq_zero]; rfl) (transfer_definable_iff_from_distinguished_model.zero (exi_101.bind h fun t => exi_101.par (τ := Empty) (w t)))
theorem exi_145 (h : PadicComplexValuation a p) (w : τ → α) : expression_bound_condition (a * (1 + 2) + card Empty + 2) fun Ω _ c => eval (c ∘ w) (p Ω c) ≠ 0 :=
  transfer_definable_iff_from_distinguished_model.iff (fun Ω _ c => by simp only [bind_constants_eq_eval, eval_C, exists_const]; rfl) (transfer_definable_iff_from_distinguished_model.ne (exi_101.bind h fun t => exi_101.par (τ := Empty) (w t)))
theorem inv_product_pos_and_le_inv_mul_pow {Ω : Type} [Field Ω] [IsAlgClosed Ω] {χ R : MvPolynomial (Fin κ) Ω} (h : ¬ ∃ w, eval w χ = 0 ∧ eval w R ≠ 0) :
    R ∈ (Ideal.span {χ}).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := Ω), mem_vanishingIdeal_iff]
  exact fun x m => by_contra fun n => h ⟨x, m χ (Ideal.mem_span_singleton_self χ), n⟩
theorem exists_monic_division_degree_bound {Ω : Type} [Field Ω] [IsAlgClosed Ω] {χ R : MvPolynomial (Fin κ) Ω} (i : Irreducible χ) :
    χ ∣ R ↔ ¬ ∃ w, eval w χ = 0 ∧ eval w R ≠ 0 :=
  ⟨fun ⟨s, e⟩ ⟨w, u, v⟩ => v (by rw [e, map_mul, u, zero_mul]), fun h => Ideal.mem_span_singleton.1
    (((Ideal.span_singleton_prime i.ne_zero).2 i.prime).radical ▸ inv_product_pos_and_le_inv_mul_pow h)⟩
theorem exists_fixed_tripotent_of_idempotent {Ω : Type} [Field Ω] [IsAlgClosed Ω] {χ : MvPolynomial (Fin κ) Ω} : ¬ IsUnit χ ↔ ∃ w, eval w χ = 0 :=
  ⟨fun n => by_contra fun h => n (Ideal.span_singleton_eq_top.1 (Ideal.radical_eq_top.1 ((Ideal.eq_top_iff_one _).2
    (inv_product_pos_and_le_inv_mul_pow fun ⟨w, u, _⟩ => h ⟨w, u⟩)))), fun ⟨w, u⟩ h => (h.map (eval w)).ne_zero u⟩

def Q (a : ℕ) (p : C.OrthogonalTripotentDecomposition α τ) : Prop := ∀ (γ : Type) (ι : α → γ), PadicComplexValuation a fun Ω _ c => p Ω (c ∘ ι)
theorem field_range_le_of_ratios_generate [Fintype τ] (l : card τ + 2 ≤ a) (h : Q a p) (h' : Q a q) :
    expression_bound_condition (20 * a) fun Ω _ c => ∃ w, eval w (p Ω c) = 0 ∧ eval w (q Ω c) ≠ 0 :=
  have := transfer_definable_iff_from_distinguished_model.ex (transfer_definable_iff_from_distinguished_model.and (derivation_eq_on_transcendence_basis (h (α ⊕ τ) .inl) .inr) (exi_145 (h' (α ⊕ τ) .inl) .inr))
  transfer_definable_iff_from_distinguished_model.mono (by simp only [Fintype.card_empty]; omega) (transfer_definable_iff_from_distinguished_model.iff (fun _ _ _ => exists_congr fun _ => Iff.rfl) this)
theorem factorial_mem_prime_of_log_norm_bound [Fintype τ] [Fintype γ] {r : C.OrthogonalTripotentDecomposition γ τ} (l : card τ + 2 ≤ a) (l' : card γ ≤ a) (h : Q a p) (U : Q a r) :
    expression_bound_condition (20 * a) fun Ω _ c => ∃ u v, p Ω c = r Ω u * r Ω v ∧ (∃ w, eval w (r Ω u) = 0) ∧ ∃ w, eval w (r Ω v) = 0 :=
  have U := U (α ⊕ (γ ⊕ γ) ⊕ τ ⊕ τ)
  have := transfer_definable_iff_from_distinguished_model.ex (transfer_definable_iff_from_distinguished_model.and (transfer_definable_iff_from_distinguished_model.zero (exi_101.sub (exi_101.mono (a.le_add_left a) (h _ .inl)) (exi_101.mul (U fun i => .inr (.inl (.inl i)))
    (U fun i => .inr (.inl (.inr i)))))) (transfer_definable_iff_from_distinguished_model.and (derivation_eq_on_transcendence_basis (U fun i => .inr (.inl (.inl i))) fun i => .inr (.inr (.inl i)))
    (derivation_eq_on_transcendence_basis (U fun i => .inr (.inl (.inr i))) fun i => .inr (.inr (.inr i)))))
  transfer_definable_iff_from_distinguished_model.mono (by simp only [Fintype.card_sum]; omega) (transfer_definable_iff_from_distinguished_model.iff (fun _ _ _ => ⟨fun ⟨_, e, x, y⟩ => ⟨_, _, sub_eq_zero.1 e, ⟨_, x⟩, _, y⟩,
    fun ⟨u, v, e, ⟨w, x⟩, w', y⟩ => ⟨Sum.elim (Sum.elim u v) (Sum.elim w w'), sub_eq_zero.2 e, x, y⟩⟩) this)
def G (B k : ℕ) (p : C.OrthogonalTripotentDecomposition α τ) : Prop := 4 ≤ B → Q (B ^ k) p
theorem exists_uniform_valuation_bound_of_is_algebraic (h : 4 ≤ B) (j k : ℕ) : B ^ j + B ^ k + 2 ≤ B ^ (j + k + 1) ∧ B ^ j * (B ^ k + 2) ≤ B ^ (j + k + 1) := by
  have u := Nat.one_le_pow j B (by omega)
  have v := Nat.one_le_pow k B (by omega)
  have w := Nat.mul_le_mul_left (B ^ j * B ^ k) h
  rw [pow_succ, pow_add]
  exact ⟨by nlinarith, by nlinarith⟩
theorem up (h : G B j p) (l : j ≤ k := by decide) : G B k p := fun b γ ι => exi_101.mono (Nat.pow_le_pow_right (by omega) l) (h b γ ι)
theorem exists_complex_lattice_realization (t : τ) : G (α := α) B 0 fun _ _ _ => X t := fun _ _ _ => exi_101.var t
theorem exists_bounded_integral_realization (i : α) : G (τ := τ) B 0 fun _ _ c => C (c i) := fun _ _ ι => exi_101.par (ι i)
theorem tendsto_of_flat_valuation_transfer : G (α := α) (τ := τ) B 0 fun _ _ _ => 1 := fun _ _ _ => exi_101.mono zero_le_one exi_101.one
theorem mul (h : G B j p) (h' : G B k q) : G B (j + k + 1) fun Ω _ c => p Ω c * q Ω c := fun b γ ι =>
  exi_101.mono (le_trans (by omega) (exists_uniform_valuation_bound_of_is_algebraic b j k).1) (exi_101.mul (h b γ ι) (h' b γ ι))
theorem fg_adjoin_and_is_transcendence_basis (h : G B j p) (h' : G B k q) : G B (j + k + 1) fun Ω _ c => p Ω c - q Ω c := fun b γ ι =>
  exi_101.mono (le_trans (by omega) (exists_uniform_valuation_bound_of_is_algebraic b j k).1) (exi_101.sub (exi_101.mono (Nat.le_add_right _ (B ^ k)) (h b γ ι)) (exi_101.mono (Nat.le_add_left _ _) (h' b γ ι)))
theorem pol_100 {r : Fin a → C.OrthogonalTripotentDecomposition α τ} (l : a ≤ B) (h : ∀ i, G B k (r i)) : G B (k + 1 + 1) fun Ω _ c => ∑ i, r i Ω c := fun b γ ι =>
  exi_101.mono (le_trans (by rw [Fintype.card_fin, pow_one]; omega) (exists_uniform_valuation_bound_of_is_algebraic b k 1).1) (exi_101.sum fun i => h i b γ ι)
theorem is_homogeneous_bind_bihomogeneous {r : τ → C.OrthogonalTripotentDecomposition α τ'} (h : G B j p) (h' : ∀ t, G B k (r t)) :
    G B (j + k + 1) fun Ω _ c => bind₁ (fun t => r t Ω c) (p Ω c) := fun b γ ι => exi_101.mono (exists_uniform_valuation_bound_of_is_algebraic b j k).2 (exi_101.bind (h b γ ι) fun t => h' t b γ ι)
theorem exists_valuation_comparison_family {N e : ℕ} (l : (e + 2) ^ (N + 2) ≤ B) (i : determinant_product_equations N e → α) : G B 1 fun _ _ c => exists_homogeneous_of_bounded_polynomial (c ∘ i) := fun _ _ ι =>
  exi_101.mono (l.trans (pow_one B).ge) (exi_101.exists_homogeneous_of_bounded_polynomial (ι ∘ i))
theorem det_preserves_growth {p : C.OrthogonalTripotentDecomposition α (Fin (κ + 1 + 1))} (h : G B k p) : G B (k + 0 + 1) fun Ω _ c => is_homogeneous_det_1 (p Ω c) :=
  is_homogeneous_bind_bihomogeneous (k := 0) (r := fun t Ω _ _ => (Fin.cons 1 X : Fin (κ + 1 + 1) → MvPolynomial (Fin (κ + 1)) Ω) t) h (Fin.cases tendsto_of_flat_valuation_transfer fun t => exists_complex_lattice_realization t)
theorem configuration_condition_lift {M δ : ℕ} (σ : HomogeneousMonomialCircuit M κ δ) (l : M + 1 ≤ B) {p : C.OrthogonalTripotentDecomposition (Fin σ.s) (Fin (κ + 1 + 1))} (h : G B k p) :
    G B (k + 3 + 1) fun Ω _ c => σ.π c (p Ω c) :=
  is_homogeneous_bind_bihomogeneous (r := fun t Ω _ c => (Fin.cons (X (σ.e 0)) (Fin.cons (∑ i, C (c (σ.n i)) * X i) fun j => X (σ.e j.succ)) :
    Fin (κ + 1 + 1) → MvPolynomial (Fin (M + 1)) Ω) t) h
    (Fin.cases (up (exists_complex_lattice_realization _)) (Fin.cases (pol_100 l fun i => mul (exists_bounded_integral_realization (σ.n i)) (exists_complex_lattice_realization i)) fun _ => up (exists_complex_lattice_realization _)))

theorem field_condition_of_dehomogenization_1 (analytic_pullback_of_unit_mul : polynomial_method_condition_1) (fr : dehomogenization_coeff_spec_1) : polynomial_extension_condition_33 := by
  intro M κ δ σ K F _ _ _ _ _ _ g β b le ty hy
  have km : κ + 1 ≤ M + 1 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding σ.e
  unfold HomogeneousMonomialCircuit.Le at le
  have sz : ∀ e N, e ≤ g → N ≤ g + 1 → (e + 2) ^ (N + 2) ≤ T 2 g := fun e N u v =>
    flat_local_transfer_1 2 0 ((Le.measure_singleton_eq_zero (le_trans (by omega) (term_le_fibre_bound 0 _))).pow (Le.measure_singleton_eq_zero (le_trans (by omega) (term_le_fibre_bound 0 _))))
  have tr : ∀ {a} {P : field_predicate (Fin σ.s)}, expression_bound_condition a P → a ≤ 20 * T 2 g ^ 59 → (P K β ↔ P F b) := fun d l =>
    analytic_pullback_of_unit_mul _ K F _ β b _ ⟨ty.1, fun R r => have e := growth_comp_le (j := 8) (l.trans (flat_local_transfer_1 (n := 11) 3 2 ((Le.exists_exponential_counting_parameters (a := 20)).mul ((Le.measure_singleton_eq_zero le_rfl).pow Le.exists_exponential_counting_parameters))))
      ty.2 R ⟨r.1.trans e, r.2.trans (Nat.pow_le_pow_right two_pos e)⟩⟩ d
  have chart_repr_eventually_eq_comp : g + 65536 ≤ T 2 g := term_le_fibre_bound 2 _
  generalize T 2 g = B at sz tr chart_repr_eventually_eq_comp
  have coordinate_norm_bound_1 : 4 ≤ B := by omega
  have Z : B ≤ B ^ 59 := Nat.le_self_pow (by omega) B
  have cf : card (Fin (κ + 1)) + 2 ≤ B ^ 59 := le_trans (by rw [Fintype.card_fin]; clear Z; omega) Z
  have determinant_product_equations_of_fintype : B ^ 59 ≤ 20 * B ^ 59 := Nat.le_mul_of_pos_left _ (by decide)
  have sd := sz σ.d (κ + 1) (by omega) (by omega)
  have H := exists_valuation_comparison_family sd σ.h
  have A := fun i => exists_valuation_comparison_family sd (σ.a i)
  have Φ := fun i => exists_valuation_comparison_family (sz δ M (by omega) (by omega)) (σ.f i)
  have χ := up (k := 59) (det_preserves_growth H) (by decide) coordinate_norm_bound_1
  have nd : ∀ {R : C.OrthogonalTripotentDecomposition (Fin σ.s) (Fin (κ + 1))}, G B 59 R → ((∃ w, eval w (is_homogeneous_det_1 (σ.H β)) = 0 ∧ eval w (R K β) ≠ 0) ↔
      ∃ w, eval w (is_homogeneous_det_1 (σ.H b)) = 0 ∧ eval w (R F b) ≠ 0) := fun h =>
    have := tr (field_range_le_of_ratios_generate cf χ (h coordinate_norm_bound_1)) le_rfl; this
  have minimal_relation_of_independent_eval : Irreducible (is_homogeneous_det_1 (σ.H β)) := by
    have z := mt (tr (transfer_definable_iff_from_distinguished_model.zero (χ _ id)) determinant_product_equations_of_fintype).1 hy.minimal_relation_of_independent_eval.ne_zero
    refine ⟨exists_fixed_tripotent_of_idempotent.2 (((nd (up tendsto_of_flat_valuation_transfer)).2 ((exists_fixed_tripotent_of_idempotent.1 hy.minimal_relation_of_independent_eval.1).imp fun w h => ⟨h, by simp⟩)).imp fun w h => h.1), fun u v e => by_contra fun n => ?_⟩
    have dg := ((fr K κ σ.d).2.2.2 (β ∘ σ.h)).1
    obtain ⟨u, rfl⟩ := (fr K κ σ.d).2.2.1 u ((totalDegree_le_of_dvd_of_isDomain ⟨v, e⟩ z).trans dg)
    obtain ⟨v, rfl⟩ := (fr K κ σ.d).2.2.1 v ((totalDegree_le_of_dvd_of_isDomain ⟨_, e.trans (mul_comm _ _)⟩ z).trans dg)
    have c : (σ.d + 1) ^ (κ + 1 + 1) ≤ B := ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans sd
    obtain ⟨x, y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := (tr (factorial_mem_prime_of_log_norm_bound cf (le_trans (by simpa only [Fintype.card_fun, Fintype.card_fin] using c) Z) χ
      (up (k := 59) (det_preserves_growth (exists_valuation_comparison_family sd id)) (by decide) coordinate_norm_bound_1)) le_rfl).1 ⟨u, v, e, exists_fixed_tripotent_of_idempotent.1 (not_or.1 n).1, exists_fixed_tripotent_of_idempotent.1 (not_or.1 n).2⟩
    exact (hy.minimal_relation_of_independent_eval.isUnit_or_isUnit mixed_anticommutator_eq_scaled_delta).elim (exists_fixed_tripotent_of_idempotent.2 y2) (exists_fixed_tripotent_of_idempotent.2 h_le_4472)
  have exists_continuous_polynomial_divided_difference : ∀ {R : C.OrthogonalTripotentDecomposition (Fin σ.s) (Fin (κ + 1))}, G B 59 R → (is_homogeneous_det_1 (σ.H β) ∣ R K β ↔ is_homogeneous_det_1 (σ.H b) ∣ R F b) := fun h =>
    (exists_monic_division_degree_bound minimal_relation_of_independent_eval).trans ((not_congr (nd h)).trans (exists_monic_division_degree_bound hy.minimal_relation_of_independent_eval).symm)
  have mul_idempotent_both : ∀ {R : C.OrthogonalTripotentDecomposition (Fin σ.s) (Fin (M + 1))}, G B 50 R → (σ.point_lies_in_open β (R K β) ↔ σ.point_lies_in_open b (R F b)) := fun h =>
    exists_continuous_polynomial_divided_difference (up (is_homogeneous_bind_bihomogeneous h fun i => det_preserves_growth (A i)))
  have π := fun i => configuration_condition_lift σ (by omega) (A i)
  have o : β (σ.h σ.μ) = 1 := by
    simpa [sub_eq_zero, hy.one] using tr (derivation_eq_on_transcendence_basis (τ := Empty) (exi_101.sub (exi_101.par (σ.h σ.μ)) (exi_101.mono zero_le_one exi_101.one)) Empty.elim)
      (le_trans (le_trans (by decide) ((Nat.le_add_left 65536 g).trans chart_repr_eventually_eq_comp)) (Z.trans determinant_product_equations_of_fintype))
  have tripotent_period_estimate : ∀ i : Fin (M + 1), G (α := Fin σ.s) B 1 fun _ _ _ => X i ^ (σ.t + δ) := fun i _ _ _ =>
    exi_101.mono (by rw [pow_one]; omega) (exi_101.pow _ (exi_101.var i))
  exact ⟨o, minimal_relation_of_independent_eval, mt (mul_idempotent_both (up (exists_complex_lattice_realization _))).1 hy.del, fun j => (exists_continuous_polynomial_divided_difference (up (fg_adjoin_and_is_transcendence_basis (det_preserves_growth (A _)) (mul (det_preserves_growth (A _)) (exists_complex_lattice_realization _))))).2 (hy.scalar_tower_polynomial_comparison j),
    (mul_idempotent_both (up (is_homogeneous_bind_bihomogeneous (configuration_condition_lift σ (by omega) H) Φ))).2 hy.on, fun i => (mul_idempotent_both (up (is_homogeneous_bind_bihomogeneous (fg_adjoin_and_is_transcendence_basis (mul (π i) (exists_complex_lattice_realization _)) (mul (π _) (exists_complex_lattice_realization i))) Φ))).2 (hy.eq i),
    mt (mul_idempotent_both (up (is_homogeneous_bind_bihomogeneous (mul (exists_complex_lattice_realization _) (π _)) Φ))).1 hy.off, fun i => (mul_idempotent_both (up (fg_adjoin_and_is_transcendence_basis (tripotent_period_estimate i) (pol_100 (by omega) fun l =>
      mul (exists_valuation_comparison_family (sz σ.t M (by omega) (by omega)) (σ.c i l)) (Φ l))))).2 (hy.polynomial_condition_of_trace i)⟩

end AlgebraicCoordinates.PolynomialSpan_3
