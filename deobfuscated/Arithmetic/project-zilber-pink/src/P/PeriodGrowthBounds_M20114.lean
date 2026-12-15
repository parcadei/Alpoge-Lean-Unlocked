import P.BlockMemLieAlgebraIff_M81612
import P.ExistsRationalShiftDiagonal_M64376
import P.ExistsMonicDivisionDegreeBound_M25418
import P.EvalEqZeroOfMappedThetaVanishing_M81562

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.Q.H
open MvPolynomial PolynomialMethods.K PolynomialMethods.PadicComplexRealization PolynomialMethods.B.FiniteRelationWitnesses Set Pointwise
variable {B : Type} {r N : ℕ} (X : Set B) (φ : B → Fin r → ℂ)
def integral_matrix_candidates (𝒢 : Set (MvPolynomial (Fin r) ℂ)) : Set B := {y ∈ X | ∀ P ∈ 𝒢, ∀ s : ℂ, s ≠ 0 → eval (s • φ y) P = 0}
def PeriodGrowthBounds (W : Set B) : Set (Fin r → ℂ) := {x | ∃ y ∈ W, ∃ s : ℂ, s ≠ 0 ∧ x = s • φ y}
abbrev integral_family_condition_2 (W : Set B) := vanishingIdeal ℂ (PeriodGrowthBounds φ W)
variable {X φ} {W Z : Set B} {𝒢 𝒢' : Set (MvPolynomial (Fin r) ℂ)} {P f g : MvPolynomial (Fin r) ℂ} {x x' : Fin r → ℂ}
  {p : Ideal (MvPolynomial (Fin r) ℂ)}
theorem mem_cone_ideal_iff : P ∈ integral_family_condition_2 φ W ↔ ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → eval (s • φ y) P = 0 :=
  ⟨fun h y u s s0 => h _ ⟨y, u, s, s0, rfl⟩, fun h _ ⟨y, u, s, s0, e⟩ => (congrArg (eval · P) e).trans (h y u s s0)⟩
theorem integral_family_antitone (h : W ⊆ Z) : integral_family_condition_2 φ Z ≤ integral_family_condition_2 φ W := fun _ a => mem_cone_ideal_iff.2 fun y u => mem_cone_ideal_iff.1 a y (h u)
theorem integral_matrix_candidates_antitone (h : 𝒢 ⊆ 𝒢') : integral_matrix_candidates X φ 𝒢' ⊆ integral_matrix_candidates X φ 𝒢 := fun _ a => ⟨a.1, fun P b => a.2 P (h b)⟩
theorem subset_integral_matrix_candidates (x : W ⊆ X) (h : p ≤ integral_family_condition_2 φ W) : W ⊆ integral_matrix_candidates X φ p := fun y u => ⟨x u, fun _ a => mem_cone_ideal_iff.1 (h a) y u⟩
theorem integral_matrix_candidates_mono (h : integral_family_condition_2 φ (integral_matrix_candidates X φ 𝒢) ≤ p) : integral_matrix_candidates X φ p ⊆ integral_matrix_candidates X φ 𝒢 := integral_matrix_candidates_antitone fun P a => h (mem_cone_ideal_iff.2 fun _ u => u.2 P a)
theorem candidates_subset_span_candidates (h : p = Ideal.span 𝒢) : integral_matrix_candidates X φ 𝒢 ⊆ integral_matrix_candidates X φ p := subset_integral_matrix_candidates (sep_subset _ _) (h.le.trans (Ideal.span_le.2 fun P a =>
  mem_cone_ideal_iff.2 fun _ u => u.2 P a))
theorem thi_100 (n : W.Nonempty) (x : W ⊆ X) (h : ∀ f g, W ⊆ integral_matrix_candidates X φ {f} ∪ integral_matrix_candidates X φ {g} → W ⊆ integral_matrix_candidates X φ {f} ∨ W ⊆ integral_matrix_candidates X φ {g}) : (integral_family_condition_2 φ W).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun a => n.elim fun y u => by simpa using mem_cone_ideal_iff.1 a y u 1 one_ne_zero, fun {f g} a =>
    (h f g fun y u => ?_).imp (fun l => mem_cone_ideal_iff.2 fun y u => (l u).2 f rfl) fun l => mem_cone_ideal_iff.2 fun y u => (l u).2 g rfl⟩
  have k : ∀ (P : MvPolynomial (Fin r) ℂ) s, (aeval (fun i => Polynomial.C (φ y i) * Polynomial.X) P).eval s = eval (s • φ y) P := fun P s => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q a b => rw [map_add, Polynomial.eval_add, a, b, map_add]
    | mul_X p i a => rw [map_mul, Polynomial.eval_mul, a, map_mul, aeval_X, eval_X, Polynomial.eval_C_mul, Polynomial.eval_X, mul_comm _ s]; rfl
  have z : ∀ f, aeval (fun i => Polynomial.C (φ y i) * Polynomial.X) f = 0 → y ∈ integral_matrix_candidates X φ {f} := fun f e =>
    ⟨x u, fun P a s _ => by rw [← k, a, e, Polynomial.eval_zero]⟩
  exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (Polynomial.funext fun s => (k _ s).trans
    ((eval_smul_eq_zero_of_ne_zero (mem_cone_ideal_iff.1 a y u) s).trans Polynomial.eval_zero.symm)))).imp (z f) (z g)
theorem eval_eq_zero_iff_of_equiv (l : 1 ≤ N) (e : Eqv period_point_functional N () x () x') (h : ZeroFreePolydisc N P) : eval x P = 0 ↔ eval x' P = 0 := by
  have k : ∀ x : Fin r → ℂ, ev x (rename (fun i => (i, ())) P : MvPolynomial (Fin r × Unit) ℂ) = eval x P := fun x => eval_rename _ _ _
  have := e _ 0 (zero_free_polydisc_rename_2 (f := fun i => (i, ())) l (fun _ _ => congrArg Prod.fst) h) ⟨Nat.zero_le _, fun _ => AckermannBounds_1.zero_is_dependent l⟩
  rwa [k, k, ev, ev, map_zero, map_zero] at this
theorem period_growth_automorphy (l : 1 ≤ N) (d : bounded_automorphy_condition N (· ∈ PeriodGrowthBounds φ X)) (h : ∀ P ∈ 𝒢, ZeroFreePolydisc N P) : bounded_automorphy_condition N (· ∈ PeriodGrowthBounds φ (integral_matrix_candidates X φ 𝒢)) := by
  rintro _ _ _ x' e ⟨y, u, s, s0, rfl⟩
  obtain ⟨y', u', s', s1, rfl⟩ := d _ _ _ _ e ⟨y, u.1, s, s0, rfl⟩
  refine ⟨y', ⟨u', fun P a t t0 => ?_⟩, s', s1, rfl⟩
  have := (exists_branched_fibers_and_pullback P (s' • φ y')).2 (fun n k => (eval_eq_zero_iff_of_equiv l e ⟨(homogeneousComponent_isHomogeneous n P).totalDegree_le.trans (k.trans (h P a).1),
    fun m => by
      rw [coeff_homogeneousComponent]
      split_ifs
      exacts [(h P a).2 m, AckermannBounds_1.zero_is_dependent l]⟩).1 ((exists_branched_fibers_and_pullback P (s • φ y)).1 (fun t t0 => by
        rw [smul_smul]; exact u.2 P a _ (mul_ne_zero t0 s0)) n k)) _ (div_ne_zero t0 s1)
  rwa [smul_smul, div_mul_cancel₀ _ s1] at this
theorem dimension_complex_pi (σ : Type) [Fintype σ] : smooth_transition_chain_rule ℂ (σ → ℂ) = Fintype.card σ := (Fintype.card_congr (β := σ × Unit) (Equiv.refl _)).trans (by simp)
theorem exists_finite_bihomogeneous_relations (b : ContainsSpecialLinear_1 N) (c : r ≤ N) (d : bounded_automorphy_condition N (· ∈ PeriodGrowthBounds φ W)) (h : p ∈ insert (integral_family_condition_2 φ W) (integral_family_condition_2 φ W).minimalPrimes) :
    p = Ideal.span {f ∈ p | ZeroFreePolydisc (A 11 N) f} := by
  have : ScaleDominates (coordinate_row_pairing b) (smooth_transition_chain_rule ℂ (Fin r → ℂ)) 0 := ⟨((dimension_complex_pi _).trans (Fintype.card_fin r)).trans_le c⟩
  have := ((box_parametrization_principle.eval_eq_zero_of_mapped_theta_vanishing Unit (Fin r) (A 2 N) (fun a => a.2 ∈ PeriodGrowthBounds φ W) () (NumberFieldPolynomials_5.exi_138 b) (o097893 (coordinate_row_pairing b) _ 2) ((Fintype.card_fin r).le.trans (NumberFieldPolynomials_5.polynomial_sum_range_bound c))
    (HasBoundedRelationComplexity.up (j := 2) ((HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing b) d).comp (Unit × (Fin r → ℂ)) Prod.snd _)).h).2 p h).2 (·.elim)
  rwa [NumberFieldPolynomials_5.iterate_bound_add] at this
variable {C : Set B → Prop} (cl : ∀ 𝒢, C (integral_matrix_candidates X φ 𝒢)) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : ∀ V, C V → ∃ 𝒢, V = integral_matrix_candidates X φ 𝒢)
include cl prime_dvd_of_deriv_eq_zero_of_residue_eq_zero
theorem minimal_relation_of_independent_eval (x : Z ⊆ X) (m : p ∈ (integral_family_condition_2 φ Z).minimalPrimes) (n : (integral_matrix_candidates X φ p).Nonempty) : RootCorootAxioms C (integral_matrix_candidates X φ p) := by
  classical
  refine ⟨cl _, n, fun U V a b l => by_contra fun k => ?_⟩
  obtain ⟨𝒜, rfl⟩ := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero U a
  obtain ⟨ℬ, rfl⟩ := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero V b
  obtain ⟨f, f1, f2⟩ := not_subset.1 fun h => k (.inl (integral_matrix_candidates_antitone h))
  obtain ⟨g, g1, g2⟩ := not_subset.1 fun h => k (.inr (integral_matrix_candidates_antitone h))
  obtain ⟨T, t⟩ : ∃ T : Finset (Ideal _), ∀ q, q ∈ T ↔ q ≠ p ∧ q ∈ (integral_family_condition_2 φ Z).minimalPrimes :=
    ⟨(Ideal.finite_minimalPrimes_of_isNoetherianRing _ (integral_family_condition_2 φ Z)).toFinset.erase p, fun q => by rw [Finset.mem_erase, Finite.mem_toFinset]⟩
  have : Ideal.span {f * g} ⊓ T.inf id ≤ p := le_trans (fun u h => mem_cone_ideal_iff.2 fun y o => by
    have o' := singleton_subset_iff.2 o
    have := thi_100 (φ := φ) (singleton_nonempty y) (o'.trans x) fun _ _ => by simp only [singleton_subset_iff]; exact id
    obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := Ideal.exists_minimalPrimes_le (integral_family_antitone (φ := φ) o')
    rcases eq_or_ne q p with rfl | e
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h.1
      intro s s0
      rw [map_mul, map_mul]
      exact mul_eq_zero_of_right _ (mul_eq_zero.2 ((l (subset_integral_matrix_candidates (o'.trans x) definable_formula_exists_arrays rfl)).imp (·.2 f f1 s s0) (·.2 g g1 s s0)))
    · exact mem_cone_ideal_iff.1 (definable_formula_exists_arrays (Finset.inf_le (f := id) ((t q).2 ⟨e, bracket_quadratic_form_le⟩) h.2)) y rfl) m.1.2
  rcases m.1.1.inf_le.1 this with h | h
  · exact (m.1.1.mem_or_mem ((Ideal.span_singleton_le_iff_mem _).1 h)).elim f2 g2
  · obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := m.1.1.inf_le'.1 h
    exact ((t q).1 bracket_quadratic_form_le).1 (definable_formula_exists_arrays.antisymm (m.2 ((t q).1 bracket_quadratic_form_le).2.1 definable_formula_exists_arrays))
theorem valuation_gap_of_noetherian_system {G : Type} [Group G] [MulAction G B] {Λ : Subgroup G} {T j C' S S' K K'} (q : NoetherianSetSystem Λ T j C C' S S' K K') (b : ContainsSpecialLinear_1 N) (c : r ≤ N)
    (d : bounded_automorphy_condition N (· ∈ PeriodGrowthBounds φ X)) (h : ∀ P ∈ 𝒢, ZeroFreePolydisc N P) (i : permuted_coordinate_valuation_gap Λ (integral_matrix_candidates X φ 𝒢) ⊆ integral_matrix_candidates X φ 𝒢) (w : Maximal (fun Y => RootCorootAxioms C' Y ∧ Y ⊆ integral_matrix_candidates X φ 𝒢) W) :
    bounded_automorphy_condition (A 11 N) (· ∈ PeriodGrowthBounds φ W) := by
  obtain ⟨Y, a, rfl⟩ := q.power_series_map_of_derivations w.1.1
  rintro _ _ _ x' e ⟨_, ⟨γ, g, y, u, rfl⟩, s, s0, rfl⟩
  have o := q.root_coroot_axioms_smul g a
  have l : γ • Y ⊆ integral_matrix_candidates X φ 𝒢 := subset_valuation_closure.trans ((smul_mem_valuation_gap g).le.trans w.1.2)
  have := thi_100 (φ := φ) o.2.1 (l.trans (sep_subset _ _)) fun _ _ => o.2.2 _ _ (cl _) (cl _)
  obtain ⟨p, m, k⟩ := Ideal.exists_minimalPrimes_le (integral_family_antitone (φ := φ) l)
  have t := subset_integral_matrix_candidates (l.trans (sep_subset _ _)) k
  obtain ⟨y', u', z⟩ := period_growth_automorphy (𝒢 := {f ∈ p | ZeroFreePolydisc (A 11 N) f}) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by decide)) (PolynomialMethods.F.expression_bound_mono d (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)) (fun _ => And.right) _ _ _ _ e
    ⟨_, integral_matrix_candidates_antitone (fun _ => And.left) (t (smul_mem_smul_set u)), s, s0, rfl⟩
  exact ⟨y', w.2 ⟨q.sbo (minimal_relation_of_independent_eval cl prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (sep_subset _ _) m (o.2.1.mono t)), (valuation_set_mono (integral_matrix_candidates_mono m.1.2)).trans i⟩ ((smul_mem_valuation_gap g).ge.trans (valuation_set_mono t))
    (subset_valuation_closure (candidates_subset_span_candidates (exists_finite_bihomogeneous_relations b c (period_growth_automorphy (le_trans (by decide) b) d h) (.inr m)) u')), z⟩

end PolynomialMethods.Q.H
