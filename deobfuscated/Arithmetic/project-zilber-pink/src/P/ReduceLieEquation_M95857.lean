module
public import P.ChartMeasureEqOfTailZero_M58821

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (etale_chart_condition_1)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}
namespace PrimeLinearIndependence_1
theorem two_le_prime_pow_succ : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
theorem digit_nat_cast (n : ℕ) (hn : n < p) : admissible_ray_of_local_bounds p 0 ((n : ℕ) : ZMod (p ^ (j + 1))) = n := by
  have : n < p ^ (j + 1) := hn.trans_le (Nat.le_self_pow j.succ_ne_zero p)
  simp [admissible_ray_of_local_bounds, ZMod.val_natCast, Nat.mod_eq_of_lt this]
theorem reduce_lift_eq (c : ZMod p) : admissible_ray_of_local_bounds p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  rw [digit_nat_cast _ (ZMod.val_lt c), ZMod.natCast_zmod_val]
theorem reduce_lie_equation (l : ℕ) : reduce_finsupp_mod_prime (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p j) = Finsupp.single l 1 := by
  simpa [reduce_finsupp_mod_prime, lie_preservation_equations] using
    congrArg (Finsupp.single l) (digit_nat_cast (p := p) (j := j) 1 (Fact.out : p.Prime).one_lt)
theorem reduce_finsupp_mod_prime_add (a b : weighted_polynomial_submodule_of_lattice_pairs p j) : reduce_finsupp_mod_prime (a + b) = reduce_finsupp_mod_prime a + reduce_finsupp_mod_prime b :=
  Finsupp.ext fun l => by simp [reduce_finsupp_mod_prime, residue_digit_zero_add]
theorem reduce_finsupp_smul_1 (c : ZMod (p ^ (j + 1))) (a : weighted_polynomial_submodule_of_lattice_pairs p j) : reduce_finsupp_mod_prime (c • a) = admissible_ray_of_local_bounds p 0 c • reduce_finsupp_mod_prime a :=
  Finsupp.ext fun l => by simp [reduce_finsupp_mod_prime, residue_zero_mul]
theorem reduce_finsupp_surjective (d : finite_coordinate_space p) : ∃ a : weighted_polynomial_submodule_of_lattice_pairs p j, reduce_finsupp_mod_prime a = d :=
  ⟨d.mapRange (fun c => ((c.val : ℕ) : ZMod (p ^ (j + 1)))) (by simp),
    Finsupp.ext fun l => by
      rw [reduce_finsupp_mod_prime, Finsupp.mapRange_apply, Finsupp.mapRange_apply]; exact reduce_lift_eq _⟩
theorem exists_limit_model_of_coprime_sequences (g : fib_100 p j) : ∃ c : residue_linear_subgroup p, ∀ a, c.1 (reduce_finsupp_mod_prime a) = reduce_finsupp_mod_prime (g.1 a) := by
  obtain ⟨b, -, hb, -⟩ := exists_surjective_reduction_mod_prime (p := p) (n := j)
  exact ⟨⟨(b g).1, (b g).2⟩, hb g⟩
omit [Fact p.Prime] in
theorem is_algebraic_of_polynomial_relation (l : ℕ) : exists_fraction_of_adjoin_eq (1 : fib_100 p j) l = lie_preservation_equations l := rfl
theorem reduce_fiber_coordinate_ne_zero (g : fib_100 p j) (i : ℕ) : reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g i) ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_limit_model_of_coprime_sequences g
  rw [exists_fraction_of_adjoin_eq, ← hc, reduce_lie_equation]
  exact (LinearEquiv.map_ne_zero_iff _).2 (Finsupp.single_ne_zero.2 one_ne_zero)
theorem linear_independent_single_pair {i i' : ℕ} (h : i ≠ i') :
    LinearIndependent (ZMod p) ![(Finsupp.single i 1 : finite_coordinate_space p), Finsupp.single i' 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := Finsupp.ext_iff.1 hst i
  have h2 := Finsupp.ext_iff.1 hst i'
  simp [h, Ne.symm h] at h1 h2
  exact ⟨h1, h2⟩
theorem exists_prescribed_fraction_prefix {i : ℕ} {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : ¬ lattice_atlas_compatible p i (reduce_finsupp_mod_prime a)) :
    ∃ g : fib_100 p j, exists_fraction_of_adjoin_eq g i = a ∧ ∀ l < i, exists_fraction_of_adjoin_eq g l = lie_preservation_equations l := by
  let v : Fin (i + 1) → weighted_polynomial_submodule_of_lattice_pairs p j := Fin.snoc (fun k : Fin i => lie_preservation_equations k) a
  have wed_100 : (fun k => reduce_finsupp_mod_prime (v k)) =
      Fin.snoc (fun k : Fin i => (Finsupp.single (k : ℕ) 1 : finite_coordinate_space p)) (reduce_finsupp_mod_prime a) := by
    funext k
    exact Fin.lastCases (by simp [v]) (fun k => by simp [v, reduce_lie_equation]) k
  have indep : LinearIndependent (ZMod p) fun k => reduce_finsupp_mod_prime (v k) := by
    rw [wed_100, linearIndependent_finSnoc]
    refine ⟨Finsupp.basisSingleOne.linearIndependent.comp (fun k : Fin i => (k : ℕ))
      Fin.val_injective,
      fun mem => ha (Finset.coe_subset.1 ((Finsupp.mem_supported _ _).1
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun k =>
          Finsupp.single_mem_supported _ _ (by simp)) mem)))⟩
  obtain ⟨g, hg⟩ := linear_independent_of_local_matrix v indep Fin.valEmbedding
  refine ⟨g, ?_, fun l hl => ?_⟩
  · simpa [v] using hg (Fin.last i)
  · have := hg (Fin.castSucc ⟨l, hl⟩)
    simp only [v, Fin.snoc_castSucc] at this
    exact this
theorem compatible_zero_iff_eq_zero {d : finite_coordinate_space p} : lattice_atlas_compatible p 0 d ↔ d = 0 := by
  simp [lattice_atlas_compatible, Finset.subset_empty]
theorem ne_zero_of_not_compatible {i : ℕ} {d : finite_coordinate_space p} (h : ¬ lattice_atlas_compatible p i d) : d ≠ 0 := by
  rintro rfl
  exact h (by simp [lattice_atlas_compatible])
theorem exists_fiber_lift {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) : ∃ g : fib_100 p j, exists_fraction_of_adjoin_eq g 0 = a := by
  obtain ⟨g, hg, -⟩ := exists_prescribed_fraction_prefix (i := 0) (a := a) (by rwa [compatible_zero_iff_eq_zero])
  exact ⟨g, hg⟩
theorem support_eventually_subset_range {R : Type} [Zero R] (a : ℕ →₀ R) :
    ∀ᶠ n in atTop, a.support ⊆ Finset.range n :=
  eventually_atTop.2 ⟨a.support.sup id + 1, fun _ hn _ hx =>
    Finset.mem_range.2 ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)).trans_le hn)⟩
theorem span_le_of_support_subset_range {d : finite_coordinate_space p} {n : ℕ} (h : d.support ⊆ Finset.range n) :
    Submodule.span (ZMod p) {d} ≤ period_map_absolute_value_bound p n :=
  (Submodule.span_singleton_le_iff_mem _ _).2
    ((Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 h))
theorem eventually_span_singleton_le_bound (d : finite_coordinate_space p) : ∀ᶠ n in atTop, Submodule.span (ZMod p) {d} ≤ period_map_absolute_value_bound p n :=
  (support_eventually_subset_range d).mono fun _ h => span_le_of_support_subset_range h
theorem coordinate_projection_condition_2 (i : ℕ) : etale_chart_condition p (Finsupp.lapply i) := by
  refine ⟨fun h => ?_, eventually_atTop.2 ⟨i + 1, fun n hn => ?_⟩⟩
  · have := LinearMap.congr_fun h (Finsupp.single i 1)
    simp at this
  · simp [e, Finsupp.single_apply]
    omega
theorem exists_auxiliary_of_orbit_approximation {d : finite_coordinate_space p} (hd : d ≠ 0) : ∃ φ : CommonFormallyEtaleHypersurfaceChart p, etale_chart_condition p φ ∧ φ d ≠ 0 := by
  obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
  exact ⟨Finsupp.lapply l, coordinate_projection_condition_2 l, by simpa using hl⟩
theorem etale_chart_condition.eventually_chart_single_eq_zero {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) :
    ∀ᶠ d in atTop, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 :=
  eventually_forall_ge_atTop.2 hφ.2
private theorem linear_system_of_det_ne_zero {φ : CommonFormallyEtaleHypersurfaceChart p} {i : ℕ} (hφ : etale_chart_condition_1 p i φ) {d : finite_coordinate_space p}
    (hd : d.support ⊆ Finset.range i) : φ d = 0 := by
  rw [← Finsupp.sum_single d, Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero fun k hk => by
    rw [← Finsupp.smul_single_one, map_smul, hφ k (Finset.mem_range.1 (hd hk)), _root_.smul_zero]
theorem chart_comp_symm_eq_self {g : fib_100 p j} {i : ℕ} (hg : finitary_linear_group.GeneratedFunctionAlgebra g i) {c : residue_linear_subgroup p}
    (hc : ∀ a, c.1 (reduce_finsupp_mod_prime a) = reduce_finsupp_mod_prime (g.1 a))
    {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition_1 p i φ) : φ ∘ₗ c.1.symm.toLinearMap = φ := by
  have key : φ ∘ₗ c.1.toLinearMap = φ := Finsupp.lhom_ext fun l b => by
    show φ (c.1 (Finsupp.single l b)) = φ (Finsupp.single l b)
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul]
    congr 1
    rw [show c.1 (Finsupp.single l 1) = reduce_finsupp_mod_prime (g.1 (lie_preservation_equations l)) by rw [← hc, reduce_lie_equation]]
    rcases lt_or_ge l i with hl | hl
    · rw [hφ l hl]
      exact linear_system_of_det_ne_zero hφ (Finsupp.support_mapRange.trans (hg.2 l hl))
    · rw [show (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p j) = Finsupp.single l 1 from rfl, hg.1 l hl]
      exact congrArg φ (reduce_lie_equation l)
  exact LinearMap.ext fun v => by simpa using (LinearMap.congr_fun key (c.1.symm v)).symm
def projective_line_vector (j : ℕ) : OnePoint (ZMod p) → weighted_polynomial_submodule_of_lattice_pairs p j
  | OnePoint.infty => lie_preservation_equations 1
  | (s : ZMod p) => lie_preservation_equations 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • lie_preservation_equations 1
def finite_point_indicator (j : ℕ) : OnePoint (ZMod p) → weighted_polynomial_submodule_of_lattice_pairs p j
  | OnePoint.infty => lie_preservation_equations 0
  | (_ : ZMod p) => lie_preservation_equations 1
omit [Fact p.Prime] in
theorem even_form_projective_line_vector (v : OnePoint (ZMod p)) : even_coordinate_form (projective_line_vector j v) = projective_linear_combination (even_coordinate_form (lie_preservation_equations 0)) (even_coordinate_form (lie_preservation_equations 1)) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s =>
    show gram_form_eq_quadratic_of_sum _ even_embedding (lie_preservation_equations 0 + _ • lie_preservation_equations 1) = _
    rw [form_add_period, gram_form_smul]
    rfl
omit [Fact p.Prime] in
theorem even_form_finite_point_indicator (v : OnePoint (ZMod p)) :
    even_coordinate_form (finite_point_indicator j v) = projective_cases (even_coordinate_form (lie_preservation_equations 0)) (even_coordinate_form (lie_preservation_equations 1)) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => rfl
theorem projective_line_combination (v : OnePoint (ZMod p)) :
    reduce_finsupp_mod_prime (projective_line_vector j v) = projective_linear_combination_1 p (Finsupp.single 0 1) (Finsupp.single 1 1) v := by
  induction v using OnePoint.rec with
  | infty => exact reduce_lie_equation 1
  | coe s =>
    show reduce_finsupp_mod_prime (lie_preservation_equations 0 + _ • lie_preservation_equations 1) = Finsupp.single 0 1 + s • Finsupp.single 1 1
    rw [reduce_finsupp_mod_prime_add, reduce_finsupp_smul_1, reduce_lie_equation, reduce_lie_equation, reduce_lift_eq]
omit [Fact p.Prime] in
theorem point_support_subset (v : OnePoint (ZMod p)) :
    (projective_line_vector j v).support ⊆ Finset.range 2 ∧ (finite_point_indicator j v).support ⊆ Finset.range 2 := by
  have h : ∀ a : weighted_polynomial_submodule_of_lattice_pairs p j, (∀ x, 2 ≤ x → a x = 0) → a.support ⊆ Finset.range 2 :=
    fun a h x hx => Finset.mem_range.2 (by_contra fun hx2 =>
      (Finsupp.mem_support_iff.1 hx) (h x (by omega)))
  have n0 : ∀ x, 2 ≤ x → (0 : ℕ) ≠ x ∧ (1 : ℕ) ≠ x := fun x hx => ⟨by omega, by omega⟩
  induction v using OnePoint.rec <;>
    exact ⟨h _ fun x hx => by simp [projective_line_vector, n0 x hx], h _ fun x hx => by simp [finite_point_indicator, n0 x hx]⟩
theorem span_first_two_fractions (v : OnePoint (ZMod p)) :
    ∃ g : fib_100 p j, exists_fraction_of_adjoin_eq g 0 = projective_line_vector j v ∧ exists_fraction_of_adjoin_eq g 1 = finite_point_indicator j v ∧
    Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g '' (({0, 1} : Finset ℕ) : Set ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq (1 : fib_100 p j) '' (({0, 1} : Finset ℕ) : Set ℕ)) := by
  have indep : LinearIndependent (ZMod p) fun k => reduce_finsupp_mod_prime (![projective_line_vector j v, finite_point_indicator j v] k) := by
    rw [show (fun k => reduce_finsupp_mod_prime (![projective_line_vector j v, finite_point_indicator j v] k)) = ![reduce_finsupp_mod_prime (projective_line_vector j v), reduce_finsupp_mod_prime (finite_point_indicator j v)]
      from funext fun k => by fin_cases k <;> rfl]
    induction v using OnePoint.rec with
    | infty => simpa [projective_line_vector, finite_point_indicator, reduce_lie_equation] using linear_independent_single_pair (p := p) one_ne_zero
    | coe c =>
      rw [LinearIndependent.pair_iff, projective_line_combination (j := j) (c : OnePoint (ZMod p))]
      intro s t hst
      have h0 := Finsupp.ext_iff.1 hst 0
      have h1 := Finsupp.ext_iff.1 hst 1
      simp [projective_linear_combination_1, finite_point_indicator, reduce_lie_equation] at h0 h1
      subst h0
      simpa using h1
  obtain ⟨g, hg⟩ := linear_independent_of_local_matrix _ indep Fin.valEmbedding
  have symmetric_shear_conjugation : exists_fraction_of_adjoin_eq g 0 = projective_line_vector j v := hg 0
  have g1 : exists_fraction_of_adjoin_eq g 1 = finite_point_indicator j v := hg 1
  refine ⟨g, symmetric_shear_conjugation, g1, ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    symmetric_shear_conjugation, g1, is_algebraic_of_polynomial_relation]
  induction v using OnePoint.rec with
  | infty => exact congrArg _ (Set.pair_comm _ _)
  | coe s =>
    show Submodule.span _ {lie_preservation_equations 0 + _ • lie_preservation_equations 1, lie_preservation_equations 1} = _
    apply le_antisymm <;>
      rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      refine ⟨Submodule.mem_span_pair.2 ?_, Submodule.subset_span (by simp)⟩
    · exact ⟨1, _, by rw [one_smul]⟩
    · exact ⟨1, -_, by rw [one_smul, neg_smul, add_neg_cancel_right]⟩
end PrimeLinearIndependence_1
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
