module

public import P.ChartMeasureEqOfTailZero_M56929

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

namespace PrimeLinearIndependence_1

theorem two_le_prime_pow_succ : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem digit_nat_cast (n : ℕ) (hn : n < p) : admissible_ray_of_local_bounds p 0 ((n : ℕ) : ZMod (p ^ (j + 1))) = n := by
  have : n < p ^ (j + 1) := hn.trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [admissible_ray_of_local_bounds, ZMod.val_cast_of_lt this, pow_zero, Nat.div_one]

theorem reduce_lift_eq (c : ZMod p) : admissible_ray_of_local_bounds p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  rw [digit_nat_cast _ (ZMod.val_lt c), ZMod.natCast_zmod_val]

theorem reduce_lie_equation (l : ℕ) : reduce_finsupp_mod_prime (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p j) = Finsupp.single l 1 := by
  have one : admissible_ray_of_local_bounds p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
    simpa using digit_nat_cast (j := j) 1 (Fact.out : p.Prime).one_lt
  rw [reduce_finsupp_mod_prime, Finsupp.mapRange_single, one]

theorem reduce_finsupp_mod_prime_add (a b : weighted_polynomial_submodule_of_lattice_pairs p j) : reduce_finsupp_mod_prime (a + b) = reduce_finsupp_mod_prime a + reduce_finsupp_mod_prime b :=
  Finsupp.ext fun l => residue_digit_zero_add (a l) (b l)

theorem reduce_finsupp_smul_1 (c : ZMod (p ^ (j + 1))) (a : weighted_polynomial_submodule_of_lattice_pairs p j) : reduce_finsupp_mod_prime (c • a) = admissible_ray_of_local_bounds p 0 c • reduce_finsupp_mod_prime a :=
  Finsupp.ext fun l => residue_zero_mul c (a l)

theorem reduce_finsupp_surjective (d : finite_coordinate_space p) : ∃ a : weighted_polynomial_submodule_of_lattice_pairs p j, reduce_finsupp_mod_prime a = d :=
  ⟨d.mapRange (fun c => ((c.val : ℕ) : ZMod (p ^ (j + 1)))) (by simp), Finsupp.ext fun l => reduce_lift_eq (d l)⟩

theorem exists_limit_model_of_coprime_sequences (g : fib_100 p j) : ∃ c : residue_linear_subgroup p, ∀ a, c.1 (reduce_finsupp_mod_prime a) = reduce_finsupp_mod_prime (g.1 a) :=
  let ⟨b, _, hb, _⟩ := exists_surjective_reduction_mod_prime (p := p) (n := j)
  ⟨⟨(b g).1, (b g).2⟩, hb g⟩

omit [Fact p.Prime] in
theorem is_algebraic_of_polynomial_relation (l : ℕ) : exists_fraction_of_adjoin_eq (1 : fib_100 p j) l = lie_preservation_equations l := rfl

theorem reduce_fiber_coordinate_ne_zero (g : fib_100 p j) (i : ℕ) : reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g i) ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_limit_model_of_coprime_sequences g
  rw [← hc, reduce_lie_equation]
  simp

theorem linear_independent_single_pair {i i' : ℕ} (h : i ≠ i') :
    LinearIndependent (ZMod p) ![(Finsupp.single i 1 : finite_coordinate_space p), Finsupp.single i' 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  have e₁ := DFunLike.congr_fun e i
  have e₂ := DFunLike.congr_fun e i'
  simp [h, h.symm] at e₁ e₂
  exact ⟨e₁, e₂⟩

theorem exists_prescribed_fraction_prefix {i : ℕ} {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : ¬ lattice_atlas_compatible p i (reduce_finsupp_mod_prime a)) :
    ∃ g : fib_100 p j, exists_fraction_of_adjoin_eq g i = a ∧ ∀ l < i, exists_fraction_of_adjoin_eq g l = lie_preservation_equations l := by
  have ind : LinearIndependent (ZMod p) fun l : Fin (i + 1) =>
      reduce_finsupp_mod_prime ((Fin.snoc (fun l : Fin i => lie_preservation_equations l) a : Fin (i + 1) → weighted_polynomial_submodule_of_lattice_pairs p j) l) := by
    have e := Fin.comp_snoc (reduce_finsupp_mod_prime : weighted_polynomial_submodule_of_lattice_pairs p j → finite_coordinate_space p) (fun l : Fin i => lie_preservation_equations l) a
    rw [← Function.comp_def reduce_finsupp_mod_prime, e, linearIndependent_finSnoc]
    simp only [Function.comp_def, reduce_lie_equation]
    refine ⟨(Finsupp.basisSingleOne (R := ZMod p)).linearIndependent.comp Fin.val Fin.val_injective, fun h => ha ?_⟩
    have le : Submodule.span (ZMod p) (Set.range fun l : Fin i => (Finsupp.single l 1 : finite_coordinate_space p)) ≤ period_map_absolute_value_bound p i := by
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact Finsupp.single_mem_supported _ _ (by simp)
    exact Finset.coe_subset.1 (le h)
  obtain ⟨g, hg⟩ := linear_independent_of_local_matrix _ ind Fin.valEmbedding
  exact ⟨g, by simpa using hg (Fin.last i), fun l hl =>
    (hg (Fin.castSucc ⟨l, hl⟩)).trans (by rw [Fin.snoc_castSucc])⟩

theorem compatible_zero_iff_eq_zero {d : finite_coordinate_space p} : lattice_atlas_compatible p 0 d ↔ d = 0 := by simp [lattice_atlas_compatible]

theorem ne_zero_of_not_compatible {i : ℕ} {d : finite_coordinate_space p} (h : ¬ lattice_atlas_compatible p i d) : d ≠ 0 := by
  rintro rfl
  exact h (by simp [lattice_atlas_compatible])

theorem exists_fiber_lift {a : weighted_polynomial_submodule_of_lattice_pairs p j} (ha : reduce_finsupp_mod_prime a ≠ 0) : ∃ g : fib_100 p j, exists_fraction_of_adjoin_eq g 0 = a :=
  (exists_prescribed_fraction_prefix (i := 0) (by rwa [compatible_zero_iff_eq_zero])).imp fun _ h => h.1

theorem support_eventually_subset_range {R : Type} [Zero R] (a : ℕ →₀ R) : ∀ᶠ n in atTop, a.support ⊆ Finset.range n :=
  (eventually_gt_atTop (a.support.sup id)).mono fun _ hn _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hn)

theorem span_le_of_support_subset_range {d : finite_coordinate_space p} {n : ℕ} (h : d.support ⊆ Finset.range n) : Submodule.span (ZMod p) {d} ≤ period_map_absolute_value_bound p n := by
  rw [Submodule.span_singleton_le_iff_mem]
  exact Finset.coe_subset.2 h

theorem eventually_span_singleton_le_bound (d : finite_coordinate_space p) : ∀ᶠ n in atTop, Submodule.span (ZMod p) {d} ≤ period_map_absolute_value_bound p n :=
  (support_eventually_subset_range d).mono fun _ => span_le_of_support_subset_range

theorem exists_auxiliary_of_orbit_approximation {d : finite_coordinate_space p} (hd : d ≠ 0) : ∃ φ : CommonFormallyEtaleHypersurfaceChart p, etale_chart_condition p φ ∧ φ d ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd
  refine ⟨Finsupp.lapply i, ⟨fun e => hi ?_, (eventually_gt_atTop i).mono fun n hn => ?_⟩, hi⟩
  · exact DFunLike.congr_fun e d
  · simp [e, hn.ne']

theorem coordinate_projection_condition_2 (i : ℕ) : etale_chart_condition p (Finsupp.lapply i) := by
  refine ⟨fun e => ?_, (eventually_gt_atTop i).mono fun n hn => by simp [e, hn.ne']⟩
  simpa using DFunLike.congr_fun e (Finsupp.single i 1)

theorem etale_chart_condition.eventually_chart_single_eq_zero {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition p φ) :
    ∀ᶠ d in atTop, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 :=
  let ⟨n, hn⟩ := eventually_atTop.1 hφ.2
  (eventually_ge_atTop n).mono fun _ hd i hi => hn i (hd.trans hi)

theorem chart_comp_symm_eq_self {g : fib_100 p j} {i : ℕ} (hg : finitary_linear_group.GeneratedFunctionAlgebra g i) {c : residue_linear_subgroup p} (hc : ∀ a, c.1 (reduce_finsupp_mod_prime a) = reduce_finsupp_mod_prime (g.1 a))
    {φ : CommonFormallyEtaleHypersurfaceChart p} (hφ : etale_chart_condition_1 p i φ) : φ ∘ₗ c.1.symm.toLinearMap = φ := by
  have exists_computable_phase_bound : ∀ d : finite_coordinate_space p, d.support ⊆ Finset.range i → φ d = 0 := fun d hd => by
    rw [← d.sum_single, map_finsuppSum]
    refine Finset.sum_eq_zero fun l hl => ?_
    beta_reduce
    rw [← Finsupp.smul_single_one, φ.map_smul, hφ l (Finset.mem_range.1 (hd hl)), smul_eq_mul, mul_zero]
  have e : φ ∘ₗ c.1.toLinearMap = φ := by
    refine Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_
    change φ (c.1 (Finsupp.single l 1)) = φ (Finsupp.single l 1)
    rw [← reduce_lie_equation (j := j), hc]
    rcases lt_or_ge l i with hl | hl
    · rw [exists_computable_phase_bound (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g l)) (Finsupp.support_mapRange.trans (hg.2 l hl)), reduce_lie_equation, hφ l hl]
    · rw [hg.1 l hl]
  refine LinearMap.ext fun d => ?_
  simpa using (DFunLike.congr_fun e (c.1.symm d)).symm

def projective_line_vector (j : ℕ) : OnePoint (ZMod p) → weighted_polynomial_submodule_of_lattice_pairs p j
  | OnePoint.infty => lie_preservation_equations 1
  | (s : ZMod p) => lie_preservation_equations 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • lie_preservation_equations 1
def finite_point_indicator (j : ℕ) : OnePoint (ZMod p) → weighted_polynomial_submodule_of_lattice_pairs p j
  | OnePoint.infty => lie_preservation_equations 0
  | (_ : ZMod p) => lie_preservation_equations 1

omit [Fact p.Prime] in
theorem even_form_projective_line_vector (v : OnePoint (ZMod p)) : even_coordinate_form (projective_line_vector j v) = projective_linear_combination (even_coordinate_form (lie_preservation_equations 0)) (even_coordinate_form (lie_preservation_equations 1)) v := by
  cases v with
  | infty => rfl
  | coe s => exact (form_add_period even_embedding _ _).trans (by rw [gram_form_smul]; rfl)

omit [Fact p.Prime] in
theorem even_form_finite_point_indicator (v : OnePoint (ZMod p)) : even_coordinate_form (finite_point_indicator j v) = projective_cases (even_coordinate_form (lie_preservation_equations 0)) (even_coordinate_form (lie_preservation_equations 1)) v := by
  cases v <;> rfl

theorem projective_line_combination (v : OnePoint (ZMod p)) :
    reduce_finsupp_mod_prime (projective_line_vector j v) = projective_linear_combination_1 p (Finsupp.single 0 1) (Finsupp.single 1 1) v := by
  cases v with
  | infty => exact reduce_lie_equation 1
  | coe s => exact (reduce_finsupp_mod_prime_add _ _).trans (by rw [reduce_finsupp_smul_1, reduce_lift_eq, reduce_lie_equation, reduce_lie_equation]; rfl)

omit [Fact p.Prime] in
theorem point_support_subset (v : OnePoint (ZMod p)) :
    (projective_line_vector j v).support ⊆ Finset.range 2 ∧ (finite_point_indicator j v).support ⊆ Finset.range 2 := by
  have s : ∀ l < 2, (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p j).support ⊆ Finset.range 2 := fun l hl =>
    Finsupp.support_single_subset.trans (by simpa using hl)
  cases v with
  | infty => exact ⟨s 1 one_lt_two, s 0 two_pos⟩
  | coe c =>
    exact ⟨Finsupp.support_add.trans (Finset.union_subset (s 0 two_pos) (Finsupp.support_smul.trans (s 1 one_lt_two))),
      s 1 one_lt_two⟩

theorem span_first_two_fractions (v : OnePoint (ZMod p)) : ∃ g : fib_100 p j, exists_fraction_of_adjoin_eq g 0 = projective_line_vector j v ∧ exists_fraction_of_adjoin_eq g 1 = finite_point_indicator j v ∧
    Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g '' (({0, 1} : Finset ℕ) : Set ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq (1 : fib_100 p j) '' (({0, 1} : Finset ℕ) : Set ℕ)) := by
  have ind : LinearIndependent (ZMod p) fun l : Fin 2 => reduce_finsupp_mod_prime ((![projective_line_vector j v, finite_point_indicator j v] : Fin 2 → weighted_polynomial_submodule_of_lattice_pairs p j) l) := by
    have e : (fun l : Fin 2 => reduce_finsupp_mod_prime ((![projective_line_vector j v, finite_point_indicator j v] : Fin 2 → weighted_polynomial_submodule_of_lattice_pairs p j) l)) =
        ![reduce_finsupp_mod_prime (projective_line_vector j v), reduce_finsupp_mod_prime (finite_point_indicator j v)] := by
      ext1 l; fin_cases l <;> rfl
    rw [e, projective_line_combination]
    cases v with
    | infty => simpa [projective_linear_combination_1, finite_point_indicator, reduce_lie_equation] using linear_independent_single_pair (p := p) (one_ne_zero (α := ℕ))
    | coe s =>
      rw [LinearIndependent.pair_iff]
      intro a b e
      have e₁ := DFunLike.congr_fun e 0
      have e₂ := DFunLike.congr_fun e 1
      simp [projective_linear_combination_1, finite_point_indicator, reduce_lie_equation] at e₁ e₂
      exact ⟨e₁, by simpa [e₁] using e₂⟩
  obtain ⟨g, hg⟩ := linear_independent_of_local_matrix _ ind Fin.valEmbedding
  have h₀ : exists_fraction_of_adjoin_eq g 0 = projective_line_vector j v := hg 0
  have h₁ : exists_fraction_of_adjoin_eq g 1 = finite_point_indicator j v := hg 1
  refine ⟨g, h₀, h₁, ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_pair, h₀, h₁, is_algebraic_of_polynomial_relation]
  cases v with
  | infty => rw [Set.pair_comm]; rfl
  | coe s =>
    refine Submodule.ext fun x => ?_
    simp only [Submodule.mem_span_pair, projective_line_vector, finite_point_indicator]
    constructor <;> rintro ⟨a, b, rfl⟩
    · exact ⟨a, a * s.val + b, by module⟩
    · exact ⟨a, b - a * s.val, by module⟩

end PrimeLinearIndependence_1

end Ari_102.PrimeLocalAnalysis
