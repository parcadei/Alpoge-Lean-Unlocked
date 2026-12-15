import P.UniformHypersurfaceHypotheses_M11232
import P.ExistsColumnChoiceForDetProduct_M26259
set_option autoImplicit false
set_option linter.deprecated false

open IntermediateField Set UniformBounds_1 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J
namespace ProjectiveVarieties_1.K.has_weierstrass_expansion
variable {k E K σ : Type} [Field k] [Field E] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {O : ValuationSubring K}
theorem mollify_support_and_fderiv {D : σ → Derivation k K K} {u : σ → K} (s : σ → K) (h : ∀ a b, ∃ t ∈ O, D a (u b) = s b * t) : O.valuation (eval_complexity_bound D u) ≤ O.valuation (∏ b, s b) := by
  choose t m e using h
  rw [eval_complexity_bound, show (Matrix.of fun a b => D a (u b)) = Matrix.of fun a b => s b * Matrix.of t a b from Matrix.ext e, Matrix.det_mul_row, map_mul]
  refine mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 ?_)
  rw [Matrix.det_apply']
  exact sum_mem fun τ _ => mul_mem (intCast_mem O _) (prod_mem fun i _ => m _ _)
theorem den (A : Subalgebra k K) [IsFractionRing A K] (fg : A.FG) (D : σ → Derivation k K K) : ∃ c ≠ (0 : K), ∀ i, ∀ a ∈ A, (c • D i) a ∈ A := by
  obtain ⟨S, hS⟩ := fg
  obtain ⟨c, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) fun q : σ × S => D q.1 q.2
  refine ⟨(c : A), fun z => nonZeroDivisors.ne_zero c.2 (Subtype.ext z), fun i a m => ?_⟩
  rw [← hS] at m
  induction m using Algebra.adjoin_induction with
  | mem a m =>
    obtain ⟨b, e⟩ := h (i, ⟨a, m⟩)
    exact (show (b : K) = (((c : A) : K) • D i) a from e) ▸ b.2
  | algebraMap r => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add a b _ _ p q => rw [map_add]; exact add_mem p q
  | mul a b u v p q => rw [Derivation.leibniz]; exact add_mem (mul_mem (hS ▸ u) q) (mul_mem (hS ▸ v) p)
theorem exists_local_derivation_coordinates [CharZero k] (exists_monic_division_degree_bound : valuation_comparison_principle_1) {z : σ → K} {D : σ → Derivation k K K} (exists_valuation_comparison_family : OrthogonalTripotentDecomposition z D) (bounded_complexity_of_uniform_implication : DualDerivationBasis k O) {c : K} (c0 : c ≠ 0)
    (h : ∀ i, ∀ a ∈ O, (c • D i) a ∈ O) : ∃ (u : σ → K) (i : σ), is_valuation_minimal k O u i ∧ siegel_uniformization_1 O (u i) := by
  refine (exists_monic_division_degree_bound k K exists_valuation_comparison_family.fg σ z D exists_valuation_comparison_family O bounded_complexity_of_uniform_implication).resolve_left fun a => ?_
  have := bounded_complexity_of_uniform_implication.1
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨u, m, l⟩ := a ((∏ _b : σ, c⁻¹) * (π : K)⁻¹)
  rw [one_mul, pow_one, map_mul] at l
  have l' := l.trans (mollify_support_and_fderiv (fun _ => c⁻¹) fun a b => ⟨_, h a _ (m b), (inv_mul_cancel_left₀ c0 _).symm⟩)
  rw [mul_le_iff_le_one_right (zero_lt_iff.2 ((map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun _ _ => inv_ne_zero c0))), O.valuation_le_one_iff] at l'
  exact ir.not_isUnit (IsUnit.of_mul_eq_one (⟨_, l'⟩ : O) (Subtype.ext (mul_inv_cancel₀ fun z => ir.ne_zero (Subtype.ext z))))
theorem drop {δ : Derivation k K K} (h : ∀ a ∈ O, δ a ∈ O) {π a : K} (m : π ∈ O) {e : ℕ} (l : O.valuation a ≤ O.valuation π ^ (e + 1)) :
    ∃ t ∈ O, δ a = π ^ e * t := by
  obtain ⟨ε, rfl⟩ := (O.valuation_le_iff a (π ^ (e + 1))).1 (by rwa [map_pow])
  refine ⟨(e + 1 : ℕ) * ε * δ π + π * δ ε, add_mem (mul_mem (mul_mem (natCast_mem O _) ε.2) (h _ m)) (mul_mem m (h _ ε.2)), ?_⟩
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  ring
theorem up (φ : E →+* K) {a b : E} (h : (O.comap φ).valuation a ≤ (O.comap φ).valuation b) : O.valuation (φ a) ≤ O.valuation (φ b) := by
  obtain ⟨t, rfl⟩ := ((O.comap φ).valuation_le_iff a b).1 h
  exact (O.valuation_le_iff _ _).2 ⟨⟨φ t, t.2⟩, (map_mul φ _ _).symm⟩
theorem exists_exponential_counting_parameters {μ e M : ℕ} (p : 0 < μ) (l : μ ≤ e + 1) : (e + 1) * (M - M ⌈/⌉ μ) ≤ e * M := by
  have h : M ≤ μ * (M ⌈/⌉ μ) := le_smul_ceilDiv p
  have := Nat.mul_le_mul_right (M ⌈/⌉ μ) l
  rw [Nat.mul_sub, Nat.succ_mul e M]
  omega
theorem exists_quartic_duplication_matrix (o : UniformHypersurfaceHypotheses) (fin : ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] [IsNoetherianRing R] [IsFractionRing R K] (g : R), g ≠ 0 →
    {O : ValuationSubring K | (IsDiscreteValuationRing O ∧ ∀ z, z ∈ O ↔ ∃ u v : R, O.valuation (algebraMap R K v) = 1 ∧
      z * algebraMap R K v = algebraMap R K u) ∧ O.valuation (algebraMap R K g) ≠ 1}.Finite) : dedekind_ideal_condition_13 := by
  intro k E K _ _ _ _ _ _ _ _ fg p r _ tr q τ D y A _ exists_valuation_comparison_family transformed_component
  have group_action_of_lie_data := o.projective_module_condition k K A transformed_component
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 transformed_component
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing (integralClosure A K) := IsNoetherianRing.of_finite A _
  have : IsFractionRing (integralClosure A K) K := integralClosure.isFractionRing_of_finite_extension K K
  obtain ⟨w, hw⟩ : ∃ w : Fin r → K, IsTranscendenceBasis E w := by
    obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' E K
    obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (hx.cardinalMk_eq_trdeg.trans tr)
    exact ⟨_, (isTranscendenceBasis_equiv e.symm).2 hx⟩
  obtain ⟨L, hL⟩ : ∃ L : ValuationSubring K → Prop, ∀ O, L O ↔ IsDiscreteValuationRing O ∧ ∀ z, z ∈ O ↔ ∃ u v : integralClosure A K,
    O.valuation (algebraMap _ K v) = 1 ∧ z * algebraMap _ K v = algebraMap _ K u := ⟨_, fun _ => Iff.rfl⟩
  have valuation_specialization_of_integral_generator : ∀ O, L O → ∀ δ : Derivation k K K, (∀ a ∈ A, δ a ∈ A) → ∀ a ∈ O, δ a ∈ O := fun O l δ h =>
    (ValuativeIntegrality.exists_column_choice_for_det_product A δ (o.projective_integrality k K A transformed_component δ h) O ((hL O).1 l).2).2
  have bounded_complexity_of_uniform_implication : ∀ O, L O → DualDerivationBasis k O := fun O l => ⟨((hL O).1 l).1, (ValuativeIntegrality.exists_column_choice_for_det_product A 0 (fun _ _ => isIntegral_zero) O ((hL O).1 l).2).1⟩
  have exists_monic_division_degree_bound : ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (_ : σ ≃ Fin r ⊕ Fin p) O, L O → ∃ (u : σ → K) (i : σ), is_valuation_minimal k O u i ∧ siegel_uniformization_1 O (u i) := fun σ _ _ e O l => by
    obtain ⟨D', f, -⟩ := (o.exists_homogeneous_of_bounded_polynomial k K fg σ _ ((isTranscendenceBasis_equiv e).2 (exists_valuation_comparison_family.tb.sumElim_comp hw))).1
    obtain ⟨c, c0, h⟩ := den A transformed_component D'
    exact exists_local_derivation_coordinates o.dvd_of_locally_bounded_ratio f (bounded_complexity_of_uniform_implication O l) c0 fun i => valuation_specialization_of_integral_generator O l _ (h i)
  refine ⟨{O | L O ∧ ¬ ∀ i, algebraMap E K (y i) ∈ O}, ?_, fun O m => ⟨fun a h => (((hL O).1 m.1).2 a).2 ⟨algebraMap A _ ⟨a, h⟩, 1, by simp, mul_one _⟩,
    ⟨_, (exists_monic_division_degree_bound _ finSumFinEquiv.symm O m.1).imp fun _ => Exists.imp fun _ h => h.1⟩, m.2⟩, fun μ M g δ permuted_coordinate_valuation_gap matrix_map_mul_1 exists_congruent_lift_of_small_coordinates hδ => ?_⟩
  · choose s hs using fun i => IsLocalization.surj (nonZeroDivisors (integralClosure A K)) (algebraMap E K (y i))
    refine (finite_iUnion fun i => fin _ K _ (nonZeroDivisors.ne_zero (s i).2.2)).subset fun O m => ?_
    obtain ⟨i, n⟩ := not_forall.1 m.2
    exact mem_iUnion.2 ⟨i, (hL O).1 m.1, fun v => n ((((hL O).1 m.1).2 _).2 ⟨_, _, v, hs i⟩)⟩
  refine ValuativeIntegrality.integral_of_derivation_valuation_bounds A transformed_component group_action_of_lie_data _ fun _ _ _ => o.mem_range_of_mem_all_dvr (integralClosure A K) K _ fun O d h => (O.valuation_le_one_iff _).1 ?_
  have l := (hL O).2 ⟨d, h⟩
  have power_image_mem_subgroup := fun i => valuation_specialization_of_integral_generator O l _ (hδ i)
  obtain ⟨u, i, du, un⟩ := exists_monic_division_degree_bound _ (Equiv.sumComm _ _) O l
  rw [map_mul, map_pow]
  rcases o.finite_bounds_of_algebraic_bounds k E K fg (Fin p) (Fin r) τ u O i exists_valuation_comparison_family.tb du with v | ⟨u₀, -, i₀, -, d₀, n₀, -⟩
  · exact mul_le_one' ((O.valuation_le_one_iff _).2 (v g)) (pow_le_one' ((mollify_support_and_fderiv (fun _ => 1) fun a b => ⟨_, power_image_mem_subgroup a _ (v _), (one_mul _).symm⟩).trans_eq (by simp)) M)
  obtain ⟨r₀, m₀, -⟩ := o.dvd_of_frequently_pow_dvd k E exists_valuation_comparison_family.fg _ _ u₀ i₀ d₀
  have a := ((o.finite_bound_of_analytic_condition k E exists_valuation_comparison_family.fg _ τ D exists_valuation_comparison_family _ r₀).2.1 u₀ i₀ M _ 1 d₀ n₀).1 (exists_congruent_lift_of_small_coordinates _ r₀ _ n₀)
  rw [one_mul, ← map_pow] at a
  replace a := up _ a
  have : Algebra.IsAlgebraic (adjoin k (range τ)) E := exists_valuation_comparison_family.tb.isAlgebraic_field
  have ch : eval_complexity_bound δ (algebraMap E K ∘ u₀) = eval_complexity_bound δ (algebraMap E K ∘ τ) * algebraMap E K (eval_complexity_bound D u₀) := eval_embedding_factorization exists_valuation_comparison_family.dual (IsScalarTower.toAlgHom k E K) δ u₀
  obtain ⟨s, s1, s2⟩ : ∃ s : K, (∀ a, ∃ t ∈ O, δ a (algebraMap E K (u₀ i₀)) = s * t) ∧
      O.valuation s ^ M ≤ O.valuation (algebraMap E K (u₀ i₀)) ^ (M - M ⌈/⌉ μ (O.comap (algebraMap E K))) := by
    by_cases b : ∀ i, algebraMap E K (y i) ∈ O
    · exact ⟨1, fun a => ⟨_, power_image_mem_subgroup a _ (m₀ i₀), (one_mul _).symm⟩, by simp [permuted_coordinate_valuation_gap.2.1 (O.comap (algebraMap E K)) b]⟩
    obtain ⟨e, e1, e2, spe_100⟩ := matrix_map_mul_1 O ⟨l, b⟩
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    refine ⟨u i ^ e, fun a => drop (power_image_mem_subgroup a) ((O.valuation_le_one_iff _).1 un.2.1.le) (e1 _ _ n₀ un).le, ?_⟩
    rw [e1 _ _ n₀ un, map_pow, ← pow_mul, ← pow_mul]
    exact pow_le_pow_right_of_le_one' un.2.1.le (exists_exponential_counting_parameters e2 spe_100)
  have b := mollify_support_and_fderiv (O := O) (D := δ) (u := algebraMap E K ∘ u₀) (fun b => if b = i₀ then s else 1) fun a b => by
    split_ifs with e
    exacts [e ▸ s1 a, ⟨_, power_image_mem_subgroup a _ (m₀ b), (one_mul _).symm⟩]
  rw [Finset.prod_ite_eq', if_pos (Finset.mem_univ _), ch, map_mul] at b
  simp only [map_mul, map_pow] at a
  have c := (pow_le_pow_left' b M).trans s2
  rw [mul_pow] at c
  refine (mul_le_iff_le_one_left (zero_lt_iff.2 (pow_ne_zero (M - M ⌈/⌉ μ (O.comap (algebraMap E K))) ((map_ne_zero O.valuation).2
    ((map_ne_zero (algebraMap E K)).2 n₀.1))))).1 (le_trans ?_ c)
  rw [mul_right_comm, mul_comm]
  exact mul_le_mul_right a _
end ProjectiveVarieties_1.K.has_weierstrass_expansion
