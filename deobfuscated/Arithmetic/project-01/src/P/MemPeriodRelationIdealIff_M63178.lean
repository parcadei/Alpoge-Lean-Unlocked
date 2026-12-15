import P.Core_M60679
import P.DifferentiableThetaValue_M12865
import P.EvalSmulOfHomogeneousTernary_M82021
import P.ExIntMul_M55249
import P.AdjointOrbitDenominatorBound_M88036

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex w_arith.AbelianHeights_1 NumberField Module MvPolynomial

variable {g M k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

variable {L : Type} [Field L]

private theorem mem_period_relation_ideal_iff_1 {i : L →+* ℂ} {P : MvPolynomial (Der_100 g M) L} :
    P ∈ period_relation_ideal L i Ω M ↔ ∀ z, eval (the_102 M Ω z) (map i P) = 0 := by
  rw [period_relation_ideal, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => Eq.congr_left ?_
  rw [eval_map]
  exact eval₂_comp_left (Pi.evalRingHom (fun _ => ℂ) z) _ _ P

theorem period_relation_ideal_prime_1 (i : L →+* ℂ) (h : Siegel_1 Ω) : (period_relation_ideal L i Ω M).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun e => by simpa using mem_period_relation_ideal_iff_1.1 e 0, fun {P Q} e => ?_⟩
  have d (P : MvPolynomial (Der_100 g M) ℂ) : Differentiable ℂ fun z => eval (the_102 M Ω z) P :=
    fun z => (AnalyticOnNhd.eval_mvPolynomial P _ trivial).differentiableAt.comp z
      (differentiable_pi.2 (differentiable_theta_value h) z)
  simp only [mem_period_relation_ideal_iff_1, map_mul, mul_eq_zero] at e ⊢
  by_contra o
  rw [not_or] at o
  have n := MeasureTheory.measure_union_null (volume_zero_set_eq_zero_of_differentiable (d (map i P)) fun k => o.1 (congrFun k))
    (volume_zero_set_eq_zero_of_differentiable (d (map i Q)) fun k => o.2 (congrFun k))
  exact isOpen_univ.measure_ne_zero _ Set.univ_nonempty (MeasureTheory.measure_mono_null (fun z _ => e z) n)

theorem variable_not_mem_period_relation_ideal (i : L →+* ℂ) (h : Siegel_1 Ω) (c : Der_100 g M) : X c ∉ period_relation_ideal L i Ω M := by
  exact fun e => theta_value_ne_zero_2 h c (funext fun z => by simpa using mem_period_relation_ideal_iff_1.1 e z)

private theorem exists_preimage_relation_coefficient (z : AlgebraicPeriodData g (M * k) L) (hM : M ≠ 0) (hk : k ≠ 0) (b : FiniteRelationWitnesses (Fin g) M) :
    ∃ φ, z.i φ = complex_relation_coefficient b := by
  obtain ⟨ζ, e⟩ := z.root
  refine ⟨ζ ^ (k ^ 2 * ∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)), ?_⟩
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have k₀ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rw [map_pow, e, ← zpow_natCast, ← ex_int_mul, complex_relation_coefficient]
  congr 1
  simp only [dotProduct, complex_of_rooted_direction_system, field_range_le_of_ratios_generate]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

private theorem period_eval_coeff_twist (h : Adj_101 Ω) (h₂ : Even M) {Q : MvPolynomial (FiniteRelationWitnesses (Fin g) M) ℂ}
    (hQ : Q.IsHomogeneous k) : Wei_100 M Ω k fun a => eval (fun b => complex_relation_coefficient b * exi_109 M Ω a b) Q :=
  Wei_100.eval (w := 1) (fun b => (Wei_100.const (complex_relation_coefficient b)).mul (weighted_frame_generic_point h h₂ b)) hQ

private theorem exists_relation_over_base_field (i : L →+* ℂ) {α β : Type} [Fintype α] {v : α → β → L} {w : α → ℂ} {a : α}
    (w₀ : w a ≠ 0) (hw : ∀ l, ∑ a, w a * i (v a l) = 0) : ∃ c : α → L, c a ≠ 0 ∧ ∀ l, ∑ a, c a * v a l = 0 := by
  let := i.toAlgebra
  obtain ⟨f, hf⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff L (w a)).1 w₀)
  refine ⟨fun a => f (w a), hf, fun l => ?_⟩
  rw [← map_zero f, ← hw l, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, mul_comm (w a), ← smul_eq_mul, ← map_smul]
  rfl

theorem hom_102 [NumberField L] (z : AlgebraicPeriodData g (M * k) L) (hM : M ≠ 0) (h₂ : Even M) (hk : k ≠ 0)
    {α : Type} [Fintype α] {G : α → MvPolynomial (Der_100 g M) L} (hG : ∀ a, (G a).IsHomogeneous k)
    (hc : (k * M ^ 2) ^ g < Fintype.card α) : ∃ c : α → L, c ≠ 0 ∧ ∑ a, c a • G a ∈ period_relation_ideal L z.i z.Ω M := by
  choose φ hφ using exists_preimage_relation_coefficient z hM hk
  choose x hx _ using polynomial_specialization_condition_holds_9 g M (M * k) L z (mul_ne_zero hM hk) (dvd_mul_right M k)
  choose κ infinite_place_bounds_1 hx using hx
  have value (l) {P : MvPolynomial (Der_100 g M) L} (hP : P.IsHomogeneous k) :
      eval (fun b => complex_relation_coefficient b * exi_109 M z.Ω (torsion_card_le_degree_pow (M * k) l) b) (map z.i P) =
        κ l ^ k * z.i (eval (φ * x l) P) := by
    rw [map_eval, ← eval_smul_of_homogeneous_ternary (hP.map z.i), hx l]
    congr 2
    funext b
    simp only [Pi.smul_apply, Function.comp_apply, Pi.mul_apply, map_mul, hφ, smul_eq_mul]
    ring
  obtain ⟨w, hw, a, w₀⟩ := Fintype.not_linearIndependent_iff.1 fun li => hc.not_ge (by
    simpa using Wei_100.elliptic_relation_descent z.exi_130 h₂ hM hk (fun a => period_eval_coeff_twist z.exi_130 h₂ ((hG a).map z.i)) li)
  obtain ⟨c, c₀, e⟩ := exists_relation_over_base_field z.i (v := fun a l => eval (φ * x l) (G a)) w₀ fun l =>
    mul_left_cancel₀ (pow_ne_zero k (infinite_place_bounds_1 l)) (by
      simpa only [value l (hG _), Finset.mul_sum, mul_left_comm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, mul_zero] using congrFun hw (torsion_card_le_degree_pow (M * k) l))
  have hP : (∑ a, c a • G a).IsHomogeneous k := (homogeneousSubmodule _ L k).sum_mem fun a _ =>
    (homogeneousSubmodule _ L k).smul_mem _ (hG a)
  refine ⟨c, fun o => c₀ (congrFun o a), mem_period_relation_ideal_iff_1.2 fun w => ?_⟩
  have zero : (fun a => eval (fun b => complex_relation_coefficient b * exi_109 M z.Ω a b) (map z.i (∑ a, c a • G a))) = 0 := by
    by_contra o
    obtain ⟨l, hl⟩ := (period_eval_coeff_twist z.exi_130 h₂ (hP.map z.i)).adjoint_orbit_denominator_bound z.exi_130 h₂
      (mul_ne_zero hM hk) dvd_rfl o
    refine hl ?_
    rw [value l hP, show eval (φ * x l) (∑ a, c a • G a) = 0 by simpa [smul_eval] using e l, map_zero,
      mul_zero]
  obtain ⟨P, hper⟩ := z.exi_130.exists_continuous_linear_equiv_uniformization
  obtain ⟨t, rfl⟩ := P.surjective w
  obtain ⟨d, -, hd⟩ := normalized_point_identity (M := M) z.exi_130 t
  rw [hper, show the_102 M z.Ω (eve_101 z.Ω t) = d • fun b => complex_relation_coefficient b * exi_109 M z.Ω t b from
    funext fun b => (hd b).trans (mul_assoc ..), eval_smul_of_homogeneous_ternary (hP.map z.i), congrFun zero t,
    Pi.zero_apply, mul_zero]

end NumberFieldEmbeddings_1
