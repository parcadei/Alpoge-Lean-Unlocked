import P.WedgeDerivativePullbackSmul_M00124
import P.AdjoinInvEqAdjoin_M28249
import P.EvalBind_M10242

noncomputable section
namespace w_arith.UniformTestBounds.ValuedPolynomialExtensions_3
open has_bounded_polynomial_representation.V Polynomial IntermediateField IsLocalRing Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] (W : ValuationSubring K) (f : L)

def coordinate_pair_subspace (n : ℕ) : Submodule W L where
  carrier := {x | x ∈ galois_double_theta_translate (n • (exists_monic_division_degree_bound K f)⁻) ∧ ∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun V hV => add_mem (ha.2 V hV) (hb.2 V hV)⟩
  zero_mem' := ⟨zero_mem _, fun V _ => zero_mem _⟩
  smul_mem' c x hx := ⟨(galois_double_theta_translate _).smul_mem (c : K) hx.1, fun V hV => by
    change (c : K) • x ∈ V.V
    rw [Algebra.smul_def]; exact mul_mem ((V.above c).2 c.2) (hx.2 V hV)⟩

theorem exists_pole_bound_and_integral {n : ℕ} {x : L} : x ∈ coordinate_pair_subspace W f n ↔ x ∈ galois_double_theta_translate (n • (exists_monic_division_degree_bound K f)⁻) ∧ ∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V := Iff.rfl

theorem polynomial_valuation_add {x y : L} {p q : K[X]} (hp : polynomial_valuation_condition_at_pair f x p) (hq : polynomial_valuation_condition_at_pair f y q) : polynomial_valuation_condition_at_pair f (x + y) (p + q) := by
  rw [polynomial_valuation_condition_at_pair, map_add, IntermediateField.coe_add, hp, hq, map_add]

theorem polynomial_valuation_smul {x : L} {p : K[X]} (hp : polynomial_valuation_condition_at_pair f x p) (c : K) : polynomial_valuation_condition_at_pair f (c • x) (c • p) := by
  have e : c • x = (algebraMap K K⟮f⟯ c) • x := (algebraMap_smul K⟮f⟯ c x).symm
  rw [polynomial_valuation_condition_at_pair, e, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, hp, map_smul, Algebra.smul_def]
  rfl

theorem polynomial_valuation_mul_generator {x : L} {p : K[X]} (hp : polynomial_valuation_condition_at_pair f x p) : polynomial_valuation_condition_at_pair f (f * x) (X * p) := by
  have e : f * x = (AdjoinSimple.gen K f) • x := rfl
  rw [polynomial_valuation_condition_at_pair, e, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, hp, map_mul, aeval_X]
  rfl

theorem polynomial_valuation_zero : polynomial_valuation_condition_at_pair f (0 : L) (0 : K[X]) := by simp [polynomial_valuation_condition_at_pair]

theorem valuation_polynomial_unique (hf : Transcendental K f) {x : L} {p q : K[X]} (hp : polynomial_valuation_condition_at_pair f x p) (hq : polynomial_valuation_condition_at_pair f x q) :
    p = q := by
  have : aeval f (p - q) = 0 := by rw [map_sub, ← hp, ← hq, sub_self]
  by_contra hpq
  exact hf ⟨p - q, sub_ne_zero.2 hpq, this⟩

variable {d : ℕ} (β : Basis (Fin d) K⟮f⟯ L)

def T (n : ℕ) : Submodule (ResidueField W) (Fin d → (ResidueField W)[X]) where
  carrier := {v | ∃ x ∈ coordinate_pair_subspace W f n, ∃ P : Fin d → W[X], (∀ a, polynomial_valuation_condition_at_pair f (x * β a) ((P a).map (algebraMap W K))) ∧
    v = fun a => (P a).map (residue W)}
  add_mem' := by
    rintro _ _ ⟨x, hx, P, hP, rfl⟩ ⟨y, hy, Q, hQ, rfl⟩
    refine ⟨x + y, add_mem hx hy, P + Q, fun a => ?_, by funext a; simp⟩
    rw [add_mul, Pi.add_apply, Polynomial.map_add]; exact polynomial_valuation_add f (hP a) (hQ a)
  zero_mem' := ⟨0, zero_mem _, 0, fun a => by simpa using polynomial_valuation_zero (K := K) f, by funext a; simp⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, P, hP, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective c
    refine ⟨c • x, Submodule.smul_mem _ c hx, c • P, fun a => ?_, by funext a; simp [Polynomial.map_smul]⟩
    have := polynomial_valuation_smul f (hP a) (c : K)
    rw [Pi.smul_apply, Polynomial.map_smul]
    change polynomial_valuation_condition_at_pair f (((c : K) • x) * β a) _
    rwa [smul_mul_assoc]

variable [IsAlgClosed K] [Mie_100 K L]

theorem coordinate_subspace_le_succ {n : ℕ} (hf : f ≠ 0) : coordinate_pair_subspace W f n ≤ coordinate_pair_subspace W f (n + 1) := fun x hx =>
  ⟨theta_translate_mono (fun P => by
    have := (inverse_degree_bound_condition (k := K) hf).nonneg_of_invariant_approximation P
    simp only [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_succ]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    nlinarith) hx.1, hx.2⟩

theorem mem_space_of_pole_divisor (hf : f ≠ 0) : f ∈ galois_double_theta_translate ((exists_monic_division_degree_bound K f)⁻) := mem_divisor_space_iff.2 fun P => by
  rw [inverse_degree_bound_condition hf P]; exact le_max_right _ _

theorem mul_mem_coordinate_subspace_succ {n : ℕ} (hf : f ≠ 0) (hfc : ∀ V ∈ exists_bounded_irreducible_cover W f, f ∈ V.V) {x : L} (hx : x ∈ coordinate_pair_subspace W f n) :
    f * x ∈ coordinate_pair_subspace W f (n + 1) := by
  refine ⟨?_, fun V hV => mul_mem (hfc V hV) (hx.2 V hV)⟩
  have := mul_mem_divisor_space_add (mem_space_of_pole_divisor f hf) hx.1
  rwa [add_comm, ← succ_nsmul] at this

theorem transform_mono {n : ℕ} (hf : f ≠ 0) : T W f β n ≤ T W f β (n + 1) := by
  rintro _ ⟨x, hx, P, hP, rfl⟩; exact ⟨x, coordinate_subspace_le_succ W f hf hx, P, hP, rfl⟩

theorem variable_smul_mem_succ {n : ℕ} (hf : f ≠ 0) (hfc : ∀ V ∈ exists_bounded_irreducible_cover W f, f ∈ V.V) {v} (wed_100 : v ∈ T W f β n) :
    (X : (ResidueField W)[X]) • v ∈ T W f β (n + 1) := by
  obtain ⟨x, hx, P, hP, rfl⟩ := wed_100
  refine ⟨f * x, mul_mem_coordinate_subspace_succ W f hf hfc hx, fun a => X * P a, fun a => ?_, by funext a; simp⟩
  rw [Polynomial.map_mul, Polynomial.map_X, mul_assoc]; exact polynomial_valuation_mul_generator f (hP a)

theorem transcendental_inverse_valuation_criterion (hf : Transcendental K f)
    (nonvanishing_on_closed_ball_of_frequently : ∀ x, x ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring K) f⁻¹ ↔ ∀ Q : PadicComplexValuation K L, Q.1 f⁻¹ ≤ 1 → Q.1 x ≤ 1)
    (trace_bound_of_entry_bounds : ∀ x ∈ preserves_product_and_polynomial_of_approx (⊤ : Subring K) f⁻¹, ∃ q : K[X], polynomial_valuation_condition_at_pair f⁻¹ x q)
    {C : ℕ} (hC : ∀ a, β a ∈ galois_double_theta_translate (C • (exists_monic_division_degree_bound K f)⁻)) {n : ℕ} {v} (wed_100 : v ∈ T W f β n) (a : Fin d) :
    (v a).natDegree ≤ n + C := by
  obtain ⟨x, hx, P, hP, rfl⟩ := wed_100
  have hm : x * β a ∈ galois_double_theta_translate ((n + C) • (exists_monic_division_degree_bound K f)⁻) := by
    rw [add_smul]; exact mul_mem_divisor_space_add hx.1 (hC a)
  refine (natDegree_map_le).trans ?_
  rw [← natDegree_map_eq_of_injective (f := algebraMap W K) Subtype.val_injective]
  exact inverse_generator_polynomial_bound hf nonvanishing_on_closed_ball_of_frequently trace_bound_of_entry_bounds hm (hP a)

end w_arith.UniformTestBounds.ValuedPolynomialExtensions_3
