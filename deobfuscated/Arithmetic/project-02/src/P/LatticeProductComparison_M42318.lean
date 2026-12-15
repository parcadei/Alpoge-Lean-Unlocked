import P.HyperbolicBoundNonneg_M43332

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {n : ℕ}

def lattice_product_comparison (a : Space_1 (n + 1)) (z : Space_1 n) : Space_1 (n + 1) := Fin.cons (a 0 + ∑ i : Fin n, a i.succ * z i) z

theorem tail_affine_embedding (a : Space_1 (n + 1)) (z : Space_1 n) : Fin.tail (lattice_product_comparison a z) = z := by
  simp [lattice_product_comparison]

theorem differentiable_lattice_product (a : Space_1 (n + 1)) : Differentiable ℂ (lattice_product_comparison a) := by
  refine differentiable_pi.2 (Fin.cases ?_ fun i => ?_)
  · simp only [lattice_product_comparison, Fin.cons_zero]; fun_prop
  · simp only [lattice_product_comparison, Fin.cons_succ]; fun_prop

theorem differentiable_lattice_product_1 (z : Space_1 n) : Differentiable ℂ fun a : Space_1 (n + 1) => lattice_product_comparison a z := by
  refine differentiable_pi.2 (Fin.cases ?_ fun i => ?_)
  · simp only [lattice_product_comparison, Fin.cons_zero]; fun_prop
  · simp only [lattice_product_comparison, Fin.cons_succ]; fun_prop

theorem lattice_product_single_tail (ξ : Space_1 (n + 1)) : lattice_product_comparison (Pi.single 0 (ξ 0)) (Fin.tail ξ) = ξ := by
  simp [lattice_product_comparison]

theorem lattice_comparison_add_smul (a : Space_1 (n + 1)) (u v : Space_1 n) (s : ℂ) : lattice_product_comparison a (u + s • v) =
    lattice_product_comparison a u + s • (Fin.cons (∑ i : Fin n, a i.succ * v i) v : Space_1 (n + 1)) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [lattice_product_comparison, mul_add, Finset.sum_add_distrib, Finset.mul_sum, add_assoc, mul_left_comm]
  · simp [lattice_product_comparison]

theorem norm_sq_le_lattice_transform (a : Space_1 (n + 1)) (z : Space_1 n) : exists_bounded_radical_certificate z ≤ exists_bounded_radical_certificate (lattice_product_comparison a z) := by
  simp [lattice_product_comparison, exists_bounded_radical_certificate, Fin.sum_univ_succ]

theorem affine_embedding_growth_bound (a : Space_1 (n + 1)) : ∃ K ≥ (1 : ℝ), ∀ z, 1 + exists_bounded_radical_certificate (lattice_product_comparison a z) ≤ K * (1 + exists_bounded_radical_certificate z) := by
  refine ⟨1 + exists_bounded_radical_certificate a, by linarith [hyperbolic_bound_nonneg a], fun z => ?_⟩
  have h1 : ‖a 0 + ∑ i : Fin n, a i.succ * z i‖ ≤
      ∑ j : Fin (n + 1), ‖a j‖ * (Fin.cons 1 fun i => ‖z i‖ : Fin (n + 1) → ℝ) j := by
    rw [Fin.sum_univ_succ]
    refine (norm_add_le _ _).trans ?_
    simpa using (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_mul_le (a (Fin.succ i)) (z i))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖a j‖)
    (Fin.cons 1 fun i => ‖z i‖ : Fin (n + 1) → ℝ)
  have h3 : ∑ j, (Fin.cons 1 fun i => ‖z i‖ : Fin (n + 1) → ℝ) j ^ 2 = 1 + exists_bounded_radical_certificate z := by
    simp [exists_bounded_radical_certificate, Fin.sum_univ_succ]
  have h4 : exists_bounded_radical_certificate (lattice_product_comparison a z) = ‖a 0 + ∑ i : Fin n, a i.succ * z i‖ ^ 2 + exists_bounded_radical_certificate z := by
    simp [lattice_product_comparison, exists_bounded_radical_certificate, Fin.sum_univ_succ]
  have h5 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  rw [h3] at h5
  rw [h4]
  change _ ≤ exists_bounded_radical_certificate a * _ at h5
  linarith

variable {X : Type} (U : BoundaryClosedFlags X (n + 1)) (a : Space_1 (n + 1))

theorem eval_slice_discriminant (z : Space_1 n) : MvPolynomial.eval z (U.slice a).Δ = MvPolynomial.eval (lattice_product_comparison a z) U.Δ := by
  have : ∀ j, MvPolynomial.eval z ((Fin.cons (MvPolynomial.C (a 0) + ∑ i : Fin n,
      MvPolynomial.C (a i.succ) * MvPolynomial.X i) MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) j) =
      lattice_product_comparison a z j := Fin.cases (by simp [lattice_product_comparison]) (by simp [lattice_product_comparison])
  change MvPolynomial.eval z (MvPolynomial.aeval _ U.Δ) = _
  induction U.Δ using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X, this]

theorem mem_slice_iff (x : X) : x ∈ (U.slice a).Ω ↔ x ∈ U.Ω ∧ lattice_product_comparison a ((U.slice a).p x) = U.p x := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => (congrFun h 0).symm⟩
  have : lattice_product_comparison a ((U.slice a).p x) = Fin.cons (U.p x 0) (Fin.tail (U.p x)) := by
    rw [h]; rfl
  rw [this, Fin.cons_self_tail]

theorem zero_locus_estimate_affine_cons (z : Space_1 n) : (U.slice a).exists_nearby_value_with_bounded_finset z = U.exists_nearby_value_with_bounded_finset (lattice_product_comparison a z) := by
  ext x
  simp only [BoundaryClosedFlags.exists_nearby_value_with_bounded_finset, mem_inter_iff, mem_slice_iff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨⟨h, h'⟩, rfl⟩
    exact ⟨h, h'.symm⟩
  · rintro ⟨h, h'⟩
    have : (U.slice a).p x = z := by
      change Fin.tail (U.p x) = z
      rw [h', tail_affine_embedding]
    exact ⟨⟨h, by rw [this, h']⟩, this⟩

theorem chart_condition_precomp_embedding [TopologicalSpace X] {O : Set (Space_1 (n + 1))} {σ : Space_1 (n + 1) → X} (h : U.evaluation_chart_condition O σ) :
    (U.slice a).evaluation_chart_condition (lattice_product_comparison a ⁻¹' O) (σ ∘ lattice_product_comparison a) := by
  have hc := (differentiable_lattice_product a).continuous
  refine ⟨h.1.preimage hc, h.2.1.comp hc.continuousOn fun _ hz => hz, fun z hz => ?_⟩
  have : σ (lattice_product_comparison a z) ∈ (U.slice a).exists_nearby_value_with_bounded_finset z := by
    rw [zero_locus_estimate_affine_cons]
    exact h.2.2 _ hz
  exact this

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
