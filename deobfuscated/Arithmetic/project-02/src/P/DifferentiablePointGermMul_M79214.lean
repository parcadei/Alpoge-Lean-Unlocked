import P.HyperbolicBoundNonneg_M43332

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n} {f g : X → ℂ}

theorem evaluation_chart_condition_mono {O O' : Set (Space_1 n)} {σ : Space_1 n → X} (h : U.evaluation_chart_condition O σ) (h_loc_12522 : IsOpen O') (hs : O' ⊆ O) :
    U.evaluation_chart_condition O' σ := ⟨h_loc_12522, h.2.1.mono hs, fun ξ hξ => h.2.2 ξ (hs hξ)⟩

theorem eventually_mem_and_tendsto_chart {O : Set (Space_1 n)} {σ : Space_1 n → X} (h : U.evaluation_chart_condition O σ) {ξ : Space_1 n} (hξ : ξ ∈ O) :
    Tendsto σ (𝓝 ξ) (𝓝[U.Ω] (σ ξ)) :=
  tendsto_nhdsWithin_iff.2 ⟨h.2.1.continuousAt (h.1.mem_nhds hξ),
    mem_of_superset (h.1.mem_nhds hξ) fun ζ hζ => (h.2.2 ζ hζ).1⟩

theorem differentiable_point_germ_congr_2 (hf : U.DifferentiablePointGerm f) (h : EqOn f g U.Ω) : U.DifferentiablePointGerm g := fun O σ hσ =>
  (hf O σ hσ).congr fun ξ hξ => (h (hσ.2.2 ξ hξ).1).symm

theorem differentiable_point_germ_const (c : ℂ) : U.DifferentiablePointGerm fun _ => c := fun _ _ _ => differentiableOn_const c

theorem differentiable_germ_add_1 (hf : U.DifferentiablePointGerm f) (hg : U.DifferentiablePointGerm g) : U.DifferentiablePointGerm fun x => f x + g x := fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

theorem differentiable_point_germ_sub (hf : U.DifferentiablePointGerm f) (hg : U.DifferentiablePointGerm g) : U.DifferentiablePointGerm fun x => f x - g x := fun O σ hσ => (hf O σ hσ).sub (hg O σ hσ)

theorem differentiable_point_germ_mul_1 (hf : U.DifferentiablePointGerm f) (hg : U.DifferentiablePointGerm g) : U.DifferentiablePointGerm fun x => f x * g x := fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

theorem differentiable_germ_pow_1 (hf : U.DifferentiablePointGerm f) (k : ℕ) : U.DifferentiablePointGerm fun x => f x ^ k := fun O σ hσ => (hf O σ hσ).pow k

theorem differentiable_germ_inv (hf : U.DifferentiablePointGerm f) (h : ∀ x ∈ U.Ω, f x ≠ 0) : U.DifferentiablePointGerm fun x => (f x)⁻¹ := fun O σ hσ =>
  (hf O σ hσ).inv fun ξ hξ => h _ (hσ.2.2 ξ hξ).1

theorem differentiable_germ_finset_prod {ι : Type*} {s : Finset ι} {F : ι → X → ℂ} (h : ∀ i ∈ s, U.DifferentiablePointGerm (F i)) :
    U.DifferentiablePointGerm fun x => ∏ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using differentiable_point_germ_const 1
  | cons i s hi ih =>
    simpa [Finset.prod_cons] using
      differentiable_point_germ_mul_1 (h i (Finset.mem_cons_self _ _)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem differentiable_point_germ_comp_1 {S : Set (Space_1 n)} {u : Space_1 n → ℂ} (hu : DifferentiableOn ℂ u S) (hS : MapsTo U.p U.Ω S) :
    U.DifferentiablePointGerm fun x => u (U.p x) := fun O σ hσ => by
  refine (hu.mono fun ξ hξ => ?_).congr fun ξ hξ => ?_
  · exact (hσ.2.2 ξ hξ).2 ▸ hS (hσ.2.2 ξ hξ).1
  · simp only [Function.comp_apply, (hσ.2.2 ξ hξ).2]

theorem differentiable_germ_eval (Q : MvPolynomial (Fin n) ℂ) : U.DifferentiablePointGerm fun x => MvPolynomial.eval (U.p x) Q :=
  differentiable_point_germ_comp_1 (differentiable_mv_polynomial_eval Q).differentiableOn (mapsTo_univ _ _)

omit [TopologicalSpace X] in
private theorem exists_uniform_discriminant_bound {a m : ℕ} {C : ℝ}
    (h : ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + exists_bounded_radical_certificate (U.p x)) ^ m) (k : ℕ) {e : ℕ}
    (he : m + k * U.Δ.totalDegree ≤ e) : ∃ C' > (0 : ℝ), ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + k) * ‖f x‖ ≤ C' * (1 + exists_bounded_radical_certificate (U.p x)) ^ e := by
  obtain ⟨K, hK, hb⟩ := exists_polynomial_norm_bound U.Δ
  refine ⟨K ^ k * max C 1, by positivity, fun x hx => ?_⟩
  have h1 := one_le_one_add_radical_bound (U.p x)
  have h0 := one_add_radical_bound_pos (U.p x)
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + k) * ‖f x‖
      = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ k * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖) := by ring
    _ ≤ (K * (1 + exists_bounded_radical_certificate (U.p x)) ^ U.Δ.totalDegree) ^ k * (max C 1 * (1 + exists_bounded_radical_certificate (U.p x)) ^ m) := by
        refine mul_le_mul (by gcongr; exact hb _) ((h x hx).trans ?_) (by positivity) (by positivity)
        gcongr
        exact le_max_left _ _
    _ = K ^ k * max C 1 * (1 + exists_bounded_radical_certificate (U.p x)) ^ (m + k * U.Δ.totalDegree) := by ring
    _ ≤ K ^ k * max C 1 * (1 + exists_bounded_radical_certificate (U.p x)) ^ e := by gcongr

theorem differentiable_of_polynomial_growth (hf : U.DifferentiablePointGerm f) {a m : ℕ} {C : ℝ}
    (h : ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + exists_bounded_radical_certificate (U.p x)) ^ m) : U.is_differentiable_function f := by
  obtain ⟨C', -, h'⟩ := exists_uniform_discriminant_bound h m (e := (a + m) * (U.Δ.totalDegree + 1)) (by nlinarith [Nat.zero_le a])
  exact ⟨hf, a + m, C', h'⟩

theorem radical_growth_bound (hf : U.is_differentiable_function f) : ∀ᶠ a : ℕ in atTop, ∃ C > (0 : ℝ), ∀ x ∈ U.Ω,
    ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + exists_bounded_radical_certificate (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := by
  obtain ⟨-, a, C, h⟩ := hf
  filter_upwards [eventually_ge_atTop a] with b hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  exact exists_uniform_discriminant_bound h k (by nlinarith [Nat.zero_le k])

theorem coordinate_weighted_bound {ι : Type*} [Finite ι] {F : ι → X → ℂ} (h : ∀ i, U.is_differentiable_function (F i)) :
    ∃ a : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖F i x‖ ≤ C * (1 + exists_bounded_radical_certificate (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := by
  obtain ⟨a, ha⟩ := (eventually_all.2 fun i => radical_growth_bound (h i)).exists
  choose C hC hb using ha
  obtain ⟨B, hB⟩ := (finite_range C).bddAbove
  refine ⟨a, max B 1, by positivity, fun i x hx => (hb i x hx).trans ?_⟩
  have h0 := one_add_radical_bound_pos (U.p x)
  gcongr
  exact (hB (mem_range_self i)).trans (le_max_left _ _)

theorem differentiable_congr_on (hf : U.is_differentiable_function f) (h : EqOn f g U.Ω) : U.is_differentiable_function g := by
  obtain ⟨hh, a, C, hb⟩ := hf
  exact ⟨differentiable_point_germ_congr_2 hh h, a, C, fun x hx => h hx ▸ hb x hx⟩

theorem differentiable_polynomial_eval_2 (Q : MvPolynomial (Fin n) ℂ) : U.is_differentiable_function fun x => MvPolynomial.eval (U.p x) Q := by
  obtain ⟨C, -, hb⟩ := exists_polynomial_norm_bound Q
  exact differentiable_of_polynomial_growth (differentiable_germ_eval Q) (a := 0) (m := Q.totalDegree) (C := C) fun x _ => by simpa using hb (U.p x)

theorem boundary_condition_const (c : ℂ) : U.is_differentiable_function fun _ => c :=
  differentiable_of_polynomial_growth (differentiable_point_germ_const c) (a := 0) (m := 0) (C := ‖c‖) fun x _ => by simp

theorem is_differentiable_function_add (hf : U.is_differentiable_function f) (hg : U.is_differentiable_function g) : U.is_differentiable_function fun x => f x + g x := by
  obtain ⟨a, ⟨C, -, h⟩, C', -, h'⟩ := ((radical_growth_bound hf).and (radical_growth_bound hg)).exists
  refine ⟨differentiable_germ_add_1 hf.1 hg.1, a, C + C', fun x hx => ?_⟩
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h x hx) (h' x hx))
  rw [← mul_add]
  gcongr
  exact norm_add_le _ _

theorem admissible_mul_discriminant (hf : U.is_differentiable_function f) (hg : U.is_differentiable_function g) : U.is_differentiable_function fun x => f x * g x := by
  obtain ⟨hf, a, C, h⟩ := hf
  obtain ⟨hg, b, C', h'⟩ := hg
  refine ⟨differentiable_point_germ_mul_1 hf hg, a + b, C * C', fun x hx => ?_⟩
  have := mul_le_mul (h x hx) (h' x hx) (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans (h x hx))
  rw [norm_mul, pow_add, add_mul, pow_add]
  linarith

theorem differentiable_function_sub (hf : U.is_differentiable_function f) (hg : U.is_differentiable_function g) : U.is_differentiable_function fun x => f x - g x :=
  differentiable_congr_on (is_differentiable_function_add hf (admissible_mul_discriminant (boundary_condition_const (-1)) hg)) fun x _ => by ring

theorem differentiable_function_pow (hf : U.is_differentiable_function f) (k : ℕ) : U.is_differentiable_function fun x => f x ^ k := by
  induction k with
  | zero => simpa using boundary_condition_const 1
  | succ k ih => simpa [pow_succ] using admissible_mul_discriminant ih hf

theorem differentiable_function_sum {ι : Type*} {s : Finset ι} {F : ι → X → ℂ} (h : ∀ i ∈ s, U.is_differentiable_function (F i)) :
    U.is_differentiable_function fun x => ∑ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using boundary_condition_const 0
  | cons i s hi ih =>
    simpa [Finset.sum_cons] using
      is_differentiable_function_add (h i (Finset.mem_cons_self _ _)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem differentiable_function_finset_prod {ι : Type*} {s : Finset ι} {F : ι → X → ℂ} (h : ∀ i ∈ s, U.is_differentiable_function (F i)) :
    U.is_differentiable_function fun x => ∏ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using boundary_condition_const 1
  | cons i s hi ih =>
    simpa [Finset.prod_cons] using
      admissible_mul_discriminant (h i (Finset.mem_cons_self _ _)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem differentiable_inv_discriminant (h : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0) :
    U.is_differentiable_function fun x => (MvPolynomial.eval (U.p x) U.Δ)⁻¹ :=
  differentiable_of_polynomial_growth (differentiable_germ_inv (differentiable_germ_eval U.Δ) h) (a := 1) (m := 0) (C := 1) fun x hx => by
    simp [mul_inv_cancel₀ (norm_ne_zero_iff.2 (h x hx))]

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
