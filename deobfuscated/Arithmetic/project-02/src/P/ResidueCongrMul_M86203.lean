import P.ExistsRightInverseMinorBound_M05259
import P.ExistsExponentialCountingParameters_M28784

noncomputable section

open Metric Set

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open DenseRationalPlaceSystem
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

section Values
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {R : Subalgebra k K}

private lemma val_eq_hom_of_mem {s : K} (hs : s ∈ R) (φ : TorusCoordinateRealization R) : φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp [TorusCoordinateRealization.val, hs]

private lemma residue_congr_mul {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : TorusCoordinateRealization R) :
    φ.val (s * t) = φ.val s * φ.val t := by
  rw [val_eq_hom_of_mem hs, val_eq_hom_of_mem ht, val_eq_hom_of_mem (R.mul_mem hs ht)]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma valuation_bound_of_curve_expansion {s : K} (hs : s ∈ R) (e : ℕ) (φ : TorusCoordinateRealization R) : φ.val (s ^ e) = φ.val s ^ e := by
  rw [val_eq_hom_of_mem hs, val_eq_hom_of_mem (R.pow_mem hs e)]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ e

private lemma val_100 (φ : TorusCoordinateRealization R) : φ.val (1 : K) = 1 := by
  rw [val_eq_hom_of_mem R.one_mem]
  exact map_one (show R →ₐ[k] ℂ from φ)

private lemma specialization_bound_of_alg_size {s : K} (hs : s ∈ R) (hi : s⁻¹ ∈ R) (eva_108 : s ≠ 0) (φ : TorusCoordinateRealization R) : φ.val s ≠ 0 := by
  intro h0
  have h1 := residue_congr_mul hs hi φ
  rw [mul_inv_cancel₀ eva_108, val_100, h0, zero_mul] at h1
  exact one_ne_zero h1

end Values

section Growth
variable {n : ℕ}

private lemma exists_bounded_radical_certificate_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma exists_boundary_eval_norm_le (P : MvPolynomial (Fin n) ℂ) :
    ∃ C : ℝ, ∀ ξ : Space_1 n, ‖MvPolynomial.eval ξ P‖ ≤ C * (1 + exists_bounded_radical_certificate ξ) ^ P.totalDegree := by
  refine ⟨∑ s ∈ P.support, ‖P.coeff s‖, fun ξ => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + exists_bounded_radical_certificate ξ := le_add_of_nonneg_right (exists_bounded_radical_certificate_nonneg ξ)
  have hξ : ∀ i, ‖ξ i‖ ≤ 1 + exists_bounded_radical_certificate ξ := by
    intro i
    have h2 : ‖ξ i‖ ^ 2 ≤ exists_bounded_radical_certificate ξ :=
      Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖ξ i‖ - 1), norm_nonneg (ξ i)]
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ξ i ^ s i‖ ≤ ∏ i, (1 + exists_bounded_radical_certificate ξ) ^ s i := by
        gcongr with i
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hξ i) _
    _ = (1 + exists_bounded_radical_certificate ξ) ^ (∑ i, s i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + exists_bounded_radical_certificate ξ) ^ P.totalDegree := by
        refine pow_le_pow_right₀ h1 ?_
        have := MvPolynomial.le_totalDegree hs
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private lemma germ_of_radical_bound {X ι : Type} [TopologicalSpace X] [Fintype ι] (U : BoundaryClosedFlags X n)
    (g : ι → X → ℂ) (f : X → ℂ) (m : ℕ) (C : ℝ) (hg : ∀ i, U.is_differentiable_function (g i)) (hf : U.DifferentiablePointGerm f)
    (h : ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * exists_bounded_radical_certificate (fun i => g i x) ^ m) : U.is_differentiable_function f := by
  refine ⟨hf, ?_⟩
  obtain ⟨K, hK⟩ := exists_boundary_eval_norm_le U.Δ
  choose a C' hC' using fun i => (hg i).2
  set D := U.Δ.totalDegree
  set A := ∑ i, a i
  have hP : ∀ x : X, (1 : ℝ) ≤ 1 + exists_bounded_radical_certificate (U.p x) := fun x => le_add_of_nonneg_right (exists_bounded_radical_certificate_nonneg _)
  have h_le_1763 : ∀ i, ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖ ≤
      (max K 0 ^ (A - a i) * max (C' i) 0) * (1 + exists_bounded_radical_certificate (U.p x)) ^ (A * (D + 1)) := by
    intro i x hx
    have hai : a i ≤ A := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
    have hQ : (0 : ℝ) ≤ 1 + exists_bounded_radical_certificate (U.p x) := zero_le_one.trans (hP x)
    have hΔ : ‖MvPolynomial.eval (U.p x) U.Δ‖ ≤ max K 0 * (1 + exists_bounded_radical_certificate (U.p x)) ^ (D + 1) :=
      calc _ ≤ K * (1 + exists_bounded_radical_certificate (U.p x)) ^ D := hK _
        _ ≤ max K 0 * (1 + exists_bounded_radical_certificate (U.p x)) ^ D := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hQ _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hP x) (Nat.le_succ _)) (le_max_right _ _)
    have hgi : ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a i * ‖g i x‖ ≤
        max (C' i) 0 * (1 + exists_bounded_radical_certificate (U.p x)) ^ (a i * (D + 1)) :=
      (hC' i x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hQ _))
    calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖
        = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (A - a i) * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a i * ‖g i x‖) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hai]
      _ ≤ (max K 0 * (1 + exists_bounded_radical_certificate (U.p x)) ^ (D + 1)) ^ (A - a i) *
            (max (C' i) 0 * (1 + exists_bounded_radical_certificate (U.p x)) ^ (a i * (D + 1))) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hΔ _) hgi (by positivity)
            (pow_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg hQ _)) _)
      _ = _ := by
          rw [mul_pow, ← pow_mul, mul_mul_mul_comm, ← pow_add]
          congr 2
          rw [mul_comm (D + 1), ← add_mul, Nat.sub_add_cancel hai]
  set S := ∑ i, (max K 0 ^ (A - a i) * max (C' i) 0) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * exists_bounded_radical_certificate (fun i => g i x) ≤
      S * (1 + exists_bounded_radical_certificate (U.p x)) ^ (2 * (A * (D + 1))) := by
    intro x hx
    rw [show exists_bounded_radical_certificate (fun i => g i x) = ∑ i, ‖g i x‖ ^ 2 from rfl, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * ‖g i x‖ ^ 2
        = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖g i x‖) ^ 2 := by ring
      _ ≤ ((max K 0 ^ (A - a i) * max (C' i) 0) * (1 + exists_bounded_radical_certificate (U.p x)) ^ (A * (D + 1))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (h_le_1763 i x hx) 2
      _ = _ := by ring
  refine ⟨A * m, Real.sqrt (max C 0 * S ^ m), fun x hx => ?_⟩
  have hQ : (0 : ℝ) ≤ 1 + exists_bounded_radical_certificate (U.p x) := zero_le_one.trans (hP x)
  have hM : 0 ≤ max C 0 * S ^ m := mul_nonneg (le_max_right _ _) (pow_nonneg hS _)
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
  calc (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (A * m) * ‖f x‖) ^ 2
      = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A)) ^ m * ‖f x‖ ^ 2 := by ring
    _ ≤ (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A)) ^ m * (max C 0 * exists_bounded_radical_certificate (fun i => g i x) ^ m) :=
        mul_le_mul_of_nonneg_left ((h x hx).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (exists_bounded_radical_certificate_nonneg _) _))) (by positivity)
    _ = max C 0 * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * A) * exists_bounded_radical_certificate (fun i => g i x)) ^ m := by ring
    _ ≤ max C 0 * (S * (1 + exists_bounded_radical_certificate (U.p x)) ^ (2 * (A * (D + 1)))) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity) (exists_bounded_radical_certificate_nonneg _))
          (hsum x hx) m) (le_max_right _ _)
    _ = _ := by rw [mul_pow (Real.sqrt _), Real.sq_sqrt hM]; ring

end Growth

private lemma sum_pow_le_card_pow_mul_sum_1 {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (m : ℕ) : (∑ i, x i) ^ m ≤ (Fintype.card ι : ℝ) ^ m * ∑ i, x i ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [pow_zero, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hm
  rw [zero_add]
  have h1 := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (fun i _ => hx i) j
  rw [Finset.card_univ] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => pow_nonneg (hx i) _))
  exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos) (Nat.le_succ j)

private lemma radical_certificate_prod {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → ℂ) (b : κ → ℂ) :
    exists_bounded_radical_certificate (fun p : ι × κ => a p.1 * b p.2) = exists_bounded_radical_certificate a * exists_bounded_radical_certificate b := by
  simp only [exists_bounded_radical_certificate, Fintype.sum_prod_type, norm_mul, mul_pow, Finset.sum_mul_sum]

private lemma radical_product_assoc {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → ℂ) (b : κ → ℂ)
    (d : μ → ℂ) : exists_bounded_radical_certificate (fun p : ι × κ × μ => a p.1 * (b p.2.1 * d p.2.2)) = exists_bounded_radical_certificate a * (exists_bounded_radical_certificate b * exists_bounded_radical_certificate d) := by
  have h := radical_certificate_prod a (fun q : κ × μ => b q.1 * d q.2)
  rw [radical_certificate_prod b d] at h
  exact h

private lemma exponential_log_ratio_bound {V X₀ X₁ X₄ Q : ℝ} (hV : 0 < V) (h₀ : 0 < X₀) (h₁ : 0 < X₁) (h₄ : 0 < X₄)
    (hQ : 0 < Q) (c M j e r : ℕ) :
    Real.exp ((M : ℝ) * (Real.log V - c * Real.log Q) - j * (Real.log X₀ - Real.log X₁) - e * Real.log X₄ +
      r * Real.log (1 + X₄)) * (X₀ ^ j * X₄ ^ e * Q ^ (c * M)) = V ^ M * X₁ ^ j * (1 + X₄) ^ r := by
  have h_le_3817 : 0 < 1 + X₄ := by linarith
  have key : (M : ℝ) * (Real.log V - c * Real.log Q) - j * (Real.log X₀ - Real.log X₁) - e * Real.log X₄ +
      r * Real.log (1 + X₄) =
        Real.log (V ^ M * X₁ ^ j * (1 + X₄) ^ r) - Real.log (X₀ ^ j * X₄ ^ e * Q ^ (c * M)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    push_cast
    ring
  rw [key, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  exact div_mul_cancel₀ _ (by positivity)

section Values
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {R : Subalgebra k K}

private lemma radical_certificate_pos {ι : Type} [Fintype ι] (g : ι → K) (i : ι) (hg : g i ∈ R) (hi : (g i)⁻¹ ∈ R)
    (eva_108 : g i ≠ 0) (φ : TorusCoordinateRealization R) : 0 < exists_bounded_radical_certificate (φ.exi_110 g) := by
  have h1 := Finset.single_le_sum (f := fun j => ‖φ.exi_110 g j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  refine lt_of_lt_of_le ?_ h1
  have := specialization_bound_of_alg_size hg hi eva_108 φ
  simp only [TorusCoordinateRealization.exi_110]
  positivity

private lemma norm_sq_le_radical_bound {ι : Type} [Fintype ι] (g : ι → K) (i : ι) (φ : TorusCoordinateRealization R) :
    ‖φ.val (g i)‖ ^ 2 ≤ exists_bounded_radical_certificate (φ.exi_110 g) :=
  Finset.single_le_sum (f := fun j => ‖φ.exi_110 g j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

end Values

theorem valuation_derivative_polynomial_estimate : differential_form_condition := by
  intro _ _ k K _ _ _ _ n c P A a affine_lie_morphism_of_torsion_fixed R U h_loc_15316 h_loc_1676 h_loc_20504 _ h_loc_8030 h_loc_11357 h_loc_17422 _ M j e r hex
  obtain ⟨h, ⟨h_loc_23680, house_zero_2, C, hC⟩, eva_108⟩ := hex
  have hw : ∀ i, A.w i ∈ R := h_loc_8030.1
  have hσ : ∀ b, A.σ b ∈ R := fun b => hw _
  have h_loc_16034 : ∀ b, A.ring b ≤ R := fun b => Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    show A.w i / A.σ b ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (hw i) (h_loc_8030.2.2 b).1)
  have hz : ∀ b i, A.z b i ∈ R := fun b i => h_loc_16034 b ((A.exists_chart_for_parameter_fiber b).2.mem i).1
  have h_loc_3489 : ∀ b, exists_mul_representative (a b) (A.z b) ∈ R ∧ (exists_mul_representative (a b) (A.z b))⁻¹ ∈ R := by
    intro b
    refine ⟨R.prod_mem fun i _ => hz b i, ?_⟩
    rw [exists_mul_representative, ← Finset.prod_inv_distrib]
    exact R.prod_mem fun i _ => (h_loc_8030.2.2 b).2.2.2 i
  have hL : ∀ b, integral_polynomial_coefficient A a b ∈ R ∧ (integral_polynomial_coefficient A a b)⁻¹ ∈ R := by
    intro b
    have h1 := h_loc_8030.2.2 b
    refine ⟨?_, ?_⟩
    · show A.compact_chart_density_gluing b / exists_mul_representative (a b) (A.z b) ∈ R
      rw [div_eq_mul_inv]
      exact R.mul_mem h1.2.1 (h_loc_3489 b).2
    · show (A.compact_chart_density_gluing b / exists_mul_representative (a b) (A.z b))⁻¹ ∈ R
      rw [inv_div, div_eq_mul_inv]
      exact R.mul_mem (h_loc_3489 b).1 h1.2.2.1
  set V : Fin A.N → K := fun b => A.σ b ^ c * integral_polynomial_coefficient A a b with h_arg_13208
  have hS : ∀ b, V b ∈ R ∧ (V b)⁻¹ ∈ R ∧ V b ≠ 0 := by
    intro b
    refine ⟨R.mul_mem (R.pow_mem (hσ b) c) (hL b).1, ?_, mul_ne_zero (pow_ne_zero _ (A.ne b)) (h_loc_20504 b).1⟩
    show (A.σ b ^ c * integral_polynomial_coefficient A a b)⁻¹ ∈ R
    rw [mul_inv, ← inv_pow]
    exact R.mul_mem (R.pow_mem (h_loc_8030.2.2 b).1 c) (hL b).2
  set W : Fin (P.len + 1) → K := Fin.cons 1 (P.w 4) with h_loc_14994
  have analytic_compatibility_1 : ∀ p, W p ∈ R := by
    intro p
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨p, rfl⟩
    · simp [W]
    · simpa [W] using (h_loc_11357 4 p).1
  obtain ⟨b₀, -⟩ := h_loc_1676.1 ⊤ (fun _ => ValuationSubring.mem_top _)
  have hN : Nonempty (Fin A.N) := ⟨b₀⟩
  have hlen : Nonempty (Fin P.len) := ⟨affine_lie_morphism_of_torsion_fixed b₀ 0⟩
  have hu : ∀ φ : TorusCoordinateRealization R, exists_bounded_radical_certificate (φ.exi_110 (A.w ∘ A.o)) = 1 + exists_bounded_radical_certificate (U.p φ) := by
    intro φ
    rw [h_loc_17422.proj]
    simp only [exists_bounded_radical_certificate, TorusCoordinateRealization.exi_110, Fin.sum_univ_succ, Function.comp_apply, A.one, val_100, norm_one, one_pow]
    rfl
  have hP : ∀ φ : TorusCoordinateRealization R, 0 < 1 + exists_bounded_radical_certificate (U.p φ) := fun φ =>
    add_pos_of_pos_of_nonneg one_pos (exists_bounded_radical_certificate_nonneg _)
  have hW : ∀ φ : TorusCoordinateRealization R, exists_bounded_radical_certificate (φ.exi_110 W) = 1 + exists_bounded_radical_certificate (φ.exi_110 (P.w 4)) := by
    intro φ
    simp only [exists_bounded_radical_certificate, TorusCoordinateRealization.exi_110, W, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, val_100, norm_one, one_pow]
  have hV : ∀ φ : TorusCoordinateRealization R, 0 < exists_bounded_radical_certificate (φ.exi_110 V) := fun φ => radical_certificate_pos V b₀ (hS b₀).1 (hS b₀).2.1 (hS b₀).2.2 φ
  have hpos : ∀ i (φ : TorusCoordinateRealization R), 0 < exists_bounded_radical_certificate (φ.exi_110 (P.w i)) := fun i φ =>
    radical_certificate_pos _ (affine_lie_morphism_of_torsion_fixed b₀ i) (h_loc_11357 i _).1 (h_loc_11357 i _).2 ((h_loc_15316 b₀).1 i).1 φ
  obtain ⟨h_arg_1733, h_arg_3289, h_arg_6183⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : TorusCoordinateRealization R) b,
      ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + exists_bounded_radical_certificate (U.p φ)) := by
    have := fun b => h_loc_17422.absolute_value_extension_estimate (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun i => hw _) (hσ b) (A.dom (A.s b)).1
    choose B hB using this
    refine ⟨∑ b, max (B b) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _, fun φ b => ?_⟩
    have hP0 := (hP φ).le
    calc ‖φ.val (A.σ b)‖ ^ 2 ≤ B b * (1 + exists_bounded_radical_certificate (U.p φ)) := by rw [← hu]; exact hB b φ
      _ ≤ max (B b) 0 * (1 + exists_bounded_radical_certificate (U.p φ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hP0
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun b => max (B b) 0) (fun  b _ => le_max_right (B b) 0)
            (Finset.mem_univ b)) hP0
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ φ : TorusCoordinateRealization R, Real.exp (target A P a U c M j e r φ) *
      (exists_bounded_radical_certificate (φ.exi_110 (P.w 0)) ^ j * exists_bounded_radical_certificate (φ.exi_110 (P.w 4)) ^ e * (1 + exists_bounded_radical_certificate (U.p φ)) ^ (c * M)) =
        exists_bounded_radical_certificate (φ.exi_110 V) ^ M * exists_bounded_radical_certificate (φ.exi_110 (P.w 1)) ^ j * (1 + exists_bounded_radical_certificate (φ.exi_110 (P.w 4))) ^ r := by
    intro φ
    have := exponential_log_ratio_bound (hV φ) (hpos 0 φ) (hpos 1 φ) (hpos 4 φ) (hP φ) c M j e r
    simp only [target, transcendental_reciprocal_coprime, weighted_sum_condition.exists_embedding_transcendental_image, weighted_sum_condition.exi_138, BoundaryClosedFlags.α, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at this ⊢
    exact this
  have h_loc_3471 : ∀ φ ∈ U.Ω, ‖h φ‖ ^ 2 *
      (exists_bounded_radical_certificate (φ.exi_110 (P.w 0)) ^ j * exists_bounded_radical_certificate (φ.exi_110 (P.w 4)) ^ e * (1 + exists_bounded_radical_certificate (U.p φ)) ^ (c * M)) ≤
        max C 0 * (exists_bounded_radical_certificate (φ.exi_110 V) ^ M * exists_bounded_radical_certificate (φ.exi_110 (P.w 1)) ^ j * (1 + exists_bounded_radical_certificate (φ.exi_110 (P.w 4))) ^ r) := by
    intro φ hφ
    rw [← parabolic_lie_automorphism_exp_of_nilpotent_ad φ, ← mul_assoc (max C 0)]
    refine mul_le_mul_of_nonneg_right ((hC φ hφ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) ?_
    exact mul_nonneg (mul_nonneg (pow_nonneg (hpos 0 φ).le _) (pow_nonneg (hpos 4 φ).le _))
      (pow_nonneg (hP φ).le _)
  set u : K := P.w 0 (affine_lie_morphism_of_torsion_fixed b₀ 0) ^ j * P.w 4 (affine_lie_morphism_of_torsion_fixed b₀ 4) ^ e with h_arg_9824
  have h_mem_55 : u ∈ R := R.mul_mem (R.pow_mem (h_loc_11357 0 _).1 _) (R.pow_mem (h_loc_11357 4 _).1 _)
  have h_mem_143 : u⁻¹ ∈ R := by
    rw [h_arg_9824, mul_inv, ← inv_pow, ← inv_pow]
    exact R.mul_mem (R.pow_mem (h_loc_11357 0 _).2 _) (R.pow_mem (h_loc_11357 4 _).2 _)
  have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero _ ((h_loc_15316 b₀).1 0).1) (pow_ne_zero _ ((h_loc_15316 b₀).1 4).1)
  set G : Fin A.N ⊕ Fin P.len ⊕ Fin (P.len + 1) ⊕ Unit → K :=
    Sum.elim V (Sum.elim (P.w 1) (Sum.elim W fun _ => u⁻¹)) with h_loc_7129
  have h_loc_24413 : ∀ i, G i ∈ R := by
    rintro (b | p | p | -)
    · exact (hS b).1
    · exact (h_loc_11357 1 p).1
    · exact analytic_compatibility_1 p
    · exact h_mem_143
  have h_loc_11854 : ∀ φ : TorusCoordinateRealization R, exists_bounded_radical_certificate (fun i => φ.val (G i)) =
      exists_bounded_radical_certificate (φ.exi_110 V) + (exists_bounded_radical_certificate (φ.exi_110 (P.w 1)) + (exists_bounded_radical_certificate (φ.exi_110 W) + ‖φ.val u⁻¹‖ ^ 2)) := by
    intro φ
    simp only [exists_bounded_radical_certificate, Fintype.sum_sum_type, G, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton, TorusCoordinateRealization.exi_110]
  have h_loc_18733 : U.is_differentiable_function h := by
    refine germ_of_radical_bound U (fun i φ => φ.val (G i)) h (M + j + r + 1) (max C 0)
      (fun i => h_loc_17422.germ_control_of_bounded_norm _ (h_loc_24413 i)) h_loc_23680 (fun φ hφ => ?_)
    set S := exists_bounded_radical_certificate (fun i => φ.val (G i))
    have hS0 : 0 ≤ S := exists_bounded_radical_certificate_nonneg _
    have hn1 := exists_bounded_radical_certificate_nonneg (φ.exi_110 V)
    have hn2 := exists_bounded_radical_certificate_nonneg (φ.exi_110 (P.w 1))
    have hn3 := exists_bounded_radical_certificate_nonneg (φ.exi_110 W)
    have h_le_4618 : 0 ≤ ‖φ.val u⁻¹‖ ^ 2 := sq_nonneg _
    have hsum := h_loc_11854 φ
    have h_le_3214 : exists_bounded_radical_certificate (φ.exi_110 V) ≤ S := by linarith
    have h_loc_20897 : exists_bounded_radical_certificate (φ.exi_110 (P.w 1)) ≤ S := by linarith
    have h_loc_8291 : 1 + exists_bounded_radical_certificate (φ.exi_110 (P.w 4)) ≤ S := by rw [← hW φ]; linarith
    have hiS : ‖φ.val u⁻¹‖ ^ 2 ≤ S := by linarith
    have h_ne_zero_489 : ‖φ.val u‖ ^ 2 * ‖φ.val u⁻¹‖ ^ 2 = 1 := by
      rw [← mul_pow, ← norm_mul, ← residue_congr_mul h_mem_55 h_mem_143, mul_inv_cancel₀ hu0, val_100, norm_one, one_pow]
    have h_le_3400 : ‖h φ‖ ^ 2 * ‖φ.val u‖ ^ 2 ≤
        max C 0 * (exists_bounded_radical_certificate (φ.exi_110 V) ^ M * exists_bounded_radical_certificate (φ.exi_110 (P.w 1)) ^ j * (1 + exists_bounded_radical_certificate (φ.exi_110 (P.w 4))) ^ r) := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (h_loc_3471 φ hφ)
      have com_102 : ‖φ.val u‖ ^ 2 = (‖φ.val (P.w 0 (affine_lie_morphism_of_torsion_fixed b₀ 0))‖ ^ 2) ^ j * (‖φ.val (P.w 4 (affine_lie_morphism_of_torsion_fixed b₀ 4))‖ ^ 2) ^ e := by
        rw [h_arg_9824, residue_congr_mul (R.pow_mem (h_loc_11357 0 _).1 _) (R.pow_mem (h_loc_11357 4 _).1 _), valuation_bound_of_curve_expansion (h_loc_11357 0 _).1,
          valuation_bound_of_curve_expansion (h_loc_11357 4 _).1, norm_mul, norm_pow, norm_pow]
        ring
      rw [com_102]
      calc (‖φ.val (P.w 0 (affine_lie_morphism_of_torsion_fixed b₀ 0))‖ ^ 2) ^ j * (‖φ.val (P.w 4 (affine_lie_morphism_of_torsion_fixed b₀ 4))‖ ^ 2) ^ e
          ≤ exists_bounded_radical_certificate (φ.exi_110 (P.w 0)) ^ j * exists_bounded_radical_certificate (φ.exi_110 (P.w 4)) ^ e :=
            mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (norm_sq_le_radical_bound _ _ φ) _)
              (pow_le_pow_left₀ (sq_nonneg _) (norm_sq_le_radical_bound _ _ φ) _) (pow_nonneg (sq_nonneg _) _)
              (pow_nonneg (hpos 0 φ).le _)
        _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (pow_nonneg (hpos 0 φ).le _) (pow_nonneg (hpos 4 φ).le _))
            (one_le_pow₀ (le_add_of_nonneg_right (exists_bounded_radical_certificate_nonneg _)))
    calc ‖h φ‖ ^ 2 = ‖h φ‖ ^ 2 * ‖φ.val u‖ ^ 2 * ‖φ.val u⁻¹‖ ^ 2 := by rw [mul_assoc, h_ne_zero_489, mul_one]
      _ ≤ max C 0 * (exists_bounded_radical_certificate (φ.exi_110 V) ^ M * exists_bounded_radical_certificate (φ.exi_110 (P.w 1)) ^ j * (1 + exists_bounded_radical_certificate (φ.exi_110 (P.w 4))) ^ r) *
          ‖φ.val u⁻¹‖ ^ 2 := mul_le_mul_of_nonneg_right h_le_3400 h_le_4618
      _ ≤ max C 0 * (S ^ M * S ^ j * S ^ r) * S := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul
            (pow_le_pow_left₀ hn1 h_le_3214 _) (pow_le_pow_left₀ hn2 h_loc_20897 _) (pow_nonneg hn2 _) (pow_nonneg hS0 _))
            (pow_le_pow_left₀ (by linarith [exists_bounded_radical_certificate_nonneg (φ.exi_110          (P.w 4))]) h_loc_8291 _)
            (pow_nonneg (by linarith [exists_bounded_radical_certificate_nonneg (φ.exi_110 (P.w           4))]) _)
            (mul_nonneg (pow_nonneg hS0 _) (pow_nonneg hS0 _))) (le_max_right _ _)) hiS h_le_4618
            (mul_nonneg (le_max_right _ _) (by positivity))
      _ = max C 0 * S ^ (M + j + r + 1) := by ring
  have h_ne_zero_784 : ∃ φ ∈ U.Ω, h φ ≠ 0 := by
    obtain ⟨φ, hφ⟩ : ∃ φ, h φ ≠ 0 := by
      by_contra H
      push Not at H
      exact eva_108 (funext H)
    exact ⟨φ, by_contra fun h' => hφ (house_zero_2 φ h'), hφ⟩
  obtain ⟨f, eq_zero_of_rat_mul_integral, hf⟩ := h_loc_17422.submodule_descent h h_loc_18733 h_ne_zero_784
  refine ⟨f, eq_zero_of_rat_mul_integral, fun O b hO B hB finsupp_identity l p => ?_⟩
  have hdom := hf (Fin A.N × Fin P.len × Fin (P.len + 1))
    (fun q => V q.1 ^ M * (P.w 1 q.2.1 ^ j * W q.2.2 ^ r)) (P.w 0 l ^ j * P.w 4 p ^ e * A.σ b ^ (c * M))
    (h_arg_1733 ^ (c * M) * (max C 0 * (((Fintype.card (Fin A.N) : ℝ) ^ M) * (((Fintype.card (Fin P.len) : ℝ) ^ j) *
      ((Fintype.card (Fin (P.len + 1)) : ℝ) ^ r)))))
    (fun q => R.mul_mem (R.pow_mem (hS q.1).1 _) (R.mul_mem (R.pow_mem (h_loc_11357 1 _).1 _) (R.pow_mem (analytic_compatibility_1 _) _)))
    (R.mul_mem (R.mul_mem (R.pow_mem (h_loc_11357 0 l).1 _) (R.pow_mem (h_loc_11357 4 p).1 _)) (R.pow_mem (hσ b) _))
    (fun φ hφ => ?_)
  · obtain ⟨⟨b', l', p'⟩, hi⟩ := hdom O (fun x => hO _ ((A.ring b).algebraMap_mem x))
    refine ⟨l', ?_⟩
    set v := O.valuation
    have h_loc_8803 : v (A.σ b) ^ (c * M) ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (A.ne b))
    have hlo_102 : v (V b') ≤ v (V b) := by
      have ht := (O.valuation_le_one_iff _).2 (hO _ ((h_loc_20504 b').2 b))
      have heq : V b' = (A.σ b' / A.σ b) ^ c * (integral_polynomial_coefficient A a b' / integral_polynomial_coefficient A a b) * V b := by
        have h_lt_325 := (h_loc_20504 b).1
        have h_le_6533 : A.σ b ≠ 0 := A.ne b
        simp only [V, div_pow]
        field_simp
      rw [heq, map_mul]
      exact mul_le_of_le_one_left' ht
    have h_loc_3366 : v (W p') ≤ B := by
      rcases Fin.eq_zero_or_eq_succ p' with rfl | ⟨p'', rfl⟩
      · simpa [W] using hB
      · simpa [W] using finsupp_identity p''
    have h2 : v (A.σ b) ^ (c * M) * v (P.w 0 l ^ j * P.w 4 p ^ e * f) ≤
        v (A.σ b) ^ (c * M) * (v (P.w 1 l') ^ j * B ^ r * v (integral_polynomial_coefficient A a b) ^ M) := by
      calc _ = v (f * (P.w 0 l ^ j * P.w 4 p ^ e * A.σ b ^ (c * M))) := by
            simp only [map_mul, map_pow]; ac_rfl
        _ ≤ _ := hi
        _ = v (V b') ^ M * (v (P.w 1 l') ^ j * v (W p') ^ r) := by simp only [map_mul, map_pow]
        _ ≤ v (V b) ^ M * (v (P.w 1 l') ^ j * B ^ r) :=
            mul_le_mul' (pow_le_pow_left' hlo_102 M) (mul_le_mul' le_rfl (pow_le_pow_left' h_loc_3366 r))
        _ = _ := by
            simp only [V, map_mul, map_pow]
            rw [mul_pow, ← pow_mul, mul_comm c M]
            simp only [mul_comm, mul_left_comm, mul_assoc]
    calc _ = (v (A.σ b) ^ (c * M))⁻¹ * (v (A.σ b) ^ (c * M) * v (P.w 0 l ^ j * P.w 4 p ^ e * f)) :=
          (inv_mul_cancel_left₀ h_loc_8803 _).symm
      _ ≤ (v (A.σ b) ^ (c * M))⁻¹ * (v (A.σ b) ^ (c * M) * (v (P.w 1 l') ^ j * B ^ r * v (integral_polynomial_coefficient A a b) ^ M)) :=
          mul_le_mul' le_rfl h2
      _ = _ := inv_mul_cancel_left₀ h_loc_8803 _
  have hg : exists_bounded_radical_certificate (φ.exi_110 fun q : Fin A.N × Fin P.len × Fin (P.len + 1) => V q.1 ^ M * (P.w 1 q.2.1 ^ j * W q.2.2 ^ r)) =
      (∑ b, (‖φ.val (V b)‖ ^ 2) ^ M) * ((∑ l, (‖φ.val (P.w 1 l)‖ ^ 2) ^ j) * ∑ p, (‖φ.val (W p)‖ ^ 2) ^ r) := by
    have ev : (φ.exi_110 fun q : Fin A.N × Fin P.len × Fin (P.len + 1) => V q.1 ^ M * (P.w 1 q.2.1 ^ j * W q.2.2 ^ r)) =
        fun q => φ.val (V q.1) ^ M * (φ.val (P.w 1 q.2.1) ^ j * φ.val (W q.2.2) ^ r) := by
      funext q
      simp only [TorusCoordinateRealization.exi_110]
      rw [residue_congr_mul (R.pow_mem (hS q.1).1 _) (R.mul_mem (R.pow_mem (h_loc_11357 1 _).1 _) (R.pow_mem (analytic_compatibility_1 _) _)),
        residue_congr_mul (R.pow_mem (h_loc_11357 1 _).1 _) (R.pow_mem (analytic_compatibility_1 _) _), valuation_bound_of_curve_expansion (hS q.1).1, valuation_bound_of_curve_expansion (h_loc_11357 1 _).1,
        valuation_bound_of_curve_expansion (analytic_compatibility_1 _)]
    rw [ev, radical_product_assoc (fun b => φ.val (V b) ^ M) (fun l => φ.val (P.w 1 l) ^ j) (fun p => φ.val (W p) ^ r)]
    simp only [exists_bounded_radical_certificate, norm_pow]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hV1 := sum_pow_le_card_pow_mul_sum_1 (fun b : Fin A.N => ‖φ.val (V b)‖ ^ 2) (fun _ => sq_nonneg _) M
  have polynomial_condition_6 := sum_pow_le_card_pow_mul_sum_1 (fun l : Fin P.len => ‖φ.val (P.w 1 l)‖ ^ 2) (fun _ => sq_nonneg _) j
  have h_loc_295 := sum_pow_le_card_pow_mul_sum_1 (fun p : Fin (P.len + 1) => ‖φ.val (W p)‖ ^ 2) (fun _ => sq_nonneg _) r
  have polynomial_eval_at_point : exists_bounded_radical_certificate (φ.exi_110 V) = ∑ b, ‖φ.val (V b)‖ ^ 2 := rfl
  have e1 : exists_bounded_radical_certificate (φ.exi_110 (P.w 1)) = ∑ l, ‖φ.val (P.w 1 l)‖ ^ 2 := rfl
  have hlo_145 : 1 + exists_bounded_radical_certificate (φ.exi_110 (P.w 4)) = ∑ p, ‖φ.val (W p)‖ ^ 2 := (hW φ).symm
  have h_ne_zero_173 : 0 ≤ ‖h φ‖ ^ 2 := sq_nonneg _
  have hs : ‖h φ * φ.val (P.w 0 l ^ j * P.w 4 p ^ e * A.σ b ^ (c * M))‖ ^ 2 =
      ‖h φ‖ ^ 2 * ((‖φ.val (P.w 0 l)‖ ^ 2) ^ j * (‖φ.val (P.w 4 p)‖ ^ 2) ^ e * (‖φ.val (A.σ b)‖ ^ 2) ^ (c * M)) := by
    rw [residue_congr_mul (R.mul_mem (R.pow_mem (h_loc_11357 0 l).1 _) (R.pow_mem (h_loc_11357 4 p).1 _)) (R.pow_mem (hσ b) _),
      residue_congr_mul (R.pow_mem (h_loc_11357 0 l).1 _) (R.pow_mem (h_loc_11357 4 p).1 _), valuation_bound_of_curve_expansion (h_loc_11357 0 l).1, valuation_bound_of_curve_expansion (h_loc_11357 4 p).1,
      valuation_bound_of_curve_expansion (hσ b)]
    simp only [norm_mul, norm_pow]
    ring
  rw [hs, hg]
  have form_nonneg_of_mem := (hpos 0 φ).le
  have h_le_4618 := (hpos 4 φ).le
  calc ‖h φ‖ ^ 2 * ((‖φ.val (P.w 0 l)‖ ^ 2) ^ j * (‖φ.val (P.w 4 p)‖ ^ 2) ^ e * (‖φ.val (A.σ b)‖ ^ 2) ^ (c * M))
      ≤ ‖h φ‖ ^ 2 * (exists_bounded_radical_certificate (φ.exi_110 (P.w 0)) ^ j * exists_bounded_radical_certificate (φ.exi_110 (P.w 4)) ^ e * (h_arg_1733 * (1 + exists_bounded_radical_certificate (U.p φ))) ^ (c * M)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul
          (pow_le_pow_left₀ (sq_nonneg _) (norm_sq_le_radical_bound _ _ φ) _)
          (pow_le_pow_left₀ (sq_nonneg _) (norm_sq_le_radical_bound _ _ φ) _) (pow_nonneg (sq_nonneg _) _)
          (pow_nonneg form_nonneg_of_mem _)) (pow_le_pow_left₀ (sq_nonneg _) (h_arg_6183 φ b) _) (pow_nonneg (sq_nonneg _) _)
          (mul_nonneg (pow_nonneg form_nonneg_of_mem _) (pow_nonneg h_le_4618 _))) h_ne_zero_173
    _ = h_arg_1733 ^ (c * M) * (‖h φ‖ ^ 2 *
          (exists_bounded_radical_certificate (φ.exi_110 (P.w 0)) ^ j * exists_bounded_radical_certificate (φ.exi_110 (P.w 4)) ^ e * (1 + exists_bounded_radical_certificate (U.p φ)) ^ (c * M))) := by
        rw [mul_pow]; ring
    _ ≤ h_arg_1733 ^ (c * M) * (max C 0 *
          (exists_bounded_radical_certificate (φ.exi_110 V) ^ M * exists_bounded_radical_certificate (φ.exi_110 (P.w 1)) ^ j * (1 + exists_bounded_radical_certificate (φ.exi_110 (P.w 4))) ^ r)) :=
        mul_le_mul_of_nonneg_left (h_loc_3471 φ hφ) (pow_nonneg h_arg_3289 _)
    _ ≤ h_arg_1733 ^ (c * M) * (max C 0 * (((Fintype.card (Fin A.N) : ℝ) ^ M * ∑ b, (‖φ.val (V b)‖ ^ 2) ^ M) *
          ((Fintype.card (Fin P.len) : ℝ) ^ j * ∑ l, (‖φ.val (P.w 1 l)‖ ^ 2) ^ j) *
          ((Fintype.card (Fin (P.len + 1)) : ℝ) ^ r * ∑ p, (‖φ.val (W p)‖ ^ 2) ^ r))) := by
        rw [polynomial_eval_at_point, e1, hlo_145]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)) (pow_nonneg h_arg_3289 _)
        have hA : 0 ≤ ∑ b, ‖φ.val (V b)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hB' : 0 ≤ ∑ l, ‖φ.val (P.w 1 l)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hC' : 0 ≤ ∑ p, ‖φ.val (W p)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact mul_le_mul (mul_le_mul hV1 polynomial_condition_6 (pow_nonneg hB' _) (le_trans (pow_nonneg hA _) hV1)) h_loc_295
          (pow_nonneg hC' _) (mul_nonneg (le_trans (pow_nonneg hA _) hV1) (le_trans (pow_nonneg hB' _) polynomial_condition_6))
    _ = _ := by ring

end w_arith.PolynomialLinearAlgebra_1.Cone
