import P.PackingPolynomialRelation_M55273

noncomputable section

open Metric Set

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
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
  rcases m with _ | j
  · simp only [pow_zero, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast Fintype.card_pos
  have h1 := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (fun i _ => hx i) j
  rw [Finset.card_univ] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => pow_nonneg (hx i) _))
  exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos) (Nat.le_succ j)

theorem polynomial_valuation_continuity : valuation_continuity_condition_3 := by
  intro _ _ _ _ k K _ _ _ _ n d c y A R U _ _ hy1 h_loc_1676 h_loc_8030 h_loc_17422 m j hh
  obtain ⟨h, ⟨h_loc_23680, house_zero_2, C, hC⟩, eva_108⟩ := hh
  have hw : ∀ i, A.w i ∈ R := h_loc_8030.1
  have hyR : ∀ a, y a ∈ R := fun a => (h_loc_8030.2.1 a).1
  have hσ : ∀ b, A.σ b ∈ R := fun b => hw _
  have h_loc_16034 : ∀ b, A.ring b ≤ R := fun b => Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    show A.w i / A.σ b ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (hw i) (h_loc_8030.2.2 b).1)
  have hz : ∀ b i, A.z b i ∈ R ∧ A.z b i ≠ 0 := fun b i =>
    ⟨h_loc_16034 b ((A.exists_chart_for_parameter_fiber b).2.mem i).1, ((A.exists_chart_for_parameter_fiber b).2.mem i).2⟩
  have h_loc_3489 : ∀ b, exists_mul_representative (A.a b) (A.z b) ∈ R ∧ (exists_mul_representative (A.a b) (A.z b))⁻¹ ∈ R ∧
      exists_mul_representative (A.a b) (A.z b) ≠ 0 := by
    intro b
    refine ⟨R.prod_mem fun i _ => (hz b i).1, ?_, Finset.prod_ne_zero_iff.2 fun i _ => (hz b i).2⟩
    rw [exists_mul_representative, ← Finset.prod_inv_distrib]
    exact R.prod_mem fun i _ => (h_loc_8030.2.2 b).2.2.2 i
  have hL : ∀ b, A.integral_polynomial_coefficient b ∈ R ∧ (A.integral_polynomial_coefficient b)⁻¹ ∈ R ∧ A.integral_polynomial_coefficient b ≠ 0 := by
    intro b
    have h1 := h_loc_8030.2.2 b
    refine ⟨?_, ?_, div_ne_zero (h_loc_1676.2 b).1 (h_loc_3489 b).2.2⟩
    · show A.compact_chart_density_gluing b / exists_mul_representative (A.a b) (A.z b) ∈ R
      rw [div_eq_mul_inv]
      exact R.mul_mem h1.2.1 (h_loc_3489 b).2.1
    · show (A.compact_chart_density_gluing b / exists_mul_representative (A.a b) (A.z b))⁻¹ ∈ R
      rw [inv_div, div_eq_mul_inv]
      exact R.mul_mem (h_loc_3489 b).1 h1.2.2.1
  have hS : ∀ b, A.σ b ^ c * A.integral_polynomial_coefficient b ∈ R ∧ (A.σ b ^ c * A.integral_polynomial_coefficient b)⁻¹ ∈ R ∧
      A.σ b ^ c * A.integral_polynomial_coefficient b ≠ 0 := by
    intro b
    refine ⟨R.mul_mem (R.pow_mem (hσ b) c) (hL b).1, ?_, mul_ne_zero (pow_ne_zero _ (A.ne b)) (hL b).2.2⟩
    rw [mul_inv, ← inv_pow]
    exact R.mul_mem (R.pow_mem (h_loc_8030.2.2 b).1 c) (hL b).2.1
  have hN : 0 < A.N := by
    obtain ⟨b, -⟩ := h_loc_1676.1 ⊤ (fun _ => ValuationSubring.mem_top _)
    exact Fin.pos b
  have : Nonempty (Fin A.N) := ⟨⟨0, hN⟩⟩
  have hu : ∀ φ : TorusCoordinateRealization R, exists_bounded_radical_certificate (φ.exi_110 (A.w ∘ A.o)) = 1 + exists_bounded_radical_certificate (U.p φ) := by
    intro φ
    rw [h_loc_17422.proj]
    simp only [exists_bounded_radical_certificate, TorusCoordinateRealization.exi_110, Fin.sum_univ_succ, Function.comp_apply, A.one, val_100, norm_one, one_pow]
    rfl
  have hP : ∀ φ : TorusCoordinateRealization R, 1 ≤ 1 + exists_bounded_radical_certificate (U.p φ) := fun φ =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hY : ∀ φ : TorusCoordinateRealization R, 1 ≤ exists_bounded_radical_certificate (φ.exi_110 y) := by
    intro φ
    have := Finset.single_le_sum (f := fun j => ‖φ.exi_110 y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ 1)
    unfold exists_bounded_radical_certificate
    simpa [TorusCoordinateRealization.exi_110, hy1, val_100] using this
  have hV : ∀ φ : TorusCoordinateRealization R, 0 < exists_bounded_radical_certificate (φ.exi_110 fun b => A.σ b ^ c * A.integral_polynomial_coefficient b) := by
    intro φ
    have := Finset.single_le_sum (f := fun b => ‖φ.exi_110 (fun b => A.σ b ^ c * A.integral_polynomial_coefficient b) b‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ ⟨0, hN⟩)
    refine lt_of_lt_of_le ?_ this
    have := specialization_bound_of_alg_size (hS ⟨0, hN⟩).1 (hS ⟨0, hN⟩).2.1 (hS ⟨0, hN⟩).2.2 φ
    simp only [TorusCoordinateRealization.exi_110]
    positivity
  obtain ⟨h_arg_1733, h_arg_3289, h_arg_6183⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : TorusCoordinateRealization R) b,
      ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + exists_bounded_radical_certificate (U.p φ)) := by
    have := fun b => h_loc_17422.absolute_value_extension_estimate (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun i => hw _) (hσ b) (A.dom (A.s b)).1
    choose B hB using this
    refine ⟨∑ b, max (B b) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _, fun φ b => ?_⟩
    have hP : 0 ≤ 1 + exists_bounded_radical_certificate (U.p φ) := by rw [← hu]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ‖φ.val (A.σ b)‖ ^ 2 ≤ B b * (1 + exists_bounded_radical_certificate (U.p φ)) := by rw [← hu]; exact hB b φ
      _ ≤ max (B b) 0 * (1 + exists_bounded_radical_certificate (U.p φ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hP
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun b => max (B b) 0) (fun  b _ => le_max_right (B b) 0)
            (Finset.mem_univ b)) hP
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ φ : TorusCoordinateRealization R,
      Real.exp ((((m : ℝ) • A.weighted_norm_mul_le U c - (j : ℝ) • exists_bounded_degree_map (TorusCoordinateRealization.exi_110 y)) : TorusCoordinateRealization R → ℝ) φ) *
        (exists_bounded_radical_certificate (φ.exi_110 y) ^ j * (1 + exists_bounded_radical_certificate (U.p φ)) ^ (c * m)) =
          exists_bounded_radical_certificate (φ.exi_110 fun b => A.σ b ^ c * A.integral_polynomial_coefficient b) ^ m := by
    intro φ
    have hP0 : 0 < 1 + exists_bounded_radical_certificate (U.p φ) := one_pos.trans_le (hP φ)
    have h_mem_1528 : 0 < exists_bounded_radical_certificate (φ.exi_110 y) := lt_of_lt_of_le one_pos (hY φ)
    rw [← Real.exp_log (hV φ), ← Real.exp_log h_mem_1528, ← Real.exp_log hP0, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, PolynomialReconstructionConditions.weighted_norm_mul_le, exists_bounded_degree_map, BoundaryClosedFlags.α]
    push_cast
    ring
  have h_loc_3471 : ∀ φ ∈ U.Ω, ‖h φ‖ ^ 2 * (exists_bounded_radical_certificate (φ.exi_110 y) ^ j * (1 + exists_bounded_radical_certificate (U.p φ)) ^ (c * m)) ≤
      max C 0 * exists_bounded_radical_certificate (φ.exi_110 fun b => A.σ b ^ c * A.integral_polynomial_coefficient b) ^ m := by
    intro φ hφ
    rw [← parabolic_lie_automorphism_exp_of_nilpotent_ad φ, ← mul_assoc (max C 0)]
    exact mul_le_mul_of_nonneg_right ((hC φ hφ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
      (mul_nonneg (pow_nonneg (zero_le_one.trans (hY φ)) _) (pow_nonneg (zero_le_one.trans (hP φ)) _))
  have hbound : ∀ φ ∈ U.Ω, ‖h φ‖ ^ 2 ≤ max C 0 * exists_bounded_radical_certificate (φ.exi_110 fun b => A.σ b ^ c * A.integral_polynomial_coefficient b) ^ m := by
    intro φ hφ
    calc ‖h φ‖ ^ 2 ≤ ‖h φ‖ ^ 2 * (exists_bounded_radical_certificate (φ.exi_110 y) ^ j * (1 + exists_bounded_radical_certificate (U.p φ)) ^ (c * m)) :=
          le_mul_of_one_le_right (sq_nonneg _)
            (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hY φ)) (one_le_pow₀ (hP φ)))
      _ ≤ _ := h_loc_3471 φ hφ
  have h_loc_18733 : U.is_differentiable_function h :=
    germ_of_radical_bound U (fun b φ => φ.val (A.σ b ^ c * A.integral_polynomial_coefficient b)) h m (max C 0)
      (fun b => h_loc_17422.germ_control_of_bounded_norm _ (hS b).1) h_loc_23680 hbound
  have h_ne_zero_784 : ∃ φ ∈ U.Ω, h φ ≠ 0 := by
    obtain ⟨φ, hφ⟩ : ∃ φ, h φ ≠ 0 := by
      by_contra H
      push Not at H
      exact eva_108 (funext H)
    exact ⟨φ, by_contra fun h' => hφ (house_zero_2 φ h'), hφ⟩
  obtain ⟨f, eq_zero_of_rat_mul_integral, hf⟩ := h_loc_17422.submodule_descent h h_loc_18733 h_ne_zero_784
  refine ⟨f, eq_zero_of_rat_mul_integral, fun O b hO a => ?_⟩
  have hdom := hf (Fin A.N) (fun b' => (A.σ b' ^ c * A.integral_polynomial_coefficient b') ^ m) (y a ^ j * A.σ b ^ (c * m))
    (h_arg_1733 ^ (c * m) * (max C 0 * (A.N : ℝ) ^ m))
    (fun b' => R.pow_mem (hS b').1 _) (R.mul_mem (R.pow_mem (hyR a) _) (R.pow_mem (hσ b) _)) (fun φ hφ => ?_)
  · obtain ⟨b', hi⟩ := hdom O (fun x => hO _ ((A.ring b).algebraMap_mem x))
    set v := O.valuation
    have h_loc_8803 : v (A.σ b) ^ (c * m) ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (A.ne b))
    have hlo_102 : v (A.σ b' ^ c * A.integral_polynomial_coefficient b') ≤ v (A.σ b ^ c * A.integral_polynomial_coefficient b) := by
      have ht := (O.valuation_le_one_iff _).2 (hO _ ((h_loc_1676.2 b').2.2.2 b).2.2)
      have heq : A.σ b' ^ c * A.integral_polynomial_coefficient b' =
          (A.σ b' / A.σ b) ^ c * (A.integral_polynomial_coefficient b' / A.integral_polynomial_coefficient b) * (A.σ b ^ c * A.integral_polynomial_coefficient b) := by
        have h_lt_325 := (hL b).2.2
        have h_le_6533 : A.σ b ≠ 0 := A.ne b
        rw [div_pow]
        field_simp
      rw [heq, map_mul]
      exact mul_le_of_le_one_left' ht
    have h2 : v (A.σ b) ^ (c * m) * v (y a ^ j * f) ≤ v (A.σ b) ^ (c * m) * v (A.integral_polynomial_coefficient b) ^ m := by
      calc _ = v (f * (y a ^ j * A.σ b ^ (c * m))) := by simp only [map_mul, map_pow]; ac_rfl
        _ ≤ _ := hi
        _ = v (A.σ b' ^ c * A.integral_polynomial_coefficient b') ^ m := map_pow _ _ _
        _ ≤ v (A.σ b ^ c * A.integral_polynomial_coefficient b) ^ m := pow_le_pow_left' hlo_102 m
        _ = _ := by rw [map_mul, map_pow, mul_pow, ← pow_mul]
    calc _ = (v (A.σ b) ^ (c * m))⁻¹ * (v (A.σ b) ^ (c * m) * v (y a ^ j * f)) :=
          (inv_mul_cancel_left₀ h_loc_8803 _).symm
      _ ≤ (v (A.σ b) ^ (c * m))⁻¹ * (v (A.σ b) ^ (c * m) * v (A.integral_polynomial_coefficient b) ^ m) := mul_le_mul' le_rfl h2
      _ = _ := inv_mul_cancel_left₀ h_loc_8803 _
  have hg : exists_bounded_radical_certificate (φ.exi_110 fun b' => (A.σ b' ^ c * A.integral_polynomial_coefficient b') ^ m) =
      ∑ b', (‖φ.val (A.σ b' ^ c * A.integral_polynomial_coefficient b')‖ ^ 2) ^ m := by
    simp only [exists_bounded_radical_certificate, TorusCoordinateRealization.exi_110]
    exact Finset.sum_congr rfl fun b' _ => by rw [valuation_bound_of_curve_expansion (hS b').1, norm_pow, ← pow_mul, ← pow_mul, mul_comm 2 m]
  have h_loc_23498 : ‖φ.val (y a)‖ ^ 2 ≤ exists_bounded_radical_certificate (φ.exi_110 y) :=
    Finset.single_le_sum (f := fun i => ‖φ.exi_110 y i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ a)
  have hVs : exists_bounded_radical_certificate (φ.exi_110 fun b => A.σ b ^ c * A.integral_polynomial_coefficient b) ^ m ≤
      (A.N : ℝ) ^ m * ∑ b', (‖φ.val (A.σ b' ^ c * A.integral_polynomial_coefficient b')‖ ^ 2) ^ m := by
    have := sum_pow_le_card_pow_mul_sum_1 (fun b' : Fin A.N => ‖φ.val (A.σ b' ^ c * A.integral_polynomial_coefficient b')‖ ^ 2)
      (fun _ => sq_nonneg _) m
    simpa [exists_bounded_radical_certificate, TorusCoordinateRealization.exi_110] using this
  have h_ne_zero_173 : 0 ≤ ‖h φ‖ ^ 2 := sq_nonneg _
  rw [residue_congr_mul (R.pow_mem (hyR a) _) (R.pow_mem (hσ b) _), valuation_bound_of_curve_expansion (hyR a), valuation_bound_of_curve_expansion (hσ b), hg]
  calc ‖h φ * (φ.val (y a) ^ j * φ.val (A.σ b) ^ (c * m))‖ ^ 2
      = ‖h φ‖ ^ 2 * ((‖φ.val (y a)‖ ^ 2) ^ j * (‖φ.val (A.σ b)‖ ^ 2) ^ (c * m)) := by
        simp only [norm_mul, norm_pow]; ring
    _ ≤ ‖h φ‖ ^ 2 * (exists_bounded_radical_certificate (φ.exi_110 y) ^ j * (h_arg_1733 * (1 + exists_bounded_radical_certificate (U.p φ))) ^ (c * m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) h_loc_23498 j)
          (pow_le_pow_left₀ (sq_nonneg _) (h_arg_6183 φ b) _) (pow_nonneg (sq_nonneg _) _)
          (pow_nonneg (zero_le_one.trans (hY φ)) _)) h_ne_zero_173
    _ = h_arg_1733 ^ (c * m) * (‖h φ‖ ^ 2 * (exists_bounded_radical_certificate (φ.exi_110 y) ^ j * (1 + exists_bounded_radical_certificate (U.p φ)) ^ (c * m))) := by
        rw [mul_pow]; ring
    _ ≤ h_arg_1733 ^ (c * m) * (max C 0 * exists_bounded_radical_certificate (φ.exi_110 fun b => A.σ b ^ c * A.integral_polynomial_coefficient b) ^ m) :=
        mul_le_mul_of_nonneg_left (h_loc_3471 φ hφ) (pow_nonneg h_arg_3289 _)
    _ ≤ h_arg_1733 ^ (c * m) * (max C 0 * ((A.N : ℝ) ^ m * ∑ b', (‖φ.val (A.σ b' ^ c * A.integral_polynomial_coefficient b')‖ ^ 2) ^ m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVs (le_max_right _ _)) (pow_nonneg h_arg_3289 _)
    _ = _ := by ring

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
