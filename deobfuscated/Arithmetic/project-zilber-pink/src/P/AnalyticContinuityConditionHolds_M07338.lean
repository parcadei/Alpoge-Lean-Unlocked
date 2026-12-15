import Mathlib
import P.AdjointGeneratingTriple_M64212
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelGeometry.holds_for_admissible_forms

private lemma linear_map_matrix_eq_sum_entries {n : Type} [Fintype n] [DecidableEq n]
    (f : Module.Dual ℂ (Matrix n n ℂ)) (M : Matrix n n ℂ) :
    f M = ∑ p, ∑ q, f (Matrix.single p q 1) * M p q := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [show Matrix.single p q (M p q) = M p q • Matrix.single p q (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

private lemma mem_of_annihilator_vanishes {n : Type} [Fintype n] (S : Submodule ℂ (Matrix n n ℂ))
    (M : Matrix n n ℂ) (h : ∀ f : Module.Dual ℂ (Matrix n n ℂ), (∀ x ∈ S, f x = 0) → f M = 0) :
    M ∈ S := by
  by_contra hM
  obtain ⟨f, hf, hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hM inferInstance
  refine hf (h f fun x hx => ?_)
  have hx' : f x ∈ S.map f := Submodule.mem_map_of_mem hx
  rwa [hS, Submodule.mem_bot] at hx'

private lemma analytic_on_nhd_dual_matrix {d n : Type} [Fintype d] [Fintype n] [DecidableEq n]
    (F : (d → ℂ) → Matrix n n ℂ) (s : Set (d → ℂ)) (hF : matrix_analytic_on ℂ F s)
    (f : Module.Dual ℂ (Matrix n n ℂ)) : AnalyticOnNhd ℂ (fun w => f (F w)) s := by
  have e : (fun w => f (F w)) = fun w => ∑ p, ∑ q, f (Matrix.single p q 1) * F w p q :=
    funext fun w => linear_map_matrix_eq_sum_entries f (F w)
  rw [e]
  exact Finset.analyticOnNhd_fun_sum _ fun p _ => Finset.analyticOnNhd_fun_sum _ fun q _ =>
    analyticOnNhd_const.mul (hF p q)

private lemma analytic_on_domain_dual_matrix {d n : Type} [Fintype n] [DecidableEq n] (h0 : is_compatible_lie_extension)
    (D : Set (d → ℂ)) (F : (d → ℂ) → Matrix n n ℂ) (hF : ∀ p q, analytic_on_domain D fun w => F w p q)
    (f : Module.Dual ℂ (Matrix n n ℂ)) : analytic_on_domain D fun w => f (F w) := by
  have h := (h0 (d → ℂ) d D id).1 (n × n) (fun w k => F w k.1 k.2)
    (∑ p, ∑ q, MvPolynomial.C (f (Matrix.single p q 1)) * MvPolynomial.X (p, q))
    (fun k => hF k.1 k.2)
  have e : (fun w => f (F w)) = fun w => MvPolynomial.eval (fun k : n × n => F w k.1 k.2)
      (∑ p, ∑ q, MvPolynomial.C (f (Matrix.single p q 1)) * MvPolynomial.X (p, q)) := by
    funext w
    rw [linear_map_matrix_eq_sum_entries f (F w)]
    simp [map_sum]
  unfold analytic_on_domain
  rw [e]
  exact h

private lemma matrix_directional_derivative_mem_submodule {d n : Type} [Fintype d] [Fintype n] [DecidableEq n]
    (S : Submodule ℂ (Matrix n n ℂ)) (F : (d → ℂ) → Matrix n n ℂ) (w v : d → ℂ)
    (hF : matrix_analytic_on ℂ F {w}) (hS : ∀ᶠ y in 𝓝 w, F y ∈ S) : matrix_directional_derivative ℂ F w v ∈ S := by
  refine mem_of_annihilator_vanishes S _ fun f hf => ?_
  have hd : ∀ p q, HasFDerivAt (fun y => F y p q) (fderiv ℂ (fun y => F y p q) w) w :=
    fun p q => ((hF p q) w rfl).differentiableAt.hasFDerivAt
  have hsum : HasFDerivAt (fun y => f (F y))
      (∑ p, ∑ q, f (Matrix.single p q 1) • fderiv ℂ (fun y => F y p q) w) w := by
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun q _ => (hd p q).const_mul (f (Matrix.single p q 1))
    convert h using 1
    funext y
    exact linear_map_matrix_eq_sum_entries f (F y)
  have house_zero_2 : HasFDerivAt (fun y => f (F y)) (0 : (d → ℂ) →L[ℂ] ℂ) w :=
    (hasFDerivAt_const 0 w).congr_of_eventuallyEq (hS.mono fun y hy => hf _ hy)
  have h2 := congrArg (fun L : (d → ℂ) →L[ℂ] ℂ => L v) (hsum.unique house_zero_2)
  rw [linear_map_matrix_eq_sum_entries]
  simpa [matrix_directional_derivative] using h2

private lemma span_closed_under_commutator {n : Type} [Fintype n] (s : Set (Matrix n n ℂ))
    (h : ∀ x ∈ s, ∀ y ∈ s, x * y - y * x ∈ Submodule.span ℂ s) : is_matrix_lie_algebra (Submodule.span ℂ s) := by
  have h1 : ∀ x ∈ s, ∀ y ∈ Submodule.span ℂ s, x * y - y * x ∈ Submodule.span ℂ s := by
    intro x hx y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp
    | add y z _ _ hy hz =>
      convert add_mem hy hz using 1
      noncomm_ring
    | smul r y _ hy =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ r hy
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx => exact h1 x hx y hy
  | zero => simp
  | add x z _ _ hx hz =>
    convert add_mem hx hz using 1
    noncomm_ring
  | smul r x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ r hx

theorem analytic_continuity_condition_holds_10 : analytic_continuity_condition_16 := by
  intro h0 h1 hA hB hC d n _ _ _ _ c a Δ D h_loc_16116 hc dif_105 bounded_field_representation_one h_loc_3891
  obtain ⟨hom, h_le_66, hchain⟩ := hA d n c D h_loc_16116.is_open_1 hc dif_105
  have h_loc_17868 : ∀ u ∈ Δ, ∑ i, deriv (fun t => a t i) u • exists_integral_adjoint_separator c i (a u) = 0 := by
    intro u hu
    have e := hchain a u (h_loc_16116.ana_103 u hu) (h_loc_16116.maps hu)
    rw [bounded_field_representation_one u hu, mul_one] at e
    rw [← e]
    ext p q
    have hc1 : (fun t => c (a t) p q) =ᶠ[𝓝 u] fun _ => (1 : Matrix n n ℂ) p q :=
      Filter.eventually_of_mem (h_loc_16116.isOpen.mem_nhds hu) fun t ht => congrFun (congrFun (bounded_field_representation_one t ht) p) q
    simp only [matrix_directional_derivative, Matrix.of_apply, Matrix.zero_apply]
    rw [hc1.fderiv_eq]
    simp
  obtain ⟨mem_subfield_of_algebraic_sequence, hu2, K, μ, hμ, exi_115⟩ := hB d n (exists_integral_adjoint_separator c) a Δ D h_loc_16116 hom h_loc_3891
  have exists_norm_reduction : a mem_subfield_of_algebraic_sequence ∈ D := h_loc_16116.maps hu2
  have hΔ : ∀ᶠ u in 𝓝 mem_subfield_of_algebraic_sequence, u ∈ Δ := h_loc_16116.isOpen.mem_nhds hu2
  have h_loc_19040 : ∀ᶠ u in 𝓝 mem_subfield_of_algebraic_sequence, ∀ j, exists_integral_adjoint_separator c j (a u) ∈
      Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator c i (a mem_subfield_of_algebraic_sequence)) := by
    refine hC d n (exists_integral_adjoint_separator c) a mem_subfield_of_algebraic_sequence K μ (h_loc_16116.ana_103 mem_subfield_of_algebraic_sequence hu2)
      (fun i p q => (hom i p q).mono (Set.singleton_subset_iff.2 exists_norm_reduction)) hμ exi_115 ?_
    filter_upwards [hΔ] with u hu
    refine ⟨h_loc_17868 u hu, fun j => ?_⟩
    have parabolic_automorphism_and_mul_inv := h_le_66 (a u) (h_loc_16116.maps hu)
    calc ∑ i, deriv (fun t => a t i) u •
          (matrix_directional_derivative ℂ (exists_integral_adjoint_separator c j) (a u) (Pi.single i 1) - matrix_directional_derivative ℂ (exists_integral_adjoint_separator c i) (a u) (Pi.single j 1))
        = ∑ i, deriv (fun t => a t i) u •
          (exists_integral_adjoint_separator c i (a u) * exists_integral_adjoint_separator c j (a u) - exists_integral_adjoint_separator c j (a u) * exists_integral_adjoint_separator c i (a u)) :=
          Finset.sum_congr rfl fun i _ => by rw [parabolic_automorphism_and_mul_inv i j]
      _ = (∑ i, deriv (fun t => a t i) u • exists_integral_adjoint_separator c i (a u)) * exists_integral_adjoint_separator c j (a u) -
          exists_integral_adjoint_separator c j (a u) * ∑ i, deriv (fun t => a t i) u • exists_integral_adjoint_separator c i (a u) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_sub, smul_mul_assoc, mul_smul_comm]
      _ = 0 := by rw [h_loc_17868 u hu, zero_mul, mul_zero, sub_zero]
  have szp_100 : ∀ w ∈ D, ∀ j, exists_integral_adjoint_separator c j w ∈ Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator c i (a mem_subfield_of_algebraic_sequence)) := by
    intro w hw j
    refine mem_of_annihilator_vanishes _ _ fun f hf => ?_
    refine (h1 d).1 D (fun w => f (exists_integral_adjoint_separator c j w)) a mem_subfield_of_algebraic_sequence h_loc_16116.is_open_1 h_loc_16116.conv.isPreconnected
      (analytic_on_nhd_dual_matrix (exists_integral_adjoint_separator c j) D (hom j) f) (analytic_on_domain_dual_matrix h0 D (exists_integral_adjoint_separator c j) (h_loc_3891 j) f)
      (h_loc_16116.ind mem_subfield_of_algebraic_sequence hu2) ?_ w hw
    filter_upwards [h_loc_19040, hΔ] with u hn hu
    exact ⟨h_loc_16116.maps hu, hf _ (hn j)⟩
  have has_deriv_at_radial_eval : ∀ i j, matrix_directional_derivative ℂ (exists_integral_adjoint_separator c j) (a mem_subfield_of_algebraic_sequence) (Pi.single i 1) ∈
      Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator c i (a mem_subfield_of_algebraic_sequence)) := fun i j =>
    matrix_directional_derivative_mem_submodule _ _ _ _ (fun p q => (hom j p q).mono (Set.singleton_subset_iff.2 exists_norm_reduction))
      (Filter.eventually_of_mem (h_loc_16116.is_open_1.mem_nhds exists_norm_reduction) fun y hy => szp_100 y hy j)
  refine ⟨mem_subfield_of_algebraic_sequence, hu2, h_loc_17868 mem_subfield_of_algebraic_sequence hu2, span_closed_under_commutator _ ?_, szp_100⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [← h_le_66 _ exists_norm_reduction i j]
  exact sub_mem (has_deriv_at_radial_eval i j) (has_deriv_at_radial_eval j i)

end SiegelGeometry.holds_for_admissible_forms
