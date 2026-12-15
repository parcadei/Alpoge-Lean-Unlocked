import P.ExistsValuationAdaptedCoordinates_M66415

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Core

section ring_lift_compatible

variable {X Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {n : ℕ}
  {U : BoundaryClosedFlags X n} {π' : Y → X} {π : Y' → X} {s : Y' → Y}

private lemma differentiable_point_germ_comp (hs : Continuous s) (h_loc_17690 : ∀ w, π' (s w) = π w) {f : Y → ℂ}
    (hf : (U.pull π').DifferentiablePointGerm f) : (U.pull π).DifferentiablePointGerm (f ∘ s) := by
  intro O σ hσ
  have h_exists_69 : (U.pull π').evaluation_chart_condition O (s ∘ σ) := by
    refine ⟨hσ.1, hs.comp_continuousOn hσ.2.1, fun ξ hξ => ?_⟩
    obtain ⟨h₁, h₂⟩ := hσ.2.2 ξ hξ
    refine ⟨?_, ?_⟩
    · show π' (s (σ ξ)) ∈ U.Ω
      rw [h_loc_17690]
      exact h₁
    · show U.p (π' (s (σ ξ))) = ξ
      rw [h_loc_17690]
      exact h₂
  exact hf O (s ∘ σ) h_exists_69

private lemma mem_scaled_coordinate_space_comp (hs : Continuous s) (h_loc_17690 : ∀ w, π' (s w) = π w) {c : ℕ} {f : Y → ℂ}
    (hf : f ∈ (U.pull π').derivation_coordinate_valuation ((c : ℝ) • (U.pull π').α)) :
    f ∘ s ∈ (U.pull π).derivation_coordinate_valuation ((c : ℝ) • (U.pull π).α) := by
  obtain ⟨h_loc_23680, house_zero_2, C, hC⟩ := hf
  refine ⟨differentiable_point_germ_comp hs h_loc_17690 h_loc_23680, fun w hw => house_zero_2 _ ?_, C, fun w hw => ?_⟩
  · show π' (s w) ∉ U.Ω
    rw [h_loc_17690]
    exact hw
  · have hα : (U.pull π).α w = (U.pull π').α (s w) := by
      show Real.log (1 + Hyperbolic_1.exists_bounded_radical_certificate (U.p (π w))) = Real.log (1 + Hyperbolic_1.exists_bounded_radical_certificate (U.p (π' (s w))))
      rw [h_loc_17690]
    have hb := hC (s w) (show π' (s w) ∈ U.Ω by rw [h_loc_17690]; exact hw)
    show ‖f (s w)‖ ^ 2 ≤ C * Real.exp ((c : ℝ) * (U.pull π).α w)
    rw [hα]
    exact hb

private lemma regular_at_point_comp (hs : Continuous s) (h_loc_17690 : ∀ w, π' (s w) = π w) {f : Y → ℂ}
    {y : Y'} {μ : ℕ} (hf : (U.pull π').regular_at_point f (s y) μ) : (U.pull π).regular_at_point (f ∘ s) y μ := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, ?_⟩
  have ht : Tendsto s (𝓝[(U.pull π).Ω] y) (𝓝[(U.pull π').Ω] (s y)) :=
    hs.continuousWithinAt.tendsto_nhdsWithin fun w hw => show π' (s w) ∈ U.Ω by rw [h_loc_17690]; exact hw
  have hp : ∀ w, (U.pull π).p w = (U.pull π').p (s w) := fun w => by
    show U.p (π w) = U.p (π' (s w))
    rw [h_loc_17690]
  filter_upwards [ht.eventually hC] with w hw
  rw [Function.comp_apply, hp, hp]
  exact hw

end ring_lift_compatible

private lemma mem_vanishing_ideal_iff_eval_zero {n : ℕ} {S : Set (Fin n → ℂ)} {Q : MvPolynomial (Fin n) ℂ} :
    Q ∈ MvPolynomial.vanishingIdeal ℂ S ↔ ∀ ξ ∈ S, MvPolynomial.eval ξ Q = 0 :=
  Iff.rfl

theorem number_field_polynomial_bound_holds_1 : ideal_sheaf_locus_of_coefficient_condition := by
  intro hl wed_100 h_loc_20058 hnorm hunc n c μ X _ A U z hU hno hsep hz
  by_contra hfin
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Set (Fin n → ℂ), ∀ j,
      S j = (U.pull (A.proj j)).p '' (U.pull (A.proj j)).exists_valuation_adapted_coordinates c (Quotient.mk'' z) μ := ⟨_, fun _ => rfl⟩
  have hx : ∀ j, (Quotient.mk'' z : A.IterateUpperBound j) ∈ (U.pull (A.proj j)).Ω := fun _ => hz
  have h_loc_16687 : ∀ j, (U.pull (A.proj j)).radial_contraction_condition := fun j =>
    (hl.cover n X (A.IterateUpperBound j) U (A.proj j) _ hU ((wed_100 X A j).2.1 n U)).1
  have orbit_height : ∀ j f, f ∈ (U.pull (A.proj j)).derivation_coordinate_valuation ((c : ℝ) • (U.pull (A.proj j)).α) →
      (U.pull (A.proj j)).is_differentiable_function f := by
    intro j f hf
    have hme_109 := (hl.germ_control_of_bounded_norm n _ _ (h_loc_16687 j)).2.2.2.2.2.2.1
    have h_loc_3113 : (U.pull (A.proj j)).IsMeromorphicUnitAtCusp ((c : ℝ) • (U.pull (A.proj j)).α) :=
      Submodule.smul_mem _ _ (Submodule.subset_span hme_109)
    exact ((hl.module_condition n _ _ (h_loc_16687 j)).2 _ h_loc_3113).2.2.1 f (Or.inr hf)
  have h_ne_zero_918 : ∀ j, ∀ ξ ∈ S j, MvPolynomial.eval ξ U.Δ ≠ 0 := by
    intro j ξ hξ
    rw [hS] at hξ
    obtain ⟨w, hw, rfl⟩ := hξ
    exact (h_loc_16687 j).2.1 w hw.1
  have hmono : ∀ i j, i ≤ j → S j ⊆ S i := by
    intro i j hij
    rw [hS i, hS j]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hcomm, hcov, -⟩ := (wed_100 X A j).2.2.2.2.2 i hij
    have h_loc_17690 : ∀ w, A.proj i (A.con_101 hij w) = A.proj j w := fun w => congrFun hcomm w
    refine ⟨A.con_101 hij w, ⟨?_, fun f hf h_mem_816 => hw.2 (f ∘ A.con_101 hij)
      (mem_scaled_coordinate_space_comp hcov.continuous h_loc_17690 hf)
      (regular_at_point_comp (y := Quotient.mk'' z) hcov.continuous h_loc_17690 h_mem_816)⟩, ?_⟩
    · show A.proj i (A.con_101 hij w) ∈ U.Ω
      rw [h_loc_17690]
      exact hw.1
    · show U.p (A.proj i (A.con_101 hij w)) = U.p (A.proj j w)
      rw [h_loc_17690]
  have hclosed : ∀ j ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
      (∀ Q ∈ MvPolynomial.vanishingIdeal ℂ (S j), MvPolynomial.eval ξ Q = 0) → ξ ∈ S j := by
    intro j ξ hΔ hQ
    obtain ⟨-, r, g, hg, hbase⟩ :=
      h_loc_20058 n c μ (A.IterateUpperBound j) (U.pull (A.proj j)) (h_loc_16687 j) (hsep j) _ (hx j)
    obtain ⟨I, hI, -⟩ := hnorm n r (A.IterateUpperBound j) (U.pull (A.proj j)) g (h_loc_16687 j) fun i => orbit_height j _ (hg i).1
    have h_le_2559 : S j = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0} := by
      rw [hS j, hbase]
      exact hI
    rw [h_le_2559]
    refine ⟨hΔ, fun Q h_mem_1752 => hQ Q (mem_vanishing_ideal_iff_eval_zero.2 fun coordinate_values h_loc_11991 => ?_)⟩
    rw [h_le_2559] at h_loc_11991
    exact h_loc_11991.2 Q h_mem_1752
  obtain ⟨j₀, degree_budget⟩ := (monotone_stabilizes_iff_noetherian (R := MvPolynomial (Fin n) ℂ)).mpr inferInstance
    ⟨fun j => MvPolynomial.vanishingIdeal ℂ (S j), fun i j hij => MvPolynomial.vanishingIdeal_anti_mono (hmono i j hij)⟩
  have hstab : ∀ j, j₀ ≤ j →
      MvPolynomial.vanishingIdeal ℂ (S j₀) = MvPolynomial.vanishingIdeal ℂ (S j) := degree_budget
  have hinf : (S j₀).Infinite := by
    intro h_le_1191
    refine hfin ⟨j₀, (h_le_1191.biUnion fun ξ _ => (h_loc_16687 j₀).2.2.2 ξ).subset fun w hw => ?_⟩
    refine mem_biUnion (x := (U.pull (A.proj j₀)).p w) ?_ ⟨hw.1, rfl⟩
    rw [hS]
    exact ⟨w, hw, rfl⟩
  have h_loc_22637 : {ξ : Fin n → ℂ | MvPolynomial.eval ξ U.Δ ≠ 0 ∧
      ∀ Q ∈ MvPolynomial.vanishingIdeal ℂ (S j₀), MvPolynomial.eval ξ Q = 0}.Infinite :=
    hinf.mono fun ξ hξ => ⟨h_ne_zero_918 j₀ ξ hξ, fun Q hQ => mem_vanishing_ideal_iff_eval_zero.1 hQ ξ hξ⟩
  obtain ⟨j, h_loc_3471, h_loc_15441⟩ := ((hunc n ((μ + n - 1).choose n) X A U
    (MvPolynomial.vanishingIdeal ℂ (S j₀)) hU hno h_loc_22637).and (eventually_ge_atTop j₀)).exists
  obtain ⟨h_loc_18314, r, g, hg, hbase⟩ :=
    h_loc_20058 n c μ (A.IterateUpperBound j) (U.pull (A.proj j)) (h_loc_16687 j) (hsep j) _ (hx j)
  obtain ⟨ξ, hΔ, hQ, hnone⟩ := h_loc_3471 r g (fun i => orbit_height j _ (hg i).1) fun ξ => by
    have h_loc_4613 : {w ∈ (U.pull (A.proj j)).exists_nearby_value_with_bounded_finset ξ | ∀ i, g i w = 0} =
        (U.pull (A.proj j)).exists_valuation_adapted_coordinates c (Quotient.mk'' z) μ ∩ (U.pull (A.proj j)).exists_nearby_value_with_bounded_finset ξ := by
      rw [hbase]
      ext w
      exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨⟨h₁, h₃⟩, h₁, h₂⟩, fun ⟨⟨h₁, h₃⟩, _, h₂⟩ => ⟨⟨h₁, h₂⟩, h₃⟩⟩
    rw [h_loc_4613]
    exact h_loc_18314 ξ
  have hξ : ξ ∈ S j := hclosed j ξ hΔ (by rw [← hstab j h_loc_15441]; exact hQ)
  rw [hS, hbase] at hξ
  obtain ⟨w, hw, rfl⟩ := hξ
  obtain ⟨i, hi⟩ := hnone w ⟨hw.1, rfl⟩
  exact hi (hw.2 i)

end w_arith.PolynomialLinearAlgebra_1.Core
