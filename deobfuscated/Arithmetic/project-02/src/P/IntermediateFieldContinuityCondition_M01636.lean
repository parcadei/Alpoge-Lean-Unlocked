import P.ExistsValuationAdaptedCoordinates_M66415
import P.DegreeFiltrationMulLe_M24223
import P.LocalPolynomialApproximationMul_M50677
import P.BoundaryWeightNonneg_M66745
import P.ConnectedComponentMemRelativeNhds_M32741

noncomputable section

open Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Core

open is_continuous_embedding.MvPolynomialEquiv_1 is_continuous_embedding.ContinuousMvPolynomial is_continuous_embedding.MvPolynomialDerivative
  is_continuous_embedding.MvPolynomialComposition

private lemma eval_translate_sub {m : ℕ} (u : MvPolynomial (Fin m) ℂ) (ξ h_loc_13854 : Fin m → ℂ) :
    MvPolynomial.eval (ξ - h_loc_13854) (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (h_loc_13854 k)) u) =
      MvPolynomial.eval ξ u := by
  induction u using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p k hp => rw [map_mul, map_mul, hp, map_mul]; simp

private lemma valuation_agreement_on_chart (hL : EquivariantRadialContraction) (hT : local_taylor_congruence) (hF : intermediate_field_continuity_1) (hP : coordinate_power_germ_representation) (hI : field_continuity_condition_1)
    {n c μ : ℕ} {X : Type} [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (hU : U.radial_contraction_condition) (hsep : U.valuation_subrings_agree_at c)
    {x : X} (hx : x ∈ U.Ω) (hfin : (U.exists_valuation_adapted_coordinates c x μ).Finite) : U.NormalizedMomentBounds c x μ := by
  have hS := hL.analytic_family_specialization_1 (n + 1) X U hU
  have hp : ContinuousWithinAt U.p U.Ω x := hS.1 x hx
  have hcont : ∀ f, U.DifferentiablePointGerm f → ContinuousWithinAt f U.Ω x := fun f hf => hS.2.2.2.2.2.1 f hf x hx
  obtain ⟨-, r, g, hg, hbase⟩ := hF (n + 1) c μ X U hU hsep x hx
  have h_loc_3113 : U.IsMeromorphicUnitAtCusp ((c : ℝ) • U.α) :=
    Submodule.smul_mem _ _ (Submodule.subset_span (hL.germ_control_of_bounded_norm (n + 1) X U hU).2.2.2.2.2.2.1)
  have orbit_height : ∀ i, U.is_differentiable_function (g i) := fun i =>
    ((hL.module_condition (n + 1) X U hU).2 _ h_loc_3113).2.2.1 _ (Or.inr (hg i).1)
  obtain ⟨e, u, hu, hrel⟩ := hP (n + 1) r X U g hU orbit_height (hbase ▸ hfin) x hx
  refine ⟨2 * ((n + 1) * e), fun l => ?_⟩
  rcases Nat.eq_zero_or_pos (l * μ) with hD | hD
  · refine ⟨fun _ _ => 0, fun _ => zero_mem_coordinate_valuation _, fun a _ => funext fun i => ?_⟩
    exact absurd i.2 (by simp [hD])
  have hl : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; simp at hD)
  have h_loc_8975 : μ ≤ l * μ := Nat.le_mul_of_pos_left μ hl
  obtain ⟨pol_110, polynomial_relation_iff, -⟩ := hT (n + 1) (l * μ) X U hU x hx
  have h_loc_8882 := (hT (n + 1) μ X U hU x hx).2.1
  choose G hG using fun i => pol_110 (g i) (hg i).1.1
  have h_loc_5913 : ∀ i, local_polynomial_approximation U x (l * μ) (g i) (G i) := hG
  have h_mem_1893 : ∀ i, G i ∈ Ideal.span (Set.range MvPolynomial.X) ^ μ := fun i => (h_loc_8882 (G i)).1
    (regular_at_point_congr (fun z _ => sub_sub_cancel _ _) (regular_at_sub (hg i).2 (regular_at_point_of_le hp h_loc_8975 (hG i))))
  have hlo_136 : Ideal.span (Set.range G) ^ l ≤ Ideal.span (Set.range MvPolynomial.X) ^ (l * μ) := by
    calc Ideal.span (Set.range G) ^ l ≤ (Ideal.span (Set.range MvPolynomial.X) ^ μ) ^ l :=
          Ideal.pow_right_mono (Ideal.span_le.2 (Set.range_subset_iff.2 h_mem_1893)) l
      _ = Ideal.span (Set.range MvPolynomial.X) ^ (l * μ) := by rw [← pow_mul, mul_comm]
  set J : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := Ideal.span (Set.range MvPolynomial.X) ^ (l * μ) with blo_104
  obtain ⟨u', hu'⟩ : ∃ u', u' = MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (U.p x k)) u :=
    ⟨_, rfl⟩
  have h_ne_zero_415 : MvPolynomial.constantCoeff u' ≠ 0 := by
    have h := eval_translate_sub u (U.p x) (U.p x)
    rw [sub_self, MvPolynomial.eval_zero, ← hu'] at h
    rw [h]
    exact hu
  obtain ⟨v, wed_100⟩ := exists_inverse_mod_variable_ideal_pow u' h_ne_zero_415 (l * μ)
  have hXe : ∀ k, MvPolynomial.X k ^ e ∈ Ideal.span (Set.range G) ⊔ J := by
    intro k
    obtain ⟨a, ha, hk⟩ := hrel k
    choose A hA using fun i => pol_110 (a i) (ha i)
    have hsum : local_polynomial_approximation U x (l * μ) (fun z => ∑ i, a i z * g i z) (∑ i, A i * G i) :=
      polynomial_relation_sum Finset.univ fun i _ => local_polynomial_approximation_mul hp (hcont _ (hg i).1.1) (hA i) (h_loc_5913 i)
    obtain ⟨P, h_loc_20177⟩ : ∃ P, P = u' * MvPolynomial.X k ^ e - ∑ i, A i * G i := ⟨_, rfl⟩
    have hPJ : P ∈ J := (polynomial_relation_iff P).1 (by
      refine regular_at_point_congr (fun z hz => ?_) hsum
      show (∑ i, a i z * g i z) - _ = _
      rw [← hk z hz, h_loc_20177, map_sub, map_mul, hu', eval_translate_sub]
      simp)
    have heq : MvPolynomial.X k ^ e =
        v * ∑ i, A i * G i + (v * P - (u' * v - 1) * MvPolynomial.X k ^ e) := by
      rw [h_loc_20177]; ring
    rw [heq]
    refine Submodule.add_mem_sup ?_ ?_
    · exact Ideal.mul_mem_left _ _
        (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
    · exact J.sub_mem (J.mul_mem_left _ hPJ) (J.mul_mem_right _ wed_100)
  obtain ⟨ι, h_inj_60, h_arg_11078⟩ := exists_injective_low_degree_indices n (l * μ)
  have key := hI (n + 1) r e l ((n + 1) * e) G J hlo_136 hXe le_rfl
  choose q' hq' hdiff using fun j => key (MvPolynomial.monomial (ι j) 1)
  have h_loc_17422 : ∀ q ∈ Submodule.span ℂ {h | ∃ (β : Fin r → ℕ) (s : MvPolynomial (Fin (n + 1)) ℂ),
      ∑ i, β i ≤ l ∧ s.totalDegree ≤ (n + 1) * e ∧ h = s * ∏ i, G i ^ β i},
      ∃ F ∈ U.derivation_coordinate_valuation (((l * c + 2 * ((n + 1) * e) : ℕ) : ℝ) • U.α), local_polynomial_approximation U x (l * μ) F q := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨β, s, hβ, hs, rfl⟩ := hh
      refine ⟨_, derivation_coordinate_membership_transfer ?_ (indicator_polynomial_eval_bound (fun i => (hg i).1) β s (U.p x) hs), ?_⟩
      · exact Nat.add_le_add_right (Nat.mul_le_mul_right c hβ) _
      · exact local_polynomial_approximation_mul hp (continuous_within_at_prod_pow (fun i => hcont _ (hg i).1.1) β)
          (polynomial_approximation_congr (fun z hz => (Set.indicator_of_mem hz _).symm) (translated_polynomial_evaluation_1 s))
          (polynomial_approximation_prod_pow hp (fun i => hcont _ (hg i).1.1) h_loc_5913 β)
    | zero => exact ⟨_, zero_mem_coordinate_valuation _, polynomial_relation_zero⟩
    | add q₁ q₂ _ _ h₁ h₂ =>
      obtain ⟨F₁, hF₁, hT₁⟩ := h₁
      obtain ⟨F₂, hF₂, hT₂⟩ := h₂
      exact ⟨_, add_mem_coordinate_space hF₁ hF₂, polynomial_relation_add hT₁ hT₂⟩
    | smul a q _ h =>
      obtain ⟨F, hF, h_mem_1883⟩ := h
      exact ⟨_, scalar_mul_mem_coordinate_space a hF, polynomial_relation_smul a h_mem_1883⟩
  choose F h_ne_zero_193 h_le_5388 using fun j => h_loc_17422 (q' j) (hq' j)
  refine ⟨F, h_ne_zero_193, fun a ha => ?_⟩
  have h_loc_15213 : local_polynomial_approximation U x (l * μ) (fun z => ∑ j, a j * F j z) (∑ j, a j • q' j) :=
    polynomial_relation_sum Finset.univ fun j _ => polynomial_relation_smul (a j) (h_le_5388 j)
  have h_mem_816 : U.regular_at_point (fun z => ∑ j, a j * F j z) x (l * μ) :=
    regular_at_point_congr (fun z _ => by simp [Finset.sum_apply]) ha
  have h_mem_464 : ∑ j, a j • q' j ∈ J :=
    (polynomial_relation_iff _).1 (regular_at_point_congr (fun z _ => sub_sub_cancel _ _) (regular_at_sub h_mem_816 h_loc_15213))
  refine coefficients_zero_of_sum_mem_ideal_pow ι h_inj_60 h_arg_11078 a ?_
  have hsplit : ∑ j, MvPolynomial.monomial (ι j) (a j) =
      ∑ j, a j • q' j + ∑ j, a j • (MvPolynomial.monomial (ι j) 1 - q' j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_sub, add_sub_cancel, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsplit]
  exact J.add_mem h_mem_464 (J.sum_mem fun j _ => Submodule.smul_of_tower_mem _ (a j) (hdiff j))

theorem intermediate_field_continuity_condition_1 : continuous_field_extension_condition_5 := by
  intro hL hT hF hP hI n c μ X _ U hU hsep x hx hfin
  have blo_104 := valuation_agreement_on_chart hL hT hF hP hI U hU hsep hx hfin
  exact ⟨blo_104, normalized_moment_bounds_comp hL.analytic_family_specialization_1 hU hx blo_104⟩

end w_arith.PolynomialLinearAlgebra_1.Core
