import P.CoordinateDichotomyEq_M37574

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedLinearIndependence

open IntermediateField Module
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem valuation_bound_on_span {N : IterateUpperBound L t} {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {r s : ℕ} {e : Fin r → V}
    (ha : is_bounded_subspace ν (.span Ω (Set.range e))) {g : Fin s → Fin r → Ω} (hg : ∀ i j, g i j ∈ N.1)
    (hgν : ∀ b i, ν b (∑ j, g i j • e j) ≤ 1) :
    ∀ x ∈ Submodule.span L (Set.range g), (∀ j, x j ∈ N.1) ∧ ∀ b, ν b (∑ j, x j • e j) ≤ 1 := by
  have hmem : ∀ x : Fin r → Ω, ∑ j, x j • e j ∈ Submodule.span Ω (Set.range e) := fun x =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨hg i, fun b => hgν b i⟩
  | zero =>
    refine ⟨fun j => N.1.zero_mem, fun b => ?_⟩
    obtain ⟨_, f, -, hon⟩ := ha.1 b
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
    rw [hon.map_zero_1]
    exact zero_le_one
  | add x y _ _ hx hy =>
    refine ⟨fun j => N.1.add_mem (hx.1 j) (hy.1 j), fun b => ?_⟩
    obtain ⟨_, f, hs, hon⟩ := ha.1 b
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    exact (hon.lev_100 (hs ▸ hmem x) (hs ▸ hmem y)).trans (max_le (hx.2 b) (hy.2 b))
  | smul c x _ hx =>
    have halg : algebraMap L Ω c ∈ N.1 := by
      rw [IsScalarTower.algebraMap_apply L L⟮t⟯ Ω]
      exact N.1.algebraMap_mem _
    refine ⟨fun j => ?_, fun b => ?_⟩
    · rw [Pi.smul_apply, Algebra.smul_def]
      exact N.1.mul_mem halg (hx.1 j)
    · obtain ⟨_, f, hs, hon⟩ := ha.1 b
      have h : ∑ j, (c • x) j • e j = algebraMap L Ω c • ∑ j, x j • e j := by
        simp only [Pi.smul_apply, Algebra.smul_def, mul_smul, Finset.smul_sum]
      rw [h, hon.smul _ (hs ▸ hmem x)]
      by_cases hc : c = 0
      · simp [hc]
      · rw [b.2.1 c hc, one_mul]
        exact hx.2 b

theorem adapted_independent_family_condition (h_loc_23042 : valuation_extension_criterion) (hC : Bou_101) (hS : bounded_subspace_of_le) (hB : valuation_field_condition)
    (hb : TrivialPolynomialReduction L t) (hM : ValuationActionHypotheses L t) (N : IterateUpperBound L t) (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) :
    ∀ (r : ℕ) (e : Fin r → V), LinearIndependent Ω e → is_adapted_family N ν e →
      is_bounded_subspace ν (.span Ω (Set.range e)) → (∀ b j, ν b (e j) ≤ 1) →
      ∀ U : Submodule L (Fin r → Ω), FiniteDimensional L U →
        (∀ x ∈ U, (∀ j, x j ∈ N.1) ∧ ∀ b, ν b (∑ j, x j • e j) ≤ 1) →
        (finrank L U : ℝ) ≤ r + finrank L⟮t⟯ N.1 * weighted_subspace_height ν (.span Ω (Set.range e)) := by
  intro r
  induction r with
  | zero =>
    intro e he hr ha h1 U hU hx
    have h_loc_10578 : finrank L U = 0 := Module.finrank_zero_of_subsingleton
    have wed_100 : ∀ b : AbsoluteValueExtensionPoint L t, compact_chart_density_gluing Ω (ν b) e = 1 := fun b => by simp [compact_chart_density_gluing]
    have h_le_2157 : weighted_subspace_height ν (Submodule.span Ω (Set.range e)) = 0 := by
      rw [(hB L Ω t hb V V V ν 0 e ha he).2.1]
      have hz : (fun b : AbsoluteValueExtensionPoint L t => eta_100 (compact_chart_density_gluing Ω (ν b) e)) = 0 := funext fun b => by
        rw [wed_100 b, multiplier_one]
        rfl
      rw [hz]
      exact hM.valuation_extension_condition_77.exists_bounded_local_ideal_expansion
    rw [h_loc_10578, h_le_2157]
    simp
  | succ n ih =>
    intro e he hr ha h1 U hU hx
    obtain ⟨D, hD0, h_le_3096, h_le_2234⟩ := special_linear_analytic_bound h_loc_23042 hC hS hB hb hM N ν e he hr ha h1
    obtain ⟨hme_108, -⟩ := hM.exists_finsupp_finite_place_exponents N
    have := hme_108
    have := hC.field_algebra_condition_18 L N.1 D
    let φ : U →ₗ[L] Ω := (LinearMap.proj (R := L) (φ := fun _ : Fin (n + 1) => Ω) (Fin.last n)).comp
      U.subtype
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    let ι : N.1 →ₗ[L] Ω :=
      { toFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrange : LinearMap.range φ ≤ (galois_double_theta_translate L D).map ι := by
      rintro _ ⟨u, rfl⟩
      obtain ⟨hN, hν⟩ := hx u.1 u.2
      refine ⟨⟨u.1 (Fin.last n), hN _⟩, h_le_2234 _ ⟨fun i => u.1 i.castSucc, fun b => ?_⟩, rfl⟩
      have h := hν b
      rw [Fin.sum_univ_castSucc] at h
      exact h
    have hr1 : finrank L (LinearMap.range φ) ≤ finrank L (galois_double_theta_translate L D) :=
      (Submodule.finrank_mono hrange).trans (Submodule.finrank_map_le _ _)
    have hdim : (finrank L (galois_double_theta_translate L D) : ℝ) ≤ D.finrank_adjoin_le_card_of_galois_labels + 1 := by exact_mod_cast hC.field_algebra_condition_13 L N.1 D hD0
    let τ : LinearMap.ker φ →ₗ[L] (Fin n → Ω) :=
      (LinearMap.pi fun i : Fin n =>
        LinearMap.proj (R := L) (φ := fun _ : Fin (n + 1) => Ω) i.castSucc).comp
        (U.subtype.comp (LinearMap.ker φ).subtype)
    have hlast : ∀ k : LinearMap.ker φ, k.1.1 (Fin.last n) = 0 := fun k => LinearMap.mem_ker.mp k.2
    have hτ : Function.Injective τ := by
      intro k k' h
      apply Subtype.ext
      apply Subtype.ext
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [hlast k, hlast k']
      · exact congrFun h i
    have exists_det_difference_representation : finrank L (LinearMap.ker φ) = finrank L (LinearMap.range τ) :=
      (LinearMap.finrank_range_of_inj hτ).symm
    have hle : Submodule.span Ω (Set.range fun i : Fin n => e i.castSucc) ≤
        Submodule.span Ω (Set.range e) :=
      Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩)
    have h_loc_17198 := ih (fun i => e i.castSucc) (he.comp Fin.castSucc (Fin.castSucc_injective n))
      (adapted_family_cast_succ hr) (hS L Ω t hb V V V ν _ _ ha hle) (fun b j => h1 b _) (LinearMap.range τ)
      inferInstance (by
        rintro _ ⟨k, rfl⟩
        obtain ⟨hN, hν⟩ := hx k.1.1 k.1.2
        refine ⟨fun j => hN _, fun b => ?_⟩
        have h := hν b
        rw [Fin.sum_univ_castSucc, hlast k, zero_smul, add_zero] at h
        exact h)
    rw [← hrk, exists_det_difference_representation]
    push_cast
    have h_le_6257 : (finrank L (LinearMap.range φ) : ℝ) ≤ finrank L (galois_double_theta_translate L D) := by exact_mod_cast hr1
    linarith

end w_arith.IntermediateFieldIndependence_2.WeightedLinearIndependence

namespace w_arith.IntermediateFieldIndependence_2

open Module

theorem valuation_independence_condition_4 : adapted_valuation_condition := by
  intro h_loc_23042 h_mem_252 hC hS hB _ L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ N ν r s e g he hr ha hg hgi hgν h1
  have h := WeightedLinearIndependence.adapted_independent_family_condition h_loc_23042 hC hS hB hb (h_mem_252 L Ω t hb) N ν r e he hr ha h1
    (Submodule.span L (Set.range g)) (FiniteDimensional.span_of_finite L (Set.finite_range g))
    (WeightedLinearIndependence.valuation_bound_on_span ha hg hgν)
  rwa [finrank_span_eq_card hgi, Fintype.card_fin] at h

end w_arith.IntermediateFieldIndependence_2
