module
public import P.SpecializationComparison_M44924
public import P.DerivationMvPolynomialAeval_M61376
public import P.ExistsCoordinateDerivationBasis_M30698
public import P.ExistsDerivationOnTranscendenceBasis_M29458
public import P.IndependentEvaluationCriterion_M47618

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.integer_integrality_condition_2
open Module Corollaries_1.GeneratedCotangent_1

namespace IntegralAdjoin

private theorem derivation_eq_zero_of_mem_bot_1 {K : Type} [Field K] [CharZero K] (d : Derivation ℚ K K) {x : K}
    (hx : x ∈ (⊥ : IntermediateField ℚ K)) : d x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact d.map_algebraMap q

theorem exists_derivation_basis {K : Type} [Field K] [CharZero K] {n : ℕ} {T : Fin n → K}
    (hT : IsTranscendenceBasis ℚ T) : Nonempty (Basis (Fin n) K (Derivation ℚ K K)) := by
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hT
  obtain ⟨D, -, hD⟩ := w_arith.V.FieldExtensionData.valuation_compatibility_holds_1 K ⊥ (Fin n) T hbot
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun d : Derivation ℚ K K => d (T i)) hg
    simpa [hD, Finset.sum_ite_eq'] using h
  have commuting_matrix_polynomial_relation : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro d _
    have house_zero_2 : d - ∑ i, d (T i) • D i = 0 := by
      refine w_arith.V.FieldExtensionData.integral_extension_principle K ⊥ K (Fin n) T hbot _ (fun x hx => ?_) (fun j => ?_)
      · simp [derivation_eq_zero_of_mem_bot_1 _ hx]
      · simp [hD, Finset.sum_ite_eq']
    rw [sub_eq_zero.1 house_zero_2]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Basis.mk hli commuting_matrix_polynomial_relation⟩

end IntegralAdjoin

open IntegralAdjoin in
theorem derivation_injectivity_criterion {K : Type} [Field K] [CharZero K] (hK : (⊤ : IntermediateField ℚ K).FG)
    {p m : ℕ} (V : Fin p → Fin m → K) (z : Fin m → K) (eva_108 : ∃ D : Derivation ℚ K K, D ≠ 0)
    (hinj : ∀ D : Derivation ℚ K K, (∀ i, ∑ l, V i l * D (z l) = 0) → D = 0)
    (h_loc_21743 : ∀ D : Derivation ℚ K K, (∀ u : Derivation ℚ K K, ∃ s : Derivation ℚ K K,
      ∀ i, D (∑ l, V i l * u (z l)) = ∑ l, V i l * s (z l)) → D = 0) :
    ∃ (n : ℕ) (aev_100 : Basis (Fin n) K (Derivation ℚ K K)) (J : Fin (n + 1) → Fin n → Fin p), 0 < n ∧
      (Matrix.of fun i j => ∑ l, V (J 0 i) l * aev_100 j (z l)).det ≠ 0 ∧
      AlgebraicIndependent ℚ fun s : Fin n =>
        (Matrix.of fun i j => ∑ l, V (J s.succ i) l * aev_100 j (z l)).det /
          (Matrix.of fun i j => ∑ l, V (J 0 i) l * aev_100 j (z l)).det := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : Fin p → Derivation ℚ K K →ₗ[K] K, ∀ i D, W i D = ∑ l, V i l * D (z l) :=
    ⟨fun i =>
      { toFun := fun D => ∑ l, V i l * D (z l)
        map_add' := fun D D' => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c D => by simp [Finset.mul_sum, mul_left_comm] }, fun _ _ => rfl⟩
  obtain ⟨n, aev_100, -⟩ := exists_dual_coordinate_derivations hK
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · obtain ⟨D, hD⟩ := eva_108
      have h0 := aev_100.sum_repr D
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0
      exact absurd h0.symm hD
    · exact h
  let w : Fin p → Fin n → K := fun i j => W i (aev_100 j)
  have hlo_136 : Submodule.span K (Set.range w) = ⊤ := by
    by_contra h
    obtain ⟨f, eq_zero_of_rat_mul_integral, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    let c : Fin n → K := fun j => f fun k => if j = k then 1 else 0
    have hD : ∑ j, c j • aev_100 j = 0 := by
      refine hinj _ fun i => ?_
      rw [← hW, map_sum]
      have h1 : f (w i) = 0 := hf (Submodule.subset_span ⟨i, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [w, c, mul_comm]
    have hc : ∀ j, c j = 0 := Fintype.linearIndependent_iff.1 aev_100.linearIndependent c hD
    apply eq_zero_of_rat_mul_integral
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
    simp [show ∀ j, (f fun k => if j = k then (1 : K) else 0) = 0 from hc]
  obtain ⟨J₀, hJ₀⟩ := independent_evaluation_criterion w hlo_136
  have h_loc_18033 : (Matrix.of fun i j => W (J₀ i) (aev_100 j)).det ≠ 0 := hJ₀
  obtain ⟨δ, -, log_height_rat_cast_le_1, com_102⟩ := exists_coordinate_derivation_basis_1 aev_100 W J₀ h_loc_18033
  let r : (Fin n → Fin p) → K := fun I =>
    (Matrix.of fun i j => W (I i) (aev_100 j)).det / (Matrix.of fun i j => W (J₀ i) (aev_100 j)).det
  have h_loc_15598 : ∀ a q, W a (δ q) = r (Function.update J₀ q a) := fun a q => by
    rw [com_102, ← log_height_rat_cast_le_1]
  let K' : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range r)
  have hlo_102 : ∀ D : Derivation ℚ K K, (∀ y ∈ K', D y = 0) → D = 0 := by
    intro D hD
    have h_loc_9630 : ∀ a q, D (W a (δ q)) = 0 := fun a q => by
      rw [h_loc_15598]; exact hD _ (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
    refine h_loc_21743 D fun u => ⟨∑ q, D (δ.repr u q) • δ q, fun i => ?_⟩
    rw [← hW, ← hW]
    conv_lhs => rw [← δ.sum_repr u]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [map_smul, smul_eq_mul, Derivation.leibniz, h_loc_9630, mul_zero, zero_add]
    ring
  have halg : Algebra.IsAlgebraic K' K :=
    ⟨fun x => is_algebraic_of_derivations_vanish K' fun D hD => by rw [hlo_102 D hD]; rfl⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range r)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
  obtain ⟨t, polynomial_criterion_of_level_bounds, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range r)
  haveI : Finite t := ((Set.finite_range r).subset polynomial_criterion_of_level_bounds).to_subtype
  obtain ⟨h_arg_11060⟩ := exists_derivation_basis (ht.comp_equiv (Finite.equivFin t).symm)
  have hcard : Nat.card t = n := by
    have h1 := Module.finrank_eq_card_basis aev_100
    have h2 := Module.finrank_eq_card_basis h_arg_11060
    simp only [Fintype.card_fin] at h1 h2
    omega
  let e : t ≃ Fin n := (Finite.equivFin t).trans (finCongr hcard)
  have hmem : ∀ s : Fin n, ∃ I, r I = (e.symm s : K) := fun s => polynomial_criterion_of_level_bounds (e.symm s).2
  choose I hI using hmem
  refine ⟨n, aev_100, Fin.cons J₀ I, hn, ?_, ?_⟩
  · simpa only [Fin.cons_zero, hW] using h_loc_18033
  · have h_loc_24996 : (fun s : Fin n =>
        (Matrix.of fun i j => ∑ l, V ((Fin.cons J₀ I : Fin (n + 1) → Fin n → Fin p) s.succ i) l * aev_100 j (z l)).det /
          (Matrix.of fun i j => ∑ l, V ((Fin.cons J₀ I : Fin (n + 1) → Fin n → Fin p) 0 i) l * aev_100 j (z l)).det) =
        ((↑) : t → K) ∘ e.symm := by
      funext s
      rw [Function.comp_apply, ← hI s]
      simp only [Fin.cons_succ, Fin.cons_zero, r, hW]
    rw [h_loc_24996]
    exact (ht.comp_equiv e.symm).1

end Corollaries_1.LogCotangent_1.integer_integrality_condition_2
