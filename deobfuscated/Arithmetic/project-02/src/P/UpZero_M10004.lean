import P.IsSubadditiveDegree_M76460
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2
open scoped NNReal Classical Matrix

namespace restricted_valuation_condition_1

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {r : ℕ}

theorem up_zero : up K (0 : Fin r → Ω) = 0 := by
  ext <;> simp [up]

theorem frobenius_scaling_estimate (a c : Fin r → Ω) : up K (a + c) = up K a + up K c := by
  ext <;> simp [up]

theorem up_smul (c : Ω) (a : Fin r → Ω) : up K (c • a) = algebraMap Ω K c • up K a := by
  ext <;> simp [up, Algebra.smul_def]

def germ_family (ε : Matrix (Fin r) (Fin r) Ω) : Fin (r + 1) → GermExpressionBound K r :=
  Fin.lastCases (0, 1) fun i => up K (ε i)

theorem independent_of_nonsingular_matrix (ε : Matrix (Fin r) (Fin r) Ω) (hε : ε.det ≠ 0) :
    LinearIndependent K (germ_family (K := K) ε) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_castSucc] at hg
  simp only [germ_family, Fin.lastCases_castSucc, Fin.lastCases_last] at hg
  have h2 := congrArg Prod.snd hg
  simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, up, mul_zero, Finset.sum_const_zero, zero_add,
    Prod.snd_zero, smul_eq_mul, mul_one] at h2
  have h1 := congrArg Prod.fst hg
  simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, h2, zero_smul, add_zero] at h1
  have wed_100 : (fun i : Fin r => g i.castSucc) ᵥ* ε.map (algebraMap Ω K) = 0 := by
    ext j
    have := congrFun h1 j
    simpa [up, Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm] using this
  have dif_105 : (ε.map (algebraMap Ω K)).det ≠ 0 := by
    rw [show (ε.map (algebraMap Ω K)).det = algebraMap Ω K ε.det from (RingHom.map_det _ _).symm]
    exact (map_ne_zero _).2 hε
  have hz : (fun i : Fin r => g i.castSucc) = 0 := by
    by_contra eva_108
    exact dif_105 (Matrix.exists_vecMul_eq_zero_iff.1 ⟨_, eva_108, wed_100⟩)
  intro i
  induction i using Fin.lastCases with
  | last => exact h2
  | cast i => exact congrFun hz i

theorem card_coordinate_extension : Fintype.card (Fin (r + 1)) = finrank K (GermExpressionBound K r) := by
  simp [Module.finrank_prod]

theorem ultrametric_span_estimate (ε : Matrix (Fin r) (Fin r) Ω) (hε : ε.det ≠ 0) :
    ∃ e : Basis (Fin (r + 1)) K (GermExpressionBound K r), germ_basis_matrix_condition ε e := by
  refine ⟨basisOfLinearIndependentOfCardEqFinrank (independent_of_nonsingular_matrix ε hε) card_coordinate_extension, ?_, ?_⟩
  · intro i
    simp [germ_family]
  · simp [germ_family]

theorem germ_submodule_of_spanning {M : Submodule K (GermExpressionBound K r)} (E : Set (Fin r → Ω)) (hE : ∀ e ∈ E, up K e ∈ M) {v : Fin r → Ω}
    (wed_100 : v ∈ Submodule.span Ω E) : up K v ∈ M := by
  induction wed_100 using Submodule.span_induction with
  | mem e he => exact hE e he
  | zero => rw [up_zero]; exact M.zero_mem
  | add a c _ _ ha hc => rw [frobenius_scaling_estimate]; exact M.add_mem ha hc
  | smul c a _ ha => rw [up_smul]; exact M.smul_mem _ ha

theorem eq_top_of_nonzero_last_coordinate {M : Submodule K (GermExpressionBound K r)} (E : Set (Fin r → Ω)) (hE : ∀ e ∈ E, up K e ∈ M)
    (hlo_136 : Submodule.span Ω E = ⊤) (w : Fin r → K) {σ : K} (hσ : σ ≠ 0) (hw : ((w, σ) : GermExpressionBound K r) ∈ M) :
    M = ⊤ := by
  have hbase : ∀ v : Fin r → K, ((v, 0) : GermExpressionBound K r) ∈ M := by
    intro v
    have wed_100 : ((v, 0) : GermExpressionBound K r) = ∑ j, v j • up K (Pi.single j (1 : Ω)) := by
      ext i
      · simp [up, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [up, Prod.snd_sum]
    rw [wed_100]
    exact M.sum_mem fun j _ => M.smul_mem _ (germ_submodule_of_spanning E hE (hlo_136 ▸ Submodule.mem_top))
  rw [eq_top_iff]
  rintro ⟨v, c⟩ -
  have hvc : ((v, c) : GermExpressionBound K r) = (c / σ) • ((w, σ) : GermExpressionBound K r) + ((v - (c / σ) • w, 0) : GermExpressionBound K r) := by
    ext i
    · simp
    · simp [div_mul_cancel₀ _ hσ]
  rw [hvc]
  exact M.add_mem (M.smul_mem _ hw) (hbase _)

theorem valuation_extension_estimate {L : Type} [Field L] [Algebra L Ω] {t : Ω} {x : K} (k : NormalLevelSubgroup) (admissible_polynomial_family_estimate : finite_fiber_dedekind_condition) (hL : TrivialPolynomialReduction L t)
    (hx : TrivialPolynomialReduction Ω x) {A A' : Derivation ℤ K K} {κ : Fin r → Ω} {ν : AbsoluteValueExtensionPoint L t → (Fin r → Ω) → ℝ≥0}
    {P : Finset (Fin r → Ω)} {G : Finset (GermExpressionBound K r)} {D CompatibleTorsionAction DefinableFormula : is_metric_interpolant K} (hS : HomogeneousMonomialCircuit A A' κ ν P G D CompatibleTorsionAction DefinableFormula) :
    Submodule.span K (G : Set (GermExpressionBound K r)) = ⊤ := by
  have := hx.closed
  obtain ⟨b⟩ := k.exists_weighted_extension hL
  obtain ⟨u, θ, y, hu, hθ, hy, -, p, -, -, w, hG⟩ := hS.shape b ⊤ fun _ _ => ValuationSubring.mem_top _
  have hu0 := ((admissible_polynomial_family_estimate K ⊤).2.1 D u hu).1
  have h_ne_zero_1249 := ((admissible_polynomial_family_estimate K ⊤).2.1 CompatibleTorsionAction θ hθ).1
  have hy0 := ((admissible_polynomial_family_estimate K ⊤).2.1 (-DefinableFormula) y hy).1
  set M := Submodule.span K (G : Set (GermExpressionBound K r))
  have key : ∀ s, s ∈ Submodule.span (⊤ : ValuationSubring K) (G : Set (GermExpressionBound K r)) → s ∈ M := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span hg
    | zero => exact M.zero_mem
    | add a c _ _ ha hc => exact M.add_mem ha hc
    | smul c a _ ha => exact M.smul_mem (c : K) ha
  have gen : ∀ s, s ∈ (fun e => u • up K e) '' {v | ν b v ≤ 1} ∪ {(u / y) • up K p, (w, u * θ * y)} → s ∈ M :=
    fun s hs => key s (hG ▸ Submodule.subset_span hs)
  have hE : ∀ e ∈ {v | ν b v ≤ 1}, up K e ∈ M := by
    intro e he
    have h1 := gen _ (Set.mem_union_left _ (Set.mem_image_of_mem _ he))
    have h2 := M.smul_mem u⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hu0, one_smul] at h2
  obtain ⟨n, e, he, h_loc_1051⟩ := hS.valuation_group_data.1 b
  have hlo_136 : Submodule.span Ω {v | ν b v ≤ 1} = ⊤ := by
    rw [eq_top_iff, ← he]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    have hi := h_loc_1051 (Pi.single i 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hi
    show ν b (e i) ≤ 1
    rw [hi]
    refine Finset.sup_le fun j _ => ?_
    by_cases hj : j = i <;> simp [hj]
  exact eq_top_of_nonzero_last_coordinate _ hE hlo_136 w (mul_ne_zero (mul_ne_zero hu0 h_ne_zero_1249) hy0)
    (gen _ (Set.mem_union_right _ (Set.mem_insert_of_mem _ rfl)))

end restricted_valuation_condition_1

theorem valuation_field_comparison_holds : valuation_field_comparison_11 := by
  intro k h_arg_1627 admissible_polynomial_family_estimate L Ω K _ _ _ _ _ t x hL hx A A' _hA r κ ν P G D CompatibleTorsionAction DefinableFormula hS
  exact ⟨restricted_valuation_condition_1.valuation_extension_estimate k admissible_polynomial_family_estimate hL hx hS, fun ε hε => restricted_valuation_condition_1.ultrametric_span_estimate ε hε⟩
