import P.FieldPointFunctor_M11548
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.FieldPointFunctor

open Module IntermediateFieldIndependence_2
open scoped NNReal Classical

variable {Ω : Type} [Field Ω] {r : ℕ}

def valued_linear_size (b : Valuation Ω ℝ≥0) (v : Fin r → Ω) : ℝ≥0 := Finset.univ.sup fun k => b (v k)

theorem valued_linear_size_zero (b : Valuation Ω ℝ≥0) : valued_linear_size b (0 : Fin r → Ω) = 0 := by
  simp [valued_linear_size]

theorem eq_zero_of_valued_size_zero (b : Valuation Ω ℝ≥0) {v : Fin r → Ω} (h : valued_linear_size b v = 0) : v = 0 := by
  funext k
  have hk : b (v k) ≤ valued_linear_size b v := Finset.le_sup (f := fun k => b (v k)) (Finset.mem_univ k)
  rw [h, nonpos_iff_eq_zero] at hk
  simpa using hk

theorem period_pair_top (b : Valuation Ω ℝ≥0) : PeriodPairCorrespondence b (valued_linear_size b) (⊤ : Submodule Ω (Fin r → Ω)) := by
  refine ⟨r, fun k => Pi.single k 1, ?_, ?_⟩
  · rw [← (Pi.basisFun Ω (Fin r)).span_eq]
    congr 2
    funext k
    simp
  · intro a
    have e : (∑ i, a i • (Pi.single i (1 : Ω) : Fin r → Ω)) = a := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e]
    rfl

theorem exists_countable_compatible_extension (b : Valuation Ω ℝ≥0) (hN : ValuedSubspaceAxioms Ω (Fin r → Ω) (Fin r → Ω) b) {W : Type}
    [AddCommGroup W] [Module Ω W] (ev : W →ₗ[Ω] Fin r → Ω) (ψ : W →ₗ[Ω] Ω)
    (hψ : ∀ w, b (ψ w) ≤ valued_linear_size b (ev w)) :
    ∃ c : Fin r → Ω, (∀ k, b (c k) ≤ 1) ∧ ∀ w, ψ w = ∑ k, c k * ev w k := by
  obtain ⟨r₁, s₁, e, e', h_arg_575, hlo_136, h_loc_1051⟩ := hN.sub (valued_linear_size b) ⊤ (LinearMap.range ev) (period_pair_top b) le_top
  set f := Fin.append e e' with hf
  have hli : LinearIndependent Ω f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := h_loc_1051 g
    rw [hg, valued_linear_size_zero] at h0
    have hi : b (g i) ≤ Finset.univ.sup fun i => b (g i) := Finset.le_sup (f := fun i => b (g i)) (Finset.mem_univ i)
    rw [← h0, nonpos_iff_eq_zero] at hi
    simpa using hi
  let B : Basis (Fin (r₁ + s₁)) Ω (Fin r → Ω) := Basis.mk hli (by rw [hlo_136])
  have hB : ∀ i, B i = f i := fun i => Basis.mk_apply hli _ i
  have hpre : ∀ j, ∃ w, ev w = e j := by
    intro j
    have : e j ∈ LinearMap.range ev := by
      rw [← h_arg_575]
      exact Submodule.subset_span (Set.mem_range_self j)
    exact this
  choose pre hpre using hpre
  have hunit : ∀ j, valued_linear_size b (e j) = 1 := by
    intro j
    have h := h_loc_1051 (Pi.single (Fin.castAdd s₁ j) 1)
    have hs : (∑ i, (Pi.single (Fin.castAdd s₁ j) (1 : Ω) : Fin (r₁ + s₁) → Ω) i • f i) = e j := by
      rw [Finset.sum_eq_single (Fin.castAdd s₁ j)]
      · simp [hf]
      · intro i _ hi
        simp [hi]
      · simp
    rw [hs] at h
    rw [h]
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      by_cases hi : i = Fin.castAdd s₁ j
      · subst hi
        simp
      · simp [hi]
    · have := Finset.le_sup (f := fun i => b ((Pi.single (Fin.castAdd s₁ j) (1 : Ω) : Fin (r₁ + s₁) → Ω) i))
        (Finset.mem_univ (Fin.castAdd s₁ j))
      simpa using this
  let lam : Fin (r₁ + s₁) → Ω := Fin.append (fun j => ψ (pre j)) 0
  have homogeneous_pred : ∀ i, b (lam i) ≤ 1 := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [lam, Fin.append_left]
      have := hψ (pre j)
      rwa [hpre j, hunit j] at this
    · simp [lam]
  let Λ : (Fin r → Ω) →ₗ[Ω] Ω := B.constr Ω lam
  have h_loc_22379 : ∀ i, Λ (f i) = lam i := by
    intro i
    rw [← hB i]
    exact B.constr_basis Ω lam i
  have hΛ : ∀ v, b (Λ v) ≤ valued_linear_size b v := by
    intro v
    have wed_100 : v ∈ Submodule.span Ω (Set.range f) := by rw [hlo_136]; trivial
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp wed_100
    rw [h_loc_1051 g, map_sum]
    refine Valuation.map_sum_le b fun i _ => ?_
    rw [map_smul, h_loc_22379, smul_eq_mul, Valuation.map_mul]
    calc b (g i) * b (lam i) ≤ b (g i) * 1 := mul_le_mul' le_rfl (homogeneous_pred i)
      _ = b (g i) := mul_one _
      _ ≤ Finset.univ.sup fun i => b (g i) := Finset.le_sup (f := fun i => b (g i)) (Finset.mem_univ i)
  have ring_hom_ext_of_surjective_mod : ∀ w, Λ (ev w) = ψ w := by
    intro w
    have hw : ev w ∈ Submodule.span Ω (Set.range e) := by rw [h_arg_575]; exact LinearMap.mem_range_self ev w
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hw
    have exists_det_difference_representation : ev (w - ∑ j, a j • pre j) = 0 := by
      rw [map_sub, map_sum]
      simp only [map_smul, hpre]
      rw [ha, sub_self]
    have h0 := hψ (w - ∑ j, a j • pre j)
    rw [exists_det_difference_representation, valued_linear_size_zero, nonpos_iff_eq_zero, Valuation.zero_iff, map_sub, sub_eq_zero] at h0
    rw [h0, ← ha, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul]
    congr 1
    have := h_loc_22379 (Fin.castAdd s₁ j)
    simpa [hf, lam] using this
  refine ⟨fun k => Λ (Pi.single k 1), fun k => ?_, fun w => ?_⟩
  · refine (hΛ _).trans (Finset.sup_le fun j _ => ?_)
    by_cases hj : j = k
    · subst hj
      simp
    · simp [hj]
  · rw [← ring_hom_ext_of_surjective_mod w]
    conv_lhs => rw [show ev w = ∑ k, ev w k • (Pi.single k (1 : Ω) : Fin r → Ω) by
      funext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.FieldPointFunctor
