module

public import P.PolynomialLocusNormSumBound_M98809
public import P.EventuallyNormSubFderivLeSecondVariabl_M94378
public import P.FinitePolynomialSystemEstimate_M26091
public import P.ExistsUniformTraceBound_M30734

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ResiduePermutation

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

variable {p : ℕ} [Fact p.Prime] {n r : ℕ} [NeZero (p ^ n)] {ν Θ D : Type} [Fintype ν] [DecidableEq ν]
  [Fintype Θ] [Fintype D] [DecidableEq D] {q₁ : ℕ} [NeZero q₁] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

theorem joint_trace_residue_bound_1 (F₀ : Fin (r + 1) × ν → characteristic_locus → D → ZMod (p ^ n))
    (Q : Fin (r + 1) × ν → characteristic_locus → D → Fin (q₁ / p ^ n)) {T : characteristic_locus → Θ}
    (h_loc_3372 : siegel_uniformization_1 (exi_114 (exi_114 (fun o x => F₀ x o) fun o x => Q x o) T))
    (R : (D → ZMod (p ^ n)) ≃ (Λ → ZMod (p ^ n))) :
    siegel_uniformization_1 (exi_114 (fun o (i : (Fin (r + 1) × ν) × Λ) => R (F₀ i.1 o) i.2) fun o => (T o, fun x j => Q x o j)) := by
  classical
  set Φ : ((Fin (r + 1) × ν → D → ZMod (p ^ n)) × (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n))) × Θ →
      ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) × (Θ × (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n))) :=
    fun z => (fun i => R (z.1.1 i.1) i.2, (z.2, z.1.2)) with hΦ
  have hb : Function.Bijective Φ := by
    refine ⟨fun a b h => ?_, fun y => ?_⟩
    · simp only [hΦ, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have hf : a.1.1 = b.1.1 := funext fun x => R.injective (funext fun k => congrFun h1 (x, k))
      exact Prod.ext (Prod.ext hf h3) h2
    · refine ⟨((fun x => R.symm fun k => y.1 (x, k), y.2.2), y.2.1), ?_⟩
      simp only [hΦ, Equiv.apply_symm_apply]
  exact PrimeIndexedMeasures.uniform_comp_bijective h_loc_3372 hb

theorem joint_trace_residue_comparison (F₀ : Fin (r + 1) × ν → characteristic_locus → D → ZMod (p ^ n))
    (Q : Fin (r + 1) × ν → characteristic_locus → D → Fin (q₁ / p ^ n)) {T : characteristic_locus → Θ}
    (h_loc_3372 : siegel_uniformization_1 (exi_114 (exi_114 (fun o x => F₀ x o) fun o x => Q x o) T))
    (R : (D → ZMod (p ^ n)) ≃ (Λ → ZMod (p ^ n))) (l : Fin (r + 1)) :
    siegel_uniformization_1 (exi_114 (fun o (i : {i : (Fin (r + 1) × ν) × Λ // l ≤ i.1.1}) => R (F₀ i.1.1 o) i.1.2)
      (exi_114 T (exi_114 (fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => F₀ x o)
        fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => Q x o))) := by
  classical
  set Φ : ((Fin (r + 1) × ν → D → ZMod (p ^ n)) × (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n))) × Θ →
      (({i : (Fin (r + 1) × ν) × Λ // l ≤ i.1.1} → ZMod (p ^ n)) ×
        (Θ × (({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod (p ^ n)) ×
          ({x : Fin (r + 1) × ν // x.1 < l} → D → Fin (q₁ / p ^ n))))) ×
      ({x : Fin (r + 1) × ν // ¬x.1 < l} → D → Fin (q₁ / p ^ n)) :=
    fun z => ((fun i => R (z.1.1 i.1.1) i.1.2, (z.2, ((fun x => z.1.1 x), fun x => z.1.2 x))), fun x => z.1.2 x)
    with hΦ
  have hb : Function.Bijective Φ := by
    refine ⟨fun a b h => ?_, fun y => ?_⟩
    · simp only [hΦ, Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
      have hf : a.1.1 = b.1.1 := by
        funext x
        by_cases hx : x.1 < l
        · exact congrFun h3 ⟨x, hx⟩
        · exact R.injective (funext fun k => congrFun h1 ⟨(x, k), not_lt.1 hx⟩)
      have hq : a.1.2 = b.1.2 := by
        funext x
        by_cases hx : x.1 < l
        · exact congrFun h4 ⟨x, hx⟩
        · exact congrFun h5 ⟨x, hx⟩
      exact Prod.ext (Prod.ext hf hq) h2
    · refine ⟨((fun x => if hx : x.1 < l then y.1.2.2.1 ⟨x, hx⟩ else R.symm fun k => y.1.1 ⟨(x, k), not_lt.1 hx⟩,
        fun x => if hx : x.1 < l then y.1.2.2.2 ⟨x, hx⟩ else y.2 ⟨x, hx⟩), y.1.2.1), ?_⟩
      obtain ⟨⟨g, t, fl, ql⟩, exists_ring_realization_of_stabilizer⟩ := y
      refine Prod.ext (Prod.ext (funext fun i => ?_) (Prod.ext rfl (Prod.ext (funext fun x => ?_) (funext fun x => ?_))))
        (funext fun x => ?_)
      · have hi : ¬i.1.1.1 < l := not_lt.2 i.2
        simp only [hΦ, dif_neg hi, Equiv.apply_symm_apply]
      · simp only [hΦ, dif_pos x.2]
      · simp only [hΦ, dif_pos x.2]
      · simp only [hΦ, dif_neg x.2]
  have double_le_scaled_pow : siegel_uniformization_1 (Φ ∘ fun o => ((fun x => F₀ x o, fun x => Q x o), T o)) := PrimeIndexedMeasures.uniform_comp_bijective h_loc_3372 hb
  exact siegel_uniformization_1.exists_level_three_translate (E' := fun o => (Φ ((fun x => F₀ x o, fun x => Q x o), T o)).2) double_le_scaled_pow

theorem joint_trace_residue_bound (F₀ : Fin (r + 1) × ν → characteristic_locus → D → ZMod (p ^ n))
    (Q : Fin (r + 1) × ν → characteristic_locus → D → Fin (q₁ / p ^ n)) {T : characteristic_locus → Θ}
    (h_loc_3372 : siegel_uniformization_1 (exi_114 (exi_114 (fun o x => F₀ x o) fun o x => Q x o) T))
    (R : (D → ZMod (p ^ n)) ≃ (Λ → ZMod (p ^ n))) (u : (Fin (r + 1) × ν) × Λ → (ZMod (p ^ n))ˣ)
    (φ : (Fin (r + 1) × ν) × Λ → Θ → ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) →
      (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ i t (Y Y' : (Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) (derivation_order_submodule h_arg_9 : Fin (r + 1) × ν → D → Fin (q₁ / p ^ n)),
      (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → (∀ x, x.1 < i.1.1 → derivation_order_submodule x = h_arg_9 x) → φ i t Y derivation_order_submodule = φ i t Y' h_arg_9)
    (l : Fin (r + 1)) :
    siegel_uniformization_1 (fun o (i : {i : (Fin (r + 1) × ν) × Λ // i.1.1 < l}) =>
      (u i : ZMod (p ^ n)) * R (F₀ i.1.1 o) i.1.2 + φ i (T o) (fun j => R (F₀ j.1 o) j.2) fun x => Q x o) := by
  classical
  have h0 := joint_trace_residue_bound_1 F₀ Q h_loc_3372 R
  set Ψ : ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) × (Θ × (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n))) →
      ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) × (Θ × (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n))) :=
    fun z => (fun i => if i.1.1 < l then (u i : ZMod (p ^ n)) * z.1 i + φ i z.2.1 z.1 z.2.2 else z.1 i, z.2)
    with hΨ
  have hinj : Function.Injective Ψ := by
    intro a b h
    simp only [hΨ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    suffices H : ∀ m : ℕ, ∀ i : (Fin (r + 1) × ν) × Λ, (i.1.1 : ℕ) < m → a.1 i = b.1 i by
      exact Prod.ext (funext fun i => H _ i (Nat.lt_succ_self _)) h2
    intro m
    induction m with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro i hi
      have hei_109 : ∀ j : (Fin (r + 1) × ν) × Λ, j.1.1 < i.1.1 → a.1 j = b.1 j := fun j hj =>
        ih j (lt_of_lt_of_le (Fin.lt_def.1 hj) (Nat.lt_succ_iff.1 hi))
      have hi' := congrFun h1 i
      split_ifs at hi' with hk
      · rw [hφ i a.2.1 a.1 b.1 a.2.2 a.2.2 hei_109 (fun _ _ => rfl), h2] at hi'
        exact (Units.mul_right_inj (u i)).1 (add_right_cancel hi')
      · exact hi'
  have hb : Function.Bijective Ψ := Finite.injective_iff_bijective.1 hinj
  have h_loc_369 : siegel_uniformization_1 (Ψ ∘ fun o => ((fun i : (Fin (r + 1) × ν) × Λ => R (F₀ i.1 o) i.2), (T o, fun x j => Q x o j))) :=
    PrimeIndexedMeasures.uniform_comp_bijective h0 hb
  have h1 := siegel_uniformization_1.exists_level_three_translate (E := fun o => (Ψ ((fun i : (Fin (r + 1) × ν) × Λ => R (F₀ i.1 o) i.2), (T o, fun x j => Q x o j))).1)
    (E' := fun o => (Ψ ((fun i : (Fin (r + 1) × ν) × Λ => R (F₀ i.1 o) i.2), (T o, fun x j => Q x o j))).2) h_loc_369
  have h2 := siegel_uniformization_1.exists_level_three_translate (distinct_coordinate_moduli_aux (e := fun i o => (Ψ ((fun i => R (F₀ i.1 o) i.2), (T o, fun x j => Q x o j))).1 i) h1
    fun i : (Fin (r + 1) × ν) × Λ => i.1.1 < l)
  refine siegel_uniformization_1.siegel_uniformization_of_ker_eq h2 fun ω ω' => ?_
  have e : ∀ ω, (fun (i : {i : (Fin (r + 1) × ν) × Λ // i.1.1 < l}) =>
      (Ψ ((fun i => R (F₀ i.1 ω) i.2), (T ω, fun x j => Q x ω j))).1 i) =
      fun (i : {i : (Fin (r + 1) × ν) × Λ // i.1.1 < l}) =>
        (u i : ZMod (p ^ n)) * R (F₀ i.1.1 ω) i.1.2 + φ i (T ω) (fun j => R (F₀ j.1 ω) j.2) fun x => Q x ω := by
    intro ω
    funext i
    simp only [hΨ, if_pos i.2]
  rw [e ω, e ω']

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ResiduePermutation
