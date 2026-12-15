module

public import P.PadicPointProximity_M70871
public import P.LocalComponentLifting_M51577
public import P.PrimeFamilyEstimate_M49943
public import P.SiegelUniformizationReindex_M04096

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem BaseChangeCompatibility.ultrafilter_scale_embedding_bound {w : com_125.FlatUltrafilterModel} {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : UltrafilterScale ω S G) {n : ℕ} {σ₀ σ : Type}
    [Fintype σ₀] [DecidableEq σ₀] [Fintype σ] [DecidableEq σ] {ι : Type} (s : Finset ι)
    (hs : (s.card : ℝ) ≤ S) (emb : ι → σ₀ ↪ σ) {q₀ : σ₀ → ℕ} {q : σ → ℕ} [∀ α, NeZero (q₀ α)]
    [∀ α, NeZero (q α)] (h_loc_5649 : ∀ i ∈ s, ∀ α, q (emb i α) = q₀ α) (hq : EncodingSizeBounds ω S n q)
    {a : Nat.Primes → σ₀ → ℕ → ℝ → ℝ≥0} (ha : prime_family_estimate ω S n a)
    (hsum : prime_family_estimate ω S n fun P => ∑ i ∈ s, Function.extend (emb i) (a P) 0) {B e : ℝ}
    (hB : s.card * B ≤ G) (he : e ≤ 1) (h : w.BaseChangeCompatibility ω S n a q₀ B e) :
    w.BaseChangeCompatibility ω S n (fun P => ∑ i ∈ s, Function.extend (emb i) (a P) 0) q (s.card * B + S ^ 30)
      (s.card * e + 1 / S) := by
  have hS : (0 : ℝ) ≤ S := by linarith [hreg.1]
  have hG : 0 ≤ G := le_trans (pow_nonneg hS 50) hreg.2.1
  have hσ : (Fintype.card σ : ℝ) ≤ S := hsum.2.1
  have hBi : ∀ i ∈ s, B ≤ G := by
    intro i hi
    have hc : (1 : ℝ) ≤ s.card := by exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
    rcases le_or_gt 0 B with h0 | h0
    · nlinarith
    · linarith
  have h_loc_24996 : (∑ i ∈ s, fun P => Function.extend (emb i) (a P) 0) =
      fun P => ∑ i ∈ s, Function.extend (emb i) (a P) 0 := by
    funext P
    simp [Finset.sum_apply]
  have hsum' : prime_family_estimate ω S n (∑ i ∈ s, fun P => Function.extend (emb i) (a P) 0) := by
    rw [h_loc_24996]; exact hsum
  have key := FlatUltrafilterModel.BaseChangeCompatibility.pol_100 hreg s hs (a := fun i P => Function.extend (emb i) (a P) 0)
    (fun i _ => PrimeMeasure_21.prime_family_estimate_extend hS (emb i) ha hσ) hsum' hq (B := fun _ => B) (e := fun _ => e) hBi
    (by simpa using hB) (fun _ _ => he) (fun i hi => PrimeMeasure_21.residue_family_extend (emb i) (h_loc_5649 i hi) ha hσ h)
  rw [h_loc_24996] at key
  simpa using key

def exists_alg_closed_valuation_extension {N n M r : ℕ} {κ : Type} (i : Fin (r + 1)) (ι : κ) (c : ℕ) (hn : 0 < n)
    (β : Fin N × Fin n × Fin M) : (Fin N × Fin n × Fin M) × Fin (r + 1) × κ :=
  if c < n then ((β.1, ⟨(β.2.1 + c) % n, Nat.mod_lt _ hn⟩, β.2.2), i, ι) else (β, i, ι)

theorem valuation_extension_injective {N n M r : ℕ} {κ : Type} (i : Fin (r + 1)) (ι : κ) (c : ℕ) (hn : 0 < n) :
    Function.Injective (exists_alg_closed_valuation_extension (N := N) (M := M) i ι c hn) := by
  intro β β' hβ
  obtain ⟨t, k, u⟩ := β
  obtain ⟨t', k', u'⟩ := β'
  unfold exists_alg_closed_valuation_extension at hβ
  split_ifs at hβ with hc
  · simp only [Prod.mk.injEq, Fin.mk.injEq] at hβ
    obtain ⟨⟨rfl, hk, rfl⟩, -⟩ := hβ
    have h1 : (k : ℕ) ≡ k' [MOD n] := Nat.ModEq.add_right_cancel' c hk
    rw [Nat.ModEq, Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt k'.2] at h1
    rw [Fin.ext h1]
  · simp only [Prod.mk.injEq] at hβ
    obtain ⟨⟨rfl, rfl, rfl⟩, -⟩ := hβ
    rfl

open Classical in
theorem sum_extend_relation_terms {N n M r : ℕ} {κ : Type} [DecidableEq κ] (hn : 0 < n) (f : Fin N → ℤ → ℕ) (h η : ℝ)
    (i : Fin (r + 1)) (ι : κ) (ν : (Fin N × Fin n × Fin M) × Fin (r + 1) × κ) :
    ∑ c ∈ Finset.range (r - (i : ℕ) + n), Function.extend (exists_alg_closed_valuation_extension i ι c hn) (coordinate_weight_family f h η) 0 ν =
      if ν.2 = (i, ι) then local_section_transform_1 f h η r ν.1 i else 0 := by
  obtain ⟨β, i', ι'⟩ := ν
  by_cases hν : (i', ι') = (i, ι)
  · obtain ⟨rfl, rfl⟩ : i' = i ∧ ι' = ι := by simpa using hν
    rw [if_pos rfl]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, k, u⟩ := β
    rw [show r - (i' : ℕ) + (m + 1) = (m + 1) + (r - i') by omega, Finset.sum_range_add]
    have h1 : ∑ c ∈ Finset.range (m + 1), Function.extend (exists_alg_closed_valuation_extension i' ι' c hn) (coordinate_weight_family f h η) 0 ((t, k, u), i', ι') =
        local_weight_1 (n := m + 1) f h η t := by
      rw [Finset.sum_range]
      have h_loc_5629 : ∀ c : Fin (m + 1),
          Function.extend (exists_alg_closed_valuation_extension i' ι' (c : ℕ) hn) (coordinate_weight_family f h η) 0 ((t, k, u), i', ι') = coordinate_weight_family f h η (t, k - c, u) := by
        intro c
        have mat_106 : exists_alg_closed_valuation_extension (M := M) i' ι' (c : ℕ) hn (t, k - c, u) = ((t, k, u), i', ι') := by
          simp only [exists_alg_closed_valuation_extension, if_pos c.2]
          refine Prod.ext (Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)) rfl
          show (((k - c : Fin (m + 1)) : ℕ) + (c : ℕ)) % (m + 1) = k
          rw [← Fin.val_add, sub_add_cancel]
        have := (valuation_extension_injective (N := N) (M := M) i' ι' (c : ℕ) hn).extend_apply (coordinate_weight_family f h η) 0 (t, k - c, u)
        rw [mat_106] at this
        exact this
      rw [Fintype.sum_congr _ _ h_loc_5629]
      rw [Fintype.sum_equiv (Equiv.subLeft k) (fun c : Fin (m + 1) => coordinate_weight_family f h η (t, k - c, u))
        (fun k' : Fin (m + 1) => coordinate_weight_family f h η (t, k', u)) (fun c => rfl)]
      rfl
    have h2 : ∑ x ∈ Finset.range (r - (i' : ℕ)),
        Function.extend (exists_alg_closed_valuation_extension i' ι' (m + 1 + x) hn) (coordinate_weight_family f h η) 0 ((t, k, u), i', ι') =
        (r - (i' : ℕ)) • coordinate_weight_family f h η (t, k, u) := by
      have h_loc_5629 : ∀ x ∈ Finset.range (r - (i' : ℕ)),
          Function.extend (exists_alg_closed_valuation_extension i' ι' (m + 1 + x) hn) (coordinate_weight_family f h η) 0 ((t, k, u), i', ι') = coordinate_weight_family f h η (t, k, u) := by
        intro x _
        have mat_106 : exists_alg_closed_valuation_extension (N := N) (M := M) i' ι' (m + 1 + x) hn (t, k, u) = ((t, k, u), i', ι') := by
          simp only [exists_alg_closed_valuation_extension, if_neg (show ¬ m + 1 + x < m + 1 by omega)]
        have := (valuation_extension_injective (N := N) (M := M) i' ι' (m + 1 + x) hn).extend_apply (coordinate_weight_family f h η) 0 (t, k, u)
        rw [mat_106] at this
        exact this
      rw [Finset.sum_congr rfl h_loc_5629, Finset.sum_const, Finset.card_range]
    rw [h1, h2]
    funext j μ
    simp [local_section_transform_1, sign_order_of_bounds, nsmul_eq_mul, add_comm]
  · rw [if_neg hν]
    apply Finset.sum_eq_zero
    intro c _
    apply Function.extend_apply'
    rintro ⟨β', hβ'⟩
    apply hν
    unfold exists_alg_closed_valuation_extension at hβ'
    split_ifs at hβ' <;> simp only [Prod.mk.injEq] at hβ' <;> (obtain ⟨-, rfl, rfl⟩ := hβ'; rfl)

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
