import P.FgAdjoinAndIsTranscendenceBasis_M98866

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.RingExpr

open Filter
open scoped NNReal

def measure_estimate_of_continuous_graph {k : Type} [Field k] (β : Valuation k ℝ≥0) : AbsoluteValue k ℝ where
  toFun a := β a
  map_mul' a b := by simp
  nonneg' a := NNReal.coe_nonneg _
  eq_zero' a := by simp
  add_le' a b := by
    have h : β (a + b) ≤ β a + β b := (β.map_add a b).trans (max_le le_self_add le_add_self)
    exact_mod_cast h

theorem coe_real_valuation {k : Type} [Field k] (β : Valuation k ℝ≥0) : ⇑(measure_estimate_of_continuous_graph β) = fun a => (β a : ℝ) := rfl

theorem valuation_absolute_value_nonarchimedean {k : Type} [Field k] (β : Valuation k ℝ≥0) : IsNonarchimedean (measure_estimate_of_continuous_graph β) := fun a b => by
  have h := β.map_add a b
  simp only [coe_real_valuation]
  exact_mod_cast h

section Mat

variable {k J : Type} [Field k] {r : ℕ} (v : k → ℝ) (A : Matrix (Fin r) J k) (ω : J → ℝ)

def isi_100 (a : Fin r → k) : ℝ := ⨆ j, v (∑ i, a i * A i j) * ω j

def top : ℝ := ⨆ p : Fin r × J, v (A p.1 p.2) * ω p.2

def valuation_constant : ℝ := ⨆ σ : Fin r → J, v (A.submatrix id σ).det * ∏ j, ω (σ j)

def valuation_scale : ℝ := max 1 (top v A ω) ^ r * max 1 (valuation_constant v A ω)⁻¹

def exists_finite_valuation_neighborhood (p : Fin r → k) : ℝ := (⨆ x : (Fin r → J) × Fin r,
  v ((A.submatrix id x.1).updateCol x.2 p).det * ∏ j ∈ Finset.univ.erase x.2, ω (x.1 j)) / valuation_constant v A ω

end Mat

structure supported_on (K : Type) : Type 1 where
  k : Type
  [field : Field k]
  φ : K → k
  v : AbsoluteValue k ℝ

attribute [instance] supported_on.field

variable {K : Type} [Field K]

variable (K) in
def gen : Filter (supported_on K) := ⨅ p : K × K,
  Filter.principal {τ | τ.φ (p.1 + p.2) = τ.φ p.1 + τ.φ p.2 ∧ τ.φ (p.1 * p.2) = τ.φ p.1 * τ.φ p.2 ∧ τ.φ 1 = 1}

theorem eventually_field_hom_supported : EventuallyFieldHom (gen K) fun τ : supported_on K => τ.φ :=
  ⟨fun a b => mem_iInf_of_mem (a, b) fun _ h => h.1, fun a b => mem_iInf_of_mem (a, b) fun _ h => h.2.1,
    mem_iInf_of_mem (0, 0) fun _ h => h.2.2⟩

theorem eventually_field_hom_transfer {I k : Type} [Field k] {U : Filter I} {φ : I → K → k} (h : EventuallyFieldHom U (B := fun _ => k) φ)
    {p : supported_on K → Prop} (hp : ∀ᶠ τ in gen K, p τ) : ∀ᶠ i in U, ∀ v, p ⟨k, φ i, v⟩ := by
  have ht : Tendsto (fun x : I × AbsoluteValue k ℝ => (⟨k, φ x.1, x.2⟩ : supported_on K)) (U ×ˢ ⊤) (gen K) :=
    tendsto_iInf.mpr fun q => tendsto_principal.mpr
      (tendsto_fst.eventually ((h.add q.1 q.2).and ((h.mul q.1 q.2).and h.one)))
  have := ht.eventually hp
  rw [← principal_univ, eventually_prod_principal_iff] at this
  exact this.mono fun i hi v => hi v trivial

theorem holds_of_eventually_generic {k : Type} [Field k] (φ : K →+* k) {p : supported_on K → Prop} (hp : ∀ᶠ τ in gen K, p τ)
    (v : AbsoluteValue k ℝ) : p ⟨k, φ, v⟩ :=
  (eventually_field_hom_transfer (EventuallyFieldHom.eventually_field_hom_of_ring_hom (pure ()) (B := fun _ => k) fun _ => φ) hp :) v

def supported_on.ana_100 (τ : supported_on K) (S : Finset K) : ℝ := ⨆ a : S, τ.v (τ.φ a)

variable (A : Subfield K)

def NaturalScalarFamilyCondition (f : ∀ τ : supported_on K, τ.k) : Prop := ∃ a ∈ A, ∀ᶠ τ in gen K, f τ = τ.φ a

def Mat_100 (f : supported_on K → ℝ) : Prop := ∃ S T : Finset K, (S : Set K) ⊆ A ∧ (T : Set K) ⊆ A ∧ (∃ t ∈ T, t ≠ 0) ∧
  ∀ᶠ τ in gen K, f τ = τ.ana_100 S / τ.ana_100 T

def EvenFourPointInequality (f : supported_on K → ℝ) : Prop := ∃ S T : Finset K, (S : Set K) ⊆ A ∧ (T : Set K) ⊆ A ∧ (∃ t ∈ S, t ≠ 0) ∧
  (∃ t ∈ T, t ≠ 0) ∧ ∀ᶠ τ in gen K, f τ = Real.log (τ.ana_100 S) - Real.log (τ.ana_100 T)

end w_arith.ValuedFieldExtensions_5.RingExpr
