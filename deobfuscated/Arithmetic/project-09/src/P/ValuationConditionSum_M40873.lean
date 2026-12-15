import P.TensorPowerWedgeNeZero_M43419

noncomputable section

open w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.FiniteValuation

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (n : ℕ)

def differential_form_supported_on (S : Set K) (w : ⋀[K]^n (Ω[K⁄k])) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin n → K), (∀ a, c a ∈ S) ∧ (∀ a i, z a i ∈ S) ∧
    w = ∑ a, c a • wedgeD_1 k n (z a)

variable {k n} {O : ValuationSubring K}

theorem valuation_ring_zero_case : differential_form_supported_on k n (O : Set K) 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, by simp⟩

theorem differential_form_supported_on.add {w w' : ⋀[K]^n (Ω[K⁄k])} (h : differential_form_supported_on k n (O : Set K) w)
    (h' : differential_form_supported_on k n (O : Set K) w') : differential_form_supported_on k n (O : Set K) (w + w') := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := h
  obtain ⟨t', c', z', hc', hz', rfl⟩ := h'
  refine ⟨t + t', Fin.append c c', Fin.append z z', fun a => ?_, fun a i => ?_, ?_⟩
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;> simp [hc, hc']
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;> simp [hz, hz']
  · simp [Fin.sum_univ_add]

theorem valuation_condition_sum {ι : Type} (s : Finset ι) (f : ι → ⋀[K]^n (Ω[K⁄k]))
    (h : ∀ a ∈ s, differential_form_supported_on k n (O : Set K) (f a)) : differential_form_supported_on k n (O : Set K) (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valuation_ring_zero_case
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

theorem differential_form_supported_on.smul {w : ⋀[K]^n (Ω[K⁄k])} {d : K} (hd : d ∈ O)
    (h : differential_form_supported_on k n (O : Set K) w) :
    differential_form_supported_on k n (O : Set K) (d • w) := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := h
  exact ⟨t, fun a => d * c a, z, fun a => mul_mem hd (hc a), hz,
    by simp [Finset.smul_sum, smul_smul]⟩

theorem regular_wedge_of_mem_valuation_ring {z : Fin n → K} (hz : ∀ i, z i ∈ O) :
    differential_form_supported_on k n (O : Set K) (wedgeD_1 k n z) :=
  ⟨1, fun _ => 1, fun _ => z, fun _ => O.one_mem, fun _ => hz, by simp⟩

theorem regular_smul_tensor_power {m : ℕ} {w : ⋀[K]^n (Ω[K⁄k])} {d : K} (hd : d ∈ O)
    (h : differential_form_supported_on k n (O : Set K) w) :
    IsRegularOn_1 k n m (O : Set K)
      (d • PiTensorProduct.tprod K fun _ : Fin m => w : PluriForm_1 k K n m) := by
  classical
  obtain ⟨t, c, z, hc, hz, rfl⟩ := h
  let e := Fintype.equivFin (Fin m → Fin t)
  refine ⟨Fintype.card (Fin m → Fin t), fun a => d * ∏ i, c (e.symm a i), fun a i => z (e.symm a i),
    fun a => mul_mem hd (prod_mem fun i _ => hc _), fun a i j => hz _ _, ?_⟩
  have hsum := (PiTensorProduct.tprod K).map_sum
    fun (_ : Fin m) (a : Fin t) => c a • wedgeD_1 k n (z a)
  simp only [MultilinearMap.map_smul_univ] at hsum
  rw [hsum, Finset.smul_sum]
  simp only [smul_smul]
  exact (e.symm.sum_comp fun r => (d * ∏ i, c (r i)) •
    (PiTensorProduct.tprod K fun i => wedgeD_1 k n (z (r i)) : PluriForm_1 k K n m)).symm

end w_arith.Hyperbolic_1.FiniteValuation
