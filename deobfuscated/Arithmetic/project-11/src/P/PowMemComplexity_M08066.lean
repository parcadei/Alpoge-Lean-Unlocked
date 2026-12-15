import Q.LinearFactorPowDvdOfWeightGap_M32042

noncomputable section

namespace ExplicitBounds_1

open MultivariatePolynomial_2

theorem pow_mem_complexity {S : Type} [CommRing S] (Φ : Mri_100 S) {a : S} {x : ℤ} (h : a ∈ Φ.F x) (k : ℕ) :
    a ^ k ∈ Φ.F (k * x) := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact Φ.mul ih h

theorem prod_pow_mem_filtration {S ι : Type} [CommRing S] (Φ : Mri_100 S) (t : Finset ι) (a : ι → S) (w : ι → ℤ)
    (h : ∀ i ∈ t, a i ∈ Φ.F (w i)) : ∏ i ∈ t, a i ∈ Φ.F (∑ i ∈ t, w i) := by
  induction t using Finset.cons_induction with
  | empty => simpa using Φ.one
  | cons i t hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact Φ.mul (h i (Finset.mem_cons_self i t)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

open MvPolynomial

variable {σ R : Type} [CommRing R] (w : σ → ℕ)

def weighted_polynomial_atlas_submodule (x : ℤ) : AddSubgroup (MvPolynomial σ R) where
  carrier := {P | ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x}
  add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := by simp
  neg_mem' := by
    intro P hP b hb
    exact hP b (by rwa [support_neg] at hb)

theorem mem_weighted_submodule_iff {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ weighted_polynomial_atlas_submodule w x ↔ ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x :=
  Iff.rfl

theorem constant_mem_weighted_submodule (a : R) : C a ∈ weighted_polynomial_atlas_submodule (σ := σ) w 0 := by
  intro b hb
  rw [C_apply] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp

theorem variable_mem_weighted_submodule (v : σ) : (X v : MvPolynomial σ R) ∈ weighted_polynomial_atlas_submodule w (w v) := by
  intro b hb
  rw [X] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

def polynomial_complexity_filtration : Mri_100 (MvPolynomial σ R) where
  F := weighted_polynomial_atlas_submodule w
  one := C_1 (R := R) ▸ constant_mem_weighted_submodule w 1
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    rw [map_add, Nat.cast_add]
    exact add_le_add (hP c hc) (hQ d hd)

theorem monotone_polynomial_complexity_filtration : Monotone (polynomial_complexity_filtration (R := R) w).F :=
  fun _ _ hxy _ hP b hb => (hP b hb).trans hxy

theorem mem_weighted_submodule_iff_1 {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ weighted_polynomial_atlas_submodule w (N : ℤ) ↔ weighted_polynomial_relation_1 w N P := by
  simp only [mem_weighted_submodule_iff, weighted_polynomial_relation_1, Nat.cast_le]

theorem prod_pow_mem_weighted_submodule {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ weighted_polynomial_atlas_submodule w' (w v)) (b : σ →₀ ℕ) :
    (b.prod fun v k => φ v ^ k) ∈ weighted_polynomial_atlas_submodule w' (Finsupp.weight w b) := by
  have h : _ ∈ weighted_polynomial_atlas_submodule w' _ := prod_pow_mem_filtration (polynomial_complexity_filtration w') b.support (fun v => φ v ^ b v)
    (fun v => (b v * w v : ℕ)) fun v _ => by
      simpa using pow_mem_complexity (polynomial_complexity_filtration w') (hφ v) (b v)
  simpa [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum] using h

theorem aeval_mem_weighted_submodule_2 {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ weighted_polynomial_atlas_submodule w' (w v)) {x : ℤ} {Q : MvPolynomial σ R} (hQ : Q ∈ weighted_polynomial_atlas_submodule w x) :
    aeval φ Q ∈ weighted_polynomial_atlas_submodule w' x := by
  rw [Q.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h := (polynomial_complexity_filtration w').mul (constant_mem_weighted_submodule w' (Q.coeff b))
    (prod_pow_mem_weighted_submodule w w' φ hφ b)
  rw [zero_add] at h
  exact monotone_polynomial_complexity_filtration w' (hQ b hb) h

end ExplicitBounds_1
