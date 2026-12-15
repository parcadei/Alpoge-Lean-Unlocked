module
public import Mathlib

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

def compare_local_sections (p : ℕ) {K : Type*} [CommRing K] (a b : K) : K :=
  ∑ i ∈ Finset.Ioo 0 p, a ^ i * b ^ (p - i) * ((p.choose i / p : ℕ) : K)

structure FrobeniusDerivation (p : ℕ) {A K : Type*} [CommRing A] [CommRing K] (π : A →+* K) (ε : K)
    (δ : A → K) : Prop where
  map_add : ∀ a b, δ (a + b) = δ a + δ b - ε * compare_local_sections p (π a) (π b)
  map_mul : ∀ a b, δ (a * b) = π a ^ p * δ b + π b ^ p * δ a

variable {p : ℕ} {A A' K K' : Type*} [CommRing A] [CommRing A'] [CommRing K] [CommRing K']

theorem map_compare_local_sections (φ : K →+* K') (a b : K) : φ (compare_local_sections p a b) = compare_local_sections p (φ a) (φ b) := by
  simp [compare_local_sections]

theorem add_pow_prime_with_correction (hp : p.Prime) (a b : K) :
    (a + b) ^ p = a ^ p + b ^ p + p * compare_local_sections p a b :=
  add_pow_prime_eq' hp a b

theorem compare_local_sections_zero_left (b : K) : compare_local_sections p 0 b = 0 :=
  Finset.sum_eq_zero fun i hi => by
    rw [zero_pow (Finset.mem_Ioo.1 hi).1.ne', zero_mul, zero_mul]

namespace FrobeniusDerivation

variable {π : A →+* K} {ε ε' : K} {δ δ' : A → K}

theorem map_zero_1 (h : FrobeniusDerivation p π ε δ) : δ 0 = 0 := by
  have := h.map_add 0 0
  rw [add_zero, π.map_zero, compare_local_sections_zero_left, mul_zero, sub_zero] at this
  exact left_eq_add.1 this

theorem map_one_1 (h : FrobeniusDerivation p π ε δ) : δ 1 = 0 := by
  have := h.map_mul 1 1
  rw [mul_one, π.map_one, one_pow, one_mul] at this
  exact left_eq_add.1 this

theorem add (h : FrobeniusDerivation p π ε δ) (h' : FrobeniusDerivation p π ε' δ') :
    FrobeniusDerivation p π (ε + ε') fun a => δ a + δ' a :=
  ⟨fun a b => by rw [h.map_add, h'.map_add]; ring, fun a b => by rw [h.map_mul, h'.map_mul]; ring⟩

theorem fg_adjoin_and_is_transcendence_basis (h : FrobeniusDerivation p π ε δ) (h' : FrobeniusDerivation p π ε' δ') :
    FrobeniusDerivation p π (ε - ε') fun a => δ a - δ' a :=
  ⟨fun a b => by rw [h.map_add, h'.map_add]; ring, fun a b => by rw [h.map_mul, h'.map_mul]; ring⟩

theorem expansion_const_mul (h : FrobeniusDerivation p π ε δ) (t : K) : FrobeniusDerivation p π (t * ε) fun a => t * δ a :=
  ⟨fun a b => by rw [h.map_add]; ring, fun a b => by rw [h.map_mul]; ring⟩

theorem pol_100 {ι : Type*} (s : Finset ι) (t w : ι → K) (γ : ι → A → K)
    (h : ∀ i ∈ s, FrobeniusDerivation p π (w i) (γ i)) :
    FrobeniusDerivation p π (∑ i ∈ s, t i * w i) fun a => ∑ i ∈ s, t i * γ i a := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [(h i hi).map_add]; ring
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [(h i hi).map_mul]; ring

theorem comp (h : FrobeniusDerivation p π ε δ) (ψ : A' →+* A) : FrobeniusDerivation p (π.comp ψ) ε fun a => δ (ψ a) :=
  ⟨fun a b => by rw [ψ.map_add, h.map_add]; rfl, fun a b => by rw [ψ.map_mul, h.map_mul]; rfl⟩

theorem map (h : FrobeniusDerivation p π ε δ) (φ : K →+* K') : FrobeniusDerivation p (φ.comp π) (φ ε) fun a => φ (δ a) :=
  ⟨fun a b => by simp [h.map_add, map_compare_local_sections], fun a b => by simp [h.map_mul]⟩

end FrobeniusDerivation

theorem frobenius_derivation_of_derivation [Fact p.Prime] [CharP K p] {B : Type*} [CommRing B] [Algebra B A]
    (π : A →+* K) (D : Derivation B A A) : FrobeniusDerivation p π 0 fun a => π (D a) ^ p :=
  ⟨fun a b => by simp [add_pow_char], fun a b => by simp [add_pow_char, mul_pow]⟩

theorem int_fermat_quotient_frobenius_derivation [hp : Fact p.Prime] [CharP K p] :
    FrobeniusDerivation p (Int.castRingHom K) 1 fun n : ℤ => (((n - n ^ p) / p : ℤ) : K) := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hd : ∀ n : ℤ, (p : ℤ) * ((n - n ^ p) / p) = n - n ^ p := fun n =>
    Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by simp))
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have : (a + b - (a + b) ^ p) / p = (a - a ^ p) / p + (b - b ^ p) / p - compare_local_sections p a b := by
      refine mul_left_cancel₀ hp0 ?_
      rw [mul_sub, mul_add, hd, hd, hd, add_pow_prime_with_correction hp.out]; ring
    rw [this, ← map_compare_local_sections]; simp
  · have : (a * b - (a * b) ^ p) / p = a ^ p * ((b - b ^ p) / p) + b ^ p * ((a - a ^ p) / p) +
        p * ((a - a ^ p) / p * ((b - b ^ p) / p)) := by
      refine mul_left_cancel₀ hp0 ?_
      have ha := hd a
      have hb := hd b
      rw [hd]
      linear_combination (-b ^ p - p * ((b - b ^ p) / p)) * ha - a * hb + mul_pow a b p * (-1)
    rw [this]; simp

end w_arith.AbelianHeights_1.valuation_level_condition
