import P.DifferentialGeneratingSystem_M97374

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.PrimeCongruences
open AbelianSetting_1 CategoryTheory MonObj Matrix Multiplicative

variable {K : Ground_1} {A : AbelianVariety_1 K} {g : ℕ}

def pre (Φ : DifferentialGeneratingSystem A g) (n : ℕ+) (H : Subgroup (TranslatedThresholdFamily A)) : AddSubgroup (SiegelGeometry.power_series_order_ideal g → ZMod n) where
  carrier := {p | Φ.t n (ofAdd p) ∈ H}
  zero_mem' := by
    show Φ.t n (ofAdd 0) ∈ H
    rw [ofAdd_zero, map_one]; exact H.one_mem
  add_mem' {a b} ha hb := by
    show Φ.t n (ofAdd (a + b)) ∈ H
    rw [ofAdd_add, map_mul]; exact H.mul_mem ha hb
  neg_mem' {a} ha := by
    show Φ.t n (ofAdd (-a)) ∈ H
    rw [ofAdd_neg, map_inv]; exact H.inv_mem ha

theorem trace_span_of_paired_scalars (Φ : DifferentialGeneratingSystem A g) (n : ℕ+) (H : Subgroup (TranslatedThresholdFamily A)) (h : ∀ P ∈ H, ∀ s, arithmeticAction_1 s P ∈ H) :
    Stab Φ.L n (pre Φ n H) := fun s p hp => by
  show Φ.t n (ofAdd (pow_100 n (Φ.L.ρ s) *ᵥ p)) ∈ H
  rw [← Φ.law]; exact h _ hp s

theorem field_range_le_of_ratios_generate (Φ : DifferentialGeneratingSystem A g) (n : ℕ+) (P : TranslatedThresholdFamily A) (hP : P ^ (n : ℕ) = 1) : ∃ p, Φ.t n (ofAdd p) = P := by
  obtain ⟨x, hx⟩ := MonoidHom.mem_range.1 (((Φ.exists_intertwining_endomorphism n).2 P).2 hP)
  exact ⟨toAdd x, by rw [ofAdd_toAdd]; exact hx⟩

theorem tor (Φ : DifferentialGeneratingSystem A g) (n : ℕ+) (p : SiegelGeometry.power_series_order_ideal g → ZMod n) : Φ.t n (ofAdd p) ^ (n : ℕ) = 1 :=
  ((Φ.exists_intertwining_endomorphism n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)

theorem _root_.TorsionPoints_1.P.galois_weight_pairing : TorsionPoints_1.arithmetic_geometry_hypothesis_1 := by
  intro K _ A _ g Φ X hD hS hP n hn H hH
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  have hst := trace_span_of_paired_scalars Φ m H (fun P h s => (hH P h).2 s)
  obtain ⟨is_compatible_lie_extension, -, -, lie_103, h_arg_800, -⟩ := hS 1 ⊥ (fun s p hp => by
    rw [AddSubgroup.mem_bot] at hp ⊢; rw [hp, Matrix.mulVec_zero])
  have hX : 1 ≤ X := le_trans lie_103 h_arg_800
  by_cases hpr : (m : ℕ).Prime ∧ X < m
  · obtain ⟨u, hu, h1, h2⟩ := hP m (pre Φ m H) hst hpr.1 hpr.2
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine ⟨1, f, one_pos, hX, ?_, ?_, fun _ _ P h_loc_14008 => ?_⟩
    · intro P h_mem_1963
      obtain ⟨p, rfl⟩ := field_range_le_of_ratios_generate Φ m P h_mem_1963
      exact (congrArg (· ∈ H) (hf m p)).mpr (h1 p)
    · intro P h_loc_14008
      obtain ⟨p, rfl⟩ := field_range_le_of_ratios_generate Φ m P (hH P h_loc_14008).1
      refine ⟨Φ.t m (ofAdd p), tor Φ m p, ?_⟩
      rw [pow_one]
      exact (hf m p).trans (congrArg (fun x => Φ.t m (ofAdd x)) (h2 p h_loc_14008))
    · obtain ⟨p, rfl⟩ := field_range_le_of_ratios_generate Φ m P (hH P h_loc_14008).1
      exact (hf m p).trans (congrArg (fun x => Φ.t m (ofAdd x)) (h2 p h_loc_14008))
  · obtain ⟨N, u, hu, hN, hNX, h1, h2⟩ := hS m (pre Φ m H) hst
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine ⟨N, f, hN, hNX, ?_, ?_, fun h_loc_21736 h2' => absurd ⟨h_loc_21736, h2'⟩ hpr⟩
    · intro P h_mem_1963
      obtain ⟨p, rfl⟩ := field_range_le_of_ratios_generate Φ m P h_mem_1963
      exact (congrArg (· ∈ H) (hf m p)).mpr (h1 p)
    · intro P h_loc_14008
      obtain ⟨p, rfl⟩ := field_range_le_of_ratios_generate Φ m P (hH P h_loc_14008).1
      obtain ⟨q, hq⟩ := h2 p h_loc_14008
      refine ⟨Φ.t m (ofAdd q), tor Φ m q, ?_⟩
      rw [← map_pow (Φ.t m), ← ofAdd_nsmul, ← hq]
      exact hf m q

end TorsionPoints_1.P.PrimeCongruences
