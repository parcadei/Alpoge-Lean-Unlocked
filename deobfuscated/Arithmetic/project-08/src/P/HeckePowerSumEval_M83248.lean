module

public import P.MemHeckeRepresentativesIff_M82155
public import P.QParameterIdentity_M26652
public import P.HasFourierExpansion_M21290
import P.ExistsQExpansionIdealPow_M32128
import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace PolynomialMinor

open Function.Periodic

private lemma sum_hecke_representatives (m : ℕ) (F : ℕ × ℕ × ℕ → ℂ) :
    ∑ x ∈ hecke_representatives m, F x =
      ∑ ad ∈ m.divisorsAntidiagonal, ∑ b ∈ Finset.range ad.2, F (ad.1, b, ad.2) := by
  unfold hecke_representatives
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun ad _ ↦ ?_
    rw [Finset.sum_image]
    intro b _ b' _ h
    simpa using h
  · intro ad _ add_lt_of_lt_1 _ eva_108
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image, Finset.mem_range] at hx hx'
    obtain ⟨b, _, rfl⟩ := hx
    obtain ⟨b', _, h⟩ := hx'
    simp only [Prod.mk.injEq] at h
    exact eva_108 (Prod.ext h.1.symm h.2.2.symm)

private lemma esymm_replicate_self (x : ℂ) (r : ℕ) : (Multiset.replicate r x).esymm r = x ^ r := by
  have h := Multiset.powersetCard_self (Multiset.replicate r x)
  rw [Multiset.card_replicate] at h
  simp [Multiset.esymm, h, Multiset.prod_replicate]

private lemma sum_exp_pow_eq_ite_dvd (d k : ℕ) (hd : d ≠ 0) :
    ∑ b ∈ Finset.range d, Complex.exp (2 * Real.pi * Complex.I / d) ^ (b * k) =
      if d ∣ k then (d : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp d hd
  have e : ∀ b ∈ Finset.range d, Complex.exp (2 * Real.pi * Complex.I / d) ^ (b * k) =
      (Complex.exp (2 * Real.pi * Complex.I / d) ^ k) ^ b :=
      fun b _ ↦ by rw [← pow_mul, Nat.mul_comm b k]
  rw [Finset.sum_congr rfl e]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd k).2 h]
    simp
  · have h1 : Complex.exp (2 * Real.pi * Complex.I / d) ^ k ≠ 1 :=
      fun h' ↦ h ((hζ.pow_eq_one_iff_dvd k).1 h')
    have h2 : (Complex.exp (2 * Real.pi * Complex.I / d) ^ k) ^ d = 1 := by
      rw [← pow_mul, Nat.mul_comm k d, pow_mul, hζ.pow_eq_one, one_pow]
    rw [geom_sum_eq h1, h2, sub_self, zero_div]

private lemma q_param_pow_eq_exp (d : ℕ) (hd : d ≠ 0) (z : ℂ) : qParam (d : ℝ) z ^ d = qParam 1 z := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd
  simp only [qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma q_param_hecke_transform (a b d : ℕ) (hd : d ≠ 0) (z : ℂ) :
    qParam 1 (((a : ℂ) * z + b) / d) =
      Complex.exp (2 * Real.pi * Complex.I / d) ^ b * qParam (d : ℝ) z ^ a := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd
  simp only [qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private def divisor_sum_coefficient (D : ℕ → ℤ) (r a d N : ℕ) : ℤ :=
  if a ∣ N ∧ r * (d ^ 2 - 1) ≤ d * (N / a) then d * D (d * (N / a) - r * (d ^ 2 - 1)) else 0

private lemma has_sum_hecke_series {r : ℕ} {D : ℕ → ℤ}
    (hD : ∀ w : ℍ, HasSum (fun n ↦ (D n : ℂ) * qParam 1 w ^ n) (qParam 1 w ^ r * upper_half_plane_value_2 w ^ r))
    {m a d : ℕ} (eventually_det_norm_controls_sum : a * d = m) (hm : m ≠ 0) (τ : ℍ) :
    HasSum (fun N ↦ (divisor_sum_coefficient D r a d N : ℂ) * qParam 1 τ ^ N)
      (qParam 1 τ ^ (r * m) * ∑ b ∈ Finset.range d, upper_half_plane_value_2 (hecke_action (a, b, d) τ) ^ r) := by
  have ha : a ≠ 0 := by rintro rfl; exact hm (by rw [← eventually_det_norm_controls_sum, zero_mul])
  have hd : d ≠ 0 := by rintro rfl; exact hm (by rw [← eventually_det_norm_controls_sum, mul_zero])
  have h_diff_4 : Complex.exp (2 * Real.pi * Complex.I / d) ^ d = 1 :=
    (Complex.isPrimitiveRoot_exp d hd).pow_eq_one
  have even_theta_relations_of_arithmetic_data : qParam (d : ℝ) τ ^ d = qParam 1 τ := q_param_pow_eq_exp d hd τ
  generalize hζ : Complex.exp (2 * Real.pi * Complex.I / d) = ζ at h_diff_4
  generalize ht : qParam (d : ℝ) τ = t at even_theta_relations_of_arithmetic_data
  generalize hq : qParam 1 (τ : ℂ) = q at even_theta_relations_of_arithmetic_data ⊢
  generalize hβ : r * (d ^ 2 - 1) = β
  have h_loc_10016 : r + β = r * d ^ 2 := by
    have h1 : d ^ 2 - 1 + 1 = d ^ 2 :=
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hd))
    rw [← hβ]
    calc r + r * (d ^ 2 - 1) = r * (d ^ 2 - 1 + 1) := by ring
      _ = r * d ^ 2 := by rw [h1]
  have hb : ∀ b ∈ Finset.range d, HasSum (fun n ↦ (D n : ℂ) * t ^ (a * (n + β)) * ζ ^ (b * (n + β)))
      (q ^ (r * m) * upper_half_plane_value_2 (hecke_action (a, b, d) τ) ^ r) := by
    intro b hb
    have hw : qParam 1 (hecke_action (a, b, d) τ : ℂ) = ζ ^ b * t ^ a := by
      rw [coe_hecke_action (mem_hecke_representatives_iff.2 ⟨eventually_det_norm_controls_sum, hm, Finset.mem_range.1 hb⟩), q_param_hecke_transform a b d hd,
        hζ, ht]
    have key : ζ ^ (b * β) * t ^ (a * β) * (ζ ^ b * t ^ a) ^ r = q ^ (r * m) := by
      have e1 : ζ ^ (b * β) * t ^ (a * β) * (ζ ^ b * t ^ a) ^ r =
          ζ ^ (b * (r + β)) * t ^ (a * (r + β)) := by ring
      have e2 : ζ ^ (b * (r * d ^ 2)) = (ζ ^ d) ^ (b * r * d) := by rw [← pow_mul]; ring_nf
      rw [e1, h_loc_10016, e2, h_diff_4, one_pow, one_mul, ← even_theta_relations_of_arithmetic_data, ← eventually_det_norm_controls_sum, ← pow_mul]
      ring_nf
    have h := (hD (hecke_action (a, b, d) τ)).mul_left (ζ ^ (b * β) * t ^ (a * β))
    rw [hw] at h
    convert h using 1
    · funext n
      ring
    · rw [← key]
      ring
  have hg := hasSum_sum hb
  rw [← Finset.mul_sum] at hg
  have hg' : HasSum (fun n ↦ (D n : ℂ) * t ^ (a * (n + β)) * (if d ∣ n + β then (d : ℂ) else 0))
      (q ^ (r * m) * ∑ b ∈ Finset.range d, upper_half_plane_value_2 (hecke_action (a, b, d) τ) ^ r) := by
    convert hg using 1
    funext n
    rw [← Finset.mul_sum, ← sum_exp_pow_eq_ite_dvd d (n + β) hd, hζ]
  set g := fun n : ℕ ↦ (D n : ℂ) * t ^ (a * (n + β)) * (if d ∣ n + β then (d : ℂ) else 0)
  set f := fun N : ℕ ↦ (divisor_sum_coefficient D r a d N : ℂ) * q ^ N
  have hfg : ∀ n, d ∣ n + β → f (a * ((n + β) / d)) = g n := by
    rintro n ⟨k, hk⟩
    have hle : β ≤ d * k := hk ▸ Nat.le_add_left β n
    have hsub : d * k - β = n := by rw [← hk, Nat.add_sub_cancel]
    simp only [f, g, hk, Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hd), divisor_sum_coefficient, hβ,
      Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero ha), dvd_mul_right, true_and, hle,
      hsub, ↓reduceIte]
    rw [← even_theta_relations_of_arithmetic_data]
    push_cast
    ring
  have hdvd : ∀ n, g n ≠ 0 → d ∣ n + β := by
    intro n hn
    by_contra h
    exact hn (by simp only [g, h, ↓reduceIte, mul_zero])
  rw [hasSum_iff_hasSum_of_ne_zero_bij (g := g) (fun x ↦ a * ((x.1 + β) / d))]
  · exact hg'
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    obtain ⟨k, hk⟩ := hdvd x hx
    obtain ⟨l, hl⟩ := hdvd y hy
    simp only [hk, hl, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)] at hxy
    have exists_compatible_local_transform : k = l := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) hxy
    subst exists_compatible_local_transform
    apply Subtype.ext
    change x = y
    omega
  · intro N hN
    have hN' : divisor_sum_coefficient D r a d N ≠ 0 :=
      fun h ↦ hN (by simp only [f, h, Int.cast_zero, zero_mul])
    unfold divisor_sum_coefficient at hN'
    rw [hβ] at hN'
    split_ifs at hN' with hc
    · obtain ⟨⟨s, rfl⟩, hle⟩ := hc
      rw [Nat.mul_div_cancel_left s (Nat.pos_of_ne_zero ha)] at hle
      have hn : d * s - β + β = d * s := Nat.sub_add_cancel hle
      have pairing_sub_left := hfg (d * s - β) ⟨s, hn⟩
      rw [hn, Nat.mul_div_cancel_left s (Nat.pos_of_ne_zero hd)] at pairing_sub_left
      refine ⟨⟨d * s - β, ?_⟩, ?_⟩
      · rw [Function.mem_support, ← pairing_sub_left]
        exact hN
      · simp only [hn, Nat.mul_div_cancel_left s (Nat.pos_of_ne_zero hd)]
    · exact absurd rfl hN'
  · rintro ⟨x, hx⟩
    exact hfg x (hdvd x hx)

theorem hecke_power_sum_eval (m r : ℕ) :
    ∃ c : ℕ → ℤ, has_fourier_expansion_1 1 (r * m) c
      fun τ ↦ ∑ x ∈ hecke_representatives m, upper_half_plane_value_2 (hecke_action x τ) ^ r := by
  obtain ⟨C, -, -, hC⟩ := q_parameter_identity
  have hj : has_fourier_expansion_1 1 1 C upper_half_plane_value_2 := fun τ ↦ by
    simpa using hC τ
  obtain ⟨D, -, hD⟩ := has_fourier_expansion_1.exists_q_expansion_ideal_pow (ι := Fin r) (⊤ : Ideal ℤ)
    (F := fun _ ↦ upper_half_plane_value_2) (c := fun _ ↦ C) (fun _ _ ↦ Submodule.mem_top) (fun _ ↦ hj) r
  have hD' : ∀ w : ℍ, HasSum (fun n ↦ (D n : ℂ) * qParam 1 w ^ n)
      (qParam 1 w ^ r * upper_half_plane_value_2 w ^ r) := by
    intro w
    have h := hD w
    simp only [Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin,
      esymm_replicate_self, mul_one, Nat.cast_one, algebraMap_int_eq, eq_intCast] at h
    exact h
  refine ⟨fun N ↦ ∑ ad ∈ m.divisorsAntidiagonal, divisor_sum_coefficient D r ad.1 ad.2 N, fun τ ↦ ?_⟩
  have h := hasSum_sum fun ad (eventually_det_norm_controls_sum : ad ∈ m.divisorsAntidiagonal) ↦
    has_sum_hecke_series hD' (Nat.mem_divisorsAntidiagonal.1 eventually_det_norm_controls_sum).1
      (Nat.mem_divisorsAntidiagonal.1 eventually_det_norm_controls_sum).2 τ
  rw [← Finset.mul_sum, ← sum_hecke_representatives m fun x ↦ upper_half_plane_value_2 (hecke_action x τ) ^ r] at h
  simpa [Finset.sum_mul] using h

end PolynomialMinor
