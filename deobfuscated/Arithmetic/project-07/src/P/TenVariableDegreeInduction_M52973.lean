module
public import P.ExpansionConstMul_M10997
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups

variable {A : Type*} [CommRing A] [Algebra A ℂ]

theorem has_fourier_expansion_1.ten_variable_degree_induction {N B : ℕ} {e : ℕ → A} {f : ℍ → ℂ} (hN : 0 < N)
    (hf : ∀ τ, f (ModularGroup.T • τ) = f τ) (he : has_fourier_expansion_1 N B e f) :
    has_fourier_expansion_1 1 (B / N) (fun n ↦ e (N * n + B % N)) f := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ = Complex.exp (2 * Real.pi * Complex.I / N) := ⟨_, rfl⟩
  have hprim : IsPrimitiveRoot ζ N := hζ ▸ Complex.isPrimitiveRoot_exp N hN.ne'
  have h_mem_816 : ∀ n, n % N ≠ B % N → algebraMap A ℂ (e n) = 0 := by
    intro n hn
    have hd := q_expansion_coeff_eq_zero hN
      (d := fun n ↦ algebraMap A ℂ (e n) * (ζ ^ n - ζ ^ B)) (fun τ ↦ by
        have h1 := he (ModularGroup.T • τ)
        rw [q_param_T, ← hζ, hf] at h1
        have h2 := (he τ).mul_left (ζ ^ B)
        convert h1.sub h2 using 1
        · funext m
          rw [mul_pow]
          ring
        · rw [mul_pow]
          ring) n
    rcases mul_eq_zero.mp hd with h | h
    · exact h
    · have hx := (hprim.isOfFinOrder hN.ne').pow_inj_mod.mp (sub_eq_zero.mp h)
      rw [← hprim.eq_orderOf] at hx
      exact absurd hx hn
  intro τ
  have hT : qParam (N : ℝ) (τ : ℂ) ≠ 0 := qParam_ne_zero _
  have hinj : Function.Injective (fun m : ℕ ↦ N * m + B % N) := fun a b hab ↦ by
    simpa [hN.ne'] using hab
  have hout : ∀ n ∉ Set.range (fun m : ℕ ↦ N * m + B % N),
      algebraMap A ℂ (e n) * qParam (N : ℝ) (τ : ℂ) ^ n = 0 := by
    intro n hn
    have eva_108 : n % N ≠ B % N := fun h ↦ hn ⟨n / N, by
      change N * (n / N) + B % N = n
      rw [← h]
      exact Nat.div_add_mod n N⟩
    rw [h_mem_816 n eva_108, zero_mul]
  have hsum := (hinj.hasSum_iff hout).mpr (he τ)
  rw [q_param_one_eq_pow_1 hN, ← hasSum_mul_left_iff (pow_ne_zero (B % N) hT)]
  convert hsum using 1
  · funext m
    simp only [Function.comp_apply]
    rw [pow_add, pow_mul]
    ring
  · conv_rhs => rw [← Nat.div_add_mod B N]
    rw [pow_add, pow_mul]
    ring

end ModularForm
