import Mathlib
import P.AnalyticCriterionOfFieldTower_M84265
set_option autoImplicit false

namespace SiegelGeometry.holds_for_admissible_forms

open MvPolynomial

theorem constraint_indicator_product_identity : constraint_indicator_product := by
  intro m d _ _ Z i Q hind int_109 w hw
  classical
  let ev : MvPolynomial d ℂ →+* (Z → ℂ) := RingHom.pi fun z => eval ((z : m → ℂ) ∘ i)
  let Φ : MvPolynomial m ℂ →+* (Z → ℂ) := RingHom.pi fun z => eval (z : m → ℂ)
  let _ : Algebra (MvPolynomial d ℂ) (Z → ℂ) := ev.toAlgebra
  have exi_115 : ∀ r z, algebraMap (MvPolynomial d ℂ) (Z → ℂ) r z = eval ((z : m → ℂ) ∘ i) r :=
    fun _ _ => rfl
  have hΦ : ∀ f z, Φ f z = eval (z : m → ℂ) f := fun _ _ => rfl
  have h_loc_25116 : ∀ r, Φ (rename i r) = algebraMap (MvPolynomial d ℂ) (Z → ℂ) r := by
    intro r; funext z; rw [hΦ, exi_115, eval_rename]
  have hinj : Function.Injective (algebraMap (MvPolynomial d ℂ) (Z → ℂ)) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    exact hind r fun z hz => by simpa [exi_115] using congrFun hr ⟨z, hz⟩
  let C := integralClosure (MvPolynomial d ℂ) (Z → ℂ)
  have h_mem_2065 : algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h ∈ C := Subalgebra.algebraMap_mem _ _
  have hint : ∀ j, algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h * Φ (X j) ∈ C := by
    intro j
    obtain ⟨c, hc⟩ := Q.lc j
    have h0 : Polynomial.aeval (Φ (X j)) (Q.P j) = 0 := by
      funext z
      rw [Pi.zero_apply, ← int_109 z.1 z.2 j, residue_weighted_subobject, Polynomial.eval_map, Polynomial.aeval_def]
      change Pi.evalRingHom (fun _ : Z => ℂ) z _ = _
      rw [Polynomial.hom_eval₂]
      exact congrArg₂ (fun f x => Polynomial.eval₂ f x (Q.P j)) (RingHom.ext fun r => rfl)
        (by simp [hΦ])
    have e : algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h * Φ (X j) =
        algebraMap _ _ c * ((Q.P j).leadingCoeff • Φ (X j)) := by
      rw [Algebra.smul_def, hc, map_mul]; ring
    rw [e]
    exact isIntegral_algebraMap.mul (isIntegral_leadingCoeff_smul _ _ h0)
  have hgen : ∀ f : MvPolynomial m ℂ,
      ∃ N : ℕ, algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h ^ N * Φ f ∈ C := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      refine ⟨0, ?_⟩
      have := h_loc_25116 (MvPolynomial.C a)
      rw [rename_C] at this
      rw [pow_zero, one_mul, this]
      exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq =>
      obtain ⟨N, hN⟩ := hp
      obtain ⟨M, hM⟩ := hq
      refine ⟨N + M, ?_⟩
      have e : algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h ^ (N + M) * Φ (p + q) =
          algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h ^ M *
              (algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h ^ N * Φ p) +
            algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h ^ N *
              (algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h ^ M * Φ q) := by
        rw [map_add]; ring
      rw [e]
      exact add_mem (mul_mem (pow_mem h_mem_2065 _) hN) (mul_mem (pow_mem h_mem_2065 _) hM)
    | mul_X p j hp =>
      obtain ⟨N, hN⟩ := hp
      refine ⟨N + 1, ?_⟩
      have e : algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h ^ (N + 1) * Φ (p * X j) =
          (algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h ^ N * Φ p) *
            (algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h * Φ (X j)) := by
        rw [map_mul]; ring
      rw [e]
      exact mul_mem hN (hint j)
  let monodromy_sup := RingHom.ker (eval w : MvPolynomial d ℂ →+* ℂ)
  have : monodromy_sup.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c => ⟨MvPolynomial.C c, eval_C c⟩
  have h_inj_115 : Function.Injective (algebraMap (MvPolynomial d ℂ) C) :=
    fun a b hab => hinj (congrArg Subtype.val hab :)
  obtain ⟨integral_transform_congruence, -, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := C) monodromy_sup
    (((RingHom.injective_iff_ker_eq_bot _).1 h_inj_115).symm ▸ bot_le)
  have is_unit_of_matrix_base_change : ∀ t ∈ Ideal.map (rename i) monodromy_sup, ∃ N : ℕ, ∃ c ∈ integral_transform_congruence,
      (c : Z → ℂ) = algebraMap (MvPolynomial d ℂ) (Z → ℂ) Q.h ^ N * Φ t := by
    intro t ht
    change t ∈ Submodule.span _ _ at ht
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, hr, rfl⟩ := hx
      refine ⟨0, algebraMap _ C r, ?_, ?_⟩
      · have : r ∈ integral_transform_congruence.under (MvPolynomial d ℂ) := hQ ▸ hr
        exact this
      · rw [pow_zero, one_mul, h_loc_25116]; rfl
    | zero => exact ⟨0, 0, integral_transform_congruence.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨N, a, ha, hae⟩ := hx
      obtain ⟨M, b, hb, hbe⟩ := hy
      refine ⟨N + M, algebraMap _ C Q.h ^ M * a + algebraMap _ C Q.h ^ N * b,
        integral_transform_congruence.add_mem (integral_transform_congruence.mul_mem_left _ ha) (integral_transform_congruence.mul_mem_left _ hb), ?_⟩
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow,
        Subalgebra.coe_algebraMap, hae, hbe, map_add]
      ring
    | smul a x _ hx =>
      obtain ⟨N, c, hc, hce⟩ := hx
      obtain ⟨K, hK⟩ := hgen a
      refine ⟨K + N, ⟨_, hK⟩ * c, integral_transform_congruence.mul_mem_left _ hc, ?_⟩
      simp only [Subalgebra.coe_mul, hce, smul_eq_mul, map_mul]
      ring
  have eva_108 : vanishingIdeal ℂ Z ⊔ Ideal.map (rename i) monodromy_sup ≠ ⊤ := by
    intro htop
    obtain ⟨y, hy, t, ht, field_condition_of_dehomogenization_1⟩ :=
      Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : (1 : MvPolynomial m ℂ) ∈ _)
    have h_loc_10489 : Φ y = 0 := by
      funext z
      rw [hΦ, Pi.zero_apply]
      simpa [coe_aeval_eq_eval] using (mem_vanishingIdeal_iff.1 hy) z.1 z.2
    obtain ⟨N, c, hc, hce⟩ := is_unit_of_matrix_base_change t ht
    have h1 : Φ t = 1 := by rw [← map_one Φ, ← field_condition_of_dehomogenization_1, map_add, h_loc_10489, zero_add]
    have hle_103 : c = algebraMap _ C Q.h ^ N :=
      Subtype.ext (by rw [hce, h1, mul_one]; simp)
    have hN : Q.h ^ N ∈ monodromy_sup := by
      rw [← hQ, Ideal.under, Ideal.mem_comap, map_pow, ← hle_103]
      exact hc
    rw [RingHom.mem_ker, map_pow] at hN
    exact hw (eq_zero_of_pow_eq_zero hN)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ eva_108
  obtain ⟨z, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  refine ⟨z, ?_, ?_⟩
  · rw [mem_zeroLocus_iff]
    intro p hp
    exact (mem_vanishingIdeal_iff.1 (hle (le_sup_left (a := vanishingIdeal ℂ Z) hp))) z rfl
  · funext k
    have hk : X k - MvPolynomial.C (w k) ∈ monodromy_sup := by rw [RingHom.mem_ker]; simp
    have := (mem_vanishingIdeal_iff.1 (hle ((le_sup_right : Ideal.map (rename i) monodromy_sup ≤ _) (Ideal.mem_map_of_mem _ hk)))) z rfl
    simpa [sub_eq_zero] using this

end SiegelGeometry.holds_for_admissible_forms
