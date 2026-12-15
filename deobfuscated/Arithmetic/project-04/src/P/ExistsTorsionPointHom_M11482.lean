module
public import P.MatrixFactor_M98314
import P.EqZeroIffMemLattice_M64649
import P.SharpSzpiroConjectureHolds_M47446

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma div_mem_lattice_iff (L : PeriodPair) (p : ℕ) [NeZero p] (m n : ℤ) :
    ((m : ℂ) * L.ω₁ + n * L.ω₂) / p ∈ L.lattice ↔ (m : ZMod p) = 0 ∧ (n : ZMod p) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  constructor
  · intro h
    obtain ⟨k, l, e⟩ := PeriodPair.mem_lattice.mp h
    rw [eq_div_iff hp'] at e
    obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp L.indep ((p : ℝ) * k - m) ((p : ℝ) * l - n)
      (by simp only [Complex.real_smul]; push_cast; linear_combination e)
    exact ⟨⟨k, by exact_mod_cast (sub_eq_zero.mp h₁).symm⟩,
      ⟨l, by exact_mod_cast (sub_eq_zero.mp h₂).symm⟩⟩
  · rintro ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩
    exact PeriodPair.mem_lattice.mpr ⟨k, l, by push_cast; field_simp⟩

private lemma scaled_period_sub_mem_lattice_iff (p : ℕ) [NeZero p] (τ : ℍ) (v : Fin 2 → ZMod p)
    (m n : ℤ) : scaled_period_vector p v τ - ((m : ℂ) - n * τ) / p ∈ (period_pair_of_tau τ).lattice ↔
      v 0 = m ∧ v 1 = n := by
  have e : scaled_period_vector p v τ - ((m : ℂ) - n * τ) / p =
      (((((v 0).val : ℤ) - m : ℤ) : ℂ) * (period_pair_of_tau τ).ω₁ +
        (((n - ((v 1).val : ℤ)) : ℤ) : ℂ) * (period_pair_of_tau τ).ω₂) / p := by
    simp only [scaled_period_vector, period_pair_of_tau]
    push_cast
    ring
  rw [e, div_mem_lattice_iff]
  simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
  exact and_congr Iff.rfl eq_comm

theorem exists_torsion_point_hom {W' : WeierstrassCurve ℂ} {Λ : PeriodPair} {c : ℂ} (τ : ℍ)
    (p : ℕ) [Fact p.Prime] (hΛ : is_period_pair W' Λ) (hc : c ≠ 0)
    (h_le_4309 : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (period_pair_of_tau τ).lattice, z = c * ω) :
    ∃ e : (Fin 2 → ZMod p) →+ W'.toAffine.Point, torsion_basis_condition W' p e ∧
      ∀ v, e v = weierstrass_uniformization_point W' Λ (c * scaled_period_vector p v τ) := by
  have hF := sharp_szpiro_conjecture_holds_1
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h_lt_457 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hmul : ∀ ω, c * ω ∈ Λ.lattice ↔ ω ∈ (period_pair_of_tau τ).lattice := fun ω ↦
    ⟨fun h ↦ by
      obtain ⟨ω', h_loc_10146, e⟩ := (h_le_4309 _).mp h
      rwa [mul_left_cancel₀ hc e],
    fun h ↦ (h_le_4309 _).mpr ⟨ω, h, rfl⟩⟩
  have heq : ∀ a b, a - b ∈ Λ.lattice → weierstrass_uniformization_point W' Λ a = weierstrass_uniformization_point W' Λ b := by
    intro a b h
    rw [← sub_add_cancel a b, add_comm, weierstrass_map_add hF hΛ,
      (eq_zero_iff_mem_lattice hF hΛ _).mpr h, add_zero]
  let e : (Fin 2 → ZMod p) →+ W'.toAffine.Point :=
    AddMonoidHom.mk' (fun v ↦ weierstrass_uniformization_point W' Λ (c * scaled_period_vector p v τ)) fun v w ↦ by
      rw [← weierstrass_map_add hF hΛ]
      apply heq
      rw [← mul_add, ← mul_sub, hmul]
      have hsum : scaled_period_vector p v τ + scaled_period_vector p w τ =
          ((((v 0).val + (w 0).val : ℤ) : ℂ) - (((v 1).val + (w 1).val : ℤ) : ℂ) * τ) / p := by
        simp only [scaled_period_vector]
        push_cast
        ring
      rw [hsum, scaled_period_sub_mem_lattice_iff]
      simp
  refine ⟨e, ⟨(injective_iff_map_eq_zero e).mpr fun v wed_100 ↦ ?_, fun T hT ↦ ?_⟩, fun v ↦ rfl⟩
  · have h := (hmul _).mp ((eq_zero_iff_mem_lattice hF hΛ _).mp wed_100)
    have h0 := (scaled_period_sub_mem_lattice_iff p τ v 0 0).mp (by simpa using h)
    funext i
    fin_cases i
    · simpa using h0.1
    · simpa using h0.2
  · obtain ⟨z, rfl⟩ := uniformization_surjective hF hΛ T
    have hz : (p : ℂ) * z ∈ Λ.lattice := by
      rw [← eq_zero_iff_mem_lattice hF hΛ, ← nsmul_eq_mul]
      change uniformization_hom hF hΛ (p • z) = 0
      rw [map_nsmul]
      exact hT
    obtain ⟨ω, hω, h_arg_6936⟩ := (h_le_4309 _).mp hz
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hω
    refine ⟨![(m : ZMod p), ((-n : ℤ) : ZMod p)], heq _ _ ?_⟩
    have hz' : z = c * (((m : ℂ) - ((-n : ℤ) : ℂ) * τ) / p) := by
      rw [mul_div_assoc', eq_div_iff h_lt_457, mul_comm z, h_arg_6936, ← hmn]
      simp only [period_pair_of_tau]
      push_cast
      ring
    rw [hz', ← mul_sub, hmul, scaled_period_sub_mem_lattice_iff]
    simp

end Corollaries_1.SubspaceDegree
