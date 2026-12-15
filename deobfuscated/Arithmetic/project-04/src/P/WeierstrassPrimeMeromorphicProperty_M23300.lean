module

public import P.WeierstrassUniformizationCoordinate_M78254

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve

private theorem prod_torsion_smul_eq {G M : Type} [AddCommGroup G] [CommMonoid M] (f : G → M)
    {p k : ℕ} (hp : p.Prime) (s : Finset G) (hs : ∀ T, T ∈ s ↔ addOrderOf T = p) (hk : 0 < k)
    (hkp : k < p) : ∏ T ∈ s, f (k • T) = ∏ T ∈ s, f T := by
  have hcop : k.Coprime p := (hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hk hkp)).symm
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
  have h_loc_11547 : m.Coprime p := Nat.coprime_of_mul_modEq_one k
    (by rw [Nat.ModEq, mul_comm, hm, Nat.mod_eq_of_lt hp.one_lt])
  have hmem : ∀ n : ℕ, n.Coprime p → ∀ T ∈ s, n • T ∈ s := fun n hn T hT => by
    rw [hs] at hT ⊢
    rw [(hT ▸ hn.symm : (addOrderOf T).Coprime n).addOrderOf_nsmul, hT]
  have hinv : ∀ a b : ℕ, a * b % p = 1 → ∀ T ∈ s, a • b • T = T := fun a b hab T hT => by
    rw [smul_smul, ← mod_addOrderOf_nsmul, (hs T).1 hT, hab, one_smul]
  refine Finset.prod_nbij' (k • ·) (m • ·) (hmem k hcop) (hmem m h_loc_11547) ?_ ?_ fun _ _ => rfl
  · exact hinv m k (by rw [mul_comm]; exact hm)
  · exact hinv k m hm

theorem weierstrass_prime_meromorphic_property : meromorphic_weierstrass_condition_1 := by
  classical
  rintro ⟨C, hC⟩ h_loc_13670
  refine ⟨C, fun W p hΔ hp hp3 => ⟨fun T hT => hC W p T hΔ hp hp3 hT, ?_⟩⟩
  obtain ⟨s, hs, hcard, height_bound_prod⟩ := h_loc_13670 W p hΔ hp hp3
  refine ⟨s, hs, hcard, ?_⟩
  rw [Finset.prod_pow] at height_bound_prod
  set P := ∏ T ∈ s, twoCubic_1 W (T.xRep 0)
  have hmul : ∏ T ∈ s, ∏ k ∈ Finset.Ico 1 p, twoCubic_1 W ((k • T).xRep 0) = P ^ (p - 1) := by
    rw [Finset.prod_comm, Finset.prod_congr rfl fun k hk => prod_torsion_smul_eq
      (fun T => twoCubic_1 W (T.xRep 0)) hp s hs (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2,
      Finset.prod_const, Nat.card_Ico]
  simp only [torsion_point_invariant]
  rw [Finset.prod_div_distrib, Finset.prod_pow, hmul, Finset.prod_const, hcard, ← mul_div_assoc,
    div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ hΔ)), ← pow_mul W.Δ,
    mul_comm (p - 1), pow_mul W.Δ, ← height_bound_prod]
  ring

end Corollaries_1
