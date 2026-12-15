import P.InvariantSiegelFamily_M72022
import P.WittCoordinateLift_M11873
set_option autoImplicit false

namespace ValuedFieldExtensions_3.CompatibleValuationFamily
open MvPolynomial Filter ValuedFieldExtensions_6 E291425

theorem exists_limit_polynomial_system (σ : RationalUltrascale) {M δ e : ℕ} (two : 2 ≤ δ) (n : σ.I → ℕ) (hn : Tendsto n σ.U atTop) (A : ∀ i, HomogeneousCoordinateMap base_field M δ e (n i)) :
    Nonempty (ModularDivisibilityData σ) := by
  obtain ⟨δ, κ, f, F, J, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7, iterate_ack_six_le_ack_eight, hierarchy_le_of_domain_vector, b, c⟩ := UltrafilterFieldPresentation.exists_limit_polynomial_system (Q := σ.Q)
    ⟨σ.U, Germ.coeRingHom (σ.U : Filter σ.I), σ.rep, σ.coe_rep, fun _ _ => Germ.coe_eq⟩ two n hn A
  refine ⟨⟨⟨M, δ, a1, f, a2, F, a3, J, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, fun x h => a7 x fun P p => h p⟩, κ, iterate_ack_six_le_ack_eight, hierarchy_le_of_domain_vector, fun x h => ⟨1, ?_⟩, fun G e h g => ?_⟩⟩
  · rw [one_smul]
    obtain ⟨p, q, r, s⟩ := b x ⟨h.1, fun P p => h.2.1 p, h.2.2.1, h.2.2.2⟩
    exact ⟨p, fun P a => q P a, r, s⟩
  · obtain ⟨x, ⟨p, q, r, s⟩, t⟩ := c G e h g
    exact ⟨x, ⟨p, fun P a => q P a, r, s⟩, t⟩

theorem dist_le_of_rare_residue_error : valuation_reduction_principle := fun h => by
  obtain ⟨N, δ, d, two, h⟩ : ∃ N δ d, 2 ≤ δ ∧ ∀ n : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : ValuedPolynomial_5.ProjectiveEndomorphismData K N δ),
      Module.finrank ℚ K = d ∧ (n : ℕ∞) < {x : Projectivization K (Fin (N + 1) → K) | f.FermionicVacuumRelations x.rep}.encard := by
    by_contra! c
    refine h fun N δ d two => ?_
    choose B hB using fun d => c N δ d two
    exact ⟨(Finset.range (d + 1)).sup B, fun K _ _ f l => (hB _ K _ inferInstance f rfl).trans
      (Nat.cast_le.2 (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l))))⟩
  obtain ⟨M, hM⟩ := exists_uniform_homogeneous_map_bound (k := base_field) N d
  exact ⟨⟨ℕ, hyperfilter ℕ, Nat.cast, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩,
    exists_limit_polynomial_system _ (e := d + 1) two id Nat.hyperfilter_le_atTop fun n => Classical.choice (by
      obtain ⟨K, _, _, f, a, b⟩ := h n
      exact hM δ n K f.F f.hom f.eq_zero_of_residue_pairings a b)⟩

end ValuedFieldExtensions_3.CompatibleValuationFamily
