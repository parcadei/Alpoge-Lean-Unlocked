module
public import P.TraceEqZeroOfAnticommute_M67225
public import P.TorsionTraceObstruction_M72712

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem frame_bound_of_local_conditions (hLP : bounded_power_torsion_matrix_condition) (h_le_5627 : weierstrass_lattice_condition) {B : ℕ → ℕ}
    (hB : elliptic_bound_condition B) {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p d : ℕ}
    [Fact p.Prime] {L : Type} [Field L] [NumberField L] (f : Frame W p L) (hW : weierstrass_field_generator_condition W p)
    (hd : finrank ℚ F ≤ d) (hp : 1000 ≤ p) (factorial_smul_divided_power : 6 * d < p) (h_loc_19980 : 1000 * B (60 * d ^ 2) < p)
    {a b : F →+* L} (hab : a ≠ b) :
    ∃ (Ψ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))) (M : ℕ), 0 < M ∧ M ≤ p ^ 2 ∧
      Ψ.card ≤ 6 * d ^ 2 + 2 ∧ (∀ ψ ∈ Ψ, ψ.det ≠ 0 ∧ residue_matrix_period_condition ψ (f.τ a) (f.τ b)) ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), finite_place_order w (6 * p * M : L) = 0 →
        0 ≤ finite_place_order w (a (jInv_1 W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ∃ ψ ∈ Ψ, ((f.S s a).adjugate * ψ).trace = 0 := by
  have hp2 : p ≠ 2 := by omega
  have five_le_prime_1 : 5 ≤ p := by omega
  have h_loc_6601 : ∀ (s : L ≃ₐ[ℚ] L) (c : F →+* L), (f.S s c).det ≠ 0 := by
    intro s c h
    have h1 := f.det s c
    rw [h, ZMod.val_zero, pow_zero] at h1
    have h2 : f.ζ = 1 := s.injective (h1.trans (map_one s).symm)
    have h3 := f.root
    rw [h2, IsPrimitiveRoot.one_left_iff] at h3
    exact (Fact.out : p.Prime).one_lt.ne' h3
  have h_loc_4021 : ∀ s : L ≃ₐ[ℚ] L, (s : L →+* L).comp a = b →
      f.S s a * f.J a = f.J b * f.S s a ∨ f.S s a * f.J a = -(f.J b * f.S s a) := by
    intro s hs
    have h := f.galois_twisted_commutation s a
    rwa [hs] at h
  have h_loc_2793 : (f.J a).det ≠ 0 := det_ne_zero_of_torsion_condition (f.weierstrass_properties_1 a)
  obtain ⟨⟨K, h_ne_zero_118, hK⟩, Φ, h_le_248, hΦ, h_arg_11672⟩ := h_le_5627 p (f.J a) d (f.weierstrass_properties_1 a) five_le_prime_1 factorial_smul_divided_power
  by_cases hl : ∃ X, PrescribedLocalFactors X (f.τ a) (f.τ b)
  · obtain ⟨X₀, Y, M, hY, h_le_5730, h_loc_6356, h_loc_828, first_period_eq, hMp, combine_arithmetic_bounds⟩ :=
      hLP B hB F W p d L f a b hW hd hp h_loc_19980 hab hl
    refine ⟨Φ.image (Y * ·), M, first_period_eq, hMp, (Finset.card_image_le).trans h_le_248, ?_, ?_⟩
    · intro ψ hψ
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hψ
      refine ⟨?_, ?_⟩
      · rw [det_mul]
        exact mul_ne_zero h_loc_6356 (hΦ φ hφ).1
      · rw [hY] at h_loc_6356 ⊢
        exact torsion_trace_obstruction h_le_5730 h_loc_6356 (hΦ φ hφ).2.1 (hΦ φ hφ).2.2
    · intro w s hw hj hs hsab
      obtain ⟨h_le_3635, m, hm1, h_le_3771, aev_102⟩ := combine_arithmetic_bounds w s hw hj hs hsab
      have h_ne_zero_870 : (Y.adjugate * f.S s a).det ≠ 0 := by
        rw [det_mul, det_adjugate]
        exact mul_ne_zero (pow_ne_zero _ h_loc_6356) (h_loc_6601 s a)
      obtain ⟨φ, hφ, trace_bound_of_entry_bounds⟩ := h_arg_11672 (Y.adjugate * f.S s a) m h_ne_zero_870
        (adjugate_mul_commutes_or_anticommutes h_loc_6356 h_loc_828 (h_loc_4021 s hsab)) h_le_3635 hm1 h_le_3771 aev_102
      exact ⟨Y * φ, Finset.mem_image.mpr ⟨φ, hφ, rfl⟩, by rw [trace_adjugate_mul_rewrite, trace_bound_of_entry_bounds]⟩
  · have hnc : ∀ X, ¬ PrescribedLocalFactors X (f.τ a) (f.τ b) := fun X hX => hl ⟨X, hX⟩
    have h2 : 2 ≤ 6 * d ^ 2 + 2 := Nat.le_add_left 2 _
    have hM : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    by_cases hs₀ : ∃ s₀ : L ≃ₐ[ℚ] L, (s₀ : L →+* L).comp a = b
    · obtain ⟨s₀, hs₀⟩ := hs₀
      refine ⟨{f.S s₀ a, f.S s₀ a * K}, 1, one_pos, hM, Finset.card_le_two.trans h2, ?_, ?_⟩
      · intro ψ hψ
        refine ⟨?_, matrix_condition_of_no_local_factors ψ hnc⟩
        rcases Finset.mem_insert.mp hψ with rfl | hψ
        · exact h_loc_6601 s₀ a
        · rw [Finset.mem_singleton.mp hψ, det_mul]
          exact mul_ne_zero (h_loc_6601 s₀ a) h_ne_zero_118
      · intro w s _ _ _ hsab
        rcases signed_intertwiner_constraint hp2 h_loc_2793 hK (h_loc_6601 s a) (h_loc_4021 s hsab) (h_loc_4021 s₀ hs₀)
          with h | h
        · exact ⟨_, Finset.mem_insert_self _ _, h⟩
        · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩
    · refine ⟨∅, 1, one_pos, hM, by simp, by simp, ?_⟩
      intro w s _ _ _ hsab
      exact absurd ⟨s, hsab⟩ hs₀

end Corollaries_1.SubspaceDegree
